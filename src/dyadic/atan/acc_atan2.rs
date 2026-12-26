// The accurate stage of atan2, which its drivers in `src/dyadic/atan.rs` try where the test of
// the second stage of the fast path fails (`fast_acc_atan2_dir2` and `acc_ziv_atan2_near`), and
// before `ziv` and `ziv_near`: bounds on atan2(y, x) at 2^-190, about 2^-187 apart, computed in
// integers, and the rounding of atan2(y, x) where both bounds round to the same `f64`. It is the
// stage of atan, asin and acos in `src/dyadic/atan/acc.rs`, whose header says how that computes,
// with the same table `ACC_ATAN` of atan(i / 64) at 2^-190 and the same reduction
// (`wide_angle` is `acc_angle` but for atan u), but with atan u at 2^-255 rather than 2^-127:
// the quotient u = |A| / B of the reduction, exact for the `f64`s y and x, from one long
// division of two digits (`wide_quot`), of which one approximation of the second, whose error
// is checked exactly (`quot_mid`), gives both of its bounds, and u times the Taylor polynomial
// of degree 12 in u^2 of atan u / u (`wide_q`). The first steps of the polynomial, whose errors
// the later ones scale down, run in `u128`s at 2^-131 (`wide_q_high`), and the last four and the
// product by u in pairs, with the high pair of their products (`mul_hi`). The bounds at 2^-190
// are then exact `Dyadic<3>`s (`wide_dyadic`), so that only their roundings to `f64` round.
// The hard cases of atan2 in `src/cr/tests/mpfr/hard_cases.wc` at which the second stage's test
// fails need up to 154.35 bits, more than the bounds of the stage of `acc.rs`, about 2^-124 of
// the result apart, decide.
//
// As in `acc.rs`, every step computes a lower and an upper bound, rounding each down and each
// up, so that the bounds hold by monotonicity and the bound on the remainder of the polynomial,
// and only their width, which decides how often the test passes, depends on the rest of the
// error analysis, which nothing needs to prove. The test `acc_atan2_bounds_hold` of
// `src/dyadic/atan/tests.rs` checks that the bounds are at most 2^-180 of atan2(y, x) apart
// where |atan2(y, x)| is at least 2^-7, at its random arguments and at the hard cases of atan2 in
// `hard_cases.wc`, but no proof bounds the width. The test `acc_atan2_settle_pins` checks, with
// and without an FMA, which of those hard cases reach the stage and which it leaves to `ziv`
// and `ziv_near` (`ACC2_PINS`).
//
// The numbers are integers scaled by a power of 2 and pairs, as in `acc.rs`. At each argument
// the drivers pass, the stage returns bounds or `None` (a decline, after which `ziv` or
// `ziv_near` computes atan2(y, x)): the steps that could go out of the range of their integers,
// or whose exact checks fail, return `None`, and the others stay in range (the comments at the
// less obvious ones say why), so that the stage does not panic. That is checked by reading.
//
// `rocq/theories/Model.v` transcribes each constant and function of this file, without the
// statements under `#[cfg(test)]`, in its module `DyadicAtan`, so it has to be updated along
// with them. The comment on each names its transcription and the proofs that use it.
// `rocq/theories/AccAtan2Arith.v` proves `mul_hi`, `sqr_hi`, `quot_mid`, `wide_quot` and
// `wide_dyadic`; `rocq/theories/AccAtan2Poly.v` the bounds of `HIGH_C` and `WIDE_C`, the
// polynomial `wide_q` (`wide_q_high_correct`, of its steps in `u128`s, `wide_q_correct` and
// `wide_q_atan`) and `wide_small`; and `rocq/theories/AccAtan2.v` `wide_angle`, `wide_round_dir`
// and `wide_round_near`, and the stage: `acc_atan2_bounds_correct`, that the bounds of
// `acc_atan2_bounds` bound atan2(y, x), `acc_atan2_dir_correct` and `acc_atan2_near_correct`,
// that a result of `acc_atan2_dir` or `acc_atan2_near` is atan2(y, x) rounded, and
// `acc_atan2_dir_some` and `acc_atan2_near_some`, that the models of both return at every y and
// x. These files build on those that the header of `acc.rs` names for the functions that this
// file takes from it.

use super::super::wide::mul_wide;
use super::super::Dyadic;
use super::acc::{
    acc_turn, add_pair, bit_len, f64_u128, failed, off, quot_dn, quot_loop, scaled, shl_pair,
    shr_pair, split, sub_pair, to_bounds, u128_f64, Bounds, Pair,
};
use super::acc_table::ACC_ATAN;
use super::TWO_128;

// floor(2^255 / (2k + 1)) for k from 0 to 3, the first coefficients of the Taylor polynomial of
// atan u / u in -u^2 at 2^-255, as pairs, each within 1 below 1 / (2k + 1), and `WIDE_C[0]` =
// 2^255 exactly: those of the steps of `wide_q` in pairs. `HIGH_C` has the others. 2^255 / d by
// 64-bit digits: hi = floor(2^127 / d) with the remainder r < d, and then floor(r 2^128 / d) as
// two digits m and l, each below 2^64 as r < d. The test `wide_c_exact` of
// `src/dyadic/atan/tests.rs` checks each entry, and is why it is `pub(super)`.
// `rocq/theories/Model.v` transcribes the entries as floor(2^255 / (2k + 1))
// (`DyadicAtan.WIDE_C`), which this block computes by reading, for the proofs of
// `wide_q_correct` and `wide_q_atan` in `rocq/theories/AccAtan2Poly.v`.
pub(super) const WIDE_C: [Pair; 4] = {
    let mut c = [(0, 0); 4];
    let mut k = 0;
    while k < 4 {
        let d = 2 * k as u128 + 1;
        let r = (1 << 127) % d;
        let m = (r << 64) / d;
        let l = (((r << 64) % d) << 64) / d;
        c[k] = ((1 << 127) / d, m << 64 | l);
        k += 1;
    }
    c
};

// floor(2^131 / (2k + 1)) for k = j + 4 and j from 0 to 8, the last coefficients of the Taylor
// polynomial of atan u / u in -u^2 at 2^-131, each within 1 below 1 / (2k + 1): those of the
// steps of `wide_q_high`. 2^131 is the largest power of 2 at which they fit in a `u128`, as
// 2^131 / 9 < 2^128 < 2^132 / 9. With 2^127 = q d + r, 2^131 / d = 16 q + 16 r / d. The test
// `high_c_exact` of `src/dyadic/atan/tests.rs` checks each entry, and is why it is
// `pub(super)`. `rocq/theories/Model.v` transcribes the entries as floor(2^131 / (2j + 9))
// (`DyadicAtan.HIGH_C`), which this block computes by reading, for the proof of
// `wide_q_high_correct` in `rocq/theories/AccAtan2Poly.v`.
pub(super) const HIGH_C: [u128; 9] = {
    let mut c = [0; 9];
    let mut j = 0;
    while j < 9 {
        let d = 2 * j as u128 + 9;
        // 16 r / d < 16 for the remainder r < d, so that the two parts share no bit.
        c[j] = (((1 << 127) / d) << 4) | ((((1 << 127) % d) << 4) / d);
        j += 1;
    }
    c
};

// 2^242 + 2^223 as a pair: the largest bound on v = u^2 at 2^-256 that the stage takes, so that
// |u| <= 2^-7 (1 + 2^-20) and v <= 2^-14 (1 + 2^-19), as `V_MAX` of `acc.rs` at 2^-127. The
// ranges of `wide_q` and `wide_q_high` rest on it. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.WIDE_VMAX`) for the proofs of `wide_small_correct` in
// `rocq/theories/AccAtan2Poly.v` and `wide_angle_correct` in `rocq/theories/AccAtan2.v` (the
// comment in `wide_angle`).
const WIDE_VMAX: Pair = ((1 << 114) + (1 << 95), 0);

// floor(a b / 2^256) if not `up`, and ceil(a b / 2^256) if `up`, for pairs a and b: the high
// pair of the 512-bit product, from the four products of their halves by `mul_wide`. With
// a b = hh 2^256 + (hl + lh) 2^128 + ll, the digit w1 at 2^128 sums the high half of ll and the
// low halves of hl and lh, with the carries c1 and c2 to 2^256, where hh, the high halves of hl
// and lh and the carries add up. w1 and the low half of ll are the bits that it drops. a b is
// at most (2^256 - 1)^2, so that the ceiling, and each sum before it, is below 2^256.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.mul_hi`) for the proof of
// `mul_hi_correct` in `rocq/theories/AccAtan2Arith.v`. `pub(super)` for the test
// `mul_hi_exact` of `src/dyadic/atan/tests.rs`, which checks it with `rug`'s integers.
#[inline(always)]
pub(super) fn mul_hi(a: Pair, b: Pair, up: bool) -> Pair {
    let (hh, hl, lh, ll) = (
        mul_wide(a.0, b.0),
        mul_wide(a.0, b.1),
        mul_wide(a.1, b.0),
        mul_wide(a.1, b.1),
    );
    let (w1, c1) = ll.0.overflowing_add(hl.1);
    let (w1, c2) = w1.overflowing_add(lh.1);
    let hi = add_pair(add_pair(hh, (0, hl.0)), (0, lh.0));
    let hi = add_pair(hi, (0, u128::from(c1) + u128::from(c2)));
    add_pair(hi, (0, u128::from(up && (w1 != 0 || ll.1 != 0))))
}

// floor(a^2 / 2^256) for a pair a: `mul_hi(a, a, false)`, but from three products by `mul_wide`
// where that takes four. With a^2 = hh 2^256 + 2 hl 2^128 + ll, 2 hl 2^128 is
// floor(hl / 2^127) 2^256 + (2 hl.1 mod 2^128) 2^128, and c is the carry of its second part and
// ll to 2^256, where hh, floor(hl / 2^127) and c add up. That sum and those before it are at
// most a^2 / 2^256 < 2^256. `rocq/theories/Model.v` transcribes it (`DyadicAtan.sqr_hi`) for the
// proof of `sqr_hi_correct` in `rocq/theories/AccAtan2Arith.v`. `pub(super)` for the test
// `mul_hi_exact` of `src/dyadic/atan/tests.rs`, which checks it with `rug`'s integers.
#[inline(always)]
pub(super) fn sqr_hi(a: Pair) -> Pair {
    let (hh, hl, ll) = (mul_wide(a.0, a.0), mul_wide(a.0, a.1), mul_wide(a.1, a.1));
    let c = ll.0.overflowing_add(hl.1 << 1).1;
    add_pair(add_pair(hh, shr_pair(hl, 127, false)), (0, u128::from(c)))
}

// 2^28: how far the second digit of `wide_quot` may be from its quotient on either side, which
// `quot_mid` checks exactly, so that the bounds of `wide_quot` are at most 2^29 apart. The one
// step of `quot_mid` leaves at most about 2^27, so that its check has room.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.QUOT_ERR`) for the proofs of
// `wide_quot_correct` in `rocq/theories/AccAtan2Arith.v` and `wide_small_correct` in
// `rocq/theories/AccAtan2Poly.v`.
const QUOT_ERR: u128 = 1 << 28;

// A q within 2^28 (`QUOT_ERR`) of Q = a 2^127 / b on either side, for a < 2^128 and any b,
// checked exactly, or `None` where the check fails or q goes out of the range of a `u128`: the
// `f64` quotient, as in `quot` of `acc.rs`, and one step of `quot_loop`, where `quot` takes two.
// For 2^127 <= b < 2^128, that leaves q within about 2^27 of Q (the comment on `quot`), but
// nothing rests on that but how often the check passes. It is then `None` only for some Q within
// 2^76 of 2^128, where the `f64` quotient may be 2^128, which `f64_u128` takes to 2^127. The
// check compares high halves alone: that of a 2^127 is a >> 1, and with k = b >> 100 =
// floor(2^28 b / 2^128), it passes where that and the high half of q b differ by at most k - 1.
// The low halves differ by less than 2^128, so that |q b - a 2^127| < k 2^128 <= 2^28 b. For
// b < 2^100, k = 0 and the check fails. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.quot_mid`) for the proof of `quot_mid_correct` in
// `rocq/theories/AccAtan2Arith.v`, from `quot_loop_range` of `rocq/theories/AccAtanArith.v`.
// `pub(super)` for the test `quot_mid_exact` of `src/dyadic/atan/tests.rs`, which checks it with
// `rug`'s integers.
#[inline(always)]
pub(super) fn quot_mid(a: u128, b: u128) -> Option<u128> {
    let bf = u128_f64(b);
    let q = f64_u128(u128_f64(a) / bf * (TWO_128 / 2.0));
    let q = quot_loop(a, b, bf, q, 1)?;
    if mul_wide(q, b).0.abs_diff(a >> 1) >= b >> 100 {
        return failed();
    }
    Some(q)
}

// Bounds [ql, qh] on Q = a 2^254 / b, for 2^127 <= b < 2^128 and a < 2^128, with
// qh <= ql + 2^29, or `None` where a check fails: q1 with q1 b <= a 2^127 from `quot_dn`,
// floor(a 2^127 / b) or one less but for some a 2^127 / b near 2^128 (below), the exact
// remainder r = a 2^127 - q1 b, of which the stage declines where it is not below 2^128, and
// then the q2 of `quot_mid`, within 2^28 (`QUOT_ERR`) of r 2^127 / b, which is below 2^128 as
// r < 2^128 <= 2 b. Q is q1 2^127 + r 2^127 / b, and so in
// [q1 2^127 + q2 - 2^28, q1 2^127 + q2 + 2^28]. r may be 0 or small, and q2 below 2^28: the
// lower bound on r 2^127 / b is then taken at 0, which holds as r >= 0, so that the bounds are
// 2^29 apart, and less only there. No sum overflows, as qh <= Q + 2^29 < 2^255 + 2^29. One
// approximation of the second digit gives both bounds, and 2^29 is nothing beside the 2^64 or
// so that the bounds at 2^-190 drop.
//
// It is `None` in two cases only. For some a 2^127 / b or r 2^127 / b within 2^76 of 2^128, the
// `f64` quotient is taken to 2^127, too far off for the steps (the comments on `quot` and
// `quot_mid`), after which q1 may be up to about 2^25 too small and r not below 2^128. And for
// some a 2^127 / b within about 2^-24 of an integer n, as `quot` may be up to 1 + 2^-24 away
// from it: just below n, `quot` may be n + 1, and then neither n + 1 nor n passes the check of
// `quot_dn`, and just above n, q1 may be n - 1, so that r >= b, which is not below 2^128 for
// some b within about 2^104 of 2^128.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.wide_quot`) for the proof of
// `wide_quot_correct` in `rocq/theories/AccAtan2Arith.v`, from `quot_dn_correct` of
// `rocq/theories/AccAtanArith.v` and `quot_mid_correct`. `pub(super)` for the test
// `wide_quot_exact` of `src/dyadic/atan/tests.rs`, which checks it with `rug`'s integers.
#[inline(always)]
pub(super) fn wide_quot(a: u128, b: u128) -> Option<(Pair, Pair)> {
    let q1 = quot_dn(a, b)?;
    let r = sub_pair((a >> 1, a << 127), mul_wide(q1, b));
    if r.0 != 0 {
        return failed();
    }
    let q2 = quot_mid(r.1, b)?;
    let q = (q1 >> 1, q1 << 127);
    Some((
        add_pair(q, (0, q2.saturating_sub(QUOT_ERR))),
        add_pair(add_pair(q, (0, q2)), (0, QUOT_ERR)),
    ))
}

// Bounds [sl, sh] at 2^-255 on sum_{k=4}^{12} (-v)^(k-4) / (2k + 1) for each v in [vl, vh] at
// 2^-128, for vh <= 2^114 + 2^95 + 1: the steps of `wide_q` from k = 12 to k = 4, by the same
// scheme, with each coefficient in [c, c + 1], but in `u128`s at 2^-131. The high half of a
// product v s, by `mul_wide`, is v s at 2^-131 rounded down, and 1 more is at least v s rounded
// up. The bounds are a few units apart, and the four steps that follow and the product by u
// multiply that width by v^4 u, at most about 2^-63, so that it adds less than 1 unit to that of
// the bounds at 2^-190. These cannot overflow: s stays in [2^126, 2^131 / 9 + 1], as
// c >= 2^131 / 25 - 1 > 2^126.3 and the high half of v s is below vh.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.wide_q_high`, and its loop as
// `DyadicAtan.wide_q_high_loop`) for the proof of `wide_q_high_correct` in
// `rocq/theories/AccAtan2Poly.v`. `pub(super)` for the test `wide_q_high_exact` of
// `src/dyadic/atan/tests.rs`, which checks it with `rug`'s integers.
#[inline(always)]
pub(super) fn wide_q_high(vl: u128, vh: u128) -> (Pair, Pair) {
    let (mut sl, mut sh) = (HIGH_C[8], HIGH_C[8] + 1);
    for &c in HIGH_C[..8].iter().rev() {
        (sl, sh) = (c - mul_wide(vh, sh).0 - 1, c + 1 - mul_wide(vl, sl).0);
    }
    // s 2^124, from 2^-131 to 2^-255, as pairs.
    ((sl >> 4, sl << 124), (sh >> 4, sh << 124))
}

// Bounds [sl, sh] at 2^-255 on atan u / u for each u >= 0 with v = u^2 in [vl, vh] at 2^-256,
// for vh <= `WIDE_VMAX`: S(v) = sum_{k=0}^{12} (-v)^k / (2k + 1) by Horner's scheme, as
// `acc_q` of `acc.rs`, which takes the bound on each side from the bound of the previous step
// that minimizes or maximizes it, with each coefficient in [c, c + 1]: s' = c - v s decreases
// with s and with v, and v s / 2^256 is rounded up by `mul_hi` for the lower bound and down for
// the upper. `wide_q_high` runs the steps from k = 12 to 4 in `u128`s, with v at 2^-128 as the
// high half of vl and that of vh plus 1, and the loop those from k = 3 to 0 in pairs. Then
// atan u = u S(u^2) - T u^27 with T in [0, 1/27] (`atan_tail_bounds` with n = 13 in
// `rocq/theories/AtanSeries.v`), and v^13 / 27 < 2^-186, which is 2^69 at 2^-255, so that
// atan u / u is in [sl - 2^69, sh]. These cannot overflow: vh.0 + 1 <= 2^114 + 2^95 + 1, and s
// stays in [2^250, 2^255 + 1], as the bounds of `wide_q_high` are from 2^126 2^124 up,
// c >= 2^255 / 7 - 1 and v s / 2^256 <= 2^241.01. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.wide_q`, and its loop as `DyadicAtan.wide_q_loop`) for the proofs of
// `wide_q_correct`, of the loop, and `wide_q_atan` in `rocq/theories/AccAtan2Poly.v`.
#[inline(always)]
fn wide_q(vl: Pair, vh: Pair) -> (Pair, Pair) {
    let (mut sl, mut sh) = wide_q_high(vl.0, vh.0 + 1);
    for &c in WIDE_C.iter().rev() {
        (sl, sh) = (
            sub_pair(c, mul_hi(vh, sh, true)),
            sub_pair(add_pair(c, (0, 1)), mul_hi(vl, sl, false)),
        );
    }
    // The remainder: atan u / u in [sl, sh] at 2^-255 for u >= 0.
    (sub_pair(sl, (0, 1 << 69)), sh)
}

// Bounds [xl, xh] at 2^-190 on atan |u| for each |u| in [ql, qh] 2^e, from pairs with
// 2^253 <= qh <= ql + 2^29 < 2^256, as `wide_quot` gives them, on which vh rests, or `None`
// where v = u^2 may be above `WIDE_VMAX` at 2^-256.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.wide_small`) for the proofs of
// `wide_small_correct` in `rocq/theories/AccAtan2Poly.v`, with `shr_pair_dn` and `shr_pair_up`
// of `rocq/theories/AccAtanPoly.v`, and of the bound on xh of `rocq/theories/AccAtan2.v` (the
// comment in `wide_angle`).
#[inline(always)]
fn wide_small(ql: Pair, qh: Pair, e: i64) -> Option<(Pair, Pair)> {
    // v = q^2 2^(2e), and `sqr_hi` gives q^2 / 2^256, at 2^(2e + 256), which a shift right by
    // -2e - 512 takes to 2^-256. That is at least 8 where |u| <= 2^-7 (1 + 2^-20), as qh >= 2^253
    // then gives e <= -260, and the stage declines where it is negative, where qh 2^e >= 2^-2.
    let s = u32::try_from(-2 * e - 512).ok()?;
    let vl = shr_pair(sqr_hi(ql), s, false);
    // vl = floor(ql^2 / 2^(s + 256)), so that ql^2 < (vl + 1) 2^(s + 256), and with M = 2^28
    // (`QUOT_ERR`) and qh <= ql + 2 M, qh^2 <= ql^2 + 4 M (ql + M) < ql^2 + 4 M 2^256, so that
    // qh^2 < (vl + 4 M + 1) 2^(s + 256) for every s >= 0, without a second square.
    // vl <= 2^256 - 4 M - 2, as ql <= 2^256 - 2 M - 1, so that vl + 4 M + 1 does not overflow.
    let vh = add_pair(vl, (0, 4 * QUOT_ERR + 1));
    if vh > WIDE_VMAX {
        return None;
    }
    let (sl, sh) = wide_q(vl, vh);
    // atan |u| in [ql sl, qh sh] at 2^(e - 255), and `mul_hi` gives q s / 2^256, at 2^(e + 1),
    // which a shift right by -191 - e, at least 69 as e <= -260, takes to 2^-190.
    let s = u32::try_from(-191 - e).ok()?;
    Some((
        shr_pair(mul_hi(ql, sl, false), s, false),
        shr_pair(mul_hi(qh, sh, true), s, true),
    ))
}

// Bounds [rl, rh] at 2^-190 on atan(n / d) for each n in [nl, nh] 2^en and d in [dl, dh] 2^ed,
// for 0 < nl <= nh < 2^128 and 0 < dl <= dh < 2^128, and an estimate q of n / d in [0, 1.0004],
// which picks i, or `None` where the stage declines: `acc_angle` of `acc.rs`, but for atan |u|,
// which it takes from `wide_quot` and `wide_small` at 2^-255 where `acc_angle` takes it from
// `quot_dn`, `quot_up` and `atan_small` at 2^-127. That needs |A| and B exact, as they are for
// the `f64`s that `acc_atan2` passes, and the stage declines where they are not.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.wide_angle`, with the pairs of `ACC_ATAN`
// as `DyadicAtan.limbs_pair`) for the proof of `wide_angle_correct` in
// `rocq/theories/AccAtan2.v`, which copies the reduction of `acc_angle_correct` in
// `rocq/theories/AccAtanAngle.v`.
#[inline(always)]
fn wide_angle(n: Bounds, d: Bounds, q: f64) -> Option<(Pair, Pair)> {
    // 64 q rounded to an integer, at most 64. `as` takes a NaN to 0.
    let i = ((q * 64.0 + 0.5) as usize).min(64);
    let (nl, nh, en) = n;
    let (dl, dh, ed) = d;
    // Bounds on |A| and B, A = 64 n - i d and B = 64 d + i n, as pairs at 2^ea and 2^eb, and
    // whether A < 0.
    let (al, ah, ea, bl, bh, eb, neg) = if i == 0 {
        // u = n / d, with A = 64 n and B = 64 d, of which the factor 64 cancels.
        ((0, nl), (0, nh), en, (0, dl), (0, dh), ed, false)
    } else {
        // n and d at 2^e, e = min(en, ed), exactly, as pairs: n 2^(en - e) and d 2^(ed - e),
        // where these shifts are at most 64. A and B are then exact, with nothing dropped before
        // the subtraction, and below 2^(128 + 64 + 7).
        let e = en.min(ed);
        let sn = u32::try_from(en - e).ok().filter(|&s| s <= 64)?;
        let sd = u32::try_from(ed - e).ok().filter(|&s| s <= 64)?;
        let c = i as u128;
        let (pl, ph) = (scaled(nl, 64, sn), scaled(nh, 64, sn));
        let (ml, mh) = (scaled(dl, c, sd), scaled(dh, c, sd));
        let bl = add_pair(scaled(dl, 64, sd), scaled(nl, c, sn));
        let bh = add_pair(scaled(dh, 64, sd), scaled(nh, c, sn));
        // A in [pl - mh, ph - ml]. Where it may be of either sign, the stage declines.
        if pl >= mh {
            (sub_pair(pl, mh), sub_pair(ph, ml), e, bl, bh, e, false)
        } else if ph <= ml {
            (sub_pair(ml, ph), sub_pair(mh, pl), e, bl, bh, e, true)
        } else {
            return None;
        }
    };
    // atan |u| in [xl, xh] at 2^-190, 0 where A = 0.
    let (xl, xh) = if ah == (0, 0) {
        ((0, 0), (0, 0))
    } else {
        // |u| = |A| / B, with |A| in [al, ah] 2^ea and B in [bl, bh] 2^eb, ah and bh from 2^127
        // to 2^128. For the `f64`s of `acc_atan2`, n and d are m 2^75 with 75 zero bits at the
        // bottom, and so are A and B, below 2^200, of which `to_bounds` drops at most 72 bits:
        // it rounds nothing, al = ah and bl = bh, and |u| = Q 2^(ea - eb - 254) for the Q of
        // one long division, between 2^253 and 2^255. Just below 2^255, and at a few other Q,
        // `wide_quot` may decline (its comment says where).
        let (al, ah, ea) = to_bounds(al, ah, ea)?;
        let (bl, bh, eb) = to_bounds(bl, bh, eb)?;
        // An exact check: no `f64`s give bounds that differ here.
        if al != ah || bl != bh {
            return failed();
        }
        let (ql, qh) = wide_quot(al, bl)?;
        wide_small(ql, qh, ea - eb - 254)?
    };
    // atan(i / 64) in [t, t + 1] at 2^-190, and atan(n / d) = atan(i / 64) ± atan |u|. Where
    // A < 0, i >= 1 and t >= atan(1/64) 2^190 > 2^183.99, above xh <= 2^183 (1 + 2^-20) + 1:
    // in `wide_small`, vh <= `WIDE_VMAX` gives qh 2^e <= 2^-7 (1 + 2^-20), and sh <= 2^255 + 1.
    let [t0, t1, t2] = ACC_ATAN[i];
    let t = (u128::from(t2), u128::from(t1) << 64 | u128::from(t0));
    let t1 = add_pair(t, (0, 1));
    Some(if neg {
        (sub_pair(t, xh), sub_pair(t1, xl))
    } else {
        (add_pair(t, xl), add_pair(t1, xh))
    })
}

// Bounds at 2^-190 on |atan2(y, x)| and whether y < 0, for |y| and |x| normal and finite, and
// `None` elsewhere or where the stage declines. With n the smaller of |y| and |x| and d the
// larger, each split as in `acc_atan`, exactly, to m 2^75 at 2^(-k - 75), from 2^127 to 2^128:
// |atan2(y, x)| is atan(n / d) for x > 0 and |y| <= |x|, π - atan(n / d) for x < 0 and
// |y| <= |x|, π/2 - atan(n / d) for x > 0 and |y| > |x|, and π/2 + atan(n / d) for x < 0 and
// |y| > |x|, which `acc_turn` takes as the arms of `acc_acos` do. The `f64` quotient n / d, at
// most 1, only picks i in `wide_angle`. `pub(super)` for the test `acc_atan2_bounds_hold` of
// `src/dyadic/atan/tests.rs`. `rocq/theories/Model.v` transcribes it (`DyadicAtan.acc_atan2`)
// for the proof of `acc_atan2_bounds_correct` in `rocq/theories/AccAtan2.v`, with
// `acc_split_correct` of `rocq/theories/AccAtanFront.v` and `acc_turn_correct` of
// `rocq/theories/AccAtanAngle.v`.
#[inline(never)]
pub(super) fn acc_atan2(y: f64, x: f64) -> Option<(Pair, Pair, bool)> {
    let (ay, ax) = (y.abs(), x.abs());
    let normal = f64::MIN_POSITIVE..=f64::MAX;
    // Also false at a NaN.
    if !(normal.contains(&ay) && normal.contains(&ax)) {
        return None;
    }
    let (my, ky) = split(ay);
    let (mx, kx) = split(ax);
    let yb = (my << 75, my << 75, -ky - 75);
    let xb = (mx << 75, mx << 75, -kx - 75);
    let r = if ay <= ax {
        let a = wide_angle(yb, xb, ay / ax)?;
        if x > 0.0 {
            acc_turn(0, false, a)
        } else {
            acc_turn(2, true, a)
        }
    } else {
        let a = wide_angle(xb, yb, ax / ay)?;
        if x > 0.0 {
            acc_turn(1, true, a)
        } else {
            acc_turn(1, false, a)
        }
    };
    Some((r.0, r.1, y < 0.0))
}

// (-1)^neg p 2^-190 exactly, as a `Dyadic<3>`, for 0 < p < 2^192: p shifted left to
// [2^191, 2^192), with the exponent that undoes the shift, and `None` for p = 0 or p >= 2^192.
// The bounds of `acc_atan2` are at most π 2^190 + 2 < 2^192, so that only p = 0, the lower
// bound where |atan2(y, x)| is below about 2^-189, gives `None`. In place of `pair_dyadic` of
// `acc.rs`, which rounds to 128 bits, as the bounds are about 2^-187 apart.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.wide_dyadic`) for the proof of
// `wide_dyadic_correct` in `rocq/theories/AccAtan2Arith.v`, from `bit_len_correct` of
// `rocq/theories/AccAtanArith.v`.
#[inline(always)]
fn wide_dyadic(neg: bool, p: Pair) -> Option<Dyadic<3>> {
    let l = bit_len(p);
    if l == 0 || l > 192 {
        return None;
    }
    let s = 192 - l;
    let (hi, lo) = shl_pair(p, s);
    Some(Dyadic {
        neg,
        exp: -190 - i64::from(s),
        m: [lo as u64, (lo >> 64) as u64, hi as u64],
    })
}

// The bounds of `acc_atan2` as `Dyadic<3>`s [lo, hi] on atan2(y, x), exactly: [-rh, -rl] at
// 2^-190 where y < 0. `rocq/theories/Model.v` transcribes it (`DyadicAtan.acc_atan2_bounds`)
// for the proof of `acc_atan2_bounds_correct` in `rocq/theories/AccAtan2.v`.
#[inline(always)]
fn acc_atan2_bounds(y: f64, x: f64) -> Option<(Dyadic<3>, Dyadic<3>)> {
    if off() {
        return None;
    }
    let (rl, rh, neg) = acc_atan2(y, x)?;
    Some(if neg {
        (wide_dyadic(true, rh)?, wide_dyadic(true, rl)?)
    } else {
        (wide_dyadic(false, rl)?, wide_dyadic(false, rh)?)
    })
}

// atan2(y, x) rounded toward +∞ if `up` and toward -∞ otherwise, where both bounds of `bounds`
// round to the same `f64`, and `None` otherwise: `round_dir` of `acc.rs` at 3 limbs. Neither
// bound is zero (`wide_dyadic`), so that the bits compare no zeros of two signs.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.wide_round_dir`) for the proof of
// `wide_round_dir_correct` in `rocq/theories/AccAtan2.v`.
#[inline(always)]
fn wide_round_dir(bounds: Option<(Dyadic<3>, Dyadic<3>)>, up: bool) -> Option<f64> {
    let (lo, hi) = bounds?;
    let (lo, hi) = (lo.to_f64(up), hi.to_f64(up));
    if lo.to_bits() == hi.to_bits() {
        Some(lo)
    } else {
        None
    }
}

// atan2(y, x) rounded to nearest, ties to even, where both bounds of `bounds` round to it, and
// `None` otherwise: `round_near` of `acc.rs` at 3 limbs. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.wide_round_near`) for the proof of `wide_round_near_correct` in
// `rocq/theories/AccAtan2.v`.
#[inline(always)]
fn wide_round_near(bounds: Option<(Dyadic<3>, Dyadic<3>)>) -> Option<f64> {
    let (lo, hi) = bounds?;
    let (lo, hi) = (lo.to_f64_near(), hi.to_f64_near());
    if lo.to_bits() == hi.to_bits() {
        Some(lo)
    } else {
        None
    }
}

// atan2(y, x) rounded toward +∞ if `up` and toward -∞ otherwise by the stage, or `None` where
// it declines. Behind `#[inline(never)]`, as `acc_atan_dir` of `acc.rs`, so that its bounds live
// in its own frame rather than in that of the driver. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.acc_atan2_dir`) for the proofs of `acc_atan2_dir_correct` and
// `acc_atan2_dir_some` in `rocq/theories/AccAtan2.v`.
#[inline(never)]
pub(super) fn acc_atan2_dir(y: f64, x: f64, up: bool) -> Option<f64> {
    wide_round_dir(acc_atan2_bounds(y, x), up)
}

// atan2(y, x) rounded to nearest, ties to even, by the stage, or `None` where it declines.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.acc_atan2_near`) for the proofs of
// `acc_atan2_near_correct` and `acc_atan2_near_some` in `rocq/theories/AccAtan2.v`.
#[inline(never)]
pub(super) fn acc_atan2_near(y: f64, x: f64) -> Option<f64> {
    wide_round_near(acc_atan2_bounds(y, x))
}
