// The accurate stage of atan, which its drivers in `src/dyadic/atan.rs` try after the fast
// path and before `ziv` and `ziv_near`: bounds on f(x) = atan x about 2^-124 of its value
// apart, computed in integers, and the rounding of f(x) where both bounds round to the same
// `f64`. As in the accurate phase of x^y (`src/dyadic/pow/acc.rs`), every step computes a lower
// and an upper bound, rounding each down and each up, so that the bounds hold by monotonicity
// and the bound on the remainder of the polynomial, and only their width, which decides how
// often the test passes, depends on the rest of the error analysis, which nothing needs to
// prove. The test `acc_bounds_hold` of `src/dyadic/atan/tests.rs` checks that the bounds are
// at most 2^-121 of f(x) apart at its random arguments and at the hard cases of
// `src/cr/tests/mpfr/hard_cases.wc`, but no proof bounds the width. Of those hard cases, the
// stage settles all but one of the 37 at which the fast path fails, in the three roundings of
// atan: 8.940696716310023e-7 toward +∞, whose result is within about 2^-126 of an `f64`, goes
// on to `ziv` (`ACC_PINS`, which the test `acc_settle_pins` checks, with and without an FMA).
//
// In a crate that links `cr`, built for haswell, on CORE-MATH's hard cases that the tests use,
// the stage took the calls of atan from 2,140.11 to 449.27 instructions per call to nearest,
// and from 2,305.09 and 2,305.22 to 646.12 and 726.45 toward -∞ and +∞, or 68.5 to 79.0 %
// fewer, with every other set of arguments of the four functions at most 0.01 more per call,
// built for haswell and for x86-64, with and without an FMA (cachegrind chase=no, 2026-12-07,
// against 98ae70b6, where `ziv` settled these calls at 2 limbs). The code of that crate grew
// by 16,312 bytes of `.text` and 1,784 of `.rodata`, 1,560 of them the table `ACC_ATAN`, of 65
// entries of 24 bytes.
//
// The function is K π/2 ± atan(n / d) up to its sign, for n, d >= 0 that its front end
// `acc_atan` gives: n / d = t or 1 / t with t = |x|. With c = i / 64 for an
// i from 0 to 64 near 64 n / d,
//   atan(n / d) = atan(c) + atan(u), u = (n - c d) / (d + c n) = (64 n - i d) / (64 d + i n),
// as `atan_sub_table` of `rocq/theories/FastAtanIdent.v` states, with atan(i / 64) from the
// table `ACC_ATAN` at 2^-190, and |u| at most about 2^-7, where atan u is u times the Taylor
// polynomial of degree 8 in u^2 of atan u / u, by Horner's scheme (`acc_q`). The quotient u is
// the one division of the stage, with bounds checked exactly (`quot_dn` and `quot_up`).
//
// The numbers are integers scaled by a power of 2: "at 2^-k" is that integer times 2^-k, and a
// "pair" is the 256-bit integer hi 2^128 + lo as (hi, lo). At each argument the drivers pass,
// the stage returns bounds or `None` (a decline, after which `ziv` or `ziv_near` computes f(x)):
// the steps that could go out of the range of their integers, or whose exact checks fail,
// return `None`, and the others stay in range (the comments at the less obvious ones say why),
// so that the stage does not panic. That is checked by reading.
//
// `rocq/theories/Model.v` transcribes each constant and function of this file, without the
// statements under `#[cfg(test)]` (outside the tests, `failed` is `None` and `off` is false), in
// its module `DyadicAtan`, so it has to be updated along with them. The comment on each names
// its transcription and the proofs that use it. `rocq/theories/AccAtanTables.v` proves the
// table `ACC_ATAN` and the constant `ACC_PIO2` (`src/dyadic/atan/acc_table.rs`);
// `rocq/theories/AccAtanArith.v` the comparisons of pairs (`DyadicAtan.pair_lt` and
// `pair_le`), `add_pair`, `sub_pair`, `shl_pair`, `mul_wide` of two `u128`s as a pair,
// `scaled`, the pairs of the entries of `ACC_ATAN` and `ACC_PIO2` (`DyadicAtan.limbs_pair`),
// `bit_len`, `to_bounds`, `quot_dn` and `quot_up`; `rocq/theories/AccAtanPoly.v` `shr_pair`,
// `atan_small` and the polynomial `acc_q` (`acc_q_correct` and `acc_q_atan`);
// `rocq/theories/AccAtanAngle.v` `acc_angle` and `acc_turn`; `rocq/theories/AccAtanFront.v`
// `split` (`DyadicAtan.acc_split`); and `rocq/theories/AccAtan.v` `to_dyadics`,
// `round_dir` and `round_near`, and the stage of atan: `acc_atan_bounds_correct`, that the
// bounds of `acc_atan_bounds` bound atan x, `acc_atan_dir_correct` and `acc_atan_near_correct`,
// that a result of `acc_atan_dir` or `acc_atan_near` is atan x rounded, and `acc_atan_dir_some`
// and `acc_atan_near_some`, that the models of both return at every finite x. These files
// build on `rocq/theories/AccPowArith.v` for the operations of `src/dyadic/wide.rs`.

use super::super::wide::{mul_dn, mul_up, mul_wide, shr_dn, shr_up};
use super::super::{round, Dyadic};
use super::acc_table::{ACC_ATAN, ACC_PIO2};
use super::{HUGE_ATAN, TINY_ASIN, TWO_128};

// A 256-bit integer hi 2^128 + lo, as (hi, lo): a pair. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.Pair`) for the proofs of `rocq/theories/AccAtanArith.v` (`pv` and `pair_ok`).
type Pair = (u128, u128);

// Bounds [lo, hi] 2^e on a positive number, as `u128`s. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.Bounds`) for the proofs of `to_bounds_correct` in `rocq/theories/AccAtanArith.v`
// and `acc_angle_correct` in `rocq/theories/AccAtanAngle.v`.
type Bounds = (u128, u128, i64);

// floor(2^127 / (2k + 1)) for k from 0 to 8, the coefficients of the Taylor polynomial of
// atan u / u in -u^2 at 2^-127, each within 1 below 1 / (2k + 1), and `ACC_C[0]` = 2^127
// exactly. `rocq/theories/Model.v` transcribes the entries (`DyadicAtan.ACC_C`) for the proofs of
// `acc_q_correct` and `acc_q_atan` in `rocq/theories/AccAtanPoly.v`.
const ACC_C: [u128; 9] = {
    let mut c = [0; 9];
    let mut k = 0;
    while k < 9 {
        c[k] = (1 << 127) / (2 * k as u128 + 1);
        k += 1;
    }
    c
};

// 2^113 + 2^94: the largest bound on v = u^2 at 2^-127 that the stage takes, so that
// |u| <= 2^-7 (1 + 2^-20) and v <= 2^-14 (1 + 2^-19). `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.V_MAX`) for the proofs of `rocq/theories/AccAtanPoly.v` (`atan_small_correct`)
// and `rocq/theories/AccAtanAngle.v`.
const V_MAX: u128 = (1 << 113) + (1 << 94);

// a + b, for pairs whose sum is below 2^256. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.add_pair`) for the proofs of `rocq/theories/AccAtanArith.v`.
#[inline(always)]
fn add_pair(a: Pair, b: Pair) -> Pair {
    let (lo, carry) = a.1.overflowing_add(b.1);
    (a.0 + b.0 + u128::from(carry), lo)
}

// a - b, for pairs with a >= b. `rocq/theories/Model.v` transcribes it (`DyadicAtan.sub_pair`)
// for the proofs of `rocq/theories/AccAtanArith.v`.
#[inline(always)]
fn sub_pair(a: Pair, b: Pair) -> Pair {
    let (lo, borrow) = a.1.overflowing_sub(b.1);
    (a.0 - b.0 - u128::from(borrow), lo)
}

// a 2^s, for s < 256 and a < 2^(256 - s), so that no bit is lost. `rocq/theories/Model.v`
// transcribes it (`DyadicAtan.shl_pair`) for the proofs of `rocq/theories/AccAtanArith.v`.
#[inline(always)]
fn shl_pair((hi, lo): Pair, s: u32) -> Pair {
    if s >= 128 {
        (lo << (s - 128), 0)
    } else if s > 0 {
        (hi << s | lo >> (128 - s), lo << s)
    } else {
        (hi, lo)
    }
}

// floor(a / 2^s) if not `up`, and ceil(a / 2^s) if `up`, for a pair a and s >= 0: as
// `shr_dn` and `shr_up`, but to a pair. The ceiling is at most a, and so below 2^256.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.shr_pair`) for the proofs of
// `rocq/theories/AccAtanPoly.v` (`shr_pair_dn` and `shr_pair_up`).
#[inline(always)]
fn shr_pair((hi, lo): Pair, s: u32, up: bool) -> Pair {
    let (q, dropped) = if s >= 256 {
        ((0, 0), hi | lo != 0)
    } else if s >= 128 {
        (
            (0, hi >> (s - 128)),
            lo != 0 || hi & ((1 << (s - 128)) - 1) != 0,
        )
    } else if s > 0 {
        (
            (hi >> s, hi << (128 - s) | lo >> s),
            lo & ((1 << s) - 1) != 0,
        )
    } else {
        ((hi, lo), false)
    };
    add_pair(q, (0, u128::from(up && dropped)))
}

// The number of bits of a pair: 0 for 0, and l for a in [2^(l - 1), 2^l).
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.bit_len`) for the proofs of
// `rocq/theories/AccAtanArith.v`.
#[inline(always)]
fn bit_len((hi, lo): Pair) -> u32 {
    if hi != 0 {
        256 - hi.leading_zeros()
    } else {
        128 - lo.leading_zeros()
    }
}

// The pair as an `f64`, within 2^-52 of it: hi 2^128 dominates where hi != 0, and lo alone
// rounds once otherwise. `rocq/theories/Model.v` transcribes it (`DyadicAtan.pair_f64`, with
// `as f64` as `DyadicAtan.of_u128`) for `quot_rem`, whose proofs in
// `rocq/theories/AccAtanArith.v` need nothing of its value.
#[inline(always)]
fn pair_f64((hi, lo): Pair) -> f64 {
    hi as f64 * TWO_128 + lo as f64
}

// The bounds [lo, hi] at 2^e, two pairs, to bounds [lo', hi'] at 2^e' of `u128`s with
// 2^127 <= hi' < 2^128, lo' rounded down and hi' up, for hi != 0. `None` where hi' rounds up
// to 2^128. `rocq/theories/Model.v` transcribes it (`DyadicAtan.to_bounds`) for the proofs of
// `rocq/theories/AccAtanArith.v`.
#[inline(always)]
fn to_bounds(lo: Pair, hi: Pair, e: i64) -> Option<Bounds> {
    // At most an exact shift to the left, by up to 127 bits, where hi < 2^128.
    let s = i64::from(bit_len(hi)) - 128;
    Some((shr_dn(lo, s)?, shr_up(hi, s)?, e + s))
}

// Where an exact check of the stage fails: `None`, after which the stage declines. The tests
// count these (`check_failures`), and no hard case of `src/cr/tests/mpfr/hard_cases.wc` makes
// one. Outside the tests it is `None`, which `rocq/theories/Model.v` writes in place of each
// call.
#[inline(always)]
fn failed<T>() -> Option<T> {
    #[cfg(test)]
    FAILED.with(|f| f.set(f.get() + 1));
    None
}

#[cfg(test)]
thread_local! {
    // The number of exact checks of the stage that failed on this thread (`failed`).
    static FAILED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The number of exact checks of the accurate stage that failed on this thread since the last
/// call, which resets it. Only the tests that compare with MPFR call it, so it exists only where
/// they do: on 64-bit Linux and macOS, where `rug` is a dev-dependency.
#[cfg(all(
    test,
    target_pointer_width = "64",
    any(target_os = "linux", target_os = "macos")
))]
pub(crate) fn check_failures() -> usize {
    FAILED.with(|f| f.replace(0))
}

// a 2^127 - q b, as whether it is negative and its magnitude as an `f64`, within 2^-52 of it.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.quot_rem`) for the proofs of
// `rocq/theories/AccAtanArith.v`.
#[inline(always)]
fn quot_rem(a: u128, b: u128, q: u128) -> (bool, f64) {
    let x = (a >> 1, a << 127);
    let p = mul_wide(q, b);
    if p > x {
        (true, pair_f64(sub_pair(p, x)))
    } else {
        (false, pair_f64(sub_pair(x, p)))
    }
}

// An approximation of Q = a 2^127 / b, for 2^127 <= b < 2^128 and a < 2^128, within about 1 of
// it, or `None` where it is not below 2^128. The `f64` quotient q0 is within 2^-50 Q + 1 <=
// 2^78 of Q, and each step adds (Q - q) b / b in `f64`, with the remainder (Q - q) b exact
// (`quot_rem`), which leaves q within 2^-51 |Q - q| + 1 of Q: 2^27 after the first and
// 1 + 2^-24 after the second. Nothing rests on these bounds but how often the checks of
// `quot_dn` and `quot_up` pass. `rocq/theories/Model.v` transcribes it (`DyadicAtan.quot`, and
// its loop as `DyadicAtan.quot_loop`) for the proofs of `rocq/theories/AccAtanArith.v`.
#[inline(always)]
fn quot(a: u128, b: u128) -> Option<u128> {
    let bf = b as f64;
    // Saturates at u128::MAX, which the steps then bring back where Q < 2^128.
    let mut q = (a as f64 / bf * (TWO_128 / 2.0)) as u128;
    for _ in 0..2 {
        let (neg, r) = quot_rem(a, b, q);
        let c = (r / bf) as u128;
        q = if neg {
            q.checked_sub(c)?
        } else {
            q.checked_add(c)?
        };
    }
    Some(q)
}

// A q with q b <= a 2^127, that of `quot` or one less, checked exactly, and `None` where neither
// passes the check. `rocq/theories/Model.v` transcribes it (`DyadicAtan.quot_dn`) for the proof
// of `quot_dn_correct` in `rocq/theories/AccAtanArith.v`.
#[inline(always)]
fn quot_dn(a: u128, b: u128) -> Option<u128> {
    let x = (a >> 1, a << 127);
    let q = quot(a, b)?;
    if mul_wide(q, b) <= x {
        Some(q)
    } else if q != 0 && mul_wide(q - 1, b) <= x {
        Some(q - 1)
    } else {
        failed()
    }
}

// A q with q b >= a 2^127, that of `quot` or one more, checked exactly, and `None` where neither
// passes the check or q + 1 overflows. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.quot_up`) for the proof of `quot_up_correct` in `rocq/theories/AccAtanArith.v`.
#[inline(always)]
fn quot_up(a: u128, b: u128) -> Option<u128> {
    let x = (a >> 1, a << 127);
    let q = quot(a, b)?;
    if mul_wide(q, b) >= x {
        Some(q)
    } else {
        let q = q.checked_add(1)?;
        if mul_wide(q, b) >= x {
            Some(q)
        } else {
            failed()
        }
    }
}

// Bounds [sl, sh] at 2^-127 on atan u / u for each u >= 0 with v = u^2 in [vl, vh] at 2^-127,
// for vh <= `V_MAX`: S(v) = sum_{k=0}^{8} (-v)^k / (2k + 1) by Horner's scheme, which takes
// the bound on each side from the bound of the previous step that minimizes or maximizes it,
// with each coefficient in [c, c + 1]: s' = c - v s decreases with s and with v. Then
// atan u = u S(u^2) - T u^19 with T in [0, 1/19] (`atan_tail_bounds` with n = 9 in
// `rocq/theories/AtanSeries.v`), and v^9 / 19 < 2^-127, so that atan u / u is in [sl - 1, sh].
// These cannot overflow: v s < 2^114 2^128, and s stays in [2^122, 2^127 + 1], as c >= 2^127 /
// 17 > 2^122.9 and v s 2^-127 <= 2^113.01. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.acc_q`, and its loop as `DyadicAtan.acc_q_loop`) for the proofs of
// `acc_q_correct`, of the loop, and `acc_q_atan` in `rocq/theories/AccAtanPoly.v`, and of the
// bound on xh of `rocq/theories/AccAtanAngle.v` (the comment in `acc_angle`).
#[inline(always)]
fn acc_q(vl: u128, vh: u128) -> (u128, u128) {
    let (mut sl, mut sh) = (ACC_C[8], ACC_C[8] + 1);
    for &c in ACC_C[..8].iter().rev() {
        (sl, sh) = (c - mul_up(vh, sh, 127), c + 1 - mul_dn(vl, sl, 127));
    }
    // The remainder: atan u / u in [sl, sh] at 2^-127 for u >= 0.
    (sl - 1, sh)
}

// Bounds [xl, xh] at 2^-190 on atan |u| for each |u| in [ql, qh] 2^e, from bounds [ql, qh]
// with 2^126 <= qh < 2^128, or `None` where v = u^2 may be above `V_MAX` at 2^-127.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.atan_small`) for the proofs of
// `atan_small_correct` in `rocq/theories/AccAtanPoly.v` and of the bound on xh of
// `rocq/theories/AccAtanAngle.v` (the comment in `acc_angle`).
#[inline(always)]
fn atan_small(ql: u128, qh: u128, e: i64) -> Option<(Pair, Pair)> {
    // v = q^2 2^(2e) is q^2 at 2^-127 shifted right by -2e - 127. `shr_dn` and `shr_up` decline
    // where that is not below 2^128, as for a q of 2^126 or above at e >= -63.
    let s = -2 * e - 127;
    let (vl, vh) = (shr_dn(mul_wide(ql, ql), s)?, shr_up(mul_wide(qh, qh), s)?);
    if vh > V_MAX {
        return None;
    }
    let (sl, sh) = acc_q(vl, vh);
    // atan |u| in [ql sl, qh sh] at 2^(e - 127), shifted right to 2^-190 by -63 - e, which is
    // at least 70: qh >= 2^126 and qh^2 2^(2e + 127) <= V_MAX give e <= -133. ql sl < 2^128 2^127
    // and qh sh <= (2^128 - 1) (2^127 + 1) < 2^256.
    let s = u32::try_from(-63 - e).ok()?;
    Some((
        shr_pair(mul_wide(ql, sl), s, false),
        shr_pair(mul_wide(qh, sh), s, true),
    ))
}

// The pair (x c) 2^s, for c <= 64 and s <= 64. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.scaled`) for the proofs of `rocq/theories/AccAtanArith.v`.
#[inline(always)]
fn scaled(x: u128, c: u128, s: u32) -> Pair {
    shl_pair(mul_wide(x, c), s)
}

// Bounds [rl, rh] at 2^-190 on atan(n / d) for each n in [nl, nh] 2^en and d in [dl, dh] 2^ed,
// for 0 < nl <= nh < 2^128 and 0 < dl <= dh < 2^128, and an estimate q of n / d in [0, 1.0004],
// which picks i, or `None` where the stage declines. Any i in [0, 64] gives bounds, so nothing
// depends on q but how often |u| <= 2^-7 (1 + 2^-20), as `atan_small` checks.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.acc_angle`, with the pairs of `ACC_ATAN`
// as `DyadicAtan.limbs_pair`) for the proof of `acc_angle_correct` in
// `rocq/theories/AccAtanAngle.v`.
#[inline(always)]
fn acc_angle(n: Bounds, d: Bounds, q: f64) -> Option<(Pair, Pair)> {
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
        // |u| = |A| / B in [ql, qh] 2^(ea - eb - 127), with |A| in [al, ah] 2^ea and B in
        // [bl, bh] 2^eb, ah and bh from 2^127 to 2^128. qh >= ah 2^127 / bh > 2^126.
        let (al, ah, ea) = to_bounds(al, ah, ea)?;
        let (bl, bh, eb) = to_bounds(bl, bh, eb)?;
        let (ql, qh) = (quot_dn(al, bh)?, quot_up(ah, bl)?);
        atan_small(ql, qh, ea - eb - 127)?
    };
    // atan(i / 64) in [t, t + 1] at 2^-190, and atan(n / d) = atan(i / 64) ± atan |u|. Where
    // A < 0, i >= 1 and t >= atan(1/64) 2^190 > 2^183.99, above xh < 2^183 (1 + 2^-18): with
    // s = -63 - e, (xh - 1) 2^s < qh sh and qh^2 <= vh 2^(2s - 1) in `atan_small`, so that
    // 2 (xh - 1)^2 < vh sh^2 <= V_MAX (2^127 + 1)^2 < 2^367 (1 + 2^-18).
    let [t0, t1, t2] = ACC_ATAN[i];
    let t = (u128::from(t2), u128::from(t1) << 64 | u128::from(t0));
    let t1 = add_pair(t, (0, 1));
    Some(if neg {
        (sub_pair(t, xh), sub_pair(t1, xl))
    } else {
        (add_pair(t, xl), add_pair(t1, xh))
    })
}

// Bounds [rl, rh] at 2^-190 on k π/2 + atan(n / d) if not `minus`, and on k π/2 - atan(n / d)
// if `minus`, from bounds [al, ah] at 2^-190 on atan(n / d), for k from 0 to 2, and k >= 1 if
// `minus`. π/2 is in [p, p + 1] at 2^-190 (`ACC_PIO2`). Where `minus`, k π/2 - atan(n / d) is
// at least π/2 - atan(1.0004) > 0.78, and the bounds stay positive: ah <= atan(1.0004) 2^190
// + 2 < k p. `rocq/theories/Model.v` transcribes it (`DyadicAtan.acc_turn`, with the pair of
// `ACC_PIO2` as `DyadicAtan.limbs_pair`) for the proof of `acc_turn_correct` in
// `rocq/theories/AccAtanAngle.v`.
#[inline(always)]
fn acc_turn(k: u32, minus: bool, (al, ah): (Pair, Pair)) -> (Pair, Pair) {
    let [p0, p1, p2] = ACC_PIO2;
    let p = (u128::from(p2), u128::from(p1) << 64 | u128::from(p0));
    // k p and k (p + 1), below 2^193.
    let (pl, ph) = match k {
        0 => ((0, 0), (0, 0)),
        1 => (p, add_pair(p, (0, 1))),
        _ => (shl_pair(p, 1), shl_pair(add_pair(p, (0, 1)), 1)),
    };
    if minus {
        (sub_pair(pl, ah), sub_pair(ph, al))
    } else {
        (add_pair(pl, al), add_pair(ph, ah))
    }
}

// The bounds [rl, rh] at 2^-190 on |f(x)|, of the sign of -1 if `neg`, as `Dyadic<2>`s [lo, hi]
// on f(x), which `round` rounds outward: lo down and hi up. rl and rh are below 2^193, and so
// four limbs each. `round` keeps 128 bits, so that each rounding adds at most 2^-127 of |f(x)|.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.to_dyadics`) for the proof of
// `to_dyadics_correct` in `rocq/theories/AccAtan.v`.
#[inline(always)]
fn to_dyadics(neg: bool, (rl, rh): (Pair, Pair)) -> (Dyadic<2>, Dyadic<2>) {
    let limbs = |(hi, lo): Pair| [lo as u64, (lo >> 64) as u64, hi as u64, (hi >> 64) as u64];
    if neg {
        (
            round::<2>(true, &limbs(rh), -190, false, false),
            round::<2>(true, &limbs(rl), -190, false, true),
        )
    } else {
        (
            round::<2>(false, &limbs(rl), -190, false, false),
            round::<2>(false, &limbs(rh), -190, false, true),
        )
    }
}

// f(x) rounded toward +∞ if `up` and toward -∞ otherwise, where both bounds of `bounds` round to
// the same `f64`, as `ziv_at` tests an enclosure, and `None` otherwise. Directed rounding is
// monotonic, so that number is then also the rounding of f(x). Neither bound is zero, so that
// the bits compare no zeros of two signs. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.round_dir`) for the proofs of `round_dir_correct` and `round_dir_some` in
// `rocq/theories/AccAtan.v`.
#[inline(always)]
fn round_dir(bounds: Option<(Dyadic<2>, Dyadic<2>)>, up: bool) -> Option<f64> {
    let (lo, hi) = bounds?;
    let (lo, hi) = (lo.to_f64(up), hi.to_f64(up));
    if lo.to_bits() == hi.to_bits() {
        Some(lo)
    } else {
        None
    }
}

// f(x) rounded to nearest, ties to even, where both bounds of `bounds` round to it, as
// `ziv_near_at` tests an enclosure, and `None` otherwise. `rocq/theories/Model.v` transcribes
// it (`DyadicAtan.round_near`) for the proofs of `round_near_correct` and `round_near_some` in
// `rocq/theories/AccAtan.v`.
#[inline(always)]
fn round_near(bounds: Option<(Dyadic<2>, Dyadic<2>)>) -> Option<f64> {
    let (lo, hi) = bounds?;
    let (lo, hi) = (lo.to_f64_near(), hi.to_f64_near());
    if lo.to_bits() == hi.to_bits() {
        Some(lo)
    } else {
        None
    }
}

// Whether the stage is off: in the tests only, where `set_inv_trig_acc` or `set_fast_path`
// turned it off, so that those tests still reach `ziv` and `ziv_near`. Outside the tests it is
// false, and `rocq/theories/Model.v` leaves it out of the transcriptions of its callers.
#[inline(always)]
fn off() -> bool {
    #[cfg(test)]
    {
        !super::acc_enabled() || !super::super::fast::fast_enabled()
    }
    #[cfg(not(test))]
    {
        false
    }
}

// The bits of t = |x| as t = m 2^-k, for a normal x: 2^52 <= m < 2^53. `rocq/theories/Model.v`
// transcribes it (`DyadicAtan.acc_split`, as `DyadicAtan.split` is `split` of
// `src/dyadic/atan.rs`) for the proof of `acc_split_correct` in
// `rocq/theories/AccAtanFront.v`.
#[inline(always)]
fn split(t: f64) -> (u128, i64) {
    let b = t.to_bits();
    (
        u128::from(b & ((1 << 52) - 1) | 1 << 52),
        1075 - (b >> 52) as i64,
    )
}

// Bounds at 2^-190 on atan |x| and whether x < 0, for 2^-27 <= |x| < 2^54, and `None` outside
// that range or where the stage declines. With t = |x| = m 2^-k, n = t and d = 1 for t <= 1,
// and n = 1 and d = t with atan t = π/2 - atan(1 / t) above, each exact, at 2^-127 for 1 and
// as m 2^75 at 2^(-k - 75) for t, so that each is from 2^127 to 2^128.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.acc_atan`) for the proof of
// `acc_atan_bounds_correct` in `rocq/theories/AccAtan.v`.
#[inline(never)]
pub(super) fn acc_atan(x: f64) -> Option<(Pair, Pair, bool)> {
    let t = x.abs();
    // Also false at a NaN.
    if !(TINY_ASIN..HUGE_ATAN).contains(&t) {
        return None;
    }
    let (m, k) = split(t);
    let tb = (m << 75, m << 75, -k - 75);
    let one = (1 << 127, 1 << 127, -127);
    let r = if t <= 1.0 {
        acc_turn(0, false, acc_angle(tb, one, t)?)
    } else {
        acc_turn(1, true, acc_angle(one, tb, 1.0 / t)?)
    };
    Some((r.0, r.1, x < 0.0))
}

// The bounds of `acc_atan` as `Dyadic<2>`s. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.acc_atan_bounds`) for the proof of `acc_atan_bounds_correct` in
// `rocq/theories/AccAtan.v`.
#[inline(always)]
fn acc_atan_bounds(x: f64) -> Option<(Dyadic<2>, Dyadic<2>)> {
    if off() {
        return None;
    }
    let (rl, rh, neg) = acc_atan(x)?;
    Some(to_dyadics(neg, (rl, rh)))
}

// atan x rounded toward +∞ if `up` and toward -∞ otherwise by the stage, or `None` where it
// declines. Behind `#[inline(never)]`, so that its bounds live in its own frame rather than in
// that of the driver. `rocq/theories/Model.v` transcribes it (`DyadicAtan.acc_atan_dir`)
// for the proofs of `acc_atan_dir_correct` and `acc_atan_dir_some` in
// `rocq/theories/AccAtan.v`.
#[inline(never)]
pub(super) fn acc_atan_dir(x: f64, up: bool) -> Option<f64> {
    round_dir(acc_atan_bounds(x), up)
}

// atan x rounded to nearest, ties to even, by the stage, or `None` where it declines.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.acc_atan_near`) for the proofs of
// `acc_atan_near_correct` and `acc_atan_near_some` in `rocq/theories/AccAtan.v`.
#[inline(never)]
pub(super) fn acc_atan_near(x: f64) -> Option<f64> {
    round_near(acc_atan_bounds(x))
}
