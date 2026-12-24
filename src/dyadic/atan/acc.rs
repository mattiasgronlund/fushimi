// The accurate stage of atan, asin and acos, which their drivers in `src/dyadic/atan.rs` try
// after the fast path and before `ziv` and `ziv_near`: bounds on f(x) about 2^-124 of its value
// apart, computed in integers, and the rounding of f(x) where both bounds round to the same
// `f64`. As in the accurate phase of x^y (`src/dyadic/pow/acc.rs`), every step computes a lower
// and an upper bound, rounding each down and each up, so that the bounds hold by monotonicity
// and the bound on the remainder of the polynomial, and only their width, which decides how
// often the test passes, depends on the rest of the error analysis, which nothing needs to
// prove. The test `acc_bounds_hold` of `src/dyadic/atan/tests.rs` checks that the bounds are
// at most 2^-121 of f(x) apart at its random arguments and at the hard cases of
// `src/cr/tests/mpfr/hard_cases.wc`, but no proof bounds the width. Of those hard cases, the
// stage settles all but two of the 195 at which the fast path fails, in the three roundings of
// atan, asin and acos: 8.940696716310023e-7 for atan toward +∞ and 1.7881393432608611e-6 for
// asin toward -∞, whose results are within about 2^-126 of an `f64`, go on to `ziv`
// (`ACC_PINS`, which the test `acc_settle_pins` checks, with and without an FMA).
// 1.7881393432608611e-6 for asin toward +∞ went on to `ziv` too until the upper bound of the
// last step of `acc_q` took its coefficient 1 exactly.
//
// In a crate that links `cr`, built for haswell, on CORE-MATH's hard cases that the tests use,
// the stage took the calls of atan from 2,140.11 to 449.27 instructions per call to nearest,
// and from 2,305.09 and 2,305.22 to 646.12 and 726.45 toward -∞ and +∞, those of asin from
// 5,268.68 to 1,086.70, and from 12,368.26 to 2,075.39 and 2,074.38, and those of acos from
// 10,446.08 to 1,717.37, and from 7,601.08 and 7,601.67 to 1,434.81 and 1,434.62, or 68.5 to
// 83.6 % fewer, with every other set of arguments of the four functions at most 0.02 more per
// call, built for haswell and for x86-64, with and without an FMA (cachegrind chase=no,
// 2026-12-07, against 98ae70b6, where `ziv` settled these calls at 2 limbs). The code of that
// crate grew by 76,456 bytes of `.text` and 1,784 of `.rodata`, 1,560 of them the table
// `ACC_ATAN`, of 65 entries of 24 bytes. Then `pair_dyadic`, in place of `round::<2>` for the
// `Dyadic<2>`s of the bounds, took the calls of atan from 449.27 to 430.72 instructions per
// call to nearest, and from 646.12 and 726.45 to 617.77 and 698.10 toward -∞ and +∞, those of
// asin from 1,086.70 to 1,051.30, and from 2,075.39 and 2,074.38 to 2,012.99 and 2,011.98, and
// those of acos from 1,717.37 to 1,663.61, and from 1,434.81 and 1,434.62 to 1,388.95 and
// 1,388.77, or 3.0 to 4.4 % fewer, with 3.0 to 10.1 fewer conditional branches per call, and
// no other set of arguments of the four functions took more instructions or conditional
// branches, to 0.01 per call, built for haswell and for x86-64, with and without an FMA
// (cachegrind chase=no, 2026-12-13, against 59d11120). The code of that crate grew by 7,408
// bytes of `.text`. Then the exact last step of `acc_q`, its steps in `u64`s, the conversions
// `u128_f64` and `f64_u128`, and the one step of `quot_up` from the quotient of `quot_dn`
// together took the calls of atan from 430.72 to 316.46 instructions per call to nearest, and
// from 617.77 and 698.10 to 443.89 and 524.21 toward -∞ and +∞, those of asin from 1,051.30 to
// 742.51, and from 2,012.99 and 2,011.98 to 1,469.04 and 1,300.74, and those of acos from
// 1,663.61 to 1,179.34, and from 1,388.95 and 1,388.77 to 971.77 and 971.58, or 24.9 to 35.4 %
// fewer, with 1.9 to 27.9 fewer conditional branches per call. Those of atan2, whose stage
// calls `quot_dn`, went from 1,976.34 to 1,820.69, and from 1,542.61 and 1,542.07 to 1,417.44
// and 1,416.90, or 7.9 to 8.1 % fewer. No other set of arguments of the four functions took
// more instructions or conditional branches, built for haswell and for x86-64, with and
// without an FMA (cachegrind chase=no, 2026-12-24, against 71b897b8). The code of that crate
// grew by 5,064 bytes of `.text`.
//
// Each function is K π/2 ± atan(n / d) up to its sign, for n, d >= 0 that its front end gives
// (`acc_atan`, `acc_asin` and `acc_acos`): n / d = t or 1 / t with t = |x| for atan, and t / r
// or r / t with r = √(1 - t^2), bounded by `sqrt1m`, for asin and acos. With c = i / 64 for an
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
// `bit_len`, `to_bounds`, the range of `f64_u128` (`f64_u128_range`), `quot_dn` and
// `quot_up`; `rocq/theories/AccAtanPoly.v` `shr_pair`, `atan_small` and the polynomial `acc_q`
// (`acc_q_correct` and `acc_q_atan`); `rocq/theories/AccAtanAngle.v` `acc_angle` and
// `acc_turn`; `rocq/theories/AccAtanFront.v` `split` (`DyadicAtan.acc_split`) and `sqrt1m`; and
// `rocq/theories/AccAtan.v` `pair_dyadic`, `to_dyadics`, `round_dir` and `round_near`, and the
// stage of atan: `acc_atan_bounds_correct`, that the bounds of `acc_atan_bounds` bound atan x,
// `acc_atan_dir_correct` and `acc_atan_near_correct`, that a result of `acc_atan_dir` or
// `acc_atan_near` is atan x rounded, and `acc_atan_dir_some` and `acc_atan_near_some`, that the
// models of both return at every finite x.
// `rocq/theories/AccAtanAsin.v` and `rocq/theories/AccAtanAcos.v` prove the same five of asin
// and acos. These files build on `rocq/theories/AccPowArith.v` for the operations of
// `src/dyadic/wide.rs`.
// The accurate stage of atan2 (`src/dyadic/atan/acc_atan2.rs`) takes from this file `split`,
// `acc_turn`, `quot_dn`, `quot_loop`, the conversions `u128_f64` and `f64_u128`, `bit_len`,
// `scaled`, `to_bounds`, the operations on pairs `add_pair`, `sub_pair`, `shl_pair` and
// `shr_pair`, and the table `ACC_ATAN`.
// `rocq/theories/AccAtan2Arith.v`, `rocq/theories/AccAtan2Poly.v` and
// `rocq/theories/AccAtan2.v` prove that stage (the header of `acc_atan2.rs` says which file
// proves what) from the proofs above of what it takes, and the comment on each of those
// functions names the proofs of these files that use it too. `wide_angle_correct` in
// `AccAtan2.v` takes the bounds of the entries of `ACC_ATAN` from `acc_row_bounds` of
// `rocq/theories/AccAtanAngle.v`, as `acc_angle_correct` does.

use super::super::wide::{mul_dn, mul_up, mul_wide, shr_dn, shr_up};
use super::super::Dyadic;
use super::acc_table::{ACC_ATAN, ACC_PIO2};
use super::{ASIN_S, HUGE_ATAN, TINY_ASIN, TWO_128};

// A 256-bit integer hi 2^128 + lo, as (hi, lo): a pair. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.Pair`) for the proofs of `rocq/theories/AccAtanArith.v` (`pv` and `pair_ok`).
pub(super) type Pair = (u128, u128);

// Bounds [lo, hi] 2^e on a positive number, as `u128`s. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.Bounds`) for the proofs of `to_bounds_correct` in `rocq/theories/AccAtanArith.v`,
// `acc_angle_correct` in `rocq/theories/AccAtanAngle.v` and `sqrt1m_correct` in
// `rocq/theories/AccAtanFront.v`.
pub(super) type Bounds = (u128, u128, i64);

// floor(2^127 / (2k + 1)) for k from 0 to 8, the coefficients of the Taylor polynomial of
// atan u / u in -u^2 at 2^-127, each within 1 below 1 / (2k + 1), and `ACC_C[0]` = 2^127
// exactly. `acc_q` takes those for k up to 4, and `ACC_C67` the others. `rocq/theories/Model.v`
// transcribes the entries (`DyadicAtan.ACC_C`) for the proofs of `acc_q_correct` and
// `acc_q_atan` in `rocq/theories/AccAtanPoly.v`.
const ACC_C: [u128; 9] = {
    let mut c = [0; 9];
    let mut k = 0;
    while k < 9 {
        c[k] = (1 << 127) / (2 * k as u128 + 1);
        k += 1;
    }
    c
};

// floor(2^67 / (2k + 1)) for k = 5 + j from 5 to 8, the coefficients of `ACC_C` from k = 5 up
// at 2^-67, from 2^62 to 2^64, each within 1 below 1 / (2k + 1), for the steps of `acc_q` in
// `u64`s. `rocq/theories/Model.v` transcribes it (`DyadicAtan.ACC_C67`, as a formula) for the
// proofs of `acc_c67_bounds`, `acc_q67_step` and `acc_q67_inv` in
// `rocq/theories/AccAtanPoly.v`. `pub(super)` for the test `acc_c67_exact` of
// `src/dyadic/atan/tests.rs`, which checks it with `rug`'s integers.
pub(super) const ACC_C67: [u64; 4] = {
    let mut c = [0; 4];
    let mut j = 0;
    while j < 4 {
        c[j] = ((1 << 67) / (2 * j as u128 + 11)) as u64;
        j += 1;
    }
    c
};

// 2^113 + 2^94: the largest bound on v = u^2 at 2^-127 that the stage takes, so that
// |u| <= 2^-7 (1 + 2^-20) and v <= 2^-14 (1 + 2^-19). `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.V_MAX`) for the proofs of `rocq/theories/AccAtanPoly.v` (`atan_small_correct`)
// and `rocq/theories/AccAtanAngle.v`.
const V_MAX: u128 = (1 << 113) + (1 << 94);

// 2^-74: the smallest |x| that the stage of acos takes. For a t = m 2^-k from it up, with
// 2^52 <= m < 2^53, k <= 126, so that W = 2^(2k) - m^2 in `sqrt1m` is below 2^252.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.tiny_acos`) for the proofs of
// `rocq/theories/AccAtanAcos.v`.
const TINY_ACOS: f64 = 1.0 / 18_889_465_931_478_580_854_784.0;

// a + b, for pairs whose sum is below 2^256. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.add_pair`) for the proofs of `rocq/theories/AccAtanArith.v`, and of
// `mul_hi_correct` and `wide_quot_correct` (through the `Local` lemma `add_low`) and
// `sqr_hi_correct` in `rocq/theories/AccAtan2Arith.v`, `wide_q_step`, `wide_q_correct`,
// `wide_q_atan` and `wide_small_correct` in `rocq/theories/AccAtan2Poly.v` and
// `wide_angle_correct` in `rocq/theories/AccAtan2.v`.
#[inline(always)]
pub(super) fn add_pair(a: Pair, b: Pair) -> Pair {
    let (lo, carry) = a.1.overflowing_add(b.1);
    (a.0 + b.0 + u128::from(carry), lo)
}

// a - b, for pairs with a >= b. `rocq/theories/Model.v` transcribes it (`DyadicAtan.sub_pair`)
// for the proofs of `rocq/theories/AccAtanArith.v`, and of `wide_quot_correct` in
// `rocq/theories/AccAtan2Arith.v`, `wide_q_step` and `wide_q_atan` in
// `rocq/theories/AccAtan2Poly.v` and `wide_angle_correct` in `rocq/theories/AccAtan2.v`.
#[inline(always)]
pub(super) fn sub_pair(a: Pair, b: Pair) -> Pair {
    let (lo, borrow) = a.1.overflowing_sub(b.1);
    (a.0 - b.0 - u128::from(borrow), lo)
}

// a 2^s, for s < 256 and a < 2^(256 - s), so that no bit is lost. `rocq/theories/Model.v`
// transcribes it (`DyadicAtan.shl_pair`) for the proofs of `rocq/theories/AccAtanArith.v`, and
// of `wide_dyadic_correct` in `rocq/theories/AccAtan2Arith.v`.
#[inline(always)]
pub(super) fn shl_pair((hi, lo): Pair, s: u32) -> Pair {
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
// `rocq/theories/AccAtanPoly.v` (`shr_pair_dn` and `shr_pair_up`), and of `sqr_hi_correct` in
// `rocq/theories/AccAtan2Arith.v` and `wide_small_correct` in
// `rocq/theories/AccAtan2Poly.v`.
#[inline(always)]
pub(super) fn shr_pair((hi, lo): Pair, s: u32, up: bool) -> Pair {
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
// `rocq/theories/AccAtanArith.v`, of `pair_dyadic_correct` in `rocq/theories/AccAtan.v` and of
// `wide_dyadic_correct` in `rocq/theories/AccAtan2Arith.v`.
#[inline(always)]
pub(super) fn bit_len((hi, lo): Pair) -> u32 {
    if hi != 0 {
        256 - hi.leading_zeros()
    } else {
        128 - lo.leading_zeros()
    }
}

// 2^64, exact.
const TWO_64: f64 = 18_446_744_073_709_551_616.0;

// x as an `f64`, within about 2^-52 of it: each 64-bit half of x rounded once, by the
// conversion of a `u64`, which is inline, and their sum once more. In place of `x as f64`,
// which calls compiler-rt's `__floatuntidf`: 36 instructions a call, 12 calls a stage call of
// atan and 20 of asin and acos, 18 % of the instructions of atan to nearest and 24 % of those
// of acos on CORE-MATH's hard cases with the conversions of `f64_u128` (callgrind, in a crate
// that links `cr`, built for haswell, on 59d11120). Nothing rests on its value but how often
// the checks of `quot_dn`, `quot_up`, `sqrt1m` and `quot_mid` of `acc_atan2.rs` pass.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.u128_f64`) for `pair_f64`, `quot`,
// `sqrt1m` and `quot_mid`, whose proofs in `rocq/theories/AccAtanArith.v`,
// `rocq/theories/AccAtanFront.v` and `rocq/theories/AccAtan2Arith.v` need nothing of its value.
// `pub(super)` for the test `u128_f64_close` of `src/dyadic/atan/tests.rs`, which checks it
// with `rug`'s integers.
#[inline(always)]
pub(super) fn u128_f64(x: u128) -> f64 {
    ((x >> 64) as u64) as f64 * TWO_64 + (x as u64) as f64
}

// c as a `u128`: c rounded toward 0 for c in [0, 2^128), as `c as u128`. With m the
// significand of c with the leading 1, below 2^53, and e its biased exponent, c is
// m 2^(e - 1075) from 1 up, and below 1, where e < 1023, the shift right is by 53 or more
// (by 63 at most, as m is a `u64`), which leaves 0. e is taken at most 1150, and as 1150 where
// the sign bit is set, so that the shift left is by at most 75 and the result below 2^128 for
// every c: from 2^128 up, where the sign bit is set, and at +∞ and a NaN, it is m 2^75, not
// `c as u128`. No caller passes a negative c, +∞ or a NaN, and only `quot` and `quot_mid` of
// `acc_atan2.rs` pass 2^128, where their quotient is near 2^128 and the stage may then decline.
// Nothing rests on the value but how often the exact checks of `quot_dn`, `quot_up`, `sqrt1m`
// and `quot_mid` pass. In place of `c as u128`, which calls compiler-rt's `__fixunsdfti`: 20
// instructions a call, 6 calls a stage call of atan and 9 of asin and acos (as for `u128_f64`).
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.f64_u128`) for `quot`, `sqrt1m` and
// `quot_mid`, whose proofs need only that it is below 2^128 (`f64_u128_range` in
// `rocq/theories/AccAtanArith.v`). `pub(super)` for the test `f64_u128_exact` of
// `src/dyadic/atan/tests.rs`, which checks it with `rug`'s integers.
#[inline(always)]
pub(super) fn f64_u128(c: f64) -> u128 {
    let b = c.to_bits();
    let e = (b >> 52).min(1150) as u32;
    let m = b & ((1 << 52) - 1) | 1 << 52;
    if e < 1075 {
        u128::from(m >> (1075 - e).min(63))
    } else {
        u128::from(m) << (e - 1075)
    }
}

// The pair as an `f64`, within about 2^-52 of it: hi 2^128 dominates where hi != 0, and lo
// alone otherwise. `rocq/theories/Model.v` transcribes it (`DyadicAtan.pair_f64`, with
// `u128_f64` as `DyadicAtan.u128_f64`) for `quot_rem` and `sqrt1m`, whose proofs in
// `rocq/theories/AccAtanArith.v` and `rocq/theories/AccAtanFront.v` need nothing of its value.
#[inline(always)]
fn pair_f64((hi, lo): Pair) -> f64 {
    u128_f64(hi) * TWO_128 + u128_f64(lo)
}

// The bounds [lo, hi] at 2^e, two pairs, to bounds [lo', hi'] at 2^e' of `u128`s with
// 2^127 <= hi' < 2^128, lo' rounded down and hi' up, for hi != 0. `None` where hi' rounds up
// to 2^128. `rocq/theories/Model.v` transcribes it (`DyadicAtan.to_bounds`) for the proofs of
// `rocq/theories/AccAtanArith.v`, and of `wide_angle_correct` in `rocq/theories/AccAtan2.v`.
#[inline(always)]
pub(super) fn to_bounds(lo: Pair, hi: Pair, e: i64) -> Option<Bounds> {
    // At most an exact shift to the left, by up to 127 bits, where hi < 2^128.
    let s = i64::from(bit_len(hi)) - 128;
    Some((shr_dn(lo, s)?, shr_up(hi, s)?, e + s))
}

// Where an exact check of the stage fails: `None`, after which the stage declines. The tests
// count these (`check_failures`), and no hard case of `src/cr/tests/mpfr/hard_cases.wc` makes
// one. Outside the tests it is `None`, which `rocq/theories/Model.v` writes in place of each
// call.
#[inline(always)]
pub(super) fn failed<T>() -> Option<T> {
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

// a 2^127 - q b, as whether it is negative and its magnitude as an `f64`, within about 2^-52 of
// it (`pair_f64`). `rocq/theories/Model.v` transcribes it (`DyadicAtan.quot_rem`) for the proofs
// of `rocq/theories/AccAtanArith.v`.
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

// n steps toward Q = a 2^127 / b from q, for 2^127 <= b < 2^128, a < 2^128 and bf = b as an
// `f64` (`u128_f64`), or `None` where q goes out of the range of a `u128`: each adds
// (Q - q) b / b in `f64`, with the remainder (Q - q) b exact (`quot_rem`), which leaves q
// within 2^-51 |Q - q| + 1 of Q. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.quot_loop`) for the proofs of `quot`, `quot_dn` and `quot_up` in
// `rocq/theories/AccAtanArith.v` (`quot_loop_range`), and of `quot_mid_correct` in
// `rocq/theories/AccAtan2Arith.v`, which uses `quot_loop_range`.
#[inline(always)]
pub(super) fn quot_loop(a: u128, b: u128, bf: f64, mut q: u128, n: u32) -> Option<u128> {
    for _ in 0..n {
        let (neg, r) = quot_rem(a, b, q);
        let c = f64_u128(r / bf);
        q = if neg {
            q.checked_sub(c)?
        } else {
            q.checked_add(c)?
        };
    }
    Some(q)
}

// An approximation of Q = a 2^127 / b, for 2^127 <= b < 2^128 and a < 2^128, within about 1 of
// it but for some Q within 2^76 of 2^128 (below), or `None` where it is not below 2^128. The
// `f64` quotient q0 is within about 2^-50 Q + 1 <= 2^78 of Q, and two steps of `quot_loop` leave
// q within 2^27 of Q after the first and 1 + 2^-24 after the second. Nothing rests on these
// bounds but how often the checks of `quot_dn` and `quot_up` pass. `rocq/theories/Model.v`
// transcribes it (`DyadicAtan.quot`) for the proofs of `rocq/theories/AccAtanArith.v`.
#[inline(always)]
fn quot(a: u128, b: u128) -> Option<u128> {
    let bf = u128_f64(b);
    // The `f64` quotient is at most 2^128, and that only where a rounds to 2^128 and b to 2^127,
    // so that a >= 2^128 - 2^74, b < 2^127 + 2^74 + 2^64 and Q > 2^128 - 3 2^74 - 2^65. Then
    // `f64_u128` takes it to 2^127, and the steps take q to 2^128, out of the range of a `u128`,
    // or leave it only within about 2^25 of Q, so that the exact checks on q may fail. The stage
    // then declines, and `ziv` or `ziv_near` gives the same result.
    let q = f64_u128(u128_f64(a) / bf * (TWO_128 / 2.0));
    quot_loop(a, b, bf, q, 2)
}

// A q with q b <= a 2^127, that of `quot` or one less, checked exactly, and `None` where neither
// passes the check. `rocq/theories/Model.v` transcribes it (`DyadicAtan.quot_dn`) for the proofs
// of `quot_dn_correct` in `rocq/theories/AccAtanArith.v` and `wide_quot_correct` in
// `rocq/theories/AccAtan2Arith.v`.
#[inline(always)]
pub(super) fn quot_dn(a: u128, b: u128) -> Option<u128> {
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

// A q with q b >= a 2^127, from a seed q0 near Q = a 2^127 / b: one step of `quot_loop` from
// q0, or one more, checked exactly, and `None` where neither passes the check, or where the step
// or the one more takes q out of the range of a `u128`. `acc_angle` passes the quotient of
// `quot_dn` for the lower bound on the same |u|, which is near Q, as the operands differ only by
// the outward roundings of `to_bounds` and the widths of the bounds on n and d: within a few
// units where these are exact, as for atan. One step then brings it within about 1 + 2^-50 of Q,
// where `quot` takes the `f64` quotient and two steps. Any q0 gives a q that passes the check,
// or `None`. `rocq/theories/Model.v` transcribes it (`DyadicAtan.quot_up`) for the proof of
// `quot_up_correct` in `rocq/theories/AccAtanArith.v`.
#[inline(always)]
fn quot_up(a: u128, b: u128, q0: u128) -> Option<u128> {
    let x = (a >> 1, a << 127);
    let q = quot_loop(a, b, u128_f64(b), q0, 1)?;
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

// floor(a b / 2^s) for 0 < s < 128: `mul_dn` of the same values, from one product of two
// `u64`s, which LLVM does not find in `mul_dn`'s product of two `u128`s. `rocq/theories/Model.v`
// transcribes it (`DyadicAtan.mul64_dn`), and `mul64_dn_eq` in `rocq/theories/AccAtanPoly.v`
// proves it equal to `Wide.mul_dn` for a, b < 2^64, for the steps of `acc_q` in `u64`s.
// `pub(super)` for the test `mul64_exact` of `src/dyadic/atan/tests.rs`, which checks it with
// `rug`'s integers.
#[inline(always)]
pub(super) fn mul64_dn(a: u64, b: u64, s: u32) -> u128 {
    (u128::from(a) * u128::from(b)) >> s
}

// ceil(a b / 2^s) for 0 < s < 128: `mul_up` of the same values, from one product of two `u64`s,
// as for `mul64_dn`, plus 1 where a bit that the shift drops is set. `rocq/theories/Model.v`
// transcribes it (`DyadicAtan.mul64_up`), and `mul64_up_eq` in `rocq/theories/AccAtanPoly.v`
// proves it equal to `Wide.mul_up` for a, b < 2^64, for the steps of `acc_q` in `u64`s.
// `pub(super)` for the test `mul64_exact`, as `mul64_dn`.
#[inline(always)]
pub(super) fn mul64_up(a: u64, b: u64, s: u32) -> u128 {
    let p = u128::from(a) * u128::from(b);
    (p >> s) + u128::from(p & ((1 << s) - 1) != 0)
}

// Bounds [sl, sh] at 2^-127 on atan u / u for each u >= 0 with v = u^2 in [vl, vh] at 2^-127,
// for vh <= `V_MAX`: S(v) = sum_{k=0}^{8} (-v)^k / (2k + 1) by Horner's scheme, which takes
// the bound on each side from the bound of the previous step that minimizes or maximizes it,
// with each coefficient in [c, c + 1]: s' = c - v s decreases with s and with v, for k from 8
// down to 1, and then the last step, k = 0, exact in its coefficient. Then
// atan u = u S(u^2) - T u^19 with T in [0, 1/19] (`atan_tail_bounds` with n = 9 in
// `rocq/theories/AtanSeries.v`), so that atan u / u is S(v) - T v^9, which the last step bounds.
// The steps for k from 8 down to 5 take `u64`s, each of whose products is one product of two
// `u64`s (`mul64_dn` and `mul64_up`): t at 2^-67 from the coefficients of `ACC_C67`, and
// w = v at 2^-77, [wl, wh] rounded outward from [vl, vh]. wh <= 2^63 + 2^44, and t stays in
// [2^62, 2^64), as c >= 2^67 / 17 > 2^62.9 and w t 2^-77 < 2^50.01, so that w t < 2^127.01
// and each `as u64` is exact. Rounding t at 2^-67 and v at 2^-77 there widens the bounds on
// S(v) by about 2^-135, as the steps from k = 4 down multiply the errors of t and w at k = 4 by
// about v^4 < 2^-55.9. The step for k = 4 takes w t at 2^-144 to 2^-127, and those down to
// k = 1 take `u128`s. These cannot overflow: v s < 2^114 2^128, and s stays in
// [2^122, 2^127 + 1], as c >= 2^127 / 17 > 2^122.9 and v s 2^-127 <= 2^113.01.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.acc_q`, its steps in `u64`s as
// `DyadicAtan.acc_q67_loop` and those for k from 3 down to 1 as `DyadicAtan.acc_q_loop`) for
// the proofs of `acc_q67_step`, `acc_q67_inv`, `acc_q_last`, `acc_q_correct`, of the loop, and
// `acc_q_atan` in `rocq/theories/AccAtanPoly.v`, and of the bound on xh of
// `rocq/theories/AccAtanAngle.v` (the comment in `acc_angle`).
#[inline(always)]
fn acc_q(vl: u128, vh: u128) -> (u128, u128) {
    let (wl, wh) = ((vl >> 50) as u64, ((vh + (1 << 50) - 1) >> 50) as u64);
    let (mut tl, mut th) = (ACC_C67[3], ACC_C67[3] + 1);
    for &c in ACC_C67[..3].iter().rev() {
        (tl, th) = (
            c - mul64_up(wh, th, 77) as u64,
            c + 1 - mul64_dn(wl, tl, 77) as u64,
        );
    }
    let (mut sl, mut sh) = (
        ACC_C[4] - mul64_up(wh, th, 17),
        ACC_C[4] + 1 - mul64_dn(wl, tl, 17),
    );
    for &c in ACC_C[1..4].iter().rev() {
        (sl, sh) = (c - mul_up(vh, sh, 127), c + 1 - mul_dn(vl, sl, 127));
    }
    // k = 0: `ACC_C[0]` = 2^127 is 1 exactly, so that the upper bound takes no 1. The lower
    // bound takes 1 for the remainder T v^9, which only lowers atan u / u and is below
    // 2^-130.2, as v <= 2^-14 (1 + 2^-19) and so v^9 / 19 < 2^-130.2: below 1 at 2^-127.
    (
        ACC_C[0] - mul_up(vh, sh, 127) - 1,
        ACC_C[0] - mul_dn(vl, sl, 127),
    )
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
// (`DyadicAtan.scaled`) for the proofs of `rocq/theories/AccAtanArith.v`, and of
// `wide_angle_correct` in `rocq/theories/AccAtan2.v` (through the `Local` lemma `scaled_full`
// of `rocq/theories/AccAtanAngle.v`).
#[inline(always)]
pub(super) fn scaled(x: u128, c: u128, s: u32) -> Pair {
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
        // ql seeds qh (`quot_up`).
        let ql = quot_dn(al, bh)?;
        let qh = quot_up(ah, bl, ql)?;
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
// `rocq/theories/AccAtanAngle.v`, and from it of `acc_atan2_bounds_correct` in
// `rocq/theories/AccAtan2.v` (through its `Local` lemma `acc_atan2_pairs`).
#[inline(always)]
pub(super) fn acc_turn(k: u32, minus: bool, (al, ah): (Pair, Pair)) -> (Pair, Pair) {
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

// (-1)^neg p 2^-190 for a pair p, its magnitude rounded to 128 bits, up if `up` and down
// otherwise, as a `Dyadic<2>`: what `round::<2>(neg, limbs, -190, false, up != neg)` gives for
// the little-endian limbs of p (`src/dyadic.rs`), with the magnitude from 2^127 up to 2^128 at
// 2^(s - 190), for p in [2^(127 + s), 2^(128 + s)), and the zero of `Dyadic::ZERO` for p = 0.
// For s <= 0 the shift is an exact one to the left. `shr_up` gives `None` only where the
// rounding up carries to 2^128, which is 2^127 at 2^(s - 189). In place of a call to
// `round::<2>`, which takes any number of limbs: `to_dyadics`, with its two calls, took 33.8 of
// the 449.27 instructions per call of atan to nearest on CORE-MATH's hard cases (callgrind,
// 2026-12-10, at 59d11120), and the header says what this saves.
// The test `pair_dyadic_rounds` of `src/dyadic/atan/tests.rs` checks that both agree.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.pair_dyadic`) for the proof of
// `pair_dyadic_correct` in `rocq/theories/AccAtan.v`, from `bit_len_correct` of
// `rocq/theories/AccAtanArith.v` and the definitions of `Wide.shr_dn` and `Wide.shr_up`.
#[inline(always)]
fn pair_dyadic(neg: bool, p: Pair, up: bool) -> Dyadic<2> {
    if p == (0, 0) {
        return Dyadic::ZERO;
    }
    let s = i64::from(bit_len(p)) - 128;
    let m = if up { shr_up(p, s) } else { shr_dn(p, s) };
    let (m, exp) = match m {
        Some(m) => (m, s - 190),
        None => (1 << 127, s - 189),
    };
    Dyadic {
        neg,
        exp,
        m: [m as u64, (m >> 64) as u64],
    }
}

// Whether `pair_dyadic(neg, p, up)` is what `round::<2>` gives for the same number and
// rounding, for the test `pair_dyadic_rounds` of `src/dyadic/atan/tests.rs`.
#[cfg(test)]
pub(crate) fn pair_dyadic_is_round(neg: bool, p: Pair, up: bool) -> bool {
    let (hi, lo) = p;
    let limbs = [lo as u64, (lo >> 64) as u64, hi as u64, (hi >> 64) as u64];
    pair_dyadic(neg, p, up) == super::super::round::<2>(neg, &limbs, -190, false, up != neg)
}

// The bounds [rl, rh] at 2^-190 on |f(x)|, of the sign of -1 if `neg`, as `Dyadic<2>`s [lo, hi]
// on f(x), which `pair_dyadic` rounds outward: lo down and hi up, so the magnitude of lo up and
// that of hi down where `neg`. rl and rh are below 2^193. `pair_dyadic` keeps 128 bits, so that
// each rounding adds at most 2^-127 of |f(x)|. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.to_dyadics`, which returns the pair under `Some`) for the proof of
// `to_dyadics_correct` in `rocq/theories/AccAtan.v`.
#[inline(always)]
fn to_dyadics(neg: bool, (rl, rh): (Pair, Pair)) -> (Dyadic<2>, Dyadic<2>) {
    if neg {
        (pair_dyadic(true, rh, true), pair_dyadic(true, rl, false))
    } else {
        (pair_dyadic(false, rl, false), pair_dyadic(false, rh, true))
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
pub(super) fn off() -> bool {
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
// `src/dyadic/atan.rs`) for the proofs of `acc_split_correct` and `acc_split_unit` in
// `rocq/theories/AccAtanFront.v`, and of `acc_atan2_bounds_correct` in
// `rocq/theories/AccAtan2.v` (through its `Local` lemma `acc_atan2_pairs`).
#[inline(always)]
pub(super) fn split(t: f64) -> (u128, i64) {
    let b = t.to_bits();
    (
        u128::from(b & ((1 << 52) - 1) | 1 << 52),
        1075 - (b >> 52) as i64,
    )
}

// Bounds [rl, rl + 1] 2^e on r = √(1 - t^2) for t = m 2^-k in [2^-74, 1), with 2^52 <= m < 2^53
// and so 53 <= k <= 126, or `None` where the exact check fails. W = 2^(2k) - m^2 = (1 - t^2)
// 2^(2k) is exact, positive, as m < 2^k, and below 2^252, and W' = W 2^(2h), for the h that
// brings W' to [2^252, 2^254), has √W' in [2^126, 2^127) and r = √W' 2^(-k - h). The `f64` root
// s0 of W' is within 2^-52 √W' + 1 <= 2^76 of it, and each step adds (W' - s^2) / (2 s) in
// `f64`, with the remainder W' - s^2 exact, which leaves s within about (√W' - s)^2 / (2 s) +
// 2^-52 |√W' - s| + 1 of √W': 2^26 after the first and 2 after the second. Nothing rests on
// these bounds but how often the check passes: an rl with rl^2 <= W' <= (rl + 1)^2, s or one
// next to it, checked exactly with the integer squares below, so that √W' is in [rl, rl + 1],
// with rl + 1 <= 2^127. `rocq/theories/Model.v` transcribes it (`DyadicAtan.sqrt1m`, and its
// loop as `DyadicAtan.sqrt1m_loop`) for the proof of `sqrt1m_correct` in
// `rocq/theories/AccAtanFront.v`.
#[inline(always)]
fn sqrt1m(m: u128, k: i64) -> Option<Bounds> {
    let k = u32::try_from(k).ok().filter(|&k| k <= 126)?;
    let w = sub_pair(shl_pair((0, 1), 2 * k), mul_wide(m, m));
    // 2h = 254 - l or 253 - l, whichever is even, for W in [2^(l - 1), 2^l): W' is then in
    // [2^253, 2^254) or [2^252, 2^253). l >= 1, as W > 0, and l <= 2k <= 252.
    let h = (254 - bit_len(w)) / 2;
    let w = shl_pair(w, 2 * h);
    // W' in [2^252, 2^254) gives an `f64` root in [2^126, 2^127], where `f64_u128` is
    // `as u128`, so that s0 >= 2^126.
    let mut s = f64_u128(pair_f64(w).sqrt());
    for _ in 0..2 {
        let p = mul_wide(s, s);
        let (neg, r) = if p > w {
            (true, pair_f64(sub_pair(p, w)))
        } else {
            (false, pair_f64(sub_pair(w, p)))
        };
        let c = f64_u128(r / (2.0 * u128_f64(s)));
        s = if neg {
            s.checked_sub(c)?
        } else {
            s.checked_add(c)?
        };
    }
    // s^2 <= W' gives rl = s where W' <= (s + 1)^2 and s + 1 where W' <= (s + 2)^2; s^2 > W'
    // gives rl = s - 1 where (s - 1)^2 <= W'.
    let sq = |s: u128| mul_wide(s, s);
    let (s1, s2) = (s.checked_add(1)?, s.checked_add(2)?);
    let rl = if sq(s) <= w {
        if sq(s1) >= w {
            s
        } else if sq(s2) >= w {
            s1
        } else {
            return failed();
        }
    } else if s != 0 && sq(s - 1) <= w {
        s - 1
    } else {
        return failed();
    };
    Some((rl, rl + 1, -i64::from(k + h)))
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

// Bounds at 2^-190 on asin |x| and whether x < 0, for 2^-27 <= |x| < 1, and `None` outside
// that range or where the stage declines. With t = |x| = m 2^-k as in `acc_atan` and
// r = √(1 - t^2) from `sqrt1m`, asin t = atan(t / r) for t <= 181/256 (`ASIN_S`), where
// t / r <= 0.9998, and π/2 - atan(r / t) above, where r / t < 1.0003, as in the fast path. The
// `f64` estimate of r only picks i in `acc_angle`. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.acc_asin`) for the proof of `acc_asin_bounds_correct` in
// `rocq/theories/AccAtanAsin.v`.
#[inline(never)]
pub(super) fn acc_asin(x: f64) -> Option<(Pair, Pair, bool)> {
    let t = x.abs();
    // Also false at a NaN.
    if !(TINY_ASIN..1.0).contains(&t) {
        return None;
    }
    let (m, k) = split(t);
    let tb = (m << 75, m << 75, -k - 75);
    let r = sqrt1m(m, k)?;
    // 1 - t is exact for t >= 1/2.
    let rf = ((1.0 - t) * (1.0 + t)).sqrt();
    let a = if t <= ASIN_S {
        acc_turn(0, false, acc_angle(tb, r, t / rf)?)
    } else {
        acc_turn(1, true, acc_angle(r, tb, rf / t)?)
    };
    Some((a.0, a.1, x < 0.0))
}

// The bounds of `acc_asin` as `Dyadic<2>`s. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.acc_asin_bounds`) for the proof of `acc_asin_bounds_correct` in
// `rocq/theories/AccAtanAsin.v`.
#[inline(always)]
fn acc_asin_bounds(x: f64) -> Option<(Dyadic<2>, Dyadic<2>)> {
    if off() {
        return None;
    }
    let (rl, rh, neg) = acc_asin(x)?;
    Some(to_dyadics(neg, (rl, rh)))
}

// asin x rounded toward +∞ if `up` and toward -∞ otherwise by the stage, or `None` where it
// declines, as `acc_atan_dir`. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.acc_asin_dir`) for the proofs of `acc_asin_dir_correct` and `acc_asin_dir_some`
// in `rocq/theories/AccAtanAsin.v`.
#[inline(never)]
pub(super) fn acc_asin_dir(x: f64, up: bool) -> Option<f64> {
    round_dir(acc_asin_bounds(x), up)
}

// asin x rounded to nearest, ties to even, by the stage, or `None` where it declines.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.acc_asin_near`) for the proofs of
// `acc_asin_near_correct` and `acc_asin_near_some` in `rocq/theories/AccAtanAsin.v`.
#[inline(never)]
pub(super) fn acc_asin_near(x: f64) -> Option<f64> {
    round_near(acc_asin_bounds(x))
}

// Bounds at 2^-190 on acos x, for 2^-74 <= |x| < 1, and `None` outside that range or where the
// stage declines. With t = |x| and r as in `acc_asin`, and 181/256 (`ASIN_S`) where the
// quotient turns over, as in the fast path: for x >= 0, acos x = atan(r / x) from 181/256 up
// and π/2 - atan(x / r) below; for x < 0, acos x = π/2 + atan(t / r) for t below 181/256 and
// π - atan(r / t) from it up. Below 2^-27 too, where the driver of asin settles asin x itself
// before the stage: `sqrt1m` takes t down to 2^-74 (`TINY_ACOS`), and there t / r is below
// 2^-7, so that `acc_angle` takes i = 0. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.acc_acos`) for the proof of `acc_acos_bounds_correct` in
// `rocq/theories/AccAtanAcos.v`.
#[inline(never)]
pub(super) fn acc_acos(x: f64) -> Option<(Pair, Pair)> {
    let t = x.abs();
    // Also false at a NaN.
    if !(TINY_ACOS..1.0).contains(&t) {
        return None;
    }
    let (m, k) = split(t);
    let tb = (m << 75, m << 75, -k - 75);
    let r = sqrt1m(m, k)?;
    // As in `acc_asin`.
    let rf = ((1.0 - t) * (1.0 + t)).sqrt();
    Some(if x >= 0.0 {
        if t >= ASIN_S {
            acc_turn(0, false, acc_angle(r, tb, rf / t)?)
        } else {
            acc_turn(1, true, acc_angle(tb, r, t / rf)?)
        }
    } else if t < ASIN_S {
        acc_turn(1, false, acc_angle(tb, r, t / rf)?)
    } else {
        acc_turn(2, true, acc_angle(r, tb, rf / t)?)
    })
}

// The bounds of `acc_acos` as `Dyadic<2>`s. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.acc_acos_bounds`) for the proof of `acc_acos_bounds_correct` in
// `rocq/theories/AccAtanAcos.v`.
#[inline(always)]
fn acc_acos_bounds(x: f64) -> Option<(Dyadic<2>, Dyadic<2>)> {
    if off() {
        return None;
    }
    Some(to_dyadics(false, acc_acos(x)?))
}

// acos x rounded toward +∞ if `up` and toward -∞ otherwise by the stage, or `None` where it
// declines, as `acc_atan_dir`. `rocq/theories/Model.v` transcribes it
// (`DyadicAtan.acc_acos_dir`) for the proofs of `acc_acos_dir_correct` and `acc_acos_dir_some`
// in `rocq/theories/AccAtanAcos.v`.
#[inline(never)]
pub(super) fn acc_acos_dir(x: f64, up: bool) -> Option<f64> {
    round_dir(acc_acos_bounds(x), up)
}

// acos x rounded to nearest, ties to even, by the stage, or `None` where it declines.
// `rocq/theories/Model.v` transcribes it (`DyadicAtan.acc_acos_near`) for the proofs of
// `acc_acos_near_correct` and `acc_acos_near_some` in `rocq/theories/AccAtanAcos.v`.
#[inline(never)]
pub(super) fn acc_acos_near(x: f64) -> Option<f64> {
    round_near(acc_acos_bounds(x))
}
