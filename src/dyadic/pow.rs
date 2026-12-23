// The powers x^y for an `f64` y and x^n for an `i32` n with the dyadic kernel, each rounded to
// an `f64` toward +∞ if `up` and toward -∞ otherwise, and, as `pow_near` and `pown_near`, to
// nearest, ties to even, as MPFR rounds them but for x^y at x < 0 (below; `src/dyadic.rs`
// says what `ziv` and `ziv_near` return at their caps). `src/mpfr_calls/kernel.rs` makes the
// first the `pow_rd`, `pow_ru`, `pown_rd` and `pown_ru` that `src/elementary.rs` calls,
// `src/cr.rs` makes both the `pow_rn`, `pow_rd`, `pow_ru`, `powi_rn`, `powi_rd` and `powi_ru`
// of `fushimi::cr`, with MPFR's values of x^y at x < 0, and the tests on 64-bit Linux and macOS
// compare them with those of MPFR, `src/mpfr_calls/mpfr.rs`.
//
// Each function first settles some arguments by rules: NaN, the zeros and the infinities, the
// zero exponents, x = 1 for x^y, and, from bounds on the exponents of the arguments, some of
// the arguments whose results overflow, are below 2^-1074 or, for x^y, are within an ulp of 1,
// all as MPFR gives them. The others of these go on to `ziv`. x^y for a finite x < 0, or for
// x = -∞, is NaN here at every y but ±0, where MPFR gives NaN only at a NaN y and, for a finite
// x, at a finite non-integer y (`src/cr.rs` gives MPFR's values there): `Interval::pow` passes
// x >= 0 or x = -0 only. Ziv's strategy cannot settle an argument whose result is an `f64`
// unless an enclosure has that `f64` as its bound in the direction of the rounding (the header
// of `src/dyadic/exp.rs` says why). x^y is an `f64` at many arguments, and `exact` finds each
// of them before the loop, from the odd parts of x and y, in integers. x^n is an `f64` only
// where binary powering of the exact x rounds nothing, so the loop settles those at its first
// level. x^y at an integer y from -2^31 to 2^31 - 1 that `exact` and the fast path (below)
// leave is computed as x^n for n = y, as binary powering took fewer instructions than the
// logarithm and the exponential of `Pow` on each set of such y counted (cachegrind);
// `mpfr_pow` also passes an integer y below 2^256 in magnitude to `mpfr_pow_z`, which computes
// x^y by multiplications. `pown_pos_ziv` computes x^n there without `pown_small` (below) and
// without trying the fast path again. Where they leave x^y at a y that is not an integer of
// `i32`, it goes on to the accurate phase of `src/dyadic/pow/acc.rs`, which bounds x^y in
// integers and returns its rounding where both bounds round to the same `f64`, and where that
// returns `None`, to `ziv` with the `Eval` `Pow`, at a first level of 4 limbs. `ziv` computes
// x^n from the `Eval` `Pown`, at a first level of 1 limb, or of 2 limbs from
// |n| = 2^`POWN_START_BITS` on. The comment on `POWN_START_BITS` says why.
//
// The functions rounded to nearest have the same rules, with the bounds at which the results
// overflow, are less than half an ulp from 1 or are at most 2^-1075, whose tie goes to +0, and
// `exact_near` in place of `exact`. Rounded to nearest, Ziv's strategy cannot settle an
// argument whose result is the midpoint of two adjacent `f64`s unless the midpoint is a bound
// of an enclosure, as in an exact one, since the two bounds of an enclosure that holds it
// strictly inside round to different `f64`s. `exact_near` finds the arguments of x^y whose
// results are `f64`s or such midpoints, q 2^e for an odd q < 2^54 and e >= -1075, as `exact`
// finds the `f64`s, and x^n at such a midpoint is again binary powering that rounds nothing,
// which the loop settles at its first level.
//
// x^y = e^t for t = y ln x, for x > 0. The evaluation takes ln x = e ln 2 + σ a for the
// (e, a, less) of `reduce` of `src/dyadic/log.rs`, with σ = -1 if `less` and 1 otherwise, and
// e^t = 2^k e^-w for w = k ln 2 - t = (k - y e) ln 2 - σ y a and an integer k near t / ln 2, as
// `scaled` of `src/dyadic/exp.rs` takes it. y e is exact, as y has 53 bits and |e| < 2^11, so
// that when e is large the bits of k and y e cancel exactly, and w loses about the bits of
// |y a| + 1 rather than of |t|. x^n is binary powering of the exact x for n > 0, and the
// quotient of 1 by it for n < 0. Its relative error grows with |n|, about a bit per squaring.
// Every product is of enclosures of nonnegative numbers but those of `Pow`, and every quotient
// is by an enclosure of positive numbers.
//
// x^y and x^n try a fast path in double-double before `ziv` and `ziv_near` (`fast_pow_dir` and
// `fast_pow_near`): `pow_near` before `exact_near`, `pow` before `exact` but where `maybe_exact`
// says that x^y may be an `f64`, and both before the integer y that they pass to x^n, through
// the out-of-line `fast_pow_dir_call` and `fast_pow_near_call`, and `pown_pos` and
// `pown_pos_near` after their two rules and `pown_small` (below), at y = n, inlined (the
// comment on `fast_pow_dir_call` says why). It computes ln x as lh + ll within 17/16 2^-79
// |ln x| (`ln_acc` of `src/dyadic/log.rs`) and t = y ln x as th + tl, with th = RN(y lh) and the
// error of that product, which is exact there (`pow_t`). For th in [-707, 709], the range of
// `fast_exp` of `src/dyadic/exp.rs`, th + tl is within 3/4 2^-69 of t, and `fast_exp` gives
// e^(th + tl) as h + l with x^y 2^-e within 2^-67 of it, which the tests of
// `src/dyadic/fast.rs` round at 2^-67 (`round_dir_err` and `round_near_err`). Beyond that
// range, th alone settles x^y where th >= `T_OVER`, at which x^y is above 2^1024, and where
// th <= `T_UNDER`, at which it is below 2^-1075, with the results of the rules of `pow` and
// `pow_near` that bound |t| from the exponents. Between those bounds and that range, where
// -746 < th < -707 or 709 < th < `T_OVER`, th + tl is within 13/16 2^-69 of t, as it is for
// every |th| <= 752. There `fast_exp_edge` of `src/dyadic/exp.rs` gives e^(th + tl) as h + l
// with x^y 2^-e again within 2^-67 of it, and `round_dir_wide_err` and `round_near_wide_err`
// round that once at 2^-67, the subnormal results and those below 2^-1074 included. They
// return `None` where the exponent of `fast_exp_edge` is 1024, at y ln x in about
// (709.78263, `T_OVER`), where x^y is 2^1024 or more, or less than 2^-13 below it, relative.
// Before the fast path, `pown_pos` and `pown_pos_near` try `pown_small`, which returns `None`
// at a subnormal x and for |n| > `SMALL_MAX`: binary powering of the significand of x in
// double-double, as h + l with x^n 2^-e within 2^-67 of it, which `round_dir_wide_err` and
// `round_near_wide_err` round at 2^-67 (`pown_small_dir` and `pown_small_near`). Against the
// fast path alone, that took 42 to 249 fewer instructions and 6 to 11 more conditional
// branches per call on sets of x^n at n = 2, 3, 5, 7, 8, -2, -7 and -8 (42 to 114 fewer built
// for Haswell, 51 to 103 built for `x86-64` and `x86-64-v2` on a CPU with FMA, and 114 to 249
// on one without), 4 to 6 more instructions and one more branch at n = 17, 2^20 and
// 2^31 - 1, where `pown_small` returns `None`, and on random n of mixed magnitude, |n| from 1
// to 40 and log-uniform below 2^31, 1.4 more to 33 fewer instructions, 1.5 to 2.5 more
// branches and about 0.24 to 0.64 more mispredicted ones (cachegrind, in a crate that links
// `cr`). `pow` and `pow_near` do not try `pown_small`: tried before their fast path at an
// integer y with |y| <= `SMALL_MAX`, it made each set of x^y counted, those of integer y
// included, take 0.7 to 5.0 more branches per call in each rounding, and most of them 6 to 25
// more instructions, at each of those builds, other than the x^y that are `f64`s rounded
// toward -∞ and +∞, which `exact` returns before that test. A try after the fast path, as in
// `pown_pos_ziv`, was not counted.
// Where `pown_small_dir` or `pown_small_near` and then the fast path return `None`, `pown_pos`
// and `pown_pos_near` call `ziv` and `ziv_near`. Where the fast path does, `pow` and `pow_near`
// go on to `exact`, at a subnormal x where `maybe_exact` did not send x^y there first (at a
// normal x, `exact` would return no `f64` there, as the comment on `maybe_exact` says), and to
// `exact_near`, then to x^n at an integer y, and otherwise to the accurate phase and then to `ziv`
// and `ziv_near`. At an x^y or x^n that is an `f64`, the directed tests of the fast path and of
// `pown_small_dir` fail, as they pass only where the scaled result lies strictly between two
// adjacent `f64`s, which is why `pow` tries `exact` first where `maybe_exact` says that x^y may be
// one. `exact` then settles x^y, and the loop settles x^n at its first level as above. The tests
// to nearest fail at a midpoint, as they pass only where the scaled result is less than half a gap
// from an `f64`, and `exact_near` settles those x^y. Where `pown_small_dir`, `pown_small_near` or
// the fast path returns, it returns the correct rounding, at these arguments too.
//
// `rocq/theories/Model.v` transcribes each function of this file except the tests, so it has
// to be updated along with them. `rocq/theories/DyPow.v` and `rocq/theories/DyPown.v` prove
// that `pow` and `pown`, at finite arguments in their domains (`pow_dom` and `pown_dom` of
// `rocq/theories/Elementary.v`) and where they do not panic, return values on the side of
// x^y and x^n that the rounding is on, and, where a rule or `exact` settles the arguments,
// `pown_small_dir`, the fast path or the accurate phase returns or a rounding test of `ziv`
// passes, x^y and x^n rounded as `mpfr_round` in `rocq/theories/Mpfr.v` says, `pow` in both of
// the orders of `exact` and the fast path that `maybe_exact` picks from. `DyPow.v` builds on
// `rocq/theories/DyPowRules.v` for the rules, `rocq/theories/DyPowCore.v` for `Pow`,
// `rocq/theories/DyPowExact.v` and `rocq/theories/DyPowArith.v` for `exact`,
// `rocq/theories/DyPowMaybe.v` for `maybe_exact` at a normal x, `DyPown.v` for the integer y that
// `pow` passes to x^n through `pown_pos_ziv`, `rocq/theories/FastPow.v` for the fast path and
// `rocq/theories/AccPow.v` for the accurate phase. `DyPown.v` proves the rules of x^n and
// binary powering, and builds on `FastPow.v` for the fast path at y = n and on
// `rocq/theories/FastPowi.v` for `pown_small_dir`. `FastPow.v` proves that the
// fast path returns x^y rounded, with and without an FMA, from `rocq/theories/FastPowLn.v` for
// `ln_acc`, `rocq/theories/FastPowMul.v` for t, `rocq/theories/FastExpCore.v` for `fast_exp`,
// `rocq/theories/FastPowRules.v` for the rules on th, `rocq/theories/FastExpEdge.v` for
// `fast_exp_edge` and `rocq/theories/FastRoundWideErr.v` for `round_dir_wide_err` and
// `round_near_wide_err`. `FastPowi.v` proves that `pown_small_dir` and `pown_small_near`
// return x^n rounded where they return, with and without an FMA, at the x and n that the rules
// of `pown_pos` leave, from `rocq/theories/FastPowiLoop.v` for the loop of `pown_small`,
// `rocq/theories/FastRoundErr.v` for `normalize`, `rocq/theories/FastDiv.v` for `dd_div` and
// `FastRoundWideErr.v` for the roundings. `AccPow.v` proves that, where they return, `acc_pow`
// bounds x^y and `acc_pow_dir` and `acc_pow_near` return x^y rounded, at every finite x > 0 and
// finite y other than ±0, from `rocq/theories/AccPowLn.v` for the bounds of `acc_t` on
// t = y ln x and `rocq/theories/AccPowExp.v` for those of `acc_exp` on e^t, which build on
// `rocq/theories/AccPowTables.v` for the tables and `LN2` and on `rocq/theories/AccPowArith.v` for
// the integer operations.
// `DyPow.v` and `DyPowNear.v` take the fast path of `pow` and `pow_near` through the models
// of `fast_pow_dir_call` and `fast_pow_near_call`. These files also show that
// `exact` finds every argument that reaches it whose exact result is an `f64`, and that both
// functions return that `f64` at every finite argument whose exact result is one, with x > 0
// for x^y and x other than 0 for x^n, `pow` from `exact` or from the fast path where that
// comes first and returns. `rocq/theories/DyPowNear.v` proves that `pow_near` and
// `pown_near`, at finite arguments in their domains, where a rule or `exact_near` settles the
// arguments, `pown_small_near`, the fast path or the accurate phase returns or a rounding test
// of `ziv_near` passes, return x^y and x^n rounded to nearest as `near_round` in
// `rocq/theories/NearF64.v` says, from the same enclosures and bounds, `FastPowi.v` for
// `pown_small_near`, `AccPow.v` for the accurate phase, the cells of `rocq/theories/NearCells.v`
// and `rocq/theories/DyPowNearExact.v` for `exact_near`.
// `DyPowNearExact.v` also shows that `exact_near` finds every argument that reaches it whose x^y is
// an `f64` or a midpoint, and `DyPowNear.v` that `pow_near` returns the rounding to nearest at
// every finite x > 0 whose x^y is one. That x^n at a midpoint is settled at the first level is not
// proved: the tests check its value, which the step of `ziv_near` at the cap would also give. That
// a test passes by the cap of `ziv` or of `ziv_near` at the other arguments is not proved, nor that
// the evaluations do not panic.
//
// `rocq/theories/DyPowWidth.v` and `rocq/theories/DyPownWidth.v` prove that the enclosures of
// `Pow` and `Pown` at N limbs, at a finite x > 0 and a finite y or an n other than 0, are at most
// 2^(23 - 64 N) x^y and |n| 2^(3 - 64 N) x^n wide, so at most 2^(34 - 64 N) x^n as |n| <= 2^31,
// relative to the result at every level. `rocq/theories/DyPowRange.v` shows that the `f64`
// estimate c puts k ln 2 - y ln x in [-2^-10, ln 2 + 2^-10], which with the check |k| <= 2^14 of
// `to_k` bounds |y ln x|, so that w, a sum of enclosures, is at most 2^(21 - 64 N) wide, from the
// widths of the operations of `Encl` in `rocq/theories/DyWidth.v` and
// `rocq/theories/DyWidthMore.v`, of ln 2 in `rocq/theories/DyConstWidth.v`, of `reduce` in
// `rocq/theories/DyLogCoreWidth.v` and of `mul_f64` in `rocq/theories/DyExpWidth.v`.
// `rocq/theories/DyPowScaledWidth.v` bounds `scaled` at such a w, from that of `exp_neg` in
// `rocq/theories/DyExpCoreWidth.v`. The bound of x^n grows with |n|, as each squaring of `powi`
// doubles the relative distance of the bounds from the power and adds a rounding.
// With `rocq/theories/DyZivGap.v`, a test would pass by the cap at an argument whose result is
// farther than 2^-4073 x^y or |n| 2^-4093 x^n from every `f64` and, to nearest, from every
// midpoint of two adjacent `f64`s too, but no theorem states that, and it is not proved of any
// argument that its result is that far.

use super::{
    consts::ln2,
    exp::{
        fast_exp, fast_exp_edge, mul_f64, mul_int, near_one, overflow, scaled, underflow, ERR67,
    },
    fast::{
        dd_div, fast_two_sum, normalize, round_dir_err, round_dir_wide_err, round_near_err,
        round_near_wide_err,
    },
    level::level_entry,
    log::{ln_acc, reduce},
    round, ziv, ziv_near, Dyadic, Encl, Eval,
};
use crate::simd::two_prod_err;
use std::f64::consts::LOG2_E;

mod acc;
mod tables;
#[cfg(test)]
mod tests;

use acc::{acc_pow_dir, acc_pow_near};

// The first level of `ziv` is 2 rather than 1 for x^n at |n| from 2 to the power of this. Any
// level gives the same results. Of the values from 4 to 12 counted (all but 5), this took the
// fewest instructions (cachegrind), summed over random sets of the arguments that reach `ziv`:
// n = ±17, |n| up to 40, and |n| log-uniform up to 2^31. x^y starts at 4 after the accurate
// phase (`acc_pow_dir` and `acc_pow_near`), whose bounds are about 2^-112 of x^y apart: where
// the phase fails, x^y is about that close to an `f64`, or to a midpoint to nearest, and the
// levels 1 and 2 seldom pass there. Of the lines of CORE-MATH's `src/binary64/pow/pow.wc`
// without a NaN or an infinity (1,002,900, repeated pairs included, in each rounding) at which
// the phase failed, the test at 2 limbs passed at 662 of 13,566 to nearest, 109 of 1,212
// toward -∞ and 3 of 1,212 toward +∞, and the one at 4 limbs at all the others. Starting at 4
// rather than 2 took about 11,000 fewer instructions per call to nearest and about 2,000 in
// each direction (cachegrind) on a set of the hard cases of `pow` in
// `src/cr/tests/mpfr/hard_cases.wc`, and no more beyond the noise on any other set of `pow` or
// `pown` counted.
const POWN_START_BITS: u32 = 9;

// (m, e) for a finite nonzero x, with |x| = m 2^e and an odd m, from the bits of x, and
// (1, 1024) for ±∞, whose bits read as those of 2^1024.
pub(super) fn odd_parts(x: f64) -> (u64, i64) {
    let bits = x.to_bits();
    let be = ((bits >> 52) & 0x7ff) as i64;
    let f = bits & ((1 << 52) - 1);
    // |x| = f 2^-1074 for a subnormal number, and (2^52 + f) 2^(be - 1075) otherwise.
    let (m, e) = if be == 0 {
        (f, -1074)
    } else {
        (f | (1 << 52), be - 1075)
    };
    let z = m.trailing_zeros();
    (m >> z, e + i64::from(z))
}

// floor(log2 |x|) for a finite nonzero x: 2^g <= |x| < 2^(g + 1). A normal x is
// (2^52 + f) 2^(be - 1075), in [2^(be - 1023), 2^(be - 1022)), so that only a subnormal one
// needs its odd parts.
fn expo(x: f64) -> i64 {
    let be = ((x.to_bits() >> 52) & 0x7ff) as i64;
    if be == 0 {
        let (m, e) = odd_parts(x);
        e + 63 - i64::from(m.leading_zeros())
    } else {
        be - 1023
    }
}

// floor(log2 v) for v >= 1, the value of `v.ilog2()`, from `leading_zeros` as
// `rocq/theories/Model.v` transcribes it (`DyadicPow.ilog2`).
fn ilog2(v: i64) -> i64 {
    63 - i64::from((v as u64).leading_zeros())
}

// The integer A with 2^A <= |ln x| < 2^(A + 3), for a finite x > 0 other than 1. For x in
// [2^g, 2^(g + 1)), ln x is in [g ln 2, (g + 1) ln 2], with ln 2 in (1/2, 1). Near 1, x - 1 is
// exact (Sterbenz's lemma), and |x - 1| / 2 <= |ln x| <= 2 |x - 1| for x in [1/2, 2), from
// 1 - 1/x <= ln x <= x - 1.
fn ln_expo(x: f64) -> i64 {
    let g = expo(x);
    if g >= 1 {
        ilog2(g) - 1
    } else if g <= -2 {
        ilog2(-g - 1) - 1
    } else {
        expo(x - 1.0) - 1
    }
}

// Whether y is an odd integer, for a finite y or ±∞: its odd part is at 2^0. `odd_parts` reads
// ±∞ as 2^1024, so that ±∞ is not one.
pub(crate) fn is_odd_integer(y: f64) -> bool {
    y != 0.0 && odd_parts(y).1 == 0
}

// Whether `pow` tries `exact` before the fast path, whose directed test fails where x^y is an
// `f64`. At a normal x > 0 other than 1 and a finite y != 0, it is false only where `exact`
// returns no `f64` (`maybe_exact_complete` in `rocq/theories/DyPowMaybe.v`), which is why
// `pow` does not call `exact` after the fast path there: `exact` returns an `f64` only at
// y = my 2^ey for an odd my < 2^11 and ey >= -10, a normal y whose 32 low bits are zeros, and,
// for x = mx 2^ex, with b = floor(log2 mx), at b = 0 for mx = 1, where t = b y is ±0, and
// otherwise at y > 0 with b y < 53, as mx = mr^(2^k) and mr^p < 2^53 give
// b y <= p log2 mr < 53; there t = b y, with no rounding, as b my < 2^17. At a subnormal x,
// the bits of x do not give floor(log2 mx), and `pow` calls `exact` after the fast path where
// this is false.
fn maybe_exact(x: f64, y: f64) -> bool {
    if y.to_bits() as u32 != 0 {
        return false;
    }
    let b = 52 - (x.to_bits() | 1 << 52).trailing_zeros();
    let t = f64::from(b) * y;
    (0.0..53.0).contains(&t)
}

// r^p for an odd r >= 3, if it is below 2^53.
fn small_power(r: u64, p: u64) -> Option<u64> {
    let mut q = 1;
    for _ in 0..p {
        let t = u128::from(q) * u128::from(r);
        if t >= 1 << 53 {
            return None;
        }
        q = t as u64;
    }
    Some(q)
}

// x^y if it is an `f64`, for a finite x > 0 other than 1 and a finite y != 0, and `None`
// otherwise. For x = mx 2^ex and |y| = p / 2^k with odd mx, and an odd p if k > 0, x^y is an
// `f64` only if x is the 2^k-th power of a dyadic number r = mr 2^er, so that mr^(2^k) = mx
// and 2^k er = ex, and r^(±p) is one, which for y < 0 needs mr = 1. A 2^k-th root of mx is k
// square roots, each of which has to be an integer, as an integer that is the square of a
// rational is the square of an integer. A square root below 2^27 is exact in `f64`. mx < 2^53
// converts to `f64` exactly through `i64`, and so does an integer root back, and the
// conversions of `i64` are single instructions on x86-64, where those of `u64` take several
// without AVX-512.
fn exact(x: f64, y: f64) -> Option<f64> {
    let (mut mx, mut ex) = odd_parts(x);
    let (my, ey) = odd_parts(y);
    // |y| >= 2^12 makes |ex y| >= 2^12 for mx = 1, as ex != 0, and mx^|y| >= 3^4096 > 2^53
    // otherwise.
    if ey > 11 {
        return None;
    }
    let (p, k) = if ey >= 0 { (my << ey, 0) } else { (my, -ey) };
    for _ in 0..k {
        let s = (mx as i64 as f64).sqrt() as i64 as u64;
        if ex % 2 != 0 || s * s != mx {
            return None;
        }
        mx = s;
        ex /= 2;
    }
    // x^y = mr^±p 2^(±p er) for the mr and er that are now mx and ex.
    let q = if mx == 1 {
        1
    } else if y < 0.0 {
        return None;
    } else {
        small_power(mx, p)?
    };
    let e = i128::from(ex) * i128::from(p);
    let e = if y < 0.0 { -e } else { e };
    // q 2^e is an `f64` if q < 2^53, which holds, and its least bit and its top bit are in
    // range.
    let top = e + i128::from(63 - q.leading_zeros());
    if e < -1074 || top > 1023 {
        return None;
    }
    Some(Dyadic::<1>::from_f64(q as f64).shl(e as i64).to_f64(false))
}

// r^p for an odd r >= 3, if it is below 2^54, as `small_power` with the bound of `exact_near`.
fn small_power_near(r: u64, p: u64) -> Option<u64> {
    let mut q = 1;
    for _ in 0..p {
        let t = u128::from(q) * u128::from(r);
        if t >= 1 << 54 {
            return None;
        }
        q = t as u64;
    }
    Some(q)
}

// x^y rounded to nearest, ties to even, if x^y is an `f64` or the midpoint of two adjacent
// `f64`s, for a finite x > 0 other than 1 and a finite y != 0, and `None` otherwise. As in
// `exact`, whose argument this repeats, but a midpoint is q 2^e for an odd q < 2^54 and
// e >= -1075, so that the bound on the power is 2^54 and the least exponent -1075.
fn exact_near(x: f64, y: f64) -> Option<f64> {
    let (mut mx, mut ex) = odd_parts(x);
    let (my, ey) = odd_parts(y);
    // |y| >= 2^12 makes |ex y| >= 2^12 for mx = 1, as ex != 0, and mx^|y| >= 3^4096 > 2^54
    // otherwise.
    if ey > 11 {
        return None;
    }
    let (p, k) = if ey >= 0 { (my << ey, 0) } else { (my, -ey) };
    for _ in 0..k {
        let s = (mx as i64 as f64).sqrt() as i64 as u64;
        if ex % 2 != 0 || s * s != mx {
            return None;
        }
        mx = s;
        ex /= 2;
    }
    // x^y = mr^±p 2^(±p er) for the mr and er that are now mx and ex.
    let q = if mx == 1 {
        1
    } else if y < 0.0 {
        return None;
    } else {
        small_power_near(mx, p)?
    };
    let e = i128::from(ex) * i128::from(p);
    let e = if y < 0.0 { -e } else { e };
    // q 2^e is a midpoint or an `f64` if q < 2^54, which holds, and its least bit and its top
    // bit are in range.
    let top = e + i128::from(63 - q.leading_zeros());
    if e < -1075 || top > 1023 {
        return None;
    }
    // q 2^e is exact in one limb.
    let d: Dyadic<1> = round(false, &[q], e as i64, false, false);
    Some(d.to_f64_near())
}

// x^y = 2^k e^-w for a finite x > 0 and a finite y, as the header says, for |y ln x| < 2^13.
struct Pow(f64, f64);

impl Eval for Pow {
    fn eval<const N: usize>(&self) -> Encl<N> {
        let (x, y) = (self.0, self.1);
        let (e, a, less) = reduce(&Dyadic::from_f64(x));
        // k = ceil(t / ln 2) up to the rounding of the estimate, which only has to be within
        // about 1 of it, as `scaled` takes w in [-ln 2, 2 - ln 2].
        let r = a.hi.to_f64(true) * LOG2_E;
        let c = y * (e as f64 + if less { -r } else { r });
        let k = to_k(c.ceil());
        let (h, l) = ln2::<N>();
        let z = Encl::point(k as f64).sub(&mul_int(&Encl::point(y), e));
        let zl = z.mul(&Encl { lo: h, hi: h }.add(&l));
        let ya = mul_f64(&a, y);
        let w = if less { zl.add(&ya) } else { zl.sub(&ya) };
        scaled(w, k, &h, &l)
    }
}

// The integer `c`, the ceiling that `Pow` takes. The rules before the loop keep |t| below
// 2^13, and so |c| below about 12,000, and this check keeps the proofs from having to show it.
fn to_k(c: f64) -> i64 {
    let k = c as i64;
    assert!(k.unsigned_abs() <= 1 << 14, "reduction out of range");
    k
}

// t = y ln x as th + tl for a finite x > 0: ln x is lh + ll within 17/16 2^-79 |ln x|
// (`ln_acc`), th = RN(y lh), and tl is the error of that product, `two_prod_err`, plus
// RN(y ll). Where 2^-60 <= |y ln x| and |th| <= 752, y lh is exact as th plus that error, and
// t is within 13/16 2^-69 of y ln x, and within 3/4 2^-69 where |th| <= 709
// (`rocq/theories/FastPowMul.v`). At x = 1 and |y| <= 2^900, th and tl are zeros.
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn pow_t<const FMA: bool>(x: f64, y: f64) -> (f64, f64) {
    let (lh, ll) = ln_acc::<FMA>(x);
    let th = y * lh;
    (th, two_prod_err::<FMA>(y, lh, th) + y * ll)
}

// The bounds on th past which the fast path settles x^y by rules: th >= `T_OVER` gives
// y ln x > 1024 ln 2 = 709.78271..., so that x^y is above the largest `f64`, and th <= `T_UNDER`
// gives y ln x < -1075 ln 2 = -745.13..., so that x^y is below 2^-1075, as th is within
// 2^-51 |th| of y ln x (`rocq/theories/FastPowRules.v`). `T_OVER` is the `f64` nearest to
// 709.7828, 8.7e-5 above 1024 ln 2; `T_UNDER` is the bound of the rule of e^x.
const T_OVER: f64 = 709.7828;
const T_UNDER: f64 = -746.0;

// x^y rounded toward +∞ if `up` and toward -∞ otherwise, and to nearest, by the fast path, or
// `None` where its rounding test fails or y ln x is out of its range. Where th is in the range
// of `fast_exp`, e^(th + tl) is h + l with x^y 2^-e within 2^-67 of it, which the tests round
// at 2^-67 (`round_dir_err` and `round_near_err`); out of it, `fast_pow_wide_dir` and
// `fast_pow_wide_near` take over. `rocq/theories/FastPow.v` proves that they return those
// roundings (`fast_pow_dir_correct` and `fast_pow_near_correct`), and the same with and without
// an FMA (`fast_pow_dir_fma` and `fast_pow_near_fma`), for 2^-60 <= |y ln x|, and for x = 1
// and |y| <= 2^900, where th = tl = 0 (`fast_pow_correct`). These two and the two below are
// always inlined, and `pow` and `pow_near` call them through `fast_pow_dir_call` and
// `fast_pow_near_call`, whose comment says why.
#[inline(always)]
fn fast_pow_dir<const FMA: bool>(x: f64, y: f64, up: bool) -> Option<f64> {
    let (th, tl) = pow_t::<FMA>(x, y);
    match fast_exp::<FMA>(th, tl) {
        Some((h, l, e)) => round_dir_err(h, l, e, ERR67, up),
        None => fast_pow_wide_dir::<FMA>(th, tl, up),
    }
}

#[inline(always)]
fn fast_pow_near<const FMA: bool>(x: f64, y: f64) -> Option<f64> {
    let (th, tl) = pow_t::<FMA>(x, y);
    match fast_exp::<FMA>(th, tl) {
        Some((h, l, e)) => round_near_err(h, l, e, ERR67),
        None => fast_pow_wide_near::<FMA>(th, tl),
    }
}

// The fast path for a th out of the range of `fast_exp`: the overflow and the underflow of
// `exp`'s rules where th >= `T_OVER` or th <= `T_UNDER`, and between them, where
// -746 < th < -707 or 709 < th < `T_OVER`, e^(th + tl) by `fast_exp_edge` with x^y 2^-e within
// 2^-67 of h + l, which `round_dir_wide_err` and `round_near_wide_err` round once, subnormal
// results included. Where `fast_exp_edge` gives e = 1024 (y ln x in about
// (709.78263, `T_OVER`), around 1024 ln 2), the tests fail. `rocq/theories/FastPow.v` proves
// them as part of `fast_pow_dir` and `fast_pow_near` (`fast_pow_dir_correct` and
// `fast_pow_near_correct`).
#[inline(always)]
fn fast_pow_wide_dir<const FMA: bool>(th: f64, tl: f64, up: bool) -> Option<f64> {
    #[cfg(test)]
    if !super::fast::fast_enabled() {
        return None;
    }
    if th >= T_OVER {
        Some(overflow(up))
    } else if th <= T_UNDER {
        Some(underflow(up))
    } else {
        let (h, l, e) = fast_exp_edge::<FMA>(th, tl)?;
        round_dir_wide_err(h, l, e, ERR67, up)
    }
}

#[inline(always)]
fn fast_pow_wide_near<const FMA: bool>(th: f64, tl: f64) -> Option<f64> {
    #[cfg(test)]
    if !super::fast::fast_enabled() {
        return None;
    }
    if th >= T_OVER {
        Some(f64::INFINITY)
    } else if th <= T_UNDER {
        Some(0.0)
    } else {
        let (h, l, e) = fast_exp_edge::<FMA>(th, tl)?;
        round_near_wide_err(h, l, e, ERR67)
    }
}

// `fast_pow_dir` and `fast_pow_near` out of line, for `pow` and `pow_near`, while `pown_pos`
// and `pown_pos_near` inline them, with the wide functions, which are always inlined too
// (counted with cachegrind, in instructions per call, on sets of x^y and x^n, in a test build
// of this crate, not in a crate that links `cr`). Left to the
// compiler, `pown_pos` called `fast_pow_dir` out of line, and most of the sets of x^n and of
// x^y at an integer y took about 4 to 10 more than before the wide functions. With those two
// inlined and the wide functions not, the `Option` that the call of a wide function returns
// met the result of the range of `fast_exp` before the caller's `if let`, a merge that the
// compiler did not thread away: one more branch per call of `pown_pos` and `pown_pos_near`,
// and 2.5 and 5 more instructions. With all four inlined, those sets take at most as many as
// before the wide functions, and two of them about 16 fewer. Inlined into `pow` and `pow_near`
// as well, the fast path took 10 to 16 more than left to the compiler on four sets of x^y at
// other y; behind these calls, the sets of x^y take at most half an instruction more. These two
// calls, `pown_pos` (through `pown_pos_dir`) and `pown_pos_near` are the entries of this file
// (`level_entry!`): each picks its copy with or without an FMA, so that `pow`, `pow_near`,
// `pown` and `pown_near` do not copy their rules for each value of `FMA`.
// A copy of `fast_pow_dir_call` per direction, where `UP` is a constant: as one function, with
// `up` in a register, it made x^y rounded toward -∞ or +∞ take 3.6 to 6.3 more instructions per
// call on random x and y and on the hard cases of x^y, other than the x^y that are `f64`s,
// which `exact` returns before the call, in a crate that links `cr`, built for Haswell
// (cachegrind). Built for `x86-64`, it took 1.4 to 3.0 more on a CPU with FMA, and 4.4 to 7.3
// more on one without.
level_entry! {
    #[inline(never)]
    fn fast_pow_dir_call<const UP: bool>(x: f64, y: f64) -> Option<f64> = fast_pow_dir_call_with;
}

// The body of `fast_pow_dir_call` (`level_entry!`).
#[inline(always)]
fn fast_pow_dir_call_with<const FMA: bool, const UP: bool>(x: f64, y: f64) -> Option<f64> {
    fast_pow_dir::<FMA>(x, y, UP)
}

level_entry! {
    #[inline(never)]
    fn fast_pow_near_call(x: f64, y: f64) -> Option<f64> = fast_pow_near;
}

/// x^y rounded toward +∞ if `up` and toward -∞ otherwise, and NaN for a finite x < 0 and for
/// x = -∞ at every y but ±0, as the header says.
#[inline(always)]
pub(crate) fn pow(x: f64, y: f64, up: bool) -> f64 {
    // A copy per direction, where `up` is a constant.
    if up {
        pow_dir::<true>(x, y)
    } else {
        pow_dir::<false>(x, y)
    }
}

// `pow` toward +∞ if `UP` and toward -∞ otherwise. Not `pow_dir` of `src/cr.rs`, a private
// function there that calls `pow`.
fn pow_dir<const UP: bool>(x: f64, y: f64) -> f64 {
    if y == 0.0 {
        1.0
    } else if x.is_nan() {
        x
    } else if y.is_nan() {
        if x == 1.0 {
            1.0
        } else {
            y
        }
    } else if x < 0.0 {
        f64::NAN
    } else if x == 1.0 {
        1.0
    } else if y.is_infinite() {
        // |x| < 1 or x > 1, where x is ±0 or positive.
        if (x > 1.0) == (y > 0.0) {
            f64::INFINITY
        } else {
            0.0
        }
    } else if x == 0.0 {
        // ±0 or ±∞, negative for x = -0 and an odd integer y.
        let r = if y < 0.0 { f64::INFINITY } else { 0.0 };
        if x.is_sign_negative() && is_odd_integer(y) {
            -r
        } else {
            r
        }
    } else if x == f64::INFINITY {
        if y > 0.0 {
            x
        } else {
            0.0
        }
    } else {
        // 2^s <= |y ln x| < 2^(s + 4), and x^y = e^(y ln x) is above 1 if y ln x > 0.
        let ey = expo(y);
        let s = ey + ln_expo(x);
        let above = (y > 0.0) == (x > 1.0);
        if s >= 10 {
            // |y ln x| >= 1024 > 1025 ln 2.
            if above {
                overflow(UP)
            } else {
                underflow(UP)
            }
        } else if s <= -58 {
            // |y ln x| < 2^-54, as exp's rule near 0. `pow_dir` takes no `FMA`, and both forms
            // of `near_one` made the same jump on `above` here (objdump of a crate that links
            // `cr`, built for Haswell and for x86-64).
            near_one::<false>(if above { 1.0 } else { -1.0 }, UP)
        } else {
            // `exact` first where x^y may be an `f64` (`maybe_exact`), and otherwise after the
            // fast path only for a subnormal x, as for a normal x `exact` then returns no `f64`.
            let first = maybe_exact(x, y);
            if first {
                if let Some(v) = exact(x, y) {
                    return v;
                }
            }
            if let Some(v) = fast_pow_dir_call::<UP>(x, y) {
                return v;
            }
            if !first && x < f64::MIN_POSITIVE {
                if let Some(v) = exact(x, y) {
                    return v;
                }
            }
            if f64::from(y as i32) == y {
                // An integer y from -2^31 to 2^31 - 1: `y as i32` saturates, so that a y
                // outside that range or not an integer fails the test. Binary powering takes at
                // most 2 log2 |y| products of enclosures, and a quotient for y < 0, where `Pow`
                // evaluates a logarithm and an exponential, as the header says. Without a
                // second fast try, as that would repeat this one.
                pown_pos_ziv(x, y as i32, UP)
            } else if let Some(v) = acc_pow_dir(x, y, UP) {
                v
            } else {
                ziv(&Pow(x, y), UP, 4)
            }
        }
    }
}

/// x^y rounded to nearest, ties to even, and NaN for a finite x < 0 and for x = -∞ at every y
/// but ±0, as `pow` takes them.
pub(crate) fn pow_near(x: f64, y: f64) -> f64 {
    if y == 0.0 {
        1.0
    } else if x.is_nan() {
        x
    } else if y.is_nan() {
        if x == 1.0 {
            1.0
        } else {
            y
        }
    } else if x < 0.0 {
        f64::NAN
    } else if x == 1.0 {
        1.0
    } else if y.is_infinite() {
        // |x| < 1 or x > 1, where x is ±0 or positive.
        if (x > 1.0) == (y > 0.0) {
            f64::INFINITY
        } else {
            0.0
        }
    } else if x == 0.0 {
        // ±0 or ±∞, negative for x = -0 and an odd integer y.
        let r = if y < 0.0 { f64::INFINITY } else { 0.0 };
        if x.is_sign_negative() && is_odd_integer(y) {
            -r
        } else {
            r
        }
    } else if x == f64::INFINITY {
        if y > 0.0 {
            x
        } else {
            0.0
        }
    } else {
        // 2^s <= |y ln x| < 2^(s + 4), and x^y = e^(y ln x) is above 1 if y ln x > 0.
        let ey = expo(y);
        let s = ey + ln_expo(x);
        let above = (y > 0.0) == (x > 1.0);
        if s >= 10 {
            // |y ln x| >= 1024 > 1025 ln 2.
            if above {
                f64::INFINITY
            } else {
                0.0
            }
        } else if s <= -58 {
            // |y ln x| < 2^-54, as the rule of `exp_near` near 0.
            1.0
        } else if let Some(v) = fast_pow_near_call(x, y) {
            v
        } else if let Some(v) = exact_near(x, y) {
            // The midpoints, which fail the test to nearest, and which an enclosure settles only
            // if they are one of its bounds.
            v
        } else if f64::from(y as i32) == y {
            // An integer y from -2^31 to 2^31 - 1, as in `pow`, without a second fast try.
            pown_pos_near_ziv(x, y as i32)
        } else if let Some(v) = acc_pow_near(x, y) {
            v
        } else {
            ziv_near(&Pow(x, y), 4)
        }
    }
}

// x^|n| for an enclosure of positive numbers x and n >= 1, by binary powering:
// x^n = (x^2)^(n / 2) times x for an odd n.
fn powi<const N: usize>(x: &Encl<N>, n: u32) -> Encl<N> {
    if n == 1 {
        *x
    } else {
        let r = powi(&x.mul(x), n / 2);
        if n % 2 == 1 {
            x.mul(&r)
        } else {
            r
        }
    }
}

// x^n for a finite x > 0 and n != 0.
struct Pown(f64, i32);

impl Eval for Pown {
    fn eval<const N: usize>(&self) -> Encl<N> {
        let p = powi(&Encl::point(self.0), self.1.unsigned_abs());
        if self.1 < 0 {
            Encl::point(1.0).div(&p)
        } else {
            p
        }
    }
}

// The largest |n| for which `pown_pos` and `pown_pos_near` try `pown_small` before the fast
// path. `rocq/theories/FastPowi.v` uses that it is 8, as `rocq/theories/FastPowiLoop.v` bounds
// the loop of `pown_small` for |n| from 1 to 8 only.
const SMALL_MAX: i64 = 8;

// x^n as (h, l, e), with 1 <= h < 2, h = RN(h + l) and x^n 2^-e within 2^-67 of h + l, for a
// finite normal x > 0 in [2^g, 2^(g + 1)) and 1 <= |n| <= `SMALL_MAX` that the underflow rule
// of `pown_pos` leaves, where the bound 2^((g + 1) n) of x^n for n > 0, and 2^(g n) for n < 0,
// is above 2^-1075, and `None` for a subnormal x or a larger |n|. x = m 2^(g + 1) with m in
// [1/2, 1), whose bits are those of x under the exponent of 1/2. m^|n| is binary powering of m
// in double-double from the top bit of |n|, as h + l: a square takes h^2 as s = RN(h h) plus
// its error, which is exact, and 2 h l, and drops l^2, and a product by m takes h m as
// p = RN(h m) plus its error and l m. Every h stays in [2^-8, 1], so that the products h h and
// h m do not underflow, and the errors of the at most three squares and two products of
// |n| <= 8 sum to far less than 2^-67 (`rocq/theories/FastPowiLoop.v`). `fast_two_sum` then
// makes h = RN(h + l), which `normalize` scales to [1, 2). For n < 0, x^n is a power of 2 times
// the quotient of 1 by that scaled h + l (`dd_div`), in [1/2, 1], which `normalize` scales
// again, as the rounding tests take 1/2 < h < 2 and a quotient can be 1/2 itself
// (`rocq/theories/FastPowi.v`). The products and the quotient are the same with and without an
// FMA, where their errors are exact.
#[inline(always)]
fn pown_small<const FMA: bool>(x: f64, n: i32, g: i64) -> Option<(f64, f64, i64)> {
    let a = i64::from(n).abs();
    if a > SMALL_MAX || g < -1022 {
        return None;
    }
    let m = f64::from_bits((x.to_bits() & ((1 << 52) - 1)) | 0x3fe0_0000_0000_0000);
    let (mut h, mut l) = (m, 0.0);
    let mut i = ilog2(a);
    while i > 0 {
        i -= 1;
        let s = h * h;
        l = two_prod_err::<FMA>(h, h, s) + (h + h) * l;
        h = s;
        if (a >> i) & 1 == 1 {
            let p = h * m;
            l = two_prod_err::<FMA>(h, m, p) + l * m;
            h = p;
        }
    }
    let (h, l) = fast_two_sum(h, l);
    let (h, l, k) = normalize(h, l);
    let e = (g + 1) * a + k;
    if n > 0 {
        Some((h, l, e))
    } else {
        let (qh, ql) = dd_div::<FMA>(1.0, 0.0, h, l);
        let (qh, ql, k) = normalize(qh, ql);
        Some((qh, ql, k - e))
    }
}

// x^n rounded toward +∞ if `up` and toward -∞ otherwise from `pown_small`, subnormal results
// included, or `None` where `pown_small` or the test of `round_dir_wide_err` fails.
// `rocq/theories/FastPowi.v` proves that it returns that rounding (`pown_small_dir_correct`) at
// the x and n that the rules of `pown_pos` leave, and the same with and without an FMA
// (`pown_small_dir_fma`).
#[inline(always)]
fn pown_small_dir<const FMA: bool>(x: f64, n: i32, g: i64, up: bool) -> Option<f64> {
    let (h, l, e) = pown_small::<FMA>(x, n, g)?;
    round_dir_wide_err(h, l, e, ERR67, up)
}

// x^n rounded to nearest, ties to even, as `pown_small_dir`. `rocq/theories/FastPowi.v` proves
// the same of it (`pown_small_near_correct` and `pown_small_near_fma`).
#[inline(always)]
fn pown_small_near<const FMA: bool>(x: f64, n: i32, g: i64) -> Option<f64> {
    let (h, l, e) = pown_small::<FMA>(x, n, g)?;
    round_near_wide_err(h, l, e, ERR67)
}

// x^n rounded toward +∞ if `up` and toward -∞ otherwise, for a finite x > 0 and n != 0. For
// x in [2^g, 2^(g + 1)), x^n is in [2^(g n), 2^((g + 1) n)) for n > 0, and in
// (2^((g + 1) n), 2^(g n)] for n < 0. |g n| < 2^42, so that the exponents of the kernel stay
// in range.
// Inlined into `pown`, and with it into `cr::powi_rd` and `cr::powi_ru` and into `pown_rd`
// and `pown_ru` of `src/mpfr_calls/kernel.rs`, where `up` is a constant, also in a build
// without the dispatch.
#[inline(always)]
fn pown_pos(x: f64, n: i32, up: bool) -> f64 {
    // A copy per direction, where `up` is a constant.
    if up {
        pown_pos_dir::<true>(x, n)
    } else {
        pown_pos_dir::<false>(x, n)
    }
}

// `pown_pos` toward +∞ if `UP` and toward -∞ otherwise, so that in a build with the dispatch
// the copy without an FMA and the one that detects the CPU also take the direction as a
// constant (`level_entry!`).
level_entry! {
    #[inline(always)]
    fn pown_pos_dir<const UP: bool>(x: f64, n: i32) -> f64 = pown_pos_dir_with;
}

// The body of `pown_pos_dir` (`level_entry!`).
#[inline(always)]
fn pown_pos_dir_with<const FMA: bool, const UP: bool>(x: f64, n: i32) -> f64 {
    pown_pos_with::<FMA>(x, n, UP)
}

// The body of `pown_pos`, with `FMA` for the products.
#[inline(always)]
fn pown_pos_with<const FMA: bool>(x: f64, n: i32, up: bool) -> f64 {
    let (g, n64) = (expo(x), i64::from(n));
    let (lo, hi) = if n > 0 {
        (g * n64, (g + 1) * n64)
    } else {
        ((g + 1) * n64, g * n64)
    };
    if lo >= 1024 {
        overflow(up)
    } else if hi <= -1075 {
        underflow(up)
    } else if let Some(v) = pown_small_dir::<FMA>(x, n, g, up) {
        v
    } else if let Some(v) = fast_pow_dir::<FMA>(x, f64::from(n), up) {
        v
    } else {
        let start = if n.unsigned_abs() >= 1 << POWN_START_BITS {
            2
        } else {
            1
        };
        ziv(&Pown(x, n), up, start)
    }
}

level_entry! {
    // x^n rounded to nearest, ties to even, for a finite x > 0 and n != 0, with the bounds of
    // `pown_pos`.
    #[cfg_attr(fushimi_kernel_dispatch, inline(always))]
    fn pown_pos_near(x: f64, n: i32) -> f64 = pown_pos_near_with;
}

// The body of `pown_pos_near`, with `FMA` for the products (`level_entry!`).
#[inline(always)]
fn pown_pos_near_with<const FMA: bool>(x: f64, n: i32) -> f64 {
    let (g, n64) = (expo(x), i64::from(n));
    let (lo, hi) = if n > 0 {
        (g * n64, (g + 1) * n64)
    } else {
        ((g + 1) * n64, g * n64)
    };
    if lo >= 1024 {
        f64::INFINITY
    } else if hi <= -1075 {
        // x^n <= 2^-1075, whose tie goes to +0.
        0.0
    } else if let Some(v) = pown_small_near::<FMA>(x, n, g) {
        v
    } else if let Some(v) = fast_pow_near::<FMA>(x, f64::from(n)) {
        v
    } else {
        let start = if n.unsigned_abs() >= 1 << POWN_START_BITS {
            2
        } else {
            1
        };
        ziv_near(&Pown(x, n), start)
    }
}

// x^n as `pown_pos` takes it, without `pown_small` and its fast path, for `pow` at an integer
// y = n whose fast try failed: the fast path at `f64::from(n)` = y would repeat that
// computation.
fn pown_pos_ziv(x: f64, n: i32, up: bool) -> f64 {
    let (g, n64) = (expo(x), i64::from(n));
    let (lo, hi) = if n > 0 {
        (g * n64, (g + 1) * n64)
    } else {
        ((g + 1) * n64, g * n64)
    };
    if lo >= 1024 {
        overflow(up)
    } else if hi <= -1075 {
        underflow(up)
    } else {
        let start = if n.unsigned_abs() >= 1 << POWN_START_BITS {
            2
        } else {
            1
        };
        ziv(&Pown(x, n), up, start)
    }
}

// x^n as `pown_pos_near` takes it, without `pown_small` and its fast path, for `pow_near` at an
// integer y = n whose fast try failed, as `pown_pos_ziv`.
fn pown_pos_near_ziv(x: f64, n: i32) -> f64 {
    let (g, n64) = (expo(x), i64::from(n));
    let (lo, hi) = if n > 0 {
        (g * n64, (g + 1) * n64)
    } else {
        ((g + 1) * n64, g * n64)
    };
    if lo >= 1024 {
        f64::INFINITY
    } else if hi <= -1075 {
        // x^n <= 2^-1075, whose tie goes to +0.
        0.0
    } else {
        let start = if n.unsigned_abs() >= 1 << POWN_START_BITS {
            2
        } else {
            1
        };
        ziv_near(&Pown(x, n), start)
    }
}

/// x^n rounded toward +∞ if `up` and toward -∞ otherwise.
// Inlined into `cr::powi_rd` and `cr::powi_ru`, and into `pown_rd` and `pown_ru` of
// `src/mpfr_calls/kernel.rs`, where `up` is a constant, with both calls of `pown_pos`. Built
// for Haswell, that makes each of `cr::powi_rd` and `cr::powi_ru` about 3.1 KB. Before
// `pown_small`, when that made them about 2.3 KB, they took 4.0 to 6.5 more instructions per
// call on random x and n where they called one `pown_pos` out of line, with `up` in a
// register, in a crate that links `cr` (cachegrind). With `pown_pos` always inlined into
// `pown` and no attribute on `pown`, the compiler kept `pown` out of line, and `cr::powi_rd`
// and `cr::powi_ru` passed it `up` in a register again. Built for `x86-64`, where they called
// `pown` out of line, they took 4.0 to 5.0 more on a CPU with FMA, and 2.0 to 2.5 more on one
// without, where the copy of `pown_pos` without an FMA then took `up` at run time
// (`pown_pos_dir` takes it as a constant now).
#[inline(always)]
pub(crate) fn pown(x: f64, n: i32, up: bool) -> f64 {
    if n == 0 {
        1.0
    } else if x.is_nan() {
        x
    } else if x == 0.0 || x.is_infinite() {
        // A zero or an infinity, negative for x < 0 or x = -0 and an odd n.
        let r = if (x == 0.0) == (n < 0) {
            f64::INFINITY
        } else {
            0.0
        };
        if x.is_sign_negative() && n % 2 != 0 {
            -r
        } else {
            r
        }
    } else if x < 0.0 && n % 2 != 0 {
        // (-x)^n rounded toward +∞ is -(x^n rounded toward -∞), and the other way round.
        -pown_pos(-x, n, !up)
    } else {
        pown_pos(x.abs(), n, up)
    }
}

/// x^n rounded to nearest, ties to even.
pub(crate) fn pown_near(x: f64, n: i32) -> f64 {
    if n == 0 {
        1.0
    } else if x.is_nan() {
        x
    } else if x == 0.0 || x.is_infinite() {
        // A zero or an infinity, negative for x < 0 or x = -0 and an odd n.
        let r = if (x == 0.0) == (n < 0) {
            f64::INFINITY
        } else {
            0.0
        };
        if x.is_sign_negative() && n % 2 != 0 {
            -r
        } else {
            r
        }
    } else if x < 0.0 && n % 2 != 0 {
        // Rounding to nearest is symmetric.
        -pown_pos_near(-x, n)
    } else {
        pown_pos_near(x.abs(), n)
    }
}
