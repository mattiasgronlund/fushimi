// The logarithms ln x, log2 x and log10 x and the inverse hyperbolic functions asinh, acosh and
// atanh with the dyadic kernel, each rounded to an `f64` toward +∞ if `up` and toward -∞
// otherwise, and, as `ln_near` and the others, to nearest, ties to even, as MPFR rounds them
// (`src/dyadic.rs` says what `ziv` and `ziv_near` return at their caps).
// `src/mpfr_calls/kernel.rs` makes the first the `ln_rd`, `ln_ru` and the others that
// `src/elementary.rs` calls, `src/cr.rs` makes both the `ln_rn`, `ln_rd`, `ln_ru` and the
// others of `fushimi::cr`, and the tests on 64-bit Linux and macOS compare them with those of
// MPFR, `src/mpfr_calls/mpfr.rs`.
//
// Each function first settles some arguments by rules: NaN, ±∞, the arguments outside its
// domain, the zeros of ln, log2 and log10 and the ±1 of atanh, whose results are infinite, the
// arguments of asinh and atanh whose results are within an ulp of x, and, after the fast path
// below, the powers 10^k from 1 to 10^22 for log10, whose results are the integers k. Ziv's
// strategy cannot settle an argument whose result is an `f64` unless an enclosure has that
// `f64` as its bound in the direction of the rounding (the header of `src/dyadic/exp.rs` says
// why). The other arguments with such results are 1 for ln and acosh and 2^k for log2, which
// each function settles before `ziv`, where its fast path returns `None` (`ln_dir_slow`,
// `log2_dir_slow` with `log2_pow2`, and `acosh_slow`). `ziv` computes the rest from an `Eval`.
// The functions rounded to nearest have the same rules, with |x| < 2^-27 (`TINY_NEAR`) for
// asinh and atanh, below which the results are less than half an ulp from x. ln, log2 and
// acosh rounded to nearest settle 1 before `ziv_near` in the same way (`ln_near_slow` and the
// others), and `ziv_near` computes the rest from the same `Eval`s. None of the results is the
// midpoint of two adjacent `f64`s, which an enclosure could settle only if the midpoint were
// one of its bounds: log2 x and log10 x are rational only at the powers of 2 and of 10, where
// they are integers, and ln x, asinh x, acosh x and atanh x are transcendental wherever they
// are not 0, by the theorem of Lindemann and Weierstrass.
//
// The evaluations reduce ln x to ln x = e ln 2 + ln m for m = x / 2^e in [1/√2, √2), where
// ln m = 2 atanh s for s = (m - 1) / (m + 1), as (1 + s) / (1 - s) = m, with
// |s| <= 3 - 2√2 < 0.172. The series atanh u = Σ_{k >= 0} u^(2k + 1) / (2k + 1) has positive
// terms, so Horner's scheme starts from an enclosure of the scaled remainder of the terms that
// it leaves out, which `atanh_sum_bounds` of `rocq/theories/AtanhSeries.v` gives
// (`atanh_series`). asinh, acosh and atanh near 0 and 1 are atanh of a small number, which
// avoids the cancellation of a logarithm near 1. Every product is of enclosures of nonnegative
// numbers, and every quotient is by an enclosure of positive numbers, for which `Encl::mul`
// and `Encl::div` take 2 products or quotients of bounds rather than 8.
//
// `rocq/theories/Model.v` transcribes each function of this file except the tests, so it has
// to be updated along with them. `rocq/theories/DyLog.v` and `rocq/theories/DyLogHyp.v` prove
// that each of the six functions, at a finite argument in its domain and where it does not
// panic, returns a value on the side of its result that the rounding is on, and, where a rule,
// the fast path or a test of an exact point settles the argument or a rounding test of `ziv`
// passes, its result rounded as `mpfr_round` in `rocq/theories/Mpfr.v` says. They build on
// `rocq/theories/DyLogCore.v` for `atanh_series`, `reduce`, `ln_dy` and `ln_encl`,
// `rocq/theories/DyLogRules.v` for the identities that the evaluations use and the rules of
// `log_rules` and of the powers of 10, and `rocq/theories/DyLogTiny.v` for the rules of asinh
// and atanh at tiny arguments. `rocq/theories/DyLogNear.v` proves that each of the six
// functions rounded to nearest, at a finite argument in its domain, where a rule, the fast
// path or a test of an exact point settles the argument or a rounding test of `ziv_near`
// passes, returns its result rounded to nearest as `near_round` in `rocq/theories/NearF64.v`
// says, from the same enclosures and bounds and the cells of `rocq/theories/NearCells.v`.
// `rocq/theories/DyLogExact.v` proves that each of the six functions returns its result, in
// both directions, at every finite argument in its domain at which it is an `f64`, asinh and
// acosh under the hypothesis `exp_not_quadratic` of `rocq/theories/ExpQuadratic.v` that e^r,
// for a rational r other than 0, is not a root of a nonzero polynomial of degree at most 2
// with integer coefficients, so that these are the arguments above: from the tests of x = 1
// before `ziv`, `log2_pow2_spec` in `rocq/theories/DyLog.v`, that `log2_pow2` returns log2 x
// where it returns, `ev_log2_exact` in `rocq/theories/DyLogPoint.v` for the exact enclosure
// of log2 2^k where `log2_pow2` returns `None`, which the proof does not rule out,
// `fast_acosh_one` in `rocq/theories/FastAhyp.v`, that the fast path of acosh returns `None`
// at 1, `pow2_rational` and `pow10_rational` in `rocq/theories/PowFactor.v` and
// `exp_irrational` in `rocq/theories/ExpIrrational.v`. Other than that, it is not proved that
// a test passes by the cap of `ziv` or of `ziv_near`, nor that the evaluations do not panic,
// nor that no result is a midpoint.
//
// `rocq/theories/DyLogWidth.v` and `rocq/theories/DyLogHypWidth.v` prove that the enclosures
// of the six evaluations at N limbs, at finite arguments in their domains, are at most
// 2^(c - 64 N) |f| wide for the result f, with c = 7 for ln, log2 and log10 and 8 for asinh,
// acosh and atanh, also near x = 1, where ln, log2, log10 and acosh are near 0, as `reduce`
// takes m - 1 and acosh x - 1 as differences of two points, rounded once, which the proofs
// bound relative to the difference. They build on the widths of the operations of
// `Encl` in `rocq/theories/DyWidth.v` and `rocq/theories/DyWidthMore.v`, of ln 2 and ln 10 in
// `rocq/theories/DyConstWidth.v` and of `atanh_series`, `reduce` and `ln_dy` in
// `rocq/theories/DyLogCoreWidth.v`. With `rocq/theories/DyZivGap.v`, a test would pass by the
// cap at an argument whose result is farther than 2^(c - 4096) |f| from every `f64` and, to
// nearest, from every midpoint of two adjacent `f64`s too, but no theorem states that, and it
// is not proved of any argument that its result is that far.
//
// ln x, log2 x and log10 x try a fast path in double-double after their rules, and before the
// powers of 10 for log10 x, `ziv` and `ziv_near` (`fast_ln` and `fast_log_by`). It computes
// the result times 2^-k, for an integer k, as h + l within 2^-68 with 1 <= |h| < 2, and rounds
// it with the tests of `src/dyadic/fast.rs`, or returns `None` at x = 1, where the result is
// 0, and where a test fails, and then the function settles the exact points above and calls
// `ziv` or `ziv_near` on the rest. At x = 2^n other than 1, where log2 x = n is an `f64`, the
// fast path computes n exactly, with l = 0, so that the directed test fails, as for 2^x in
// `src/dyadic/exp.rs`, and `log2_pow2` settles x as above, and the test rounded to nearest
// passes and returns n. At x = 10^k other than 1, where log10 x = k is an `f64`, the directed
// tests fail too, as a test that passes puts the result strictly between two adjacent `f64`s,
// and the rule settles x; the test rounded to nearest returns k where it passes, and the rule
// where it fails.
// `rocq/theories/FastLogCore.v` bounds the error of `ln_core`, from
// `rocq/theories/FastLogReduce.v` for its reduction, `rocq/theories/FastLogTables.v` for its
// table and constants, and `rocq/theories/FastLogPoly.v` for its polynomial,
// `rocq/theories/FastLogLn.v` and `rocq/theories/FastLogBy.v` bound those of `fast_ln` and
// `fast_log_by`, `rocq/theories/FastSign.v` proves the rounding tests for a negative h, and
// `rocq/theories/FastLog.v` proves that the fast path returns ln x, log2 x and log10 x
// rounded, with and without an FMA.
//
// asinh, acosh and atanh try a fast path in double-double after their rules, before `ziv` and
// `ziv_near`, which computes the result times 2^-k as h + l and rounds it. For t = |x| below
// 2^-8, asinh t and atanh t are taken as their odd Taylor polynomials of degree 9,
// t + t^3 P(t^2), with P in `f64` (`odd_series`), and for 1 < x < 1 + 2^-8, acosh x is
// 2 asinh s for s = √((x - 1) / 2), with s by `dd_sqrt` and asinh s taken as s times a
// polynomial of degree 7 in s^2 (`fast_acosh_near1`). These three are within 2^-67 and round
// with `round_dir_err` and `round_near_err` at `ERR67`. Elsewhere, h + l is within 2^-68 as for
// ln x and rounds with the same tests: asinh t = ln(t + √(1 + t^2)),
// acosh x = ln(x + √(x^2 - 1)) and atanh t = ln((1 + t) / (1 - t)) / 2, where the square roots
// are `dd_sqrt` of 1 + t^2 and x^2 - 1 in double-double, the quotient is `dd_div`, both of
// `src/dyadic/fast.rs`, and `fast_ln_dd` takes ln of a double-double xh + xl as
// ln xh + xl / xh, with `ln_core` of xh. From 2^26 on, asinh t and acosh x are taken as
// ln 2 + ln(t ± 1/(4t)), which needs no t^2 and so does not overflow. The sign of x is put
// back for asinh and atanh, which are odd. The fast path returns `None` at acosh 1, where the
// result is 0, and where a test fails.
// `rocq/theories/AsinhTaylor.v` bounds the remainders of the Taylor polynomials of asinh,
// `rocq/theories/FastAhypOdd.v` the error of `odd_series` for asinh and atanh,
// `rocq/theories/FastAhypNear1.v` that of `fast_acosh_near1`, from
// `rocq/theories/FastAhypNear1Poly.v` and `rocq/theories/FastAhypNear1Sum.v`,
// `rocq/theories/FastDdSqrt.v` that of `dd_sqrt`, `rocq/theories/FastLogDd.v` that of
// `fast_ln_dd`, `rocq/theories/FastAhypAsinh.v`, `rocq/theories/FastAhypAcosh.v` and
// `rocq/theories/FastAhypAtanh.v` those of the three functions elsewhere before the rounding,
// and `rocq/theories/FastAhyp.v` proves that the fast path returns asinh x, acosh x and atanh x
// rounded, with and without an FMA.
//
// The fast path of x^y and x^n in `src/dyadic/pow.rs` takes ln x from `ln_acc`, which computes
// it as `fast_ln` does, from the same `ln_split` and table, but with `ln_core_acc` and
// `log1p_poly_acc`, the Taylor polynomial of degree 9 with its first three terms in
// double-double, and without the normalization of `fast_ln`, within 17/16 2^-79 |ln x| of ln x.
// `rocq/theories/FastPowPoly.v` bounds the error of `log1p_poly_acc`, from
// `rocq/theories/FastPowTaylor.v`, `rocq/theories/FastPowHorner.v` and
// `rocq/theories/FastPowCube.v`, and `rocq/theories/FastPowCore.v` and
// `rocq/theories/FastPowLn.v` those of `ln_core_acc` and `ln_acc`.

use super::{
    consts::{ln10, ln2},
    exp::{away, mul_int, toward_zero, ERR67, POW10, SH3, TINY_HYP, TINY_NEAR},
    fast::{
        dd_div, dd_sqrt, fast_two_sum, normalize as normalize_pos, round_dir, round_dir_err,
        round_dir_signed, round_dir_signed_branch, round_near_err, round_near_signed,
        round_near_signed_branch, two_sum, xor_sign,
    },
    level::level_entry,
    ziv, ziv_near, Dyadic, Encl, Eval,
};
use crate::simd::two_prod_err;
use tables::LOG_TABLE;

mod tables;
#[cfg(test)]
mod tests;

// floor(2^64 / √2): a normalized `Dyadic` whose top limb is at least this is at least 1 / √2
// times the next power of 2 above it, up to 2^-64 of it.
const SQRT_HALF: u64 = 0xb504_f333_f9de_6484;

// 11/64: atanh, and asinh through atanh(t / √(1 + t^2)), take the series for arguments up to
// it, which keeps u^2 below 2^-5 in `atanh_series`. Above it, the logarithms that they take
// instead are of numbers above 1.186, whose logarithms are above 0.17.
const SERIES_MAX: f64 = 0.171875;

// 1 + 2^-6: acosh takes the series up to it, at u = √(x^2 - 1) / x, whose square is then below
// 2^-5.
const ACOSH_SERIES_MAX: f64 = 1.015625;

// The terms of `atanh_series` at `N` limbs, which make 2 z^n < 2^-(64 N + 4) for z <= 2^-5.
// Any number of terms up to 1,024 gives an enclosure, and the proofs bound the exponents of its
// bounds for those.
fn terms<const N: usize>() -> u64 {
    (64 * N as u64 + 10) / 5
}

// atanh u for the u of `u`, which has to be in [0, 1/2], by Horner's scheme on the scaled
// remainders of its series, T_k = (atanh u - Σ_{i < k} u^(2i + 1) / (2i + 1)) / u^(2k + 1),
// with T_k = 1 / (2k + 1) at u = 0. They satisfy T_k = 1 / (2k + 1) + u^2 T_(k + 1), and
// atanh u = u T_0. The remainders are at least 0, as the terms are positive, and at most
// u^(2k + 1) / (1 - u^2), so each T_k is in [0, 4/3] for u <= 1/2, and the scheme starts from
// [0, 2] at k = `terms`.
fn atanh_series<const N: usize>(u: &Encl<N>) -> Encl<N> {
    assert!(
        u.lo >= Dyadic::ZERO && u.hi <= Dyadic::from_f64(0.5),
        "series out of range"
    );
    let z = u.mul(u);
    let one = Encl::point(1.0);
    let mut t = Encl {
        lo: Dyadic::ZERO,
        hi: Dyadic::from_f64(2.0),
    };
    for k in (0..terms::<N>()).rev() {
        t = one.div_u64(2 * k + 1).add(&z.mul(&t));
    }
    u.mul(&t)
}

// (e, a, less) for a positive `d`, with d = m 2^e for m in [1/√2, √2) up to 2^-64 m, an
// enclosure `a` of 2 atanh |s| = |ln m| for s = (m - 1) / (m + 1), and whether m < 1, so that
// ln d = e ln 2 - a if `less` and e ln 2 + a otherwise. The check of e keeps the proofs from
// having to bound it.
pub(super) fn reduce<const N: usize>(d: &Dyadic<N>) -> (i64, Encl<N>, bool) {
    assert!(!d.neg && !d.is_zero(), "logarithm of a nonpositive number");
    // 2^(b - 1) <= d < 2^b, which fits an `i128`, as `round_up` of `src/dyadic.rs` takes it.
    let b = i128::from(d.exp) + 64 * N as i128;
    let e = if d.m[N - 1] >= SQRT_HALF { b } else { b - 1 };
    assert!(e.unsigned_abs() <= 2048, "reduction out of range");
    let e = e as i64;
    let m = d.shl(-e);
    let (m, one) = (Encl { lo: m, hi: m }, Encl::point(1.0));
    let less = m.lo < one.lo;
    // |m - 1|, which is exact, and 1 / m = (1 + s) / (1 - s) for s = (1 - m) / (1 + m) if m < 1.
    let num = if less { one.sub(&m) } else { m.sub(&one) };
    let s = num.div(&m.add(&one));
    (e, atanh_series(&s).shl(1), less)
}

// ln d for a positive `d`: e ln 2 ± a for the (e, a, less) of `reduce`, where ln 2 = h + l as
// `ln2` gives it, so that e h is exact as |e| <= 2048 < 2^12. For e != 0, |e ln 2| >= 0.69
// and |ln m| <= 0.35, so that the sum cancels at most about a bit.
fn ln_dy<const N: usize>(d: &Dyadic<N>) -> Encl<N> {
    let (e, a, less) = reduce(d);
    let (h, l) = ln2::<N>();
    let k = mul_int(&Encl { lo: h, hi: h }, e).add(&mul_int(&l, e));
    k.add(&if less { a.neg() } else { a })
}

// ln y for the y of `a`, which has to be positive: [ln lo, ln lo + (hi - lo) / lo] encloses it,
// as ln y <= ln x + (y - x) / x for 0 < x <= y, from ln t <= t - 1. This takes one series where
// ln lo and ln hi would take two.
fn ln_encl<const N: usize>(a: &Encl<N>) -> Encl<N> {
    let l = ln_dy(&a.lo);
    let w = a.hi.sub(&a.lo, true).div(&a.lo, true);
    Encl {
        lo: l.lo,
        hi: l.hi.add(&w, true),
    }
}

// ln x, for a positive finite x.
struct Ln(f64);

impl Eval for Ln {
    fn eval<const N: usize>(&self) -> Encl<N> {
        ln_dy(&Dyadic::from_f64(self.0))
    }
}

// log2 x = e + ln m / ln 2, for a positive finite x, for the e and m of `reduce`. At x = 2^e,
// m = 1, so that s = 0 and the quotient are the exact enclosure [0, 0], and log2 x = e is exact.
struct Log2(f64);

impl Eval for Log2 {
    fn eval<const N: usize>(&self) -> Encl<N> {
        let (e, a, less) = reduce(&Dyadic::from_f64(self.0));
        let (h, l) = ln2::<N>();
        let r = a.div(&Encl { lo: h, hi: h }.add(&l));
        mul_int(&Encl::point(1.0), e).add(&if less { r.neg() } else { r })
    }
}

// log10 x = ln x / ln 10, for a positive finite x.
struct Log10(f64);

impl Eval for Log10 {
    fn eval<const N: usize>(&self) -> Encl<N> {
        let (h, l) = ln10::<N>();
        ln_dy(&Dyadic::from_f64(self.0)).div(&Encl { lo: h, hi: h }.add(&l))
    }
}

// asinh x, for a finite x with |x| >= 2^-26, from asinh t for t = |x|, as asinh is odd:
// atanh(t / c) for c = √(1 + t^2) if t <= `SERIES_MAX`, as tanh(asinh t) = t / c, and
// ln(t + c) otherwise.
struct Asinh(f64);

impl Eval for Asinh {
    fn eval<const N: usize>(&self) -> Encl<N> {
        let t = Encl::point(self.0.abs());
        let c = Encl::point(1.0).add(&t.mul(&t)).sqrt();
        let r = if self.0.abs() <= SERIES_MAX {
            atanh_series(&t.div(&c))
        } else {
            ln_encl(&t.add(&c))
        };
        if self.0 < 0.0 {
            r.neg()
        } else {
            r
        }
    }
}

// acosh x, for a finite x >= 1: atanh(r / x) for r = √(x^2 - 1) if x <= `ACOSH_SERIES_MAX`,
// as tanh(acosh x) = r / x, and ln(x + r) otherwise. x^2 - 1 = (x - 1)(x + 1), where x - 1 is
// exact for x in [1, 2], so that r keeps its relative precision near x = 1, where it is 0.
struct Acosh(f64);

impl Eval for Acosh {
    fn eval<const N: usize>(&self) -> Encl<N> {
        let x = Encl::point(self.0);
        let one = Encl::point(1.0);
        let r = x.sub(&one).mul(&x.add(&one)).sqrt();
        if self.0 <= ACOSH_SERIES_MAX {
            atanh_series(&r.div(&x))
        } else {
            ln_encl(&x.add(&r))
        }
    }
}

// atanh x, for 2^-26 <= |x| < 1, from atanh t for t = |x|, as atanh is odd: the series if
// t <= `SERIES_MAX`, and otherwise ln q / 2 for q = (1 + t) / (1 - t), where 1 + t and 1 - t
// are exact, as t >= 1/8 has no bit below 2^-55, and q > 1.4.
struct Atanh(f64);

impl Eval for Atanh {
    fn eval<const N: usize>(&self) -> Encl<N> {
        let t = Encl::point(self.0.abs());
        let r = if self.0.abs() <= SERIES_MAX {
            atanh_series(&t)
        } else {
            let one = Encl::point(1.0);
            ln_encl(&one.add(&t).div(&one.sub(&t))).shl(-1)
        };
        if self.0 < 0.0 {
            r.neg()
        } else {
            r
        }
    }
}

// The rules of `ln`, `log2` and `log10`: NaN and +∞ give themselves, ±0 gives -∞ in both
// directions, as MPFR gives it, and the negative numbers give NaN.
fn log_rules(x: f64) -> Option<f64> {
    if x.is_nan() || x == f64::INFINITY {
        Some(x)
    } else if x == 0.0 {
        Some(f64::NEG_INFINITY)
    } else if x < 0.0 {
        Some(f64::NAN)
    } else {
        None
    }
}

// The constants of the fast path, as the bits of `f64`s, which `rocq/theories/Model.v`
// transcribes as `Z`s. `LN2H` is ln 2 with its significand cut to 42 bits, so that e LN2H is exact
// for |e| < 2^11, and `LN2L` = RN(ln 2 - LN2H); `LG2` is log10(2) cut and rounded the same way,
// [LG2H, LG2L], and `ONE` is [1, 0]. `C2` and `C10` are 1/ln 2 and 1/ln 10 in double-double,
// [RN(v), RN(v - RN(v))]. `Q3`, `Q5`, `Q6` and `Q7` are RN(1/3), RN(1/5), RN(-1/6) and RN(1/7),
// the coefficients of the Taylor polynomial of ln(1 + z) that are not powers of 2.
const LN2H: u64 = 0x3fe62e42fefa3800;
const LN2L: u64 = 0x3d2ef35793c76730;
const LG2: [u64; 2] = [0x3fd34413509f7800, 0x3d1fef311f12b358];
const ONE: [u64; 2] = [0x3ff0000000000000, 0];
const C2: [u64; 2] = [0x3ff71547652b82fe, 0x3c7777d0ffda0d24];
const C10: [u64; 2] = [0x3fdbcb7b1526e50e, 0x3c695355baaafad3];
const Q3: u64 = 0x3fd5555555555555;
const Q5: u64 = 0x3fc999999999999a;
const Q6: u64 = 0xbfc5555555555555;
const Q7: u64 = 0x3fc2492492492492;

// The constants of the more accurate logarithm of x^y (`log1p_poly_acc`): `Q3L` = RN(1/3 - Q3),
// so that Q3 + Q3L is 1/3 within 2^-109, and `Q9` = RN(1/9).
const Q3L: u64 = 0x3c75555555555555;
const Q9: u64 = 0x3fbc71c71c71c71c;

// 2^52, which scales a subnormal `f64` to a normal one exactly, and the mask of the fraction
// field of an `f64`.
const TWO52: f64 = 4_503_599_627_370_496.0;
const FRAC: u64 = 0x000f_ffff_ffff_ffff;

// (e, m, i) with x = 2^e m exactly, m in [(362 + i) / 512, (363 + i) / 512) and i in [0, 361],
// for a finite x > 0. Then m is in [0.707, 1.415) and e in [-1074, 1024].
// `rocq/theories/FastLogReduce.v` proves it (`ln_split_correct`). The accurate phase of x^y
// (`src/dyadic/pow/acc.rs`) takes it too.
pub(super) fn ln_split(x: f64) -> (i64, f64, usize) {
    let (mut b, mut e) = (x.to_bits(), 0);
    if b < 1 << 52 {
        // A subnormal x: x 2^52 is exact and normal.
        b = (x * TWO52).to_bits();
        e = -52;
    }
    // x = 2^e M with M in [1, 2), whose top 9 fraction bits are j, so that M is in
    // [1 + j / 512, 1 + (j + 1) / 512). Where M >= 1 + 212/512, m = M / 2, so that
    // floor(512 m) = 256 + j / 2, and otherwise m = M, so that floor(512 m) = 512 + j.
    let j = (b >> 43) & 0x1ff;
    let c = (j >= 212) as u64;
    e += (b >> 52) as i64 - 1023 + c as i64;
    let m = f64::from_bits((b & FRAC) | ((1023 - c) << 52));
    let i = if c == 1 { (j >> 1) - 106 } else { j + 150 };
    (e, m, i as usize)
}

// ln(1 + z) for z = z1 + z2 with |z1| <= 2^-9 and |z2| <= 2^-53 |z1|, as ah + pl: the Taylor
// polynomial z - z^2/2 + z^3/3 - ... - z^8/8 at z1, with z1 - z1^2/2 in double-double, as z1^2 is
// exact as sh + sl (`two_prod_err`) and Fast2Sum is exact as |sh / 2| < |z1| [Dekker], the
// terms of degree 3 to 8 by Horner's scheme in `f64`, and z2 (1 - z1), the term of ln(1 + z) of
// first order in z2. `rocq/theories/FastLogPoly.v` proves the bound (`log1p_poly_correct`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn log1p_poly<const FMA: bool>(z1: f64, z2: f64) -> (f64, f64) {
    let sh = z1 * z1;
    let sl = two_prod_err::<FMA>(z1, z1, sh);
    let (q3, q5, q6, q7) = (
        f64::from_bits(Q3),
        f64::from_bits(Q5),
        f64::from_bits(Q6),
        f64::from_bits(Q7),
    );
    let q = z1 * sh * (q3 + z1 * (-0.25 + z1 * (q5 + z1 * (q6 + z1 * (q7 + z1 * -0.125)))));
    let (ah, al) = fast_two_sum(z1, -0.5 * sh);
    (ah, al + ((q - 0.5 * sl) + z2 * (1.0 - z1)))
}

// ln x = e ln 2 + a_h + a_l up to 3 * 2^-71 |ln m|, for a finite x > 0, as (e, a_h, a_l), with
// m = x / 2^e and a_h = RN(a_h + a_l). The reduction and the size of the table are those of
// CORE-MATH's `log` [CORE-MATH]: ln m = -ln r + ln(1 + z) for z = r m - 1 and the r of
// `LOG_TABLE` for the interval of m, with |z| <= 3/2048, or z = m - 1 with |z| <= 2^-9 for the
// two intervals around 1, where r = 1. Unlike CORE-MATH, r has 53 bits and z is computed exactly
// with `two_prod_err`, and the polynomial is the Taylor polynomial of degree 8 rather than a
// minimax one. `rocq/theories/FastLogCore.v` proves the bound (`ln_core_correct`), from
// `rocq/theories/FastLogReduce.v` for the reduction and z, `rocq/theories/FastLogTables.v` for
// the table and `rocq/theories/FastLogPoly.v` for the polynomial.
//
// [CORE-MATH] P. Zimmermann et al., the CORE-MATH project, `src/binary64/log/log.c` (MIT
// license); no constant or table is copied from it.
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn ln_core<const FMA: bool>(x: f64) -> (i64, f64, f64) {
    let (e, m, i) = ln_split(x);
    let [r, th, tl] = LOG_TABLE[i];
    let (r, th, tl) = (f64::from_bits(r), f64::from_bits(th), f64::from_bits(tl));
    // z = r m - 1 = z1 + z2 exactly: p = RN(r m) is within 2^-8 of 1, so p - 1 is exact
    // (Sterbenz), pe = r m - p exactly (`two_prod_err`), and |pe| <= ulp(p) / 2 <= |p - 1|
    // unless p = 1, so Fast2Sum is exact. [Dekker]
    let p = r * m;
    let pe = two_prod_err::<FMA>(r, m, p);
    let (z1, z2) = fast_two_sum(p - 1.0, pe);
    let (ah, pl) = log1p_poly::<FMA>(z1, z2);
    // ln m = th + tl + ah + pl, where |th| >= 2^-9 > |ah| unless r = 1 and th = tl = 0.
    let (u, v) = fast_two_sum(th, ah);
    let (a_h, a_l) = fast_two_sum(u, v + (tl + pl));
    (e, a_h, a_l)
}

// (h 2^-k, l 2^-k, k) for the exponent k of h, so that 1 <= |h 2^-k| < 2, or `None` if h = 0.
// The fast paths below pass 2^-56 <= |h| < 2^11, so k is in [-56, 10], h 2^-k is exact and
// l 2^-k is exact unless it is below 2^-1022. `rocq/theories/FastLogNorm.v` proves the bound
// (`normalize_correct`).
fn normalize(h: f64, l: f64) -> Option<(f64, f64, i64)> {
    if h == 0.0 {
        return None;
    }
    let k = ((h.to_bits() >> 52) & 0x7ff) as i64 - 1023;
    let s = f64::from_bits(((1023 - k) as u64) << 52);
    Some((h * s, l * s, k))
}

// ln x as (h, l, k) with |ln x 2^-k - (h + l)| <= 2^-68, h = RN(h + l) and 1 <= |h| < 2, for a
// finite x > 0, or `None` for x = 1, where ln x = 0. e LN2H is exact, and |e LN2H| > 1/2 > |a_h|
// unless e = 0. `rocq/theories/FastLogLn.v` proves it, with 1/2 < |h| < 2, which the rounding
// tests take (`fast_ln_correct`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_ln<const FMA: bool>(x: f64) -> Option<(f64, f64, i64)> {
    let (e, a_h, a_l) = ln_core::<FMA>(x);
    let ef = e as f64;
    let (s, t) = fast_two_sum(ef * f64::from_bits(LN2H), a_h);
    let (h, l) = fast_two_sum(s, t + (a_l + ef * f64::from_bits(LN2L)));
    normalize(h, l)
}

// The same for e (dh + dl) + (a_h + a_l) (ch + cl), with c and d given as the bits [ch, cl] and
// [dh, dl]: log2 x for c = 1/ln 2 (`C2`) and d = 1 (`ONE`), and log10 x for c = 1/ln 10 (`C10`)
// and d = log10(2) (`LG2`). a_h ch is exact as ph + `two_prod_err`, e dh is exact, and
// |e dh| > |ph| unless e = 0, as |a_h| < 0.35. `rocq/theories/FastLogBy.v` proves it for log2
// and log10, with 1/2 < |h| < 2 as for ln (`fast_log2_correct`, `fast_log10_correct`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_log_by<const FMA: bool>(x: f64, c: [u64; 2], d: [u64; 2]) -> Option<(f64, f64, i64)> {
    let (e, a_h, a_l) = ln_core::<FMA>(x);
    let ef = e as f64;
    let (ch, cl) = (f64::from_bits(c[0]), f64::from_bits(c[1]));
    let (dh, dl) = (f64::from_bits(d[0]), f64::from_bits(d[1]));
    let ph = a_h * ch;
    let pl = two_prod_err::<FMA>(a_h, ch, ph) + (a_h * cl + a_l * ch);
    let (s, t) = fast_two_sum(ef * dh, ph);
    let (h, l) = fast_two_sum(s, t + (pl + ef * dl));
    normalize(h, l)
}

// ln(1 + z) for z = z1 + z2 with |z1| <= 2^-9 and |z2| <= 2^-53 |z1|, as bh + pl, more
// accurately than `log1p_poly`, for x^y: the Taylor polynomial of degree 9 at z1, with
// z1 - z1^2/2 + z1^3/3 in double-double, the terms of degree 4 to 9 by Horner's scheme in `f64`,
// added last, and z2 (1 - z1 + z1^2), the terms of ln(1 + z) of first order in z2. z1^2 is exact
// as sh + sl and z1 sh as ch plus its error (`two_prod_err`), so that z1^3 is ch + cl up to the
// roundings of z1 sl and of the sum in cl; ch Q3 is exact as dh plus its error, so that z1^3 / 3
// is dh + dl up to the roundings of cl Q3, ch Q3L and the two sums in dl, with Q3 + Q3L within
// 2^-109 of 1/3. The two Fast2Sums are exact, as |sh / 2| < |z1| and |dh| < |ah| [Dekker].
// `rocq/theories/FastPowPoly.v` proves the bound (`log1p_poly_acc_correct`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn log1p_poly_acc<const FMA: bool>(z1: f64, z2: f64) -> (f64, f64) {
    let sh = z1 * z1;
    let sl = two_prod_err::<FMA>(z1, z1, sh);
    let ch = z1 * sh;
    let cl = two_prod_err::<FMA>(z1, sh, ch) + z1 * sl;
    let (q3, q3l) = (f64::from_bits(Q3), f64::from_bits(Q3L));
    let dh = ch * q3;
    let dl = two_prod_err::<FMA>(ch, q3, dh) + (cl * q3 + ch * q3l);
    let (q5, q6, q7, q9) = (
        f64::from_bits(Q5),
        f64::from_bits(Q6),
        f64::from_bits(Q7),
        f64::from_bits(Q9),
    );
    let q = ch * z1 * (-0.25 + z1 * (q5 + z1 * (q6 + z1 * (q7 + z1 * (-0.125 + z1 * q9)))));
    let (ah, al) = fast_two_sum(z1, -0.5 * sh);
    let (bh, bl) = fast_two_sum(ah, dh);
    (
        bh,
        q + ((al + bl) + ((dl - 0.5 * sl) + z2 * ((1.0 - z1) + sh))),
    )
}

// ln x = e ln 2 + a_h + a_l up to 2^-79 |ln m|, for a finite x > 0, as (e, a_h, a_l), with
// m = x / 2^e and a_h = RN(a_h + a_l): `ln_core` with `log1p_poly_acc`.
// `rocq/theories/FastPowCore.v` proves the bound (`ln_core_acc_correct`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn ln_core_acc<const FMA: bool>(x: f64) -> (i64, f64, f64) {
    let (e, m, i) = ln_split(x);
    let [r, th, tl] = LOG_TABLE[i];
    let (r, th, tl) = (f64::from_bits(r), f64::from_bits(th), f64::from_bits(tl));
    // z = r m - 1 = z1 + z2 exactly, as in `ln_core`.
    let p = r * m;
    let pe = two_prod_err::<FMA>(r, m, p);
    let (z1, z2) = fast_two_sum(p - 1.0, pe);
    let (ah, pl) = log1p_poly_acc::<FMA>(z1, z2);
    let (u, v) = fast_two_sum(th, ah);
    let (a_h, a_l) = fast_two_sum(u, v + (tl + pl));
    (e, a_h, a_l)
}

// ln x as lh + ll, with lh = RN(lh + ll) and |ln x - (lh + ll)| <= 17/16 2^-79 |ln x|, for a
// finite x > 0, for x^y in `src/dyadic/pow.rs`: e ln 2 + a_h + a_l as in `fast_ln`, without its
// normalization. `rocq/theories/FastPowLn.v` proves it (`ln_acc_correct`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
pub(super) fn ln_acc<const FMA: bool>(x: f64) -> (f64, f64) {
    let (e, a_h, a_l) = ln_core_acc::<FMA>(x);
    let ef = e as f64;
    let (s, t) = fast_two_sum(ef * f64::from_bits(LN2H), a_h);
    fast_two_sum(s, t + (a_l + ef * f64::from_bits(LN2L)))
}

// ln x, log2 x and log10 x rounded toward +∞ if `up` and toward -∞ otherwise, and to nearest,
// by the fast path, or `None` where its rounding test fails or x = 1. Rounded down or up, they
// round with `round_dir_signed`, with no branch on the sign of h, which is negative for x < 1.
// In a crate that links `cr`, built for Haswell, they then take 3.28 to 6.55 fewer instructions
// and one conditional branch fewer per call than with the branch (`round_dir_signed_branch`),
// on sets of 4,096 random x: in [0.1, 10), in two sets of random exponents, and within 2^-8 of
// 1, and half a mispredicted branch fewer on the last three, where about half the x are below
// 1; on their hard cases, 4.21 to 5.25 fewer instructions (cachegrind, row 192). To nearest
// they keep the branch (`round_near_signed_branch`), as the form without it,
// `round_near_signed`, took 1.98 to 2.91 more instructions per call on those sets, and 1.73 to
// 2.02 more on the hard cases. Both went the same way in both copies of the build for x86-64.
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_ln_dir<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    let (h, l, k) = fast_ln::<FMA>(x)?;
    round_dir_signed(h, l, k, up)
}

// Always inlined, as is `fast_log10_dir`: LLVM did not inline them into `log2_dir` and
// `log10_dir` on its own, and the calls there, with `up` in a register, cost 10 to 13
// instructions per directed `log2` or `log10` on random arguments, in a crate that links
// `cr`, built for Haswell (cachegrind, row 121).
#[inline(always)]
fn fast_log2_dir<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    let (h, l, k) = fast_log_by::<FMA>(x, C2, ONE)?;
    round_dir_signed(h, l, k, up)
}

#[inline(always)]
fn fast_log10_dir<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    let (h, l, k) = fast_log_by::<FMA>(x, C10, LG2)?;
    round_dir_signed(h, l, k, up)
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_ln_near<const FMA: bool>(x: f64) -> Option<f64> {
    let (h, l, k) = fast_ln::<FMA>(x)?;
    round_near_signed_branch(h, l, k)
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_log2_near<const FMA: bool>(x: f64) -> Option<f64> {
    let (h, l, k) = fast_log_by::<FMA>(x, C2, ONE)?;
    round_near_signed_branch(h, l, k)
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_log10_near<const FMA: bool>(x: f64) -> Option<f64> {
    let (h, l, k) = fast_log_by::<FMA>(x, C10, LG2)?;
    round_near_signed_branch(h, l, k)
}

// log2 x = k at x = 2^k, from the bits b of a finite x > 0, and `None` at the other x: a normal
// x is 2^k where its fraction field f is 0, with k its biased exponent b >> 52 less 1023, and a
// subnormal x is f 2^-1074, with b = f, so it is 2^k where f is a power of 2, with k the
// trailing zeros of f less 1074. `rocq/theories/DyLog.v` proves that where it returns, it
// returns log2 x (`log2_pow2_spec`); that it returns k at every 2^k is tested
// (`log2_pow2_at_powers_of_2` in `src/dyadic/log/tests.rs`), not proved.
fn log2_pow2(x: f64) -> Option<f64> {
    let b = x.to_bits();
    let f = b & ((1 << 52) - 1);
    if f == 0 {
        Some(((b >> 52) as i64 - 1023) as f64)
    } else if b == f && f.is_power_of_two() {
        Some((i64::from(f.trailing_zeros()) - 1074) as f64)
    } else {
        None
    }
}

// The bounds of the fast paths of asinh, acosh and atanh: asinh t and atanh t below `AHYP_NEAR`
// = 2^-8 take an odd polynomial (`odd_series`), acosh x below `ACOSH_NEAR1` = 1 + 2^-8 a
// series in √((x - 1) / 2) (`fast_acosh_near1`), and asinh t and acosh x from `AHYP_LARGE` =
// 2^26 on take ln 2 + ln(t ± 1/(4t)) (`fast_ln_dd`).
const AHYP_NEAR: f64 = 1.0 / 256.0;
const ACOSH_NEAR1: f64 = 1.0 + 1.0 / 256.0;
const AHYP_LARGE: f64 = 67_108_864.0;

// The coefficients of the Taylor series of asinh s = s + A3 s^3 + A5 s^5 + ..., as the bits of
// `f64`s: `A<n>` is RN(a) for the coefficient a = (-1)^m C(2m, m) / (4^m n) of s^n, n = 2m + 1,
// that is 3/40, -5/112, 35/1152, -63/2816, 231/13312 and -143/10240 for n = 5 to 15; A3 =
// RN(-1/6) is `Q6`. `ASINH_ODD` and `ATANH_ODD` are the coefficients of s^3 to s^9 of asinh
// and atanh, [Q6, A5, A7, A9] and [Q3, Q5, Q7, Q9], for `odd_series`.
const A5: u64 = 0x3fb3333333333333;
const A7: u64 = 0xbfa6db6db6db6db7;
const A9: u64 = 0x3f9f1c71c71c71c7;
const A11: u64 = 0xbf96e8ba2e8ba2e9;
const A13: u64 = 0x3f91c4ec4ec4ec4f;
const A15: u64 = 0xbf8c99999999999a;
const ASINH_ODD: [u64; 4] = [Q6, A5, A7, A9];
const ATANH_ODD: [u64; 4] = [Q3, Q5, Q7, Q9];

// t + t^3 (c0 + c1 t^2 + c2 t^4 + c3 t^6) for the coefficients c = [c0, c1, c2, c3] as bits, as
// (h, l, k) as for `fast_ln`, for 2^-27 <= t < 2^-8: with u = RN(t^2), the correction
// RN(t u) p, where p is the polynomial at u by Horner's scheme in `f64`, is below t^3 / 2 <
// 2^-17 t, so that Fast2Sum is exact [Dekker], and its few roundings of 2^-53 stay relative to
// t^3. `rocq/theories/FastAhypOdd.v` proves it for asinh and atanh (`asinh_odd_correct`,
// `atanh_odd_correct`), within 2^-67 of the result scaled by 2^-k.
fn odd_series(t: f64, c: [u64; 4]) -> (f64, f64, i64) {
    let u = t * t;
    let p = f64::from_bits(c[0])
        + u * (f64::from_bits(c[1]) + u * (f64::from_bits(c[2]) + u * f64::from_bits(c[3])));
    let (h, l) = fast_two_sum(t, t * u * p);
    normalize_pos(h, l)
}

// acosh x as (h, l, k) as for `fast_ln`, for a finite x with 1 < x < 1 + 2^-8, or `None` for
// x <= 1: acosh(1 + d) = 2 asinh s for s = √u, u = d / 2, as cosh 2y = 1 + 2 sinh^2 y. d = x - 1
// is exact (Sterbenz) and so is u, and s = sh + sl by `dd_sqrt`. asinh s = s (1 + w) with w =
// -u/6 + u^2 (a5 + a7 u + ... + a15 u^5), for the exact coefficients a<n> of s^n above, up to
// u^8 / 80 < 2^-78 for u < 2^-9, and their roundings `A<n>` move w by less than 2^-74. -u/6 is
// -(mh + ml + u SH3[1]) in double-double, mh + ml = u SH3[0] exactly (`two_prod_err`), and
// the rest of w is wl in `f64`, so that wl - mh is w within 2^-71; s (1 + w) is
// sh - sh mh + (sl - sl mh + sh wl) up to sl wl, below 2^-74 sh, with sh mh = ph + pe exactly,
// and the factor 2 is k + 1. `rocq/theories/FastAhypNear1.v` proves it (`acosh_near1_correct`),
// within 2^-67 of the result scaled by 2^-k.
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_acosh_near1<const FMA: bool>(x: f64) -> Option<(f64, f64, i64)> {
    if x <= 1.0 {
        return None;
    }
    let u = 0.5 * (x - 1.0);
    let (sh, sl) = dd_sqrt::<FMA>(u, 0.0);
    let c3 = f64::from_bits(SH3[0]);
    let mh = u * c3;
    let ml = two_prod_err::<FMA>(u, c3, mh);
    let r = u
        * u
        * (f64::from_bits(A5)
            + u * (f64::from_bits(A7)
                + u * (f64::from_bits(A9)
                    + u * (f64::from_bits(A11)
                        + u * (f64::from_bits(A13) + u * f64::from_bits(A15))))));
    let wl = r - (ml + u * f64::from_bits(SH3[1]));
    let ph = sh * mh;
    let pe = two_prod_err::<FMA>(sh, mh, ph);
    let (a, b) = fast_two_sum(sh, -ph);
    let (h, l) = fast_two_sum(a, b + ((sl + sh * wl) - (pe + sl * mh)));
    let (h, l, k) = normalize_pos(h, l);
    Some((h, l, k + 1))
}

// e0 ln 2 + ln(xh + xl) as (h, l, k) as for `fast_ln`, for xh > 0, |xl| <= 2^-51 xh,
// 0 <= e0 <= 64 and xh 2^e0 <= 2^1025: ln(xh + xl) = ln xh + ln(1 + xl / xh), where ln(1 + d)
// is d within d^2 / (2 (1 - |d|)), below 2^-102 for |d| <= 2^-51, so that `ln_core` of xh
// serves unchanged and xl / xh joins the low sum. `rocq/theories/FastLogDd.v` proves it where
// the result is at least 2^-20 (`fast_ln_dd_correct`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_ln_dd<const FMA: bool>(xh: f64, xl: f64, e0: i64) -> Option<(f64, f64, i64)> {
    let (e, a_h, a_l) = ln_core::<FMA>(xh);
    let ef = (e + e0) as f64;
    let (s, t) = fast_two_sum(ef * f64::from_bits(LN2H), a_h);
    let (h, l) = fast_two_sum(s, t + (a_l + (ef * f64::from_bits(LN2L) + xl / xh)));
    normalize(h, l)
}

// asinh t as (h, l, k) as for `fast_ln`, for a finite t >= 2^-8: ln(t + c) with c = √(1 + t^2)
// by `dd_sqrt`, and as ln 2 + ln(t + 1/(4t)) from 2^26 on, where 2 (t + 1/(4t)) is t + c within
// 1/(8 t^3), 2^-108 of it. `rocq/theories/FastAhypAsinh.v` proves it (`fast_asinh_pos_correct`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_asinh_pos<const FMA: bool>(t: f64) -> Option<(f64, f64, i64)> {
    if t >= AHYP_LARGE {
        return fast_ln_dd::<FMA>(t, 0.25 / t, 1);
    }
    // 1 + t^2 = ah + al + pl exactly (`two_prod_err`, TwoSum [Knuth]), and al + pl rounds by at
    // most 2^-105 ah, as |al| and |pl| are at most half an ulp of ah.
    let ph = t * t;
    let pl = two_prod_err::<FMA>(t, t, ph);
    let (ah, al) = two_sum(1.0, ph);
    let (ch, cl) = dd_sqrt::<FMA>(ah, al + pl);
    let (xh, xl) = fast_two_sum(ch, t);
    fast_ln_dd::<FMA>(xh, xl + cl, 0)
}

// asinh x as (h, l, k) as for `fast_ln`, for a finite x with |x| >= 2^-8: asinh is odd.
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_asinh<const FMA: bool>(x: f64) -> Option<(f64, f64, i64)> {
    let (h, l, k) = fast_asinh_pos::<FMA>(x.abs())?;
    Some(if x < 0.0 { (-h, -l, k) } else { (h, l, k) })
}

// acosh x as (h, l, k) as for `fast_ln`, for a finite x >= 1 + 2^-8: ln(x + r) with
// r = √(x^2 - 1) by `dd_sqrt`, and as ln 2 + ln(x - 1/(4x)) from 2^26 on, where 2 (x - 1/(4x)) is
// x + r within 1/(4 x^3). `rocq/theories/FastAhypAcosh.v` proves it (`fast_acosh_correct`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_acosh<const FMA: bool>(x: f64) -> Option<(f64, f64, i64)> {
    if x >= AHYP_LARGE {
        return fast_ln_dd::<FMA>(x, -0.25 / x, 1);
    }
    // x^2 - 1 = ah + al exactly: x^2 = ph + pl (`two_prod_err`), ph - 1 is exact for
    // 1 < ph < 2^53, and |pl| <= ulp(ph) / 2 <= |ph - 1|, so Fast2Sum is exact [Dekker].
    let ph = x * x;
    let pl = two_prod_err::<FMA>(x, x, ph);
    let (ah, al) = fast_two_sum(ph - 1.0, pl);
    let (rh, rl) = dd_sqrt::<FMA>(ah, al);
    let (xh, xl) = fast_two_sum(x, rh);
    fast_ln_dd::<FMA>(xh, xl + rl, 0)
}

// atanh t as (h, l, k) as for `fast_ln`, for a finite t with 2^-8 <= t < 1, from
// 2 atanh t = ln((1 + t) / (1 - t)) as (h, l, k + 1): as -j ln 2 + ln q for the quotient
// q = (1 + t) / ((1 - t) 2^-j) by `dd_div`, where `normalize` scales 1 - t into [1, 2) by 2^-j.
// `rocq/theories/FastAhypAtanh.v` proves it (`fast_atanh_pos_correct`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_atanh_pos<const FMA: bool>(t: f64) -> Option<(f64, f64, i64)> {
    // 1 - t and 1 + t are exact as double-doubles (Fast2Sum [Dekker]).
    let (dh, dl) = fast_two_sum(1.0, -t);
    let (nh, nl) = fast_two_sum(1.0, t);
    let (dh, dl, j) = normalize_pos(dh, dl);
    let (qh, ql) = dd_div::<FMA>(nh, nl, dh, dl);
    let (h, l, k) = fast_ln_dd::<FMA>(qh, ql, -j)?;
    Some((h, l, k - 1))
}

// atanh x as (h, l, k) as for `fast_ln`, for a finite x with 2^-8 <= |x| < 1: atanh is odd.
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_atanh<const FMA: bool>(x: f64) -> Option<(f64, f64, i64)> {
    let (h, l, k) = fast_atanh_pos::<FMA>(x.abs())?;
    Some(if x < 0.0 { (-h, -l, k) } else { (h, l, k) })
}

// asinh x, acosh x and atanh x rounded toward +∞ if `up` and toward -∞ otherwise, and to
// nearest, by the fast path, or `None` where its rounding test fails or acosh x = 0. Near 0
// (asinh and atanh) and near 1 (acosh), the series round with the bound `ERR67` and
// `round_dir_err`/`round_near_err`; asinh and atanh are odd, so for x < 0, f(x) rounded up is
// -f(-x) rounded down, and the direction and the sign of the result come from the sign bit of
// x with no jump on it (`xor_sign`), which differs from x < 0 only at x = -0 and at a NaN with
// its sign bit set, which the rules for a tiny |x| and for NaN take first. Elsewhere the
// results are within 2^-68 and round with
// `round_dir_signed_branch`/`round_near_signed_branch`, except atanh to nearest, with
// `round_near_signed`, and acosh rounded down or up, whose h is positive, with `round_dir`.
// In a crate that links `cr`, built for Haswell, `xor_sign` near 0 saves asinh and atanh
// rounded down or up 1.51 instructions, one conditional branch and half a mispredicted one per
// call, and to nearest 1.00 instruction, on 4,096 random x of random sign with |x| < 2^-8, and
// with 2^-9 <= |x| < 2^-8 (cachegrind, row 192). Elsewhere each takes, of the form with the
// branch on the sign of h and one without it, a form that lost on none of the sets of 4,096
// random x and the hard cases counted in such crates, built for Haswell and for x86-64, in its
// copies with FMA and without (row 192). asinh rounded down or up keeps the branch: without
// it, it saved up to 1.62 instructions and up to one branch per call at Haswell, but its hard
// cases took 0.47 to 0.92 more mispredicted branches per call there, beyond the spread of the
// layouts at every pairing, in code the change did not touch, where those of the old code moved
// by up to 3.11 in a build that changed only other functions; that is for a timing row to judge.
// asinh to nearest keeps it, as `round_near_signed`, for up to one branch fewer, took 1.74 to
// 3.51 more instructions per call for x86-64 (1.23 to 3.48 without FMA). atanh rounded down or up
// keeps it, as without it the copies for x86-64 saved and restored a callee-saved register
// (`push rbx`) also on the paths that return before the far arm: 2 more instructions per call
// (4.5 to 5.0 without FMA) on the sets whose calls mostly take those paths. atanh to nearest
// takes `round_near_signed`: one branch and half a mispredicted one fewer per call at Haswell,
// at equal instructions, and 13.5 fewer instructions for x86-64 (9.5 without FMA), where LLVM
// inlines it into atanh and called the form with the branch out of line, on random x of random
// sign, nearly all with 2^-8 <= |x| < 1. acosh rounded down or up takes `round_dir`: 4.00 fewer
// instructions and one branch fewer per call at Haswell on random x, nearly all above 1 + 2^-8,
// and 3.62 fewer on its hard cases. acosh to nearest keeps the branch, which its h > 0 never
// takes, as `round_near` took 1.00 more instruction per call in the FMA copy for x86-64 on x in
// [1, 1 + 2^-8), which the series take, though 3.00 fewer and one branch fewer above that.
// `rocq/theories/FastAhyp.v` proves them.
// Always inlined, as are the drivers `asinh` to `atanh_near` below: with the near branches
// inside, LLVM no longer inlined the drivers into `cr::asinh_rd` and the others, where `up` is
// a constant, which cost up to about 8 instructions per call also on the arguments outside the
// near ranges (cachegrind, in the tests of the crate, built for Haswell, row 99).
#[inline(always)]
fn fast_asinh_dir<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    let t = x.abs();
    if t < AHYP_NEAR {
        let (h, l, k) = odd_series(t, ASINH_ODD);
        let r = round_dir_err(h, l, k, ERR67, up != x.is_sign_negative())?;
        return Some(xor_sign(r, x));
    }
    let (h, l, k) = fast_asinh::<FMA>(x)?;
    round_dir_signed_branch(h, l, k, up)
}

#[inline(always)]
fn fast_acosh_dir<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    if x < ACOSH_NEAR1 {
        let (h, l, k) = fast_acosh_near1::<FMA>(x)?;
        return round_dir_err(h, l, k, ERR67, up);
    }
    let (h, l, k) = fast_acosh::<FMA>(x)?;
    round_dir(h, l, k, up)
}

#[inline(always)]
fn fast_atanh_dir<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    let t = x.abs();
    if t < AHYP_NEAR {
        let (h, l, k) = odd_series(t, ATANH_ODD);
        let r = round_dir_err(h, l, k, ERR67, up != x.is_sign_negative())?;
        return Some(xor_sign(r, x));
    }
    let (h, l, k) = fast_atanh::<FMA>(x)?;
    round_dir_signed_branch(h, l, k, up)
}

#[inline(always)]
fn fast_asinh_near<const FMA: bool>(x: f64) -> Option<f64> {
    let t = x.abs();
    if t < AHYP_NEAR {
        let (h, l, k) = odd_series(t, ASINH_ODD);
        let r = round_near_err(h, l, k, ERR67)?;
        return Some(xor_sign(r, x));
    }
    let (h, l, k) = fast_asinh::<FMA>(x)?;
    round_near_signed_branch(h, l, k)
}

#[inline(always)]
fn fast_acosh_near<const FMA: bool>(x: f64) -> Option<f64> {
    if x < ACOSH_NEAR1 {
        let (h, l, k) = fast_acosh_near1::<FMA>(x)?;
        return round_near_err(h, l, k, ERR67);
    }
    let (h, l, k) = fast_acosh::<FMA>(x)?;
    round_near_signed_branch(h, l, k)
}

#[inline(always)]
fn fast_atanh_near<const FMA: bool>(x: f64) -> Option<f64> {
    let t = x.abs();
    if t < AHYP_NEAR {
        let (h, l, k) = odd_series(t, ATANH_ODD);
        let r = round_near_err(h, l, k, ERR67)?;
        return Some(xor_sign(r, x));
    }
    let (h, l, k) = fast_atanh::<FMA>(x)?;
    round_near_signed(h, l, k)
}

/// ln x rounded toward +∞ if `up` and toward -∞ otherwise.
#[inline(always)]
pub(crate) fn ln(x: f64, up: bool) -> f64 {
    // A copy per direction, where `up` is a constant.
    if up {
        ln_dir::<true>(x)
    } else {
        ln_dir::<false>(x)
    }
}

level_entry! {
    // `ln` toward +∞ if `UP` and toward -∞ otherwise.
    fn ln_dir<const UP: bool>(x: f64) -> f64 = ln_dir_with;
}

// The body of `ln_dir`, with `FMA` for the products (`level_entry!`).
#[inline(always)]
fn ln_dir_with<const FMA: bool, const UP: bool>(x: f64) -> f64 {
    match log_rules(x) {
        Some(r) => r,
        None => match fast_ln_dir::<FMA>(x, UP) {
            Some(r) => r,
            None => ln_dir_slow::<UP>(&Ln(x)),
        },
    }
}

// What `ln_dir_with` does where the fast path returns `None`, out of line, at the x of
// `f = &Ln(x)`, as are the others of the file that test an exact point before `ziv` or
// `ziv_near`. With the test inline, LLVM merged the return of its constant with the constant
// returns of `log_rules`, and every return of the function then copied the result from another
// register (objdump, in builds for x86-64, with and without `fushimi_force_no_fma`). Out of line
// and of x, the call was a tail call, and in builds for Haswell the frame of `ln_dir_with` was
// then set up before `log_rules`, two more instructions on each return of `log_rules`
// (objdump). Of the `&Ln(x)` that `ziv` takes, which points into the frame of `ln_dir_with`,
// the call is not a tail call, as in `exp2_dir_slow`.
#[inline(never)]
fn ln_dir_slow<const UP: bool>(f: &Ln) -> f64 {
    let x = f.0;
    if x == 1.0 {
        // ln 1 = 0, where the fast path returns `None`.
        0.0
    } else {
        // `ziv` starts at 2 limbs, as in `log10_dir_with`. When it started at 1 limb here,
        // level 1 also decided some hard cases next to 1 at the arguments of `hard_cases`,
        // `random_levels` and `full_hard_cases` in `src/cr/tests/mpfr/hard_cases.rs`, in
        // builds for Haswell and without an FMA, which now take a 2-limb evaluation
        // (measured, not proved).
        ziv(f, UP, 2)
    }
}

level_entry! {
    /// ln x rounded to nearest, ties to even.
    pub(crate) fn ln_near(x: f64) -> f64 = ln_near_with;
}

// The body of `ln_near` (`level_entry!`).
#[inline(always)]
fn ln_near_with<const FMA: bool>(x: f64) -> f64 {
    match log_rules(x) {
        Some(r) => r,
        None => match fast_ln_near::<FMA>(x) {
            Some(r) => r,
            None => ln_near_slow(&Ln(x)),
        },
    }
}

// What `ln_near_with` does where the fast path returns `None`, out of line as `ln_dir_slow`.
#[inline(never)]
fn ln_near_slow(f: &Ln) -> f64 {
    let x = f.0;
    if x == 1.0 {
        // ln 1 = 0, as in `ln_dir_slow`.
        0.0
    } else {
        // `ziv_near` starts at 2 limbs, as `ziv` in `ln_dir_slow`: here too level 1 also
        // decided some of those hard cases, which now take a 2-limb evaluation (measured, not
        // proved).
        ziv_near(f, 2)
    }
}

/// log2 x rounded toward +∞ if `up` and toward -∞ otherwise.
#[inline(always)]
pub(crate) fn log2(x: f64, up: bool) -> f64 {
    // A copy per direction, where `up` is a constant.
    if up {
        log2_dir::<true>(x)
    } else {
        log2_dir::<false>(x)
    }
}

level_entry! {
    // `log2` toward +∞ if `UP` and toward -∞ otherwise.
    fn log2_dir<const UP: bool>(x: f64) -> f64 = log2_dir_with;
}

// The body of `log2_dir` (`level_entry!`).
#[inline(always)]
fn log2_dir_with<const FMA: bool, const UP: bool>(x: f64) -> f64 {
    match log_rules(x) {
        Some(r) => r,
        None => match fast_log2_dir::<FMA>(x, UP) {
            Some(r) => r,
            None => log2_dir_slow::<UP>(&Log2(x)),
        },
    }
}

// What `log2_dir_with` does where the fast path returns `None`, out of line as `ln_dir_slow`.
#[inline(never)]
fn log2_dir_slow<const UP: bool>(f: &Log2) -> f64 {
    match log2_pow2(f.0) {
        // log2(2^k) = k, where the directed test fails.
        Some(k) => k,
        // `ziv` starts at 2 limbs, as in `log10_dir_with`. When it started at 1 limb here,
        // level 1 also decided a few hard cases at the arguments of `random_levels` in
        // `src/cr/tests/mpfr/hard_cases.rs`, in builds for Haswell and without an FMA, which
        // now take a 2-limb evaluation (measured, not proved).
        None => ziv(f, UP, 2),
    }
}

level_entry! {
    /// log2 x rounded to nearest, ties to even.
    pub(crate) fn log2_near(x: f64) -> f64 = log2_near_with;
}

// The body of `log2_near` (`level_entry!`).
#[inline(always)]
fn log2_near_with<const FMA: bool>(x: f64) -> f64 {
    match log_rules(x) {
        Some(r) => r,
        None => match fast_log2_near::<FMA>(x) {
            Some(r) => r,
            None => log2_near_slow(&Log2(x)),
        },
    }
}

// What `log2_near_with` does where the fast path returns `None`, out of line as `ln_dir_slow`.
#[inline(never)]
fn log2_near_slow(f: &Log2) -> f64 {
    let x = f.0;
    if x == 1.0 {
        // log2 1 = 0, where the fast path returns `None`; it returns n at the other 2^n.
        0.0
    } else {
        // `ziv_near` starts at 2 limbs, as `ziv` in `log2_dir_slow`: here too level 1 also
        // decided a few of those hard cases, which now take a 2-limb evaluation (measured, not
        // proved).
        ziv_near(f, 2)
    }
}

/// log10 x rounded toward +∞ if `up` and toward -∞ otherwise.
#[inline(always)]
pub(crate) fn log10(x: f64, up: bool) -> f64 {
    // A copy per direction, where `up` is a constant.
    if up {
        log10_dir::<true>(x)
    } else {
        log10_dir::<false>(x)
    }
}

level_entry! {
    // `log10` toward +∞ if `UP` and toward -∞ otherwise.
    fn log10_dir<const UP: bool>(x: f64) -> f64 = log10_dir_with;
}

// The body of `log10_dir` (`level_entry!`).
#[inline(always)]
fn log10_dir_with<const FMA: bool, const UP: bool>(x: f64) -> f64 {
    match log_rules(x) {
        Some(r) => r,
        None => match fast_log10_dir::<FMA>(x, UP) {
            Some(r) => r,
            None => match POW10.iter().position(|&p| p == x) {
                // log10(10^k) = k.
                Some(k) => k as f64,
                // `ziv` starts at 2 limbs: where the fast test fails, log10 x is within about
                // 2^-67 |log10 x| of an `f64`, and when `ziv` started at 1 limb here, no call
                // returned at 1 limb at the arguments of `hard_cases`, `random_levels` and
                // `full_hard_cases` in `src/cr/tests/mpfr/hard_cases.rs` (the last with a clone
                // of CORE-MATH of 2026-11-01), in builds for Haswell and without an FMA. That
                // is measured, not proved.
                None => ziv(&Log10(x), UP, 2),
            },
        },
    }
}

level_entry! {
    /// log10 x rounded to nearest, ties to even.
    pub(crate) fn log10_near(x: f64) -> f64 = log10_near_with;
}

// The body of `log10_near` (`level_entry!`).
#[inline(always)]
fn log10_near_with<const FMA: bool>(x: f64) -> f64 {
    match log_rules(x) {
        Some(r) => r,
        None => match fast_log10_near::<FMA>(x) {
            Some(r) => r,
            None => match POW10.iter().position(|&p| p == x) {
                // log10(10^k) = k.
                Some(k) => k as f64,
                // `ziv_near` starts at 2 limbs, as `ziv` in `log10_dir_with`: here log10 x is
                // within about 2^-67 |log10 x| of a midpoint between two `f64`s, and no call
                // returned at 1 limb at the arguments of the same tests (measured, not proved).
                None => ziv_near(&Log10(x), 2),
            },
        },
    }
}

level_entry! {
    /// asinh x rounded toward +∞ if `up` and toward -∞ otherwise.
    // Always inlined, as are the five drivers below (see `fast_asinh_dir`).
    #[inline(always)]
    pub(crate) fn asinh(x: f64, up: bool) -> f64 = asinh_with;
}

// The body of `asinh` (`level_entry!`).
#[inline(always)]
fn asinh_with<const FMA: bool>(x: f64, up: bool) -> f64 {
    if x.is_nan() || x.is_infinite() {
        x
    } else if x.abs() < TINY_HYP {
        // x - x^3 / 6 <= asinh x <= x for x in [0, 1], and asinh is odd.
        toward_zero(x, up)
    } else {
        match fast_asinh_dir::<FMA>(x, up) {
            Some(r) => r,
            // `ziv` starts at 2 limbs, as in `log10_dir_with`: where the fast test fails,
            // asinh x is within about 2^-66 |asinh x| of an `f64` (2^-67 from |x| = 2^-8 on),
            // and no call returned at 1 limb at the arguments of the same tests (measured, not
            // proved).
            None => ziv(&Asinh(x), up, 2),
        }
    }
}

level_entry! {
    /// asinh x rounded to nearest, ties to even.
    #[inline(always)]
    pub(crate) fn asinh_near(x: f64) -> f64 = asinh_near_with;
}

// The body of `asinh_near` (`level_entry!`).
#[inline(always)]
fn asinh_near_with<const FMA: bool>(x: f64) -> f64 {
    if x.is_nan() || x.is_infinite() {
        x
    } else if x.abs() < TINY_NEAR {
        // x - x^3 / 6 <= asinh x <= x for x in [0, 1], and asinh is odd.
        x
    } else {
        match fast_asinh_near::<FMA>(x) {
            Some(r) => r,
            // `ziv_near` starts at 2 limbs, as `ziv` in `log10_dir_with`: where the fast test
            // fails, asinh x is within about 2^-66 |asinh x| of a midpoint between two `f64`s
            // (2^-67 from |x| = 2^-8 on), and no call returned at 1 limb at the arguments of
            // the same tests (measured, not proved).
            None => ziv_near(&Asinh(x), 2),
        }
    }
}

level_entry! {
    /// acosh x rounded toward +∞ if `up` and toward -∞ otherwise.
    #[inline(always)]
    pub(crate) fn acosh(x: f64, up: bool) -> f64 = acosh_with;
}

// The body of `acosh` (`level_entry!`).
#[inline(always)]
fn acosh_with<const FMA: bool>(x: f64, up: bool) -> f64 {
    if x.is_nan() || x == f64::INFINITY {
        x
    } else if x < 1.0 {
        f64::NAN
    } else {
        match fast_acosh_dir::<FMA>(x, up) {
            Some(r) => r,
            None => acosh_slow(&Acosh(x), up),
        }
    }
}

// What `acosh_with` does where the fast path returns `None`, out of line as `ln_dir_slow`.
#[inline(never)]
fn acosh_slow(f: &Acosh, up: bool) -> f64 {
    let x = f.0;
    if x == 1.0 {
        // acosh 1 = 0, where the fast path returns `None`.
        0.0
    } else {
        // `ziv` starts at 2 limbs, as in `log10_dir_with`: when it started at 1 limb here,
        // level 1 decided no call at the arguments of `hard_cases`, `random_levels` and
        // `full_hard_cases` in `src/cr/tests/mpfr/hard_cases.rs` other than those at 1, which
        // the test above now settles, in builds for Haswell and without an FMA (measured, not
        // proved).
        ziv(f, up, 2)
    }
}

level_entry! {
    /// acosh x rounded to nearest, ties to even.
    #[inline(always)]
    pub(crate) fn acosh_near(x: f64) -> f64 = acosh_near_with;
}

// The body of `acosh_near` (`level_entry!`).
#[inline(always)]
fn acosh_near_with<const FMA: bool>(x: f64) -> f64 {
    if x.is_nan() || x == f64::INFINITY {
        x
    } else if x < 1.0 {
        f64::NAN
    } else {
        match fast_acosh_near::<FMA>(x) {
            Some(r) => r,
            None => acosh_near_slow(&Acosh(x)),
        }
    }
}

// What `acosh_near_with` does where the fast path returns `None`, out of line as `ln_dir_slow`.
#[inline(never)]
fn acosh_near_slow(f: &Acosh) -> f64 {
    let x = f.0;
    if x == 1.0 {
        // acosh 1 = 0, as in `acosh_slow`.
        0.0
    } else {
        // `ziv_near` starts at 2 limbs, as `ziv` in `acosh_slow`: here too level 1 decided no
        // call of those other than at 1 (measured, not proved).
        ziv_near(f, 2)
    }
}

level_entry! {
    /// atanh x rounded toward +∞ if `up` and toward -∞ otherwise.
    #[inline(always)]
    pub(crate) fn atanh(x: f64, up: bool) -> f64 = atanh_with;
}

// The body of `atanh` (`level_entry!`).
#[inline(always)]
fn atanh_with<const FMA: bool>(x: f64, up: bool) -> f64 {
    let t = x.abs();
    if x.is_nan() {
        x
    } else if t > 1.0 {
        f64::NAN
    } else if t == 1.0 {
        // atanh(±1) = ±∞ in both directions, as MPFR gives it.
        if x > 0.0 {
            f64::INFINITY
        } else {
            f64::NEG_INFINITY
        }
    } else if t < TINY_HYP {
        // x <= atanh x <= x + x^3 / (3 (1 - x^2)) for x in [0, 1), and atanh is odd.
        away(x, up)
    } else {
        match fast_atanh_dir::<FMA>(x, up) {
            Some(r) => r,
            // `ziv` starts at 2 limbs, as in `log10_dir_with`. When it started at 1 limb here,
            // level 1 also decided a hard case near 1e-8 at the arguments of `full_hard_cases`
            // in `src/cr/tests/mpfr/hard_cases.rs`, in builds for Haswell and without an FMA,
            // which now takes a 2-limb evaluation (measured, not proved).
            None => ziv(&Atanh(x), up, 2),
        }
    }
}

level_entry! {
    /// atanh x rounded to nearest, ties to even.
    #[inline(always)]
    pub(crate) fn atanh_near(x: f64) -> f64 = atanh_near_with;
}

// The body of `atanh_near` (`level_entry!`).
#[inline(always)]
fn atanh_near_with<const FMA: bool>(x: f64) -> f64 {
    let t = x.abs();
    if x.is_nan() {
        x
    } else if t > 1.0 {
        f64::NAN
    } else if t == 1.0 {
        if x > 0.0 {
            f64::INFINITY
        } else {
            f64::NEG_INFINITY
        }
    } else if t < TINY_NEAR {
        // x <= atanh x <= x + x^3 / (3 (1 - x^2)) for x in [0, 1), and atanh is odd.
        x
    } else {
        match fast_atanh_near::<FMA>(x) {
            Some(r) => r,
            // `ziv_near` starts at 2 limbs, as `ziv` in `atanh_with`: here too level 1 also
            // decided some hard cases near 1e-8, which now take a 2-limb evaluation (measured,
            // not proved).
            None => ziv_near(&Atanh(x), 2),
        }
    }
}
