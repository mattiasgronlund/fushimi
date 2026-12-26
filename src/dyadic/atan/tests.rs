// Tests of the inverse trigonometric functions of the dyadic kernel. Every generator runs on
// every platform through `check` and `check2`, which check that the two directions give the
// same `f64` or two adjacent ones, or NaN for both, and that the rounding to nearest gives one
// of them, or NaN if they are. On 64-bit Linux and macOS, where the tests have MPFR, they also
// compare the two directions and the rounding to nearest with the functions of
// `src/mpfr_calls/mpfr.rs` that compute the same function with MPFR, which they have to agree
// with bit for bit.

use super::*;
use crate::dyadic::{
    fast::{fast_counts, reset_fast_counts, set_fast_path},
    tests::Rng,
};
use crate::next_float::{next_down, next_up};
use crate::simd::HAS_FMA;
use std::f64::consts::{FRAC_1_SQRT_2, FRAC_PI_2, PI, SQRT_2};

type Directed = fn(f64, bool) -> f64;

const ATAN: usize = 0;
const ASIN: usize = 1;
const ACOS: usize = 2;

const FUNCTIONS: [(&str, Directed); 3] = [("atan", atan), ("asin", asin), ("acos", acos)];

type Near = fn(f64) -> f64;

// The functions of `FUNCTIONS` rounded to nearest, in the same order.
const NEAR: [Near; 3] = [atan_near, asin_near, acos_near];

// The signs of (y, x) in the four quadrants.
const QUADRANTS: [(f64, f64); 4] = [(1.0, 1.0), (1.0, -1.0), (-1.0, 1.0), (-1.0, -1.0)];

// 2^n, for n in [-1074, 1023].
fn pow2(n: i32) -> f64 {
    if n < -1022 {
        f64::from_bits(1 << (n + 1074))
    } else {
        f64::from_bits(u64::try_from(n + 1023).unwrap() << 52)
    }
}

// An integer uniform in [lo, hi].
fn uniform(rng: &mut Rng, lo: i32, hi: i32) -> i32 {
    lo + rng.below(u64::try_from(hi - lo + 1).unwrap()) as i32
}

// m 2^e for a random m in [1, 2) and an e uniform in [lo, hi], for lo and hi in
// [-1074, 1023], rounded to a subnormal below e = -1022.
fn log_uniform(rng: &mut Rng, lo: i32, hi: i32) -> f64 {
    let e = uniform(rng, lo, hi);
    let m = 1.0 + rng.below(1 << 52) as f64 / (1u64 << 52) as f64;
    m * pow2(e)
}

// 1 or -1, at random.
fn random_sign(rng: &mut Rng) -> f64 {
    if rng.below(2) == 0 {
        -1.0
    } else {
        1.0
    }
}

// `lo` and `hi`, the two directions of `name` at `args`, are equal or adjacent, or NaN both.
fn check_pair(name: &str, args: &str, lo: f64, hi: f64) {
    if lo.is_nan() || hi.is_nan() {
        assert!(
            lo.is_nan() && hi.is_nan(),
            "{}({}): {:e} {:e}",
            name,
            args,
            lo,
            hi
        );
    } else {
        assert!(
            lo.to_bits() == hi.to_bits() || next_up(lo).to_bits() == hi.to_bits(),
            "{}({}): {:e} and {:e} are neither equal nor adjacent",
            name,
            args,
            lo,
            hi
        );
    }
}

// `near`, the rounding to nearest of `name` at `args`, is one of `lo` and `hi`, its two
// directions, or NaN if they are. This holds for zeros too: a number of magnitude at most
// 2^-1075 rounds to nearest to the zero of its sign, which the direction toward 0 also gives.
fn check_near(name: &str, args: &str, lo: f64, hi: f64, near: f64) {
    let ok = if lo.is_nan() {
        near.is_nan()
    } else {
        near.to_bits() == lo.to_bits() || near.to_bits() == hi.to_bits()
    };
    assert!(
        ok,
        "{}({}): {:e} to nearest, outside ({:e}, {:e})",
        name, args, near, lo, hi
    );
}

// Checks the function `i` at `x` in both directions and to nearest, as the header says.
fn check(i: usize, x: f64) {
    let (name, f) = FUNCTIONS[i];
    let (lo, hi) = (f(x, false), f(x, true));
    let near = NEAR[i](x);
    let args = format!("{:e}", x);
    check_pair(name, &args, lo, hi);
    check_near(name, &args, lo, hi, near);
    #[cfg(all(
        target_pointer_width = "64",
        any(target_os = "linux", target_os = "macos")
    ))]
    {
        mpfr::check(i, x, lo, hi);
        mpfr::check_near(i, x, near);
    }
}

// Checks atan2 at (y, x) in both directions and to nearest, as the header says.
fn check2(y: f64, x: f64) {
    let (lo, hi) = (atan2(y, x, false), atan2(y, x, true));
    let near = atan2_near(y, x);
    let args = format!("{:e}, {:e}", y, x);
    check_pair("atan2", &args, lo, hi);
    check_near("atan2", &args, lo, hi, near);
    #[cfg(all(
        target_pointer_width = "64",
        any(target_os = "linux", target_os = "macos")
    ))]
    {
        mpfr::check2(y, x, lo, hi);
        mpfr::check2_near(y, x, near);
    }
}

// `x` and the `k` `f64`s on each side of it, for an `x` that has `k` finite `f64`s on each
// side of it.
fn around(x: f64, k: usize) -> Vec<f64> {
    let (mut a, mut b) = (x, x);
    let mut v = vec![x];
    for _ in 0..k {
        a = next_down(a);
        b = next_up(b);
        v.push(a);
        v.push(b);
    }
    v
}

// Arguments on which mismatches were found, as `(function, arguments)`, each with what it
// broke and where it was found. The arguments of atan2 are `"y, x"`.
fn regressions() -> Vec<(&'static str, &'static str)> {
    vec![]
}

#[test]
fn regressions_hold() {
    for (name, args) in regressions() {
        if name == "atan2" {
            let (y, x) = args.split_once(", ").unwrap();
            check2(y.parse().unwrap(), x.parse().unwrap());
        } else {
            let i = FUNCTIONS.iter().position(|(n, _)| *n == name).unwrap();
            check(i, args.parse().unwrap());
        }
    }
}

// Special values, both signs of each: the zeros, the infinities and NaN, at which the rules give
// results, and finite values from the least to the greatest, among them 1, where the domains of
// asin and acos end.
const SPECIAL: [f64; 9] = [
    0.0,
    // 2^-1074, the least `f64` above 0.
    f64::from_bits(1),
    f64::MIN_POSITIVE,
    0.5,
    1.0,
    2.0,
    f64::MAX,
    f64::INFINITY,
    f64::NAN,
];

#[test]
fn special_and_exact() {
    for i in 0..FUNCTIONS.len() {
        for x in SPECIAL {
            check(i, x);
            check(i, -x);
        }
    }
    for y in SPECIAL {
        for x in SPECIAL {
            for (sy, sx) in QUADRANTS {
                check2(sy * y, sx * x);
            }
        }
    }
    for up in [false, true] {
        // atan and asin keep the sign of a zero, and acos(1) is +0.
        for x in [0.0, -0.0] {
            assert_eq!(atan(x, up).to_bits(), x.to_bits());
            assert_eq!(asin(x, up).to_bits(), x.to_bits());
        }
        assert_eq!(acos(1.0, up).to_bits(), 0);
        // atan2 at the zeros and infinities where `mpfr_atan2` gives y, or 0 with the sign of y.
        for y in [0.0, -0.0] {
            for x in [0.0, 1.0, f64::INFINITY] {
                assert_eq!(atan2(y, x, up).to_bits(), y.to_bits());
            }
        }
        for y in [1.0, -1.0, f64::MAX, -f64::MAX] {
            assert_eq!(
                atan2(y, f64::INFINITY, up).to_bits(),
                0.0_f64.copysign(y).to_bits()
            );
        }
    }
    // atan2 at the zeros and infinities where `mpfr_atan2` gives c π, for c = 1/4, 1/2, 3/4 or 1
    // with the sign of y: c π in both directions and to nearest, as `ziv` and `ziv_near` give it
    // from `PiMul(c)`, and not as `pi_times` and `pi_times_near` give it, as atan2 calls them
    // there.
    let at_pi_times = |y: f64, x: f64, c: f64| {
        for up in [false, true] {
            assert_eq!(
                atan2(y, x, up).to_bits(),
                ziv(&PiMul(c), up, 1).to_bits(),
                "atan2({:e}, {:e}) toward {}",
                y,
                x,
                if up { "+∞" } else { "-∞" }
            );
        }
        assert_eq!(
            atan2_near(y, x).to_bits(),
            ziv_near(&PiMul(c), 1).to_bits(),
            "atan2({:e}, {:e}) to nearest",
            y,
            x
        );
    };
    for s in [1.0, -1.0] {
        // y = ±0, the sign of s.
        let y = 0.0 * s;
        for x in [-0.0, -1.0, f64::NEG_INFINITY] {
            at_pi_times(y, x, s);
        }
        for y in [s, s * f64::MAX] {
            at_pi_times(y, f64::NEG_INFINITY, s);
            for x in [0.0, -0.0] {
                at_pi_times(y, x, 0.5 * s);
            }
        }
        let y = s * f64::INFINITY;
        at_pi_times(y, f64::INFINITY, 0.25 * s);
        at_pi_times(y, f64::NEG_INFINITY, 0.75 * s);
        for x in [0.0, -0.0, 1.0, -1.0, f64::MAX, -f64::MAX] {
            at_pi_times(y, x, 0.5 * s);
        }
    }
    // To nearest: atan and asin keep the sign of a zero, atan(±2^54) and asin(1) are the `f64`
    // nearest ±π/2, acos(1) is +0 and acos(-1) the `f64` nearest π.
    for x in [0.0, -0.0] {
        assert_eq!(atan_near(x).to_bits(), x.to_bits());
        assert_eq!(asin_near(x).to_bits(), x.to_bits());
    }
    assert_eq!(atan_near(HUGE_ATAN), FRAC_PI_2);
    assert_eq!(atan_near(-HUGE_ATAN), -FRAC_PI_2);
    assert_eq!(asin_near(1.0), FRAC_PI_2);
    assert_eq!(acos_near(1.0).to_bits(), 0);
    assert_eq!(acos_near(-1.0), PI);
}

// The exact enclosure of acos 1, which no rule settles: `Acos` gives the point 0 there, whose
// `f64` is +0 (`ev_acos_one`).
#[test]
fn exact_enclosure() {
    crate::dyadic::tests::check_exact(&Acos(1.0), 0.0, "acos(1)");
}

// `pi_times` and `pi_times_near` take c π from the bits of `pi_bounds` at |c| = 1/4, 1/2, 3/4
// and 1, and from `ziv` and `ziv_near` at any other c. At both signs of those c, and of a few
// that `pi_bounds` does not take, they give the bits that `ziv` and `ziv_near` give from
// `PiMul(c)`, in both directions and to nearest. So do atan at `HUGE_ATAN`, the `f64` after
// it, `f64::MAX` and +∞, where the rule of atan calls them with c = 1/2, and at their
// negatives, with c = -1/2.
#[test]
fn pi_times_constants() {
    let ks = [
        (0.25, true),
        (0.5, true),
        (0.75, true),
        (1.0, true),
        (0.125, false),
        (1.5, false),
        (3.0, false),
    ];
    for (k, constant) in ks {
        assert_eq!(pi_bounds(k).is_some(), constant, "pi_bounds({})", k);
        for s in [1.0, -1.0] {
            let c = s * k;
            for up in [false, true] {
                assert_eq!(
                    pi_times(c, up).to_bits(),
                    ziv(&PiMul(c), up, 1).to_bits(),
                    "pi_times({}, {})",
                    c,
                    up
                );
            }
            assert_eq!(
                pi_times_near(c).to_bits(),
                ziv_near(&PiMul(c), 1).to_bits(),
                "pi_times_near({})",
                c
            );
        }
    }
    for x in [HUGE_ATAN, next_up(HUGE_ATAN), f64::MAX, f64::INFINITY] {
        for x in [x, -x] {
            let c = 0.5_f64.copysign(x);
            for up in [false, true] {
                assert_eq!(
                    atan(x, up).to_bits(),
                    ziv(&PiMul(c), up, 1).to_bits(),
                    "atan({:e}, {})",
                    x,
                    up
                );
            }
            assert_eq!(
                atan_near(x).to_bits(),
                ziv_near(&PiMul(c), 1).to_bits(),
                "atan_near({:e})",
                x
            );
        }
    }
}

// Each rule and each case of `atan_encl` at its threshold and the 3 `f64`s on each side of it,
// both signs of them: `TINY_HYP` and `HUGE_ATAN` for atan, `TINY_ASIN` for asin, 1 for asin
// and acos, where their domains end, `T1`, 1 and `T2` for atan, and `ASIN_SPLIT` for asin and
// acos. The rules to nearest take `TINY_NEAR` and `HUGE_ATAN` for atan and `TINY_ASIN` for
// asin, and atan is checked at 2^53 too, where `ziv_near` settles atan x to nearest. For
// atan2, y = q d and x = d for q at `TINY_NEAR` and `TINY_HYP` and the `f64`s around them,
// where y / x = q exactly for d = 1 and 2^1000, which the rule of `tiny_quotient` takes below
// `TINY_HYP` and that of `atan2_near` below `TINY_NEAR`, and where y is subnormal for
// d = `f64::MIN_POSITIVE` and the subnormal 2^-1048, or 0 for the latter, and the quotients
// |y| / |x| at the thresholds of `atan_encl`, in each quadrant.
#[test]
fn rules_at_their_thresholds() {
    let thresholds = [
        (ATAN, TINY_NEAR),
        (ATAN, TINY_HYP),
        (ATAN, pow2(53)),
        (ATAN, HUGE_ATAN),
        (ATAN, T1),
        (ATAN, 1.0),
        (ATAN, T2),
        (ASIN, TINY_ASIN),
        (ASIN, ASIN_SPLIT),
        (ASIN, 1.0),
        (ACOS, ASIN_SPLIT),
        (ACOS, 1.0),
    ];
    for (i, t) in thresholds {
        for x in around(t, 3) {
            check(i, x);
            check(i, -x);
        }
    }
    for q in [around(TINY_NEAR, 3), around(TINY_HYP, 3)].concat() {
        // y = q d, which is exact for d = 1 and 2^1000, and rounded for the other d unless
        // q d fits in an `f64`: for 2^-1000 and `f64::MIN_POSITIVE` it is subnormal, with fewer
        // bits than q, and for 2^-1048 it is 0 or 2^-1074.
        for d in [
            1.0,
            pow2(-1000),
            pow2(1000),
            3.0,
            0.75,
            f64::MAX / 3.0,
            f64::MIN_POSITIVE,
            pow2(-1048),
        ] {
            for (y, x) in [(q * d, d), (-q * d, d), (q * d, -d), (-q * d, -d)] {
                check2(y, x);
                check2(x, y);
            }
        }
    }
    for t in [T1, 1.0, T2] {
        for q in around(t, 3) {
            for (y, x) in [(q, 1.0), (1.0, q)] {
                for (sy, sx) in QUADRANTS {
                    check2(sy * y, sx * x);
                }
            }
        }
    }
}

// The arguments around the edges of the reductions, both signs of them: asin and acos around
// 1/2 and 2^-11, where 1 - t is exact by Sterbenz's lemma for t >= 1/2, and 1 - t and 1 + t,
// multiples of 2^-63 of at most 2 for t >= 2^-11, are exact in 64 bits; atan around
// tan(π/8) = √2 - 1 and tan(3π/8) = 1 + √2, which `T1` and `T2` approximate from below; and
// atan2 at the quotients |y| / |x| around √2 - 1 and their inverses, in each quadrant.
#[test]
fn reductions_at_their_edges() {
    for t in [0.5, pow2(-11)] {
        for x in around(t, 3) {
            for i in [ASIN, ACOS] {
                check(i, x);
                check(i, -x);
            }
        }
    }
    for t in [SQRT_2 - 1.0, 1.0 + SQRT_2] {
        for x in around(t, 3) {
            check(ATAN, x);
            check(ATAN, -x);
        }
    }
    for q in around(SQRT_2 - 1.0, 3) {
        for (y, x) in [(q, 1.0), (1.0, q)] {
            for (sy, sx) in QUADRANTS {
                check2(sy * y, sx * x);
            }
        }
    }
}

// `atan_series` around `NO_HALVE` = 2^-3, up to which it takes the series at u itself and above
// which it halves u first, at the arguments around those at which u = 2^-3, both signs of them:
// atan at 2^-3, where u = w, at 7/9 and 9/7, where u = (1 - w) / (1 + w) and (w - 1) / (w + 1),
// and at 8, where u = 1 / w; asin and acos at 2^-3 / √(1 + 2^-6) and 1 / √(1 + 2^-6), at which
// t / √(1 - t^2) and √(1 - t^2) / t are 2^-3; and atan2 at y around 2^-3, 1 and 7/8 with x = 1,
// 8 and 9/8, where |y| / |x| is 2^-3 or 7/9, in each quadrant, and at (x, y). The `f64`
// arithmetic gives each of these arguments within 2 `f64`s of the number at which u = 2^-3, and
// the enclosures of u are far narrower than the steps of u between adjacent `f64`s, so that the
// 3 `f64`s on each side of it take both branches (a check of u at one limb found both in each
// family).
#[test]
fn halving_at_its_threshold() {
    let s = (1.0 + NO_HALVE * NO_HALVE).sqrt();
    let (below, above) = (1.0 - NO_HALVE, 1.0 + NO_HALVE);
    for t in [NO_HALVE, below / above, above / below, 1.0 / NO_HALVE] {
        for x in around(t, 3) {
            check(ATAN, x);
            check(ATAN, -x);
        }
    }
    for t in [NO_HALVE / s, 1.0 / s] {
        for x in around(t, 3) {
            for i in [ASIN, ACOS] {
                check(i, x);
                check(i, -x);
            }
        }
    }
    for (y0, x) in [(NO_HALVE, 1.0), (1.0, 1.0 / NO_HALVE), (below, above)] {
        for y in around(y0, 3) {
            for (sy, sx) in QUADRANTS {
                check2(sy * y, sx * x);
                check2(sx * x, sy * y);
            }
        }
    }
}

// Arguments whose results are close to an `f64`, so that `ziv` may need more than one level
// for them, with the roundings that follow where bounds determine them, both signs of each.
//
// atan at 2^k for k from -60 to 60, and asin and acos at 2^-k for k from 1 to 60. For
// 0 < x < 1, x - x^3 / 3 < atan x < x, as the series of atan alternates with terms that
// decrease, and x < asin x < x + x^3 / (6 (1 - x^2)), as the coefficients of the series
// x + x^3 / 6 + 3 x^5 / 40 + ... of asin are positive and decrease. For x = 2^k with
// k <= -26, x^3 / 3 is below 2^-53 x, the distance from x to the `f64` below it, so that
// atan x is between the two. For x = 2^-k with k >= 25, x^3 / (6 (1 - x^2)) is below 2^-52 x,
// the distance from x to the `f64` above it, so that asin x is between the two. The rules
// settle the arguments below 2^-26 and from 2^54 up for atan and below 2^-27 for asin, and
// `ziv` the others.
//
// asin and acos at 1 - y for y = 2^-k and k from 1 to 53. acos(1 - y) = 2 asin s for
// s = √(y / 2), as cos 2θ = 1 - 2 sin^2 θ, so that 2 s < acos(1 - y) < 2 s (1 + s^2 / (6 (1 -
// s^2))) by the bounds of asin above. For odd k, 2 s = 2^((1 - k) / 2) is an `f64`, and for
// k >= 49 also s^2 / (6 (1 - s^2)) < 2^-52, as s^2 = 2^-(k + 1), so that acos(1 - y) is
// between 2 s and the `f64` above it.
//
// atan2(y, x) in each quadrant at exact quotients y / x = q = j 2^-a, for j in [2^10, 2^11)
// and a from 36 to 50, with x = i 2^(a + s - 1074) and y = i j 2^(s - 1074): for an i in
// [1, 2^(52 - a)), y and x are subnormal at s = 0, and `f64`s for s up to 2046. |q| is in
// [2^-40, 2^-25), on both sides of `TINY_HYP` = 2^-26, below which the rule of atan2 settles
// the quotients for x > 0. The cases are q = j 2^-36 for j in 1024..1028, from 2^-26 up, and
// q = j 2^-37 for j in 2044..2048, below 2^-26, with i = 1 and s in {0, 60, 1074, 2046}, and
// 1,000 random ones, with s uniform in [0, 60], across which y and x become normal, half of
// the time, and in [0, 2046] otherwise.
//
// For x > 0, atan2(y, x) = atan q, which the bounds of atan above put between q and the
// `f64` t next to it toward 0 if |q|^3 / 3 < |q - t|. That holds for every |q| < 2^-26, as
// |q - t| >= 2^-53 |q| and q^2 < 2^-52, and the test also takes it where it holds above 2^-26.
// q has at most 11 bits, so that `f64` arithmetic gives |q|^3 and 3 |q - t| exactly. Each case
// also checks atan2(x, y), whose quotient |x / y| is above 2^25.
#[test]
fn close_to_an_f64() {
    let expect = |i: usize, x: f64, lo: f64, hi: f64| {
        check(i, x);
        let (name, f) = FUNCTIONS[i];
        assert!(
            f(x, false) == lo && f(x, true) == hi,
            "{}({:e}): ({:e}, {:e}) != ({:e}, {:e})",
            name,
            x,
            f(x, false),
            f(x, true),
            lo,
            hi
        );
    };
    for k in -60..=60 {
        let x = pow2(k);
        if k <= -26 {
            expect(ATAN, x, next_down(x), x);
            expect(ATAN, -x, -x, next_up(-x));
        } else {
            check(ATAN, x);
            check(ATAN, -x);
        }
    }
    for k in 1..=60 {
        let x = pow2(-k);
        if k >= 25 {
            expect(ASIN, x, x, next_up(x));
            expect(ASIN, -x, next_down(-x), -x);
        } else {
            check(ASIN, x);
            check(ASIN, -x);
        }
        check(ACOS, x);
        check(ACOS, -x);
    }
    for k in 1..=53 {
        let x = 1.0 - pow2(-k);
        if k % 2 == 1 && k >= 49 {
            let p = pow2((1 - k) / 2);
            expect(ACOS, x, p, next_up(p));
        } else {
            check(ACOS, x);
        }
        check(ACOS, -x);
        check(ASIN, x);
        check(ASIN, -x);
    }
    let mut cases = vec![];
    for (a, js) in [(36, 1024..1028), (37, 2044..2048)] {
        for j in js {
            for s in [0, 60, 1074, 2046] {
                cases.push((1, j, a, s));
            }
        }
    }
    let mut rng = Rng(70);
    for _ in 0..1000 {
        let a = uniform(&mut rng, 36, 50);
        let i = 1 + rng.below((1 << (52 - a)) - 1);
        let j = 1024 + rng.below(1024);
        let s = if rng.below(2) == 0 {
            uniform(&mut rng, 0, 60)
        } else {
            uniform(&mut rng, 0, 2046)
        };
        cases.push((i, j, a, s));
    }
    // v 2^s, exact for the v and s here.
    let scaled = |v: f64, s: i32| v * pow2(s.min(1023)) * pow2(s - s.min(1023));
    for (i, j, a, s) in cases {
        let (y, x) = (
            scaled(f64::from_bits(i * j), s),
            scaled(f64::from_bits(i << a), s),
        );
        for (sy, sx) in QUADRANTS {
            let (y, x) = (sy * y, sx * x);
            check2(y, x);
            check2(x, y);
            let q = y / x;
            let t = if q > 0.0 { next_down(q) } else { next_up(q) };
            if x > 0.0 && q * q * q.abs() < 3.0 * (q - t).abs() {
                let (lo, hi) = (atan2(y, x, false), atan2(y, x, true));
                assert!(
                    lo == q.min(t) && hi == q.max(t),
                    "atan2({:e}, {:e}): ({:e}, {:e}) is not q = {:e} and the `f64` next to it \
                     toward 0",
                    y,
                    x,
                    lo,
                    hi,
                    q
                );
            }
        }
    }
}

// An odd number of `bits` bits, at random, for `bits` in [1, 63].
fn odd(rng: &mut Rng, bits: u32) -> u64 {
    (1 << (bits - 1)) | rng.below(1 << (bits - 1)) | 1
}

// atan2 at y = X m 2^(k - 1075) and x = X 2^k for odd X and m with X m < 2^53 and k >= 1, so
// that y / x = m 2^-1075 is midway between the `f64`s (m - 1) 2^-1075 and (m + 1) 2^-1075, and
// atan(y / x) rounds to nearest to the first, which `midpoint_quotient` gives, and for -y. The
// cases are X = 1 with m = 1 at k = 1, which is atan2(2^-1074, 2) = atan 2^-1075, m = 2^53 - 1
// at k = 1, the greatest quotient, and m = 0x1272d1a7f62303 at k = 785, which is
// atan2(0x1.272d1a7f62303p-238, 2^785), at which `ziv_near` took 64 limbs before the rule, in
// the CORE-MATH run of `src/cr/tests/mpfr/hard_cases.rs`, and 2,000 random ones: X = 1, so
// that x = 2^k, with m of 1 to 53 bits for half of them, and otherwise X of b in [2, 52] bits
// with m of 1 to 53 - b bits, and k uniform in [1, 1024 - b], so that x <= `f64::MAX`.
//
// Each case also checks atan2 at the `f64`s y' next to y and -y, at which `midpoint_quotient`
// gives `None`: y' / x = m 2^-1075 ± u / x for the step u <= 2^(k - 1075), a power of 2, from
// y to y', which is not a dyadic number for X > 1, the `f64` (m ± 1) 2^-1075 for X = 1 and
// u = 2^(k - 1075), and an odd multiple of u / x < 2^-1075 otherwise. On 64-bit Linux and
// macOS, `atan2_near` takes at most 4 limbs at each argument.
#[test]
fn midpoint_quotients() {
    let mut cases = vec![
        (1, 1, 1),
        (1, (1 << 53) - 1, 1),
        (1, 0x0012_72d1_a7f6_2303, 785),
    ];
    let mut rng = Rng(1075);
    for _ in 0..2000 {
        let (xo, bm, kmax) = if rng.below(2) == 0 {
            (1, 53, 1023)
        } else {
            let b = uniform(&mut rng, 2, 52);
            (odd(&mut rng, b as u32), 53 - b, 1024 - b)
        };
        let bits = uniform(&mut rng, 1, bm) as u32;
        let m = odd(&mut rng, bits);
        let k = uniform(&mut rng, 1, kmax);
        cases.push((xo, m, k));
    }
    for (xo, m, k) in cases {
        // X m < 2^53 and X are exact, and so are their products by 2^(k - 1075) and 2^k.
        let (y, x) = ((xo * m) as f64 * pow2(k - 1075), xo as f64 * pow2(k));
        // (m - 1) 2^-1075 = ((m - 1) / 2) 2^-1074, below 2^-1022.
        let f = f64::from_bits((m - 1) / 2);
        for s in [1.0, -1.0] {
            let (y, f) = (s * y, s * f);
            let args = format!("{:e}, {:e}", y, x);
            assert_eq!(
                midpoint_quotient::<HAS_FMA>(y, x).map(f64::to_bits),
                Some(f.to_bits()),
                "midpoint_quotient({})",
                args
            );
            assert_eq!(
                atan2_near(y, x).to_bits(),
                f.to_bits(),
                "atan2({}) to nearest",
                args
            );
            for y1 in around(y, 1) {
                if y1 != y {
                    assert_eq!(
                        midpoint_quotient::<HAS_FMA>(y1, x),
                        None,
                        "midpoint_quotient({:e}, {:e})",
                        y1,
                        x
                    );
                }
                check2(y1, x);
                #[cfg(all(
                    target_pointer_width = "64",
                    any(target_os = "linux", target_os = "macos")
                ))]
                {
                    let level = mpfr::near_level2(y1, x);
                    assert!(level <= 4, "atan2({:e}, {:e}): {} limbs", y1, x, level);
                }
            }
        }
    }
}

// `tiny_quotient` and `midpoint_quotient` as they were before their `f64` tests: each checked
// the exponents of its `Dyadic`s before dividing, which `tiny_quotient` no longer does, and of
// `midpoint_quotient` only `midpoint_quotient_dyadic` does, for x >= 2^996. They are kept to
// check that the `f64` tests leave the maps from (y, x) to results unchanged.
fn tiny_quotient_old(y: f64, x: f64) -> Option<f64> {
    let (a, b) = (Dyadic::<1>::from_f64(y), Dyadic::<1>::from_f64(x));
    if a.exp - b.exp >= -25 {
        return None;
    }
    let (lo, hi) = (a.div(&b, false), a.div(&b, true));
    let q = lo.to_f64(false);
    if q == hi.to_f64(true) && q.abs() < TINY_HYP {
        Some(q)
    } else {
        None
    }
}

fn midpoint_quotient_old(y: f64, x: f64) -> Option<f64> {
    let (a, b) = (Dyadic::<1>::from_f64(y), Dyadic::<1>::from_f64(x));
    if a.exp - b.exp > -1022 {
        return None;
    }
    let (lo, hi) = (a.div(&b, false), a.div(&b, true));
    if lo == hi && lo.exp + i64::from(lo.m[0].trailing_zeros()) == -1075 {
        Some(lo.to_f64(lo.neg))
    } else {
        None
    }
}

// floor(log2 |v|), for finite v != 0, subnormal or not.
fn exponent(v: f64) -> i32 {
    let bits = v.abs().to_bits();
    if bits >> 52 == 0 {
        // A subnormal v is bits 2^-1074, whose highest bit is bit 63 - leading_zeros.
        -1011 - bits.leading_zeros() as i32
    } else {
        (bits >> 52) as i32 - 1023
    }
}

// v 2^t rounded to nearest, as `log_uniform` rounds m 2^e, for v in [1, 2) and t <= 1023, and
// below -1074 too: for t in [-2096, -1075], v 2^(t + 1074) is a normal `f64`, which the
// product by 2^-1074 rounds, and for t < -2096, v 2^t < 2^-2096 rounds to 0.
fn times_pow2(v: f64, t: i32) -> f64 {
    if t >= -1074 {
        v * pow2(t)
    } else if t >= -2096 {
        v * pow2(t + 1074) * pow2(-1074)
    } else {
        0.0
    }
}

// `tiny_quotient` and `midpoint_quotient` give the same results at (y, x) as
// `tiny_quotient_old` and `midpoint_quotient_old`, for finite y != 0 and x > 0; where the
// check of the exponents of a reference passes, a.exp - b.exp <= -26 or a.exp - b.exp <= -1022,
// the `f64` test of the function passes too, |y| 2^25 < x or |y| 2^1021 < x; and where the
// `f64` test passes and the check of the exponents does not, a.exp - b.exp is -25 or -1021.
// Returns whether a.exp - b.exp <= -26, |y| 2^25 < x, a.exp - b.exp <= -1022 and
// |y| 2^1021 < x hold, in that order.
fn same_map(y: f64, x: f64) -> [bool; 4] {
    let diff = Dyadic::<1>::from_f64(y).exp - Dyadic::<1>::from_f64(x).exp;
    let passes = [
        diff <= -26,
        y.abs() * TWO_25 < x,
        diff <= -1022,
        y.abs() * TWO_1021 < x,
    ];
    assert!(
        (!passes[0] || passes[1]) && (!passes[2] || passes[3]),
        "({:e}, {:e}): a check of the exponents passes and the `f64` test not, {:?}",
        y,
        x,
        passes
    );
    assert!(
        (passes[0] || !passes[1] || diff == -25) && (passes[2] || !passes[3] || diff == -1021),
        "({:e}, {:e}): an `f64` test passes at a.exp - b.exp = {}, {:?}",
        y,
        x,
        diff,
        passes
    );
    assert_eq!(
        tiny_quotient::<HAS_FMA>(y, x).map(f64::to_bits),
        tiny_quotient_old(y, x).map(f64::to_bits),
        "tiny_quotient({:e}, {:e})",
        y,
        x
    );
    assert_eq!(
        midpoint_quotient::<HAS_FMA>(y, x).map(f64::to_bits),
        midpoint_quotient_old(y, x).map(f64::to_bits),
        "midpoint_quotient({:e}, {:e})",
        y,
        x
    );
    passes
}

// `same_map` at 10^5 random (y, x) around the thresholds of the tests, with both signs of y:
// x = mx 2^e for an e uniform in [-1074, 1023], rounded to a subnormal below e = -1022 as
// `log_uniform` rounds it, and y = my 2^(ex + d), rounded the same way (`times_pow2`), for the
// exponent ex of x and a d uniform in [-28, -22] for half of them, around the thresholds of
// `tiny_quotient`, and in [-1025, -1019] for the other half, around those of
// `midpoint_quotient`, leaving out the y that round to 0. my and mx are random in [1, 2), and
// for 1 in 8 of them one of the edges 1, next_up(1), 1.5 and next_down(2). Each of the four
// tests passes at some of them and fails at others; the `f64` tests pass at some where the
// checks of the exponents do not, at a.exp - b.exp = -25 with |y| 2^25 < x and at
// a.exp - b.exp = -1021 with |y| 2^1021 < x; and each function gives a quotient at some.
#[test]
fn quotient_rules_same_map() {
    let edges = [1.0, next_up(1.0), 1.5, next_down(2.0)];
    let mantissa = |rng: &mut Rng| {
        if rng.below(8) == 0 {
            edges[rng.below(4) as usize]
        } else {
            1.0 + rng.below(1 << 52) as f64 / (1u64 << 52) as f64
        }
    };
    let mut rng = Rng(100);
    // The arguments at which each test fails and passes, at which the `f64` tests pass and the
    // checks of the exponents do not, and at which each function gives a quotient.
    let mut sides = [[0; 2]; 4];
    let mut windows = [0; 2];
    let mut quotients = [0; 2];
    let mut n = 0;
    while n < 100_000 {
        let x = mantissa(&mut rng) * pow2(uniform(&mut rng, -1074, 1023));
        let d = if n % 2 == 0 {
            uniform(&mut rng, -28, -22)
        } else {
            uniform(&mut rng, -1025, -1019)
        };
        let y = random_sign(&mut rng) * times_pow2(mantissa(&mut rng), exponent(x) + d);
        if y == 0.0 {
            continue;
        }
        n += 1;
        let passes = same_map(y, x);
        for (side, pass) in sides.iter_mut().zip(passes) {
            side[usize::from(pass)] += 1;
        }
        windows[0] += usize::from(!passes[0] && passes[1]);
        windows[1] += usize::from(!passes[2] && passes[3]);
        quotients[0] += usize::from(tiny_quotient::<HAS_FMA>(y, x).is_some());
        quotients[1] += usize::from(midpoint_quotient::<HAS_FMA>(y, x).is_some());
    }
    assert!(
        sides.iter().flatten().all(|&c| c > 0) && windows.iter().chain(&quotients).all(|&c| c > 0),
        "sides {sides:?}, windows {windows:?}, quotients {quotients:?}"
    );
}

// `same_map` and `check2` at the thresholds of the tests, with both signs of y:
// - y = my 2^(k + d), rounded as `times_pow2` rounds it, and x = mx 2^k, for d in
//   {-26, -25, -24} and {-1023, -1022, -1021}, around the thresholds of the checks of the
//   exponents, (my, mx) in {1, next_up(1), next_down(2)}^2, at which my / mx is 1, next to 1
//   on each side, and the least and the greatest, and k in {-60, 0, 500, 1000};
// - y = x 2^-25 and y = x 2^-1021 where they are exact, at which the `f64` tests just fail,
//   and the `f64`s next to them, for x at those mx 2^k, `f64::MAX`, `f64::MIN_POSITIVE` and
//   2^-1048;
// - |y| at 2^999 and 8 and the 2 `f64`s on each side, around which |y| 2^25 and |y| 2^1021
//   reach +∞, with x = `f64::MAX`, the `f64` before it and 2^1023;
// - subnormal y, 2^-1074, 3 2^-1074 and 2^-1023, with x = 2^-1048, 2^-1047,
//   `f64::MIN_POSITIVE` and 1, and subnormal x, 2^-1074 and 2^-1050, with y = 2^-1074,
//   3 2^-1074, 2^-1060 and 2^-1050.
// Both `f64` tests pass at some of them where the checks of the exponents do not. The bits of
// `TWO_25` and `TWO_1021` are those that `rocq/theories/Model.v` gives `two_25` and
// `two_1021`.
#[test]
fn quotient_rules_at_their_thresholds() {
    assert_eq!(TWO_25.to_bits(), 0x4180_0000_0000_0000);
    assert_eq!(TWO_1021.to_bits(), 0x7fc0_0000_0000_0000);
    let ms = [1.0, next_up(1.0), next_down(2.0)];
    let ks = [-60, 0, 500, 1000];
    let mut args = vec![];
    for d in [-26, -25, -24, -1023, -1022, -1021] {
        for my in ms {
            for mx in ms {
                for k in ks {
                    args.push((times_pow2(my, k + d), mx * pow2(k)));
                }
            }
        }
    }
    let mut xs = vec![f64::MAX, f64::MIN_POSITIVE, pow2(-1048)];
    for mx in ms {
        xs.extend(ks.iter().map(|&k| mx * pow2(k)));
    }
    for x in xs {
        for k in [25, 1021] {
            // x 2^-k is exact if scaling it back by 2^k, which is exact, gives x.
            let y = x * pow2(-k);
            if y * pow2(k) == x {
                args.extend(around(y, 1).into_iter().map(|y| (y, x)));
            }
        }
    }
    for y in [around(pow2(999), 2), around(8.0, 2)].concat() {
        for x in [f64::MAX, next_down(f64::MAX), pow2(1023)] {
            args.push((y, x));
        }
    }
    for y in [5e-324, 1.5e-323, pow2(-1023)] {
        for x in [pow2(-1048), pow2(-1047), f64::MIN_POSITIVE, 1.0] {
            args.push((y, x));
        }
    }
    for x in [5e-324, pow2(-1050)] {
        for y in [5e-324, 1.5e-323, pow2(-1060), pow2(-1050)] {
            args.push((y, x));
        }
    }
    let mut windows = [0; 2];
    for (y, x) in args {
        // Some my 2^(k + d) round to 0, which the functions do not take.
        if y == 0.0 {
            continue;
        }
        for y in [y, -y] {
            let passes = same_map(y, x);
            windows[0] += usize::from(!passes[0] && passes[1]);
            windows[1] += usize::from(!passes[2] && passes[3]);
            check2(y, x);
        }
    }
    assert!(windows[0] > 0 && windows[1] > 0, "windows {windows:?}");
}

// The hardest arguments that three searches found, as (function, x), and as (y, x) for atan2:
// those whose results are the closest to an `f64` relative to the result, so that a directed
// rounding of them needs the most bits. The searches, harnesses outside the crate, rounded each
// argument that no rule settles down and up at the first level of `ziv` that settles it
// (`ziv_at::<N>` for N = 1, 2, 4, .., 64 limbs), and measured the bits that each needs, -log2
// of the distance from f(x) to the nearest `f64` relative to |f(x)|, with MPFR at 1024 bits.
// A fourth source adds the arguments at which the kernel needed level 2 (below). F and F/2 are
// the `f64`s nearest π and π/2, both below them.
//
// The list search ran on atan at m 2^e in [2^-26, 2^-8] and asin at m 2^e in [2^-27, 2^-8],
// for odd m < 2^12 with 3 | m; atan at tan G and acos at cos G, each rounded down, to nearest
// and up, for G = F/2 - k 2^-52, and acos also for G = F/2 + k 2^-52, with k in 0..=64 and 2^j
// for j in 7..=30; asin and acos at ±(1 - j 2^-k) for odd j up to 15; atan at 2^k and 3 2^k
// for k in -60..=60; the 50 `f64`s on each side of `T1`, 1, `T2` and `TINY_HYP` for atan, of
// `ASIN_SPLIT`, 1/√2, 1/2 and 2^-11 for asin and acos, and of `TINY_ASIN` for asin; atan2 at
// the `f64`s y within 2 steps of q x, for x in {1 + j 2^-52 (j in 1..=8), 3, 5, 7} and
// q = 2^-k (k in 26..=60) or 1,000 random q in [2^-60, 2^-26); and atan2 in each quadrant at
// |y / x| = (m1 / m2) 2^±k, for 10 pairs of mantissas and k in 26..=80. None of them needed
// more than level 2.
//
// The random search ran on 10^7 arguments per set: atan uniform in [-10, 10) and log-uniform
// over the finite `f64`s, asin and acos uniform in [-1, 1) and log-uniform in magnitude over
// [2^-27, 1) with a random sign, and atan2 at y and x log-uniform with random signs. It also
// ran on 10^6 r per set, at the roundings down and up of tan r for r uniform in [-F/2, F/2)
// and for r = ±(F/2 - d) with d log-uniform in [2^-52, 1), of sin r for r in [-F/2, F/2), of
// cos r for r in [0, F), and, for atan2, of (sin r, cos r) times 2^k, for r in (-F, F] and k
// in [-900, 900]. None of them needed more than level 2 either.
//
// The continued-fraction search ran on atan2 at pairs (y, x) built from an `f64` G so that
// atan2(y, x) is close to G: the smaller of |y| and |x| over the larger is p 2^-s / r, for p / r
// a convergent or semiconvergent, with p, r < 2^53, of the continued fraction of q 2^s, where
// q = |tan G| or 1 / |tan G|, whichever is at most 1, and y and x have the signs of sin G and
// cos G. It took G = F - k, F/2 - k and F/2 + k, the `f64`s k steps from F and F/2, for k in
// 0..=64 and 2^j for j <= 30, with all four signs of (y, x), and 10^6 random G in (-π, π].
// Each of those G near F and F/2 has a pair that needs level 4, as do 9 of the pairs from the
// random G, and none needs level 8.
//
// The fourth source, a temporary test that recorded how asin and acos, each rounded down, to
// nearest and up, returned at a sample of 42,020 of the arguments that a program using the
// crate passed to acos, kept those at which a rounding of the kernel needed level 2. Their
// bits are measured as above, except for the asin case, which needs level 2 only to nearest:
// its distance is from f(x) to the nearest midpoint of two `f64`s, where a rounding to nearest
// changes, and its comment gives its level to nearest too.
//
// Each comment gives the search and family of its cases, the bits that they need, and their
// levels down and up, where the search recorded them.
const HARD_CASES: [(usize, f64); 25] = [
    // The list search at the roundings of tan G for atan and of cos G for acos: the hardest of
    // each, at G = F/2, and one more of each, at G = F/2 - 17 2^-52 for atan, which the random
    // search also found at tan r for r near ±F/2, and at G = F/2 + 2^-52 for acos, where
    // cos G < 0. Level 2 both ways.
    (ATAN, 1.633123935319537e16),    // 110.4 bits.
    (ACOS, 6.123233995736766e-17),   // 109.7 bits.
    (ATAN, 2.6068885409315966e14),   // 108.0 bits.
    (ACOS, -1.6081226496766366e-16), // 106.8 bits.
    // The list search at m 2^e with 3 | m, the hardest, at 3 2^-25 for both: 97.4 bits for
    // asin, level 2 both ways, and 96.0 bits for atan, also the hardest of atan at 2^k and
    // 3 2^k, level 1 down, 2 up.
    (ASIN, 8.940696716308594e-8),
    (ATAN, 8.940696716308594e-8),
    // The list search at ±(1 - j 2^-k): the hardest for acos, one for acos with x < 0, and the
    // hardest for asin.
    (ACOS, 9.99999999999984e-1), // 1 - 9 2^-49: 97.4 bits, level 2 both ways.
    (ACOS, -9.999986886978149e-1), // -(1 - 11 2^-23): 64.4 bits, level 2 both ways.
    (ASIN, 9.999999993597157e-1), // 1 - 11 2^-34: 64.4 bits, level 2 down, 1 up.
    // The list search around the thresholds, the hardest, around 1/2 for acos and asin: 63.0
    // bits, level 2 both ways.
    (ACOS, 5.000000000000043e-1),  // 1/2 + 39 2^-53.
    (ASIN, 4.9999999999999784e-1), // 1/2 - 39 2^-54.
    // The random search, the hardest of each set except the log-uniform ones of atan and acos,
    // which it did not keep. Level 2 in the direction given; it did not record the other.
    (ATAN, 1.5505446268308878e11), // tan r for r near ±F/2: 108.5 bits, level 2 down.
    (ATAN, 8.915406962099676e-1),  // tan r: 85.1 bits, level 2 down.
    (ATAN, -3.727914694724161e0),  // Uniform: 80.3 bits, level 2 down.
    (ASIN, -9.983078951290868e-1), // sin r: 76.6 bits, level 2 down.
    (ASIN, 1.6362731384061311e-3), // Log-uniform: 76.6 bits, level 2 down.
    (ASIN, 1.1106174921949541e-1), // Uniform: 76.6 bits, level 2 down.
    (ACOS, 1.1379607369459111e-4), // cos r: 81.2 bits, level 2 down.
    (ACOS, -3.47639092730899e-1),  // Uniform: 76.7 bits, level 2 down.
    // The fourth source, every argument that it kept but acos at 6.123233995736766e-17, which
    // is above: asin to nearest, 70.7 bits from the nearest midpoint of two `f64`s, level 2 to
    // nearest, 0 down and up; then acos at tiny x, |x| < 2^-27, where acos(x) is about π/2 - x
    // and lies next to F/2 + k 2^-52 for the k given, level 2 both ways.
    (ASIN, 6.756288704322327e-1),
    (ACOS, 6.12323399573676e-17),   // k = 0: 104.4 bits.
    (ACOS, 2.83276944882399e-16),   // k = -1: 106.5 bits.
    (ACOS, 2.8327694488239903e-16), // k = -1: 104.3 bits.
    (ACOS, 7.273661547324616e-16),  // k = -3: 106.5 bits.
    (ACOS, -6.049014748177279e-16), // k = 3: 99.6 bits.
];

const HARD_CASES2: [(f64, f64); 21] = [
    // The continued-fraction search, every pair that it kept: G near F and F/2, then random G.
    // Level 4 both ways, unless the comment says otherwise.
    (8.348261586694187e15, -3.1961893001271595e0), // G = F/2 + 2: 162.4 bits.
    (4.1201915676139095e1, -6.988558433347855e15), // G = F - 13: 160.3 bits.
    (4.04619298314177e-1, -3.303967303845392e15),  // G = F: 159.7 bits.
    (8.489318394131119e15, 1.748488697008458e1),   // G = F/2 - 9: 159.6 bits.
    (3.303967303845392e15, 2.023096491570885e-1),  // G = F/2: 159.5 bits.
    (6.696859921733803e15, 3.9916395715555847e8),  // G = F/2 - 2^28: 136.2 bits.
    (6.233561154109819e15, -1.4861967927238917e9), // G = F/2 + 2^30: 133.5 bits.
    (2.392500748241855e9, -5.017437727887909e15),  // G = F - 2^30: 128.8 bits.
    (4.364319539732576e15, 1.0405348636754832e9),  // G = F/2 - 2^30: 128.2 bits, level 2 down.
    (3.041429972524739e15, 3.568075885211432e8),   // G ≈ π/2 - 1.2e-7: 130.5 bits.
    (-5.623987414280757e15, 3.0515394011885803e11), // G ≈ -π/2 + 5.4e-5: 128.6 bits.
    (6.905814737551836e15, -6.601961719691604e9),  // G ≈ π/2 + 9.6e-7: 127.7 bits, level 2 down.
    (-4.407321304926047e15, 7.348978608197395e14), // G ≈ -1.4056: 127.4 bits, level 2 up.
    (-5.83492264382218e9, -8.000348713048871e15),  // G ≈ -π + 7.3e-7: 127.0 bits, level 2 down.
    (-6.4610141479295e14, -1.607126037342111e15),  // G ≈ -2.7593: 126.9 bits, level 2 down.
    // The list search at y next to q x for x > 0, the hardest and two others: y = 2^-51 -
    // 2^-104 and x = 1 + 2^-52 (106.6 bits), y = 2^-50 + 2^-100 and x = 1 + 5 2^-52 (105.6
    // bits), and y = 3 2^-26 - 2^-77, the `f64` below 3 2^-26, and x = 3 (104.2 bits). Level 2
    // both ways.
    (4.4408920985006257e-16, 1.0000000000000002e0),
    (8.88178419700126e-16, 1.000000000000001e0),
    (4.470348358154296e-8, 3e0),
    // The list search at |y / x| = (m1 / m2) 2^±k, the hardest: 63.5 bits, level 1 down, 2 up.
    (-1.1815284661573021e-23, 5.328167642752469e-3),
    // The random search, the hardest of atan2 at (sin r, cos r) rounded and scaled (80.7 bits,
    // level 2 down), and of atan2 log-uniform, where y is subnormal (76.9 bits, level 2 up).
    (2.3810621280335295e-95, -4.788119905650108e-94),
    (-5.978e-319, 7.440514250656314e-30),
];

// Each case, and its negation, at (-y, x) for atan2, where atan, asin and atan2 give the
// negated results, which need as many bits.
#[test]
fn hard_cases() {
    for (i, x) in HARD_CASES {
        check(i, x);
        check(i, -x);
    }
    for (y, x) in HARD_CASES2 {
        check2(y, x);
        check2(-y, x);
    }
}

#[test]
fn random_arguments() {
    let mut rng = Rng(64);
    for _ in 0..2000 {
        // Of any exponent, from the bits of a positive finite `f64`, and its negation: in
        // [0, 1) for asin and acos.
        for i in 0..FUNCTIONS.len() {
            let bits = match i {
                ATAN => rng.below(0x7ff0_0000_0000_0000),
                _ => rng.below(0x3ff0_0000_0000_0000),
            };
            let x = f64::from_bits(bits);
            check(i, x);
            check(i, -x);
            // Uniform in [-10, 10) for atan and in [-1, 1) for asin and acos.
            let u = rng.below(1 << 53) as f64 / (1u64 << 52) as f64 - 1.0;
            check(i, if i == ATAN { 10.0 * u } else { u });
        }
        // atan2 in all four quadrants: both arguments of any exponent, and y = q x, rounded,
        // for a q of magnitude in [2^-60, 2^61).
        let (y, x) = (
            f64::from_bits(rng.below(0x7ff0_0000_0000_0000)),
            f64::from_bits(rng.below(0x7ff0_0000_0000_0000)),
        );
        let x2 = 1.0 + rng.below(1 << 52) as f64 / (1u64 << 52) as f64;
        let q = (1.0 + rng.below(1 << 52) as f64 / (1u64 << 52) as f64)
            * pow2(rng.below(121) as i32 - 60);
        for (sy, sx) in QUADRANTS {
            check2(sy * y, sx * x);
            check2(sy * q * x2, sx * x2);
        }
    }
    for _ in 0..2000 {
        // Log-uniform, with a random sign: e in [-1074, 1023] for atan, and in [-60, -1] for
        // asin and acos, so that |x| < 1, which also take 1 - m 2^e for e in [-53, -2], in
        // [1/2, 1) and log-uniform in its distance from 1, which is at least 2^-53.
        for i in 0..FUNCTIONS.len() {
            let x = if i == ATAN {
                log_uniform(&mut rng, -1074, 1023)
            } else {
                let d = log_uniform(&mut rng, -53, -2);
                check(i, random_sign(&mut rng) * (1.0 - d));
                log_uniform(&mut rng, -60, -1)
            };
            check(i, random_sign(&mut rng) * x);
        }
        // atan2 in all four quadrants at y = my 2^(e + k) and x = mx 2^e, rounded as
        // `log_uniform` rounds them, so that |y / x| is about 2^k my / mx: k uniform in
        // [-2100, 2100] and clamped to [-2097, 2097], the most by which the exponents of two
        // `f64`s differ, and e uniform among the exponents for which e and e + k are both in
        // [-1074, 1023].
        let k = uniform(&mut rng, -2100, 2100).clamp(-2097, 2097);
        let e = uniform(&mut rng, (-1074).max(-1074 - k), 1023.min(1023 - k));
        let (y, x) = (
            log_uniform(&mut rng, e + k, e + k),
            log_uniform(&mut rng, e, e),
        );
        for (sy, sx) in QUADRANTS {
            check2(sy * y, sx * x);
        }
    }
}

// The three roundings of the function `i` at x, as the bits of the `f64`s: toward -∞, toward +∞
// and to nearest.
fn roundings(i: usize, x: f64) -> [u64; 3] {
    let f = FUNCTIONS[i].1;
    [
        f(x, false).to_bits(),
        f(x, true).to_bits(),
        NEAR[i](x).to_bits(),
    ]
}

// The same for atan2 at (y, x).
fn roundings2(y: f64, x: f64) -> [u64; 3] {
    [
        atan2(y, x, false).to_bits(),
        atan2(y, x, true).to_bits(),
        atan2_near(y, x).to_bits(),
    ]
}

// The function `i` gives the same `f64`s at x, in both directions and to nearest, with the fast
// path as with it disabled (`set_fast_path`), where the kernel computes every result that the
// rules leave, and `check` holds.
fn check_fast(i: usize, x: f64) {
    let fast = roundings(i, x);
    set_fast_path(false);
    let kernel = roundings(i, x);
    set_fast_path(true);
    assert!(
        fast == kernel,
        "{}({:e}): {:?} with the fast path != {:?} without it",
        FUNCTIONS[i].0,
        x,
        fast.map(f64::from_bits),
        kernel.map(f64::from_bits)
    );
    check(i, x);
}

// The same for atan2 at (y, x), with `check2`.
fn check2_fast(y: f64, x: f64) {
    let fast = roundings2(y, x);
    set_fast_path(false);
    let kernel = roundings2(y, x);
    set_fast_path(true);
    assert!(
        fast == kernel,
        "atan2({:e}, {:e}): {:?} with the fast path != {:?} without it",
        y,
        x,
        fast.map(f64::from_bits),
        kernel.map(f64::from_bits)
    );
    check2(y, x);
}

// The function `i` gives the same `f64`s at x, in both directions and to nearest, with every
// stage of the fast paths, without stage 0 of asin and acos (`set_inv_trig_stage0`), where their
// second stages answer, and without the first stages of atan and atan2 either
// (`set_atan_stage1`), where the second stages answer for those too, and `check_fast` holds,
// which compares them with the kernel and with MPFR.
fn check_stages(i: usize, x: f64) {
    let all = roundings(i, x);
    set_inv_trig_stage0(false);
    let first = roundings(i, x);
    set_atan_stage1(false);
    let second = roundings(i, x);
    set_atan_stage1(true);
    set_inv_trig_stage0(true);
    assert!(
        all == first,
        "{}({:e}): {:?} with every stage != {:?} without stage 0",
        FUNCTIONS[i].0,
        x,
        all.map(f64::from_bits),
        first.map(f64::from_bits)
    );
    assert!(
        first == second,
        "{}({:e}): {:?} with the first stage != {:?} without it",
        FUNCTIONS[i].0,
        x,
        first.map(f64::from_bits),
        second.map(f64::from_bits)
    );
    check_fast(i, x);
}

// The same for atan2 at (y, x), with `check2_fast`. Without its stage 0, atan2 takes its rules and
// its first stage.
fn check2_stages(y: f64, x: f64) {
    let all = roundings2(y, x);
    set_inv_trig_stage0(false);
    let first = roundings2(y, x);
    set_atan_stage1(false);
    let second = roundings2(y, x);
    set_atan_stage1(true);
    set_inv_trig_stage0(true);
    assert!(
        all == first,
        "atan2({:e}, {:e}): {:?} with every stage != {:?} without stage 0",
        y,
        x,
        all.map(f64::from_bits),
        first.map(f64::from_bits)
    );
    assert!(
        first == second,
        "atan2({:e}, {:e}): {:?} with the first stage != {:?} without it",
        y,
        x,
        first.map(f64::from_bits),
        second.map(f64::from_bits)
    );
    check2_fast(y, x);
}

// The random argument `n` of the function `i` in `fast_path_agrees_with_kernel` and
// `copies_agree`: for even `n`, of any exponent, and otherwise of a moderate magnitude.
fn random_arg(rng: &mut Rng, i: usize, n: u32) -> f64 {
    if n % 2 == 0 {
        // Of any exponent, from the bits of a positive finite `f64`, in [0, 1) for asin and
        // acos, with a random sign.
        let bits = match i {
            ATAN => rng.below(0x7ff0_0000_0000_0000),
            _ => rng.below(0x3ff0_0000_0000_0000),
        };
        random_sign(rng) * f64::from_bits(bits)
    } else {
        // Uniform in [-10, 10) for atan and in [-1, 1) for asin and acos.
        let u = rng.below(1 << 53) as f64 / (1u64 << 52) as f64 - 1.0;
        if i == ATAN {
            10.0 * u
        } else {
            u
        }
    }
}

// The random arguments `n` (y, x) of atan2 in `fast_path_agrees_with_kernel` and
// `copies_agree`: for even `n`, both of any exponent with random signs, and otherwise at
// y = q x, rounded, for a q of magnitude in [2^-60, 2^61), in a random quadrant.
fn random_args2(rng: &mut Rng, n: u32) -> (f64, f64) {
    if n % 2 == 0 {
        (
            random_sign(rng) * f64::from_bits(rng.below(0x7ff0_0000_0000_0000)),
            random_sign(rng) * f64::from_bits(rng.below(0x7ff0_0000_0000_0000)),
        )
    } else {
        let x = 1.0 + rng.below(1 << 52) as f64 / (1u64 << 52) as f64;
        let q = (1.0 + rng.below(1 << 52) as f64 / (1u64 << 52) as f64)
            * pow2(rng.below(121) as i32 - 60);
        (random_sign(rng) * q * x, random_sign(rng) * x)
    }
}

// atan, asin, acos and atan2 give the same `f64`s, in both directions and to nearest, with the
// fast path as with it disabled, and agree with MPFR, on random arguments of any exponent and of
// a moderate magnitude (`random_arg`, `random_args2`), and most of their rounding tests pass.
// asin, acos and atan2 take their arguments twice: with every stage, and without stage 0
// (`set_inv_trig_stage0`), where the counts are taken, so that they are those of the first and
// second stages of atan and atan2 and of the second stages of asin and acos. The tests of stage 0
// are counted by `stage0_pass_rates`, for asin and acos, where they fail more often, and by
// `atan2_stage0_pass_rates`.
#[test]
fn fast_path_agrees_with_kernel() {
    let mut rng = Rng(91);
    for (i, (name, _)) in FUNCTIONS.iter().enumerate() {
        let args: Vec<f64> = (0..3000).map(|n| random_arg(&mut rng, i, n)).collect();
        if i != ATAN {
            for &x in &args {
                check_fast(i, x);
            }
        }
        set_inv_trig_stage0(false);
        reset_fast_counts();
        for &x in &args {
            check_fast(i, x);
        }
        set_inv_trig_stage0(true);
        let (passed, failed) = fast_counts();
        assert!(
            passed > 100 * failed,
            "{name}: {passed} passed, {failed} failed"
        );
    }
    let args: Vec<(f64, f64)> = (0..3000).map(|n| random_args2(&mut rng, n)).collect();
    for &(y, x) in &args {
        check2_fast(y, x);
    }
    set_inv_trig_stage0(false);
    reset_fast_counts();
    for &(y, x) in &args {
        check2_fast(y, x);
    }
    set_inv_trig_stage0(true);
    let (passed, failed) = fast_counts();
    assert!(
        passed > 100 * failed,
        "atan2: {passed} passed, {failed} failed"
    );
}

// The second stages of the fast paths, which take the calls that the first stages of atan and
// atan2 leave, where their rounding tests fail or `fast_atan1` returns `None`, and those at which
// the tests of stage 0 of asin, acos and atan2 fail, give the same `f64`s as the kernel where the
// first stages (`set_atan_stage1`) and stage 0 (`set_inv_trig_stage0`) are disabled.
#[test]
fn fast_stage2_agrees_with_kernel() {
    let mut rng = Rng(110);
    set_inv_trig_stage0(false);
    set_atan_stage1(false);
    for n in 0..300 {
        let u = rng.below(1 << 53) as f64 / (1u64 << 52) as f64 - 1.0;
        check_fast(ATAN, 10.0 * u);
        check_fast(ASIN, u);
        check_fast(ACOS, u);
        if n % 3 == 0 {
            check2_fast(10.0 * u, 10.0 * random_sign(&mut rng) * (u + 1.5));
        }
    }
    set_atan_stage1(true);
    set_inv_trig_stage0(true);
}

// The function `i` of `FUNCTIONS` at x, toward -∞, toward +∞ and to nearest, by the bodies of
// its entries with `FMA` for the products (`level_entry!`).
fn bodies<const FMA: bool>(i: usize, x: f64) -> [f64; 3] {
    match i {
        ATAN => [
            atan_dir_with::<FMA, false>(x),
            atan_dir_with::<FMA, true>(x),
            atan_near_with::<FMA>(x),
        ],
        ASIN => [
            asin_dir_with::<FMA, false>(x),
            asin_dir_with::<FMA, true>(x),
            asin_near_with::<FMA>(x),
        ],
        ACOS => [
            acos_dir_with::<FMA, false>(x),
            acos_dir_with::<FMA, true>(x),
            acos_near_with::<FMA>(x),
        ],
        _ => unreachable!(),
    }
}

// The same for atan2 at (y, x).
fn bodies2<const FMA: bool>(y: f64, x: f64) -> [f64; 3] {
    [
        atan2_dir_with::<FMA, false>(y, x),
        atan2_dir_with::<FMA, true>(y, x),
        atan2_near_with::<FMA>(y, x),
    ]
}

// Checks that the three rows of `copies` are the same `f64`s.
fn assert_copies_agree(what: &str, copies: [[f64; 3]; 3]) {
    let bits = copies.map(|row| row.map(f64::to_bits));
    assert!(
        bits[0] == bits[1] && bits[1] == bits[2],
        "{what}: {:?} without an FMA, {:?} with one, {:?} by the entries",
        copies[0],
        copies[1],
        copies[2]
    );
}

// Checks that the function `i` gives the same `f64`s at x, as `bodies` gives them, by the copy
// of each entry without an FMA in its products, by the copy with one (`level_entry!`), and by
// the functions of `FUNCTIONS` and `NEAR`, which call the entries.
fn check_copies(i: usize, x: f64) {
    assert_copies_agree(
        &format!("{}({x:e})", FUNCTIONS[i].0),
        [
            bodies::<false>(i, x),
            bodies::<true>(i, x),
            [
                FUNCTIONS[i].1(x, false),
                FUNCTIONS[i].1(x, true),
                NEAR[i](x),
            ],
        ],
    );
}

// The same for atan2 at (y, x), with `bodies2`, `atan2` and `atan2_near`.
fn check2_copies(y: f64, x: f64) {
    assert_copies_agree(
        &format!("atan2({y:e}, {x:e})"),
        [
            bodies2::<false>(y, x),
            bodies2::<true>(y, x),
            [atan2(y, x, false), atan2(y, x, true), atan2_near(y, x)],
        ],
    );
}

// The random arguments `n` (y, x) of atan2 in `copies_agree`, with |y / x| below 2^-1021 and
// random signs, at which `tiny_quotient` and `midpoint_quotient` run their `f64` checks for
// x > 0. For even `n`, y is an odd multiple of 2^-1074 below 2^-1022 and x is in [1, 2^60).
// Otherwise, as in `midpoint_quotients`, y = X m 2^(k - 1075) and x = X 2^k for an odd X of b
// bits, b in [1, 26], a random m in [1, 2^(53 - b)) and k in [1, 60], so that y / x = m 2^-1075
// exactly: midway between two `f64`s for odd m, and an `f64` for even m. In a third of those, y
// is replaced by the `f64` next to it, toward +∞ or toward -∞, as `midpoint_quotients` also
// does.
fn tiny_quotient_args(rng: &mut Rng, n: u32) -> (f64, f64) {
    let (y, x) = if n % 2 == 0 {
        let bits = uniform(rng, 1, 52) as u32;
        // Below 2^-1022 the bits of an `f64` are the integer y / 2^-1074.
        (f64::from_bits(odd(rng, bits)), log_uniform(rng, 0, 59))
    } else {
        let b = uniform(rng, 1, 26);
        let xo = odd(rng, b as u32);
        let m = 1 + rng.below((1 << (53 - b)) - 1);
        let k = uniform(rng, 1, 60);
        // X m < 2^53 and X are exact, and so are their products by 2^(k - 1075) >= 2^-1074 and
        // 2^k.
        let y = (xo * m) as f64 * pow2(k - 1075);
        let y = match rng.below(6) {
            0 => next_up(y),
            1 => next_down(y),
            _ => y,
        };
        (y, xo as f64 * pow2(k))
    };
    (random_sign(rng) * y, random_sign(rng) * x)
}

// The copies of atan, asin, acos and atan2 without an FMA and with one, and the entries, give the
// same `f64`s, bit for bit, in both directions and to nearest (`check_copies`, `check2_copies`),
// on random arguments drawn as in `fast_path_agrees_with_kernel` (`random_arg`, `random_args2`)
// and as in `fast_range_random` (`BRANCHES` and `BRANCHES2`), on atan2 at quotients below
// 2^-1021 (`tiny_quotient_args`), and on `SPECIAL` and its pairs, `HARD_CASES`, `HARD_CASES2`
// and `regressions()`. It checks them all three times: with every stage of the fast paths,
// without stage 0 of asin, acos and atan2 (`set_inv_trig_stage0`), where the second stages of asin
// and acos and the first stage of atan2 answer, and without the first stages of atan and atan2
// either (`set_atan_stage1`), where the second stages answer for those too, that of
// `fast_acc_atan2_dir2` among them. `rocq/theories/FastAtan.v`, `rocq/theories/FastAtan2Row.v`
// and `rocq/theories/FastAsin.v` prove it of the fast paths as `Model.v` transcribes them
// (`fast_atan_dir_fma`, `fast_atan2_dir0_fma`, `fast_asin_dir_fma` and the others), on the
// arguments that their hypotheses allow; this test checks the code as compiled, where the entries
// call the copy built with the target feature `fma` in a build with the dispatch, on a CPU that
// has it.
#[test]
fn copies_agree() {
    for (stage0, stage1) in [(true, true), (false, true), (false, false)] {
        set_inv_trig_stage0(stage0);
        set_atan_stage1(stage1);
        // The same arguments in every pass.
        let mut rng = Rng(920);
        for i in [ATAN, ASIN, ACOS] {
            for n in 0..2000 {
                check_copies(i, random_arg(&mut rng, i, n));
            }
        }
        for n in 0..2000 {
            let (y, x) = random_args2(&mut rng, n);
            check2_copies(y, x);
        }
        for (i, a, b) in BRANCHES {
            for n in 0..250 {
                let t = in_range(&mut rng, a, b, n % 2 == 1);
                check_copies(i, random_sign(&mut rng) * t);
            }
        }
        for branch in BRANCHES2 {
            for n in 0..250 {
                let (y, x) = in_branch2(&mut rng, branch, n % 2 == 1);
                check2_copies(y, x);
            }
        }
        for n in 0..2000 {
            let (y, x) = tiny_quotient_args(&mut rng, n);
            check2_copies(y, x);
        }
        // Both signs of each special value, and every pair of them for atan2.
        for x in SPECIAL.into_iter().flat_map(|x| [x, -x]) {
            for i in [ATAN, ASIN, ACOS] {
                check_copies(i, x);
            }
            for y in SPECIAL {
                check2_copies(y, x);
                check2_copies(-y, x);
            }
        }
        // As in `hard_cases`.
        for (i, x) in HARD_CASES {
            check_copies(i, x);
            check_copies(i, -x);
        }
        for (y, x) in HARD_CASES2 {
            check2_copies(y, x);
            check2_copies(-y, x);
        }
        for (name, args) in regressions() {
            if name == "atan2" {
                let (y, x) = args.split_once(", ").unwrap();
                check2_copies(y.parse().unwrap(), x.parse().unwrap());
            } else {
                let i = FUNCTIONS.iter().position(|(n, _)| *n == name).unwrap();
                check_copies(i, args.parse().unwrap());
            }
        }
    }
    set_atan_stage1(true);
    set_inv_trig_stage0(true);
}

// The branches of the fast paths of atan, asin and acos, as (function, a, b) for the arguments x
// with |x| in [a, b) of each, which both signs of x take. atan takes the polynomial at |x|
// itself below about 1/128, where 64 |x| rounds to 0, from `TINY_NEAR` on (the directed rule
// settles |x| below `TINY_HYP`), the table up to 1, and π/2 - atan(1 / |x|) up to `HUGE_ATAN`.
// The second stages of asin and acos take atan(t / √(1 - t^2)) up to `ASIN_S` and
// atan(√(1 - t^2) / t) above it, for t = |x|, and acos takes π/2 - x below `TINY_ASIN`, down to
// 2^-1074, and π - acos t for x < 0. Stage 0 has its own branches (`BRANCHES0`).
const BRANCHES: [(usize, f64, f64); 8] = [
    (ATAN, TINY_NEAR, 1.0 / 128.0),
    (ATAN, 1.0 / 128.0, 1.0),
    (ATAN, 1.0, HUGE_ATAN),
    (ASIN, TINY_ASIN, ASIN_S),
    (ASIN, ASIN_S, 1.0),
    (ACOS, 5e-324, TINY_ASIN),
    (ACOS, TINY_ASIN, ASIN_S),
    (ACOS, ASIN_S, 1.0),
];

// The branches of the fast path of atan2, as (swap, neg, lo, hi) for the arguments (y, x) with
// |y| > |x| if `swap`, x < 0 if `neg`, and q = min(|y|, |x|) / max(|y|, |x|) in [2^lo, 2^hi),
// in each of the four octants that `octant` takes. The core takes q where the exponents of the
// two arguments differ by at most 60, which q >= 2^-59 ensures, and q < 2^-62 ensures that they
// differ by more: there the fast path takes q itself for x > 0 and |y| < |x|, and π/2 ± q or
// π - q otherwise.
const BRANCHES2: [(bool, bool, i32, i32); 8] = [
    (false, false, -59, 0),
    (false, true, -59, 0),
    (true, false, -59, 0),
    (true, true, -59, 0),
    (false, false, -1000, -62),
    (false, true, -1000, -62),
    (true, false, -1000, -62),
    (true, true, -1000, -62),
];

// A random `f64` in [a, b), for 0 < a < b: uniform if `log` is false, and otherwise with an
// exponent uniform over those of [a, b] and a random significand.
fn in_range(rng: &mut Rng, a: f64, b: f64, log: bool) -> f64 {
    let exponent = |x: f64| (x.to_bits() >> 52) as i32 - 1023;
    loop {
        let t = if log {
            log_uniform(rng, exponent(a), exponent(b))
        } else {
            a + (b - a) * (rng.below(1 << 53) as f64 / (1u64 << 53) as f64)
        };
        if a <= t && t < b {
            return t;
        }
    }
}

// A random (y, x) in the branch (swap, neg, lo, hi) of `BRANCHES2`, with a random sign of y: q
// in [2^lo, 2^hi) from `in_range`, and (y, x) from `at_quotient`.
fn in_branch2(rng: &mut Rng, (swap, neg, lo, hi): (bool, bool, i32, i32), log: bool) -> (f64, f64) {
    let q = in_range(rng, pow2(lo), pow2(hi), log);
    at_quotient(rng, swap, neg, q)
}

// A random (y, x) with |y| > |x| if `swap`, x < 0 if `neg` and a random sign of y, at about the
// quotient q in (0, 1] of the lesser magnitude by the greater: d = m 2^e for a random m in [1, 2)
// and an e uniform in [-20, 1000], and q d rounded, which is normal for q >= 2^-1000, as the
// other argument.
fn at_quotient(rng: &mut Rng, swap: bool, neg: bool, q: f64) -> (f64, f64) {
    let d = log_uniform(rng, -20, 1000);
    let (a, b) = if swap { (d, q * d) } else { (q * d, d) };
    (random_sign(rng) * a, if neg { -b } else { b })
}

// atan, asin, acos and atan2 on random arguments of each branch of their fast paths (`BRANCHES`
// and `BRANCHES2`), half uniform over the branch and half of any exponent in it, with either
// sign, against MPFR. Most of the rounding tests pass in each branch. The branches are those of
// the first and second stages, so stage 0 of asin, acos and atan2 is disabled
// (`set_inv_trig_stage0`), as in `fast_path_agrees_with_kernel`.
#[test]
fn fast_range_random() {
    set_inv_trig_stage0(false);
    let mut rng = Rng(911);
    for (i, a, b) in BRANCHES {
        reset_fast_counts();
        for n in 0..2000 {
            let t = in_range(&mut rng, a, b, n % 2 == 1);
            check(i, random_sign(&mut rng) * t);
        }
        let (passed, failed) = fast_counts();
        assert!(
            passed > 100 * failed,
            "{} on [{a:e}, {b:e}): {passed} passed, {failed} failed",
            FUNCTIONS[i].0
        );
    }
    for branch in BRANCHES2 {
        reset_fast_counts();
        for n in 0..2000 {
            let (y, x) = in_branch2(&mut rng, branch, n % 2 == 1);
            check2(y, x);
        }
        let (passed, failed) = fast_counts();
        assert!(
            passed > 100 * failed,
            "atan2 on {branch:?}: {passed} passed, {failed} failed"
        );
    }
    set_inv_trig_stage0(true);
}

// atan, asin, acos and atan2 give the same `f64`s with the first stages of their fast paths, and
// stage 0 of asin, acos and atan2, as with them disabled, and as with the fast paths disabled, and
// agree with MPFR (`check_stages`, `check2_stages`), on random arguments of each branch of their
// fast paths (`BRANCHES` and `BRANCHES2`), half uniform over the branch and half of any exponent
// in it, with either sign, as in `fast_range_random`, and of each set of `COUNT_SETS` and
// `COUNT_SETS2`, the sets of the instruction counts.
#[test]
fn first_stage_random() {
    let mut rng = Rng(1102);
    for (i, a, b) in BRANCHES {
        for n in 0..2000 {
            let t = in_range(&mut rng, a, b, n % 2 == 1);
            check_stages(i, random_sign(&mut rng) * t);
        }
    }
    for branch in BRANCHES2 {
        for n in 0..2000 {
            let (y, x) = in_branch2(&mut rng, branch, n % 2 == 1);
            check2_stages(y, x);
        }
    }
    for (i, set) in COUNT_SETS {
        for _ in 0..2000 {
            check_stages(i, count_arg(&mut rng, i, set));
        }
    }
    for set in COUNT_SETS2 {
        for _ in 0..2000 {
            let (y, x) = count_args2(&mut rng, set);
            check2_stages(y, x);
        }
    }
}

// (h, l, e, err) of the fast path of the function `i` at x, as the function computes them before
// its rounding tests, or `None` where the fast path leaves x to the kernel, for an x that the
// rules leave: atan and asin take |x|, and give the sign of x to the rounding.
fn fast_parts(i: usize, x: f64) -> Option<(f64, f64, i64, f64)> {
    match i {
        ATAN => fast_atan_pos::<HAS_FMA>(x.abs()),
        ASIN => fast_asin_pos::<HAS_FMA>(x.abs()),
        ACOS => fast_acos_val::<HAS_FMA>(x),
        _ => unreachable!(),
    }
}

// The same for atan2 at (y, x), which takes |y| and |x| and gives the sign of y to the rounding.
fn fast_parts2(y: f64, x: f64) -> Option<(f64, f64, i64, f64)> {
    fast_atan2_pos::<HAS_FMA>(y.abs(), x.abs(), x < 0.0)
}

// The parts of the first stage of the fast path of atan at x, as `fast_parts` gives those of the
// second stage: `None` is the second stage's turn. asin and acos have stage 0 (`fast_parts0`) in
// place of a first stage.
fn fast_parts1(i: usize, x: f64) -> Option<(f64, f64, i64, f64)> {
    match i {
        ATAN => fast_atan_pos1::<HAS_FMA>(x.abs()),
        _ => unreachable!(),
    }
}

// The same for atan2 at (y, x), where `Some(None)` sends the result, below 2^-1021, to the kernel.
fn fast_parts1_2(y: f64, x: f64) -> Option<Option<(f64, f64, i64, f64)>> {
    fast_atan2_pos1::<HAS_FMA>(y.abs(), x.abs(), x < 0.0)
}

// The parts of stage 0 of the fast path of asin or acos at x, as `fast_parts` gives those of the
// second stage, for |x| <= 1 (above 1 the index into `ASIN_TABLE` can be out of bounds): `None`
// leaves x to the second stage, which acos does only at 1.
fn fast_parts0(i: usize, x: f64) -> Option<(f64, f64, i64, f64)> {
    match i {
        ASIN => Some(fast_asin_pos0::<HAS_FMA>(x.abs())),
        ACOS => fast_acos_val0::<HAS_FMA>(x),
        _ => unreachable!(),
    }
}

// atan, asin, acos and atan2 next to the edges of the table, of its index, of the reductions and
// of the ranges of their fast paths, both signs of each, where they give the same `f64`s with the
// first stages of the fast paths, and stage 0 of asin, acos and atan2, as with them disabled, with
// the fast path as with it disabled, and as MPFR (`check_stages`, `check2_stages`):
// - atan at the points j/64 of the table, at the ties (2j + 1)/128 of its index, and at their
//   inverses, which π/2 - atan(1 / t) takes, and the 2 `f64`s on each side of them;
// - asin and acos at the t at which t / √(1 - t^2) or √(1 - t^2) / t is one of those points, as
//   the `f64` arithmetic gives them, and the `f64` on each side;
// - atan at `TINY_NEAR`, `TINY_HYP`, 1 and `HUGE_ATAN`, asin and acos at `TINY_ASIN`, 1/2, above
//   which stage 0 takes acos in place of asin, `ASIN_S`, 1/√2, where both quotients are 1, and
//   1, and the 3 `f64`s on each side of them, and acos at 0 and at 2^k for k in [-1074, -28],
//   which π/2 - x takes;
// - asin and acos at the points and ties of the index into `ASIN_TABLE` of `fast_asin_poly`, and
//   the `f64` on each side;
// - atan2, in each quadrant and with y and x swapped, at |y| / |x| at the points and ties of the
//   table, at |y| = |x|, next to the axes, at exponents of |y| and |x| that differ by 59 to 62,
//   where the core stops, for x > 0 at quotients around 2^-1021, below which the results are left
//   to the kernel, and at the arguments of its rules: the zeros, infinities and NaN, the tiny
//   quotients of `rules_at_their_thresholds`, and odd multiples of 2^-1075, the midway quotients
//   of `midpoint_quotient`, and next to them.
// The fast path computes its parts at every argument of atan in [2^-27, 1], whose core has no
// quotient, of acos below 2^-27 and at -1, and of asin at ±1, and not of acos at 1; and for x > 0
// and exponents that differ by more than 60, exactly at the results of at least 2^-1021. So does
// the first stage of atan and atan2, but for atan at the points j/64 for j >= 1, which it leaves
// to the second; and for those exponents it sends the results below 2^-1021 to the kernel
// itself. Stage 0 of asin and acos computes its parts at every argument of asin in [2^-27, 1] and
// of acos in [-1, 1).
#[test]
fn fast_edges() {
    let mut args = vec![];
    for j in 0..=64 {
        let c = f64::from(j) / 64.0;
        let tie = f64::from(2 * j + 1) / 128.0;
        for t in [c, tie, 1.0 / c, 1.0 / tie] {
            if t.is_finite() && t > 0.0 {
                args.extend(around(t, 2).into_iter().map(|x| (ATAN, x)));
            }
        }
        // t / √(1 - t^2) = s for t = s / √(1 + s^2), and √(1 - t^2) / t = s for
        // t = 1 / √(1 + s^2).
        for s in [c, tie] {
            let r = (1.0 + s * s).sqrt();
            for t in [s / r, 1.0 / r] {
                if t > 0.0 && t < 1.0 {
                    for x in around(t, 1) {
                        args.push((ASIN, x));
                        args.push((ACOS, x));
                    }
                }
            }
        }
    }
    for t in [TINY_NEAR, TINY_HYP, 1.0, HUGE_ATAN] {
        args.extend(around(t, 3).into_iter().map(|x| (ATAN, x)));
    }
    for t in [TINY_ASIN, 0.5, ASIN_S, FRAC_1_SQRT_2, 1.0] {
        for x in around(t, 3) {
            args.push((ASIN, x));
            args.push((ACOS, x));
        }
    }
    // The points and ties of the index of `fast_asin_poly`: up to 1/2, the t at which 256 t^2 is
    // j or j + 1/2, as the `f64` arithmetic gives them, and above it, the t = 1 - j/128 and
    // 1 - (2j + 1)/256 at which 64 (2 - 2t) is j or j + 1/2, exactly.
    for j in 0..=64 {
        let (p, tie) = (f64::from(j) / 256.0, f64::from(2 * j + 1) / 512.0);
        let (q, tie2) = (f64::from(j) / 128.0, f64::from(2 * j + 1) / 256.0);
        for t in [p.sqrt(), tie.sqrt(), 1.0 - q, 1.0 - tie2] {
            if t > 0.0 && t < 1.0 {
                for x in around(t, 1) {
                    args.push((ASIN, x));
                    args.push((ACOS, x));
                }
            }
        }
    }
    args.push((ACOS, 0.0));
    args.extend((-1074..=-28).map(|k| (ACOS, pow2(k))));
    for (i, x) in args {
        for x in [x, -x] {
            check_stages(i, x);
            let always = match i {
                ATAN => (TINY_NEAR..=1.0).contains(&x.abs()),
                ASIN => x.abs() == 1.0,
                _ => x.abs() < TINY_ASIN || x == -1.0,
            };
            assert!(
                !always || fast_parts(i, x).is_some(),
                "{}({:e}): no parts",
                FUNCTIONS[i].0,
                x
            );
            // The first stage of atan too, but at the points j/64 of the table for j >= 1, where
            // `fast_atan1` leaves t = c to the core.
            let point = i == ATAN && x.abs() >= 1.0 / 64.0 && (64.0 * x).fract() == 0.0;
            assert!(
                !always || point || i != ATAN || fast_parts1(i, x).is_some(),
                "{}({:e}): no parts of the first stage",
                FUNCTIONS[i].0,
                x
            );
            // Stage 0 of asin and acos, at every argument of asin in [2^-27, 1] and of acos in
            // [-1, 1).
            let always0 = match i {
                ASIN => (TINY_ASIN..=1.0).contains(&x.abs()),
                ACOS => x.abs() <= 1.0 && x != 1.0,
                _ => false,
            };
            assert!(
                !always0 || fast_parts0(i, x).is_some(),
                "{}({:e}): no parts of stage 0",
                FUNCTIONS[i].0,
                x
            );
        }
    }
    assert!(fast_parts(ACOS, 1.0).is_none());
    assert!(fast_parts0(ACOS, 1.0).is_none());

    let mut args2 = vec![];
    // The points and ties of the table, as y / x.
    for j in 1..=64 {
        for (y, x) in [(f64::from(j), 64.0), (f64::from(2 * j - 1), 128.0)] {
            args2.extend(around(y, 1).into_iter().map(|y| (y, x)));
        }
    }
    // |y| = |x|, and next to it.
    for d in [
        1.0,
        3.0,
        0.75,
        pow2(-1000),
        pow2(1000),
        5e-324,
        f64::MIN_POSITIVE,
    ] {
        args2.extend(around(d, 2).into_iter().map(|y| (y, d)));
    }
    args2.push((f64::MAX, f64::MAX));
    args2.push((next_down(f64::MAX), f64::MAX));
    // Next to the axes.
    for t in [5e-324, 1.5e-323, f64::MIN_POSITIVE, pow2(-1000)] {
        for d in [1.0, 3.0, f64::MAX] {
            args2.push((t, d));
        }
    }
    // Exponents that differ by 59 to 62, scaled by powers of 2, which keeps the quotients.
    for n in [
        pow2(-62),
        pow2(-61),
        next_down(pow2(-60)),
        pow2(-60),
        1.5 * pow2(-60),
        next_down(pow2(-59)),
        pow2(-59),
        next_down(pow2(-58)),
    ] {
        for d in [1.0, next_up(1.0), 1.5, next_down(2.0)] {
            for s in [1.0, pow2(-500), pow2(500)] {
                args2.push((n * s, d * s));
            }
        }
    }
    // For x > 0, the quotients y / x = (my / mx) 2^e at the results around 2^-1021, at which the
    // fast path takes y / x itself, `normalize` scales my / mx into [1, 2), by 2 if my < mx,
    // which takes 1 from e, and the rounding tests scale the result back only if it is at least
    // 2^-1021.
    let ms = [1.0, next_up(1.0), 1.25, 1.5, next_down(2.0)];
    for e in -1024..=-1019 {
        for my in ms {
            for mx in ms {
                for k in [2, 30, 500, 1000] {
                    let (y, x) = (my * pow2(e + k), mx * pow2(k));
                    args2.push((y, x));
                    let scaled = e + if my < mx { -1 } else { 0 };
                    assert_eq!(
                        fast_parts2(y, x).is_some(),
                        scaled >= -1021,
                        "atan2({y:e}, {x:e})"
                    );
                    // The first stage owns these quotients: `Some(None)` sends the same
                    // results to the kernel, and the second stage never runs.
                    assert_eq!(
                        fast_parts1_2(y, x).map(|p| p.is_some()),
                        Some(scaled >= -1021),
                        "atan2({y:e}, {x:e}): first stage"
                    );
                }
            }
        }
    }
    // The rules: the zeros, infinities and NaN with each other and with finite values, the tiny
    // quotients, and the midway quotients (2m + 1) 2^-1075, here (2m + 1) 2^(j - 1074) / 2^(j + 1),
    // and next to them.
    for y in SPECIAL {
        for x in SPECIAL {
            args2.push((y, x));
        }
    }
    for q in [around(TINY_NEAR, 3), around(TINY_HYP, 3)].concat() {
        for d in [
            1.0,
            pow2(-1000),
            pow2(1000),
            3.0,
            0.75,
            f64::MAX / 3.0,
            f64::MIN_POSITIVE,
            pow2(-1048),
        ] {
            args2.push((q * d, d));
        }
    }
    for m in [0.0, 1.0, 2.0, 1e6] {
        for j in [0, 1, 30, 52] {
            let y = (2.0 * m + 1.0) * pow2(j - 1074);
            args2.extend(around(pow2(j + 1), 1).into_iter().map(|x| (y, x)));
        }
    }
    for (y, x) in args2 {
        for (sy, sx) in QUADRANTS {
            check2_stages(sy * y, sx * x);
            check2_stages(sx * x, sy * y);
        }
    }
}

// The rounding tests of the fast paths at (h, l, err), as `round_dir_err` and `round_near_err`
// take them: whether the directed tests pass but would fail with 2^6 err in place of err, and
// the same for the test to nearest.
fn narrow((h, l, _, err): (f64, f64, i64, f64)) -> (bool, bool) {
    let wide = 64.0 * err;
    // Half the gap between h and the next `f64` above it, and below it.
    let above = if h >= 1.0 {
        f64::EPSILON / 2.0
    } else {
        f64::EPSILON / 4.0
    };
    let below = if h > 1.0 {
        f64::EPSILON / 2.0
    } else {
        f64::EPSILON / 4.0
    };
    let h_ok = 0.5 < h && h < 2.0;
    (
        h_ok && err < l.abs() && l.abs() <= wide,
        h_ok && l < above - err
            && l > -(below - err)
            && (l >= above - wide || l <= -(below - wide)),
    )
}

// atan, asin, acos and atan2 where a rounding test of their fast paths passes, but would fail
// with 2^6 err in place of the bound err that the fast path returns, as in `hyp_widened` of
// `src/dyadic/exp/tests.rs`: there an error in the bound would show first, so the fast paths
// have to give the same `f64`s as the kernel, and as MPFR. Each branch of `BRANCHES` and
// `BRANCHES2` is sampled until it has 40 narrow passes of the directed tests and 40 of the test
// to nearest, but for the branches of atan2 at which the fast path adds a q below 2^-62 to π/2
// or π, or subtracts it, where the low part stays within 2^-62 of that of π/2 and the tests
// pass by far. A directed test is taken from `TINY_HYP` on for atan.
#[test]
fn widened() {
    let mut rng = Rng(912);
    for (i, a, b) in BRANCHES {
        let (mut dir, mut near, mut n) = (0, 0, 0);
        while dir < 40 || near < 40 {
            n += 1;
            assert!(
                n <= 1_000_000,
                "{} on [{a:e}, {b:e}): {dir} narrow passes of the directed tests and {near} of \
                 the test to nearest in 1000000 arguments",
                FUNCTIONS[i].0
            );
            let x = random_sign(&mut rng) * in_range(&mut rng, a, b, n % 2 == 1);
            let Some(parts) = fast_parts(i, x) else {
                continue;
            };
            let (narrow_dir, narrow_near) = narrow(parts);
            let narrow_dir = narrow_dir && (i != ATAN || x.abs() >= TINY_HYP);
            if !narrow_dir && !narrow_near {
                continue;
            }
            dir += usize::from(narrow_dir);
            near += usize::from(narrow_near);
            check_fast(i, x);
        }
    }
    for branch in BRANCHES2 {
        let (swap, neg, lo, _) = branch;
        if lo < -60 && (swap || neg) {
            continue;
        }
        let (mut dir, mut near, mut n) = (0, 0, 0);
        while dir < 40 || near < 40 {
            n += 1;
            assert!(
                n <= 1_000_000,
                "atan2 on {branch:?}: {dir} narrow passes of the directed tests and {near} of \
                 the test to nearest in 1000000 arguments"
            );
            let (y, x) = in_branch2(&mut rng, branch, n % 2 == 1);
            let Some(parts) = fast_parts2(y, x) else {
                continue;
            };
            let (narrow_dir, narrow_near) = narrow(parts);
            if !narrow_dir && !narrow_near {
                continue;
            }
            dir += usize::from(narrow_dir);
            near += usize::from(narrow_near);
            check2_fast(y, x);
        }
    }
}

// The same for the first stages of the fast paths of atan and atan2, at their parts
// (`fast_parts1`, `fast_parts1_2`): where a rounding test of a first stage passes, but would fail
// with 2^6 err in place of its err, atan and atan2 give the same `f64`s with the first stages as
// with them disabled, as the kernel and as MPFR (`check_stages`, `check2_stages`). The arguments
// that a first stage leaves to the second, or atan2's to the kernel, are skipped. The branches and
// skips are those of `widened`, but for those of asin and acos, which have stage 0 in place of a
// first stage (`widened0`). atan2's branch of the q below 2^-62 for x > 0 and |y| < |x| stays,
// though its first stage answers it with err = `ERR70` too, as the second stage does: the first
// takes q from `fast_quot`, which the second does not.
#[test]
fn widened1() {
    let mut rng = Rng(1103);
    for (i, a, b) in BRANCHES {
        if i != ATAN {
            continue;
        }
        let (mut dir, mut near, mut n) = (0, 0, 0);
        while dir < 40 || near < 40 {
            n += 1;
            assert!(
                n <= 1_000_000,
                "{} on [{a:e}, {b:e}): {dir} narrow passes of the directed tests and {near} of \
                 the test to nearest of the first stage in 1000000 arguments",
                FUNCTIONS[i].0
            );
            let x = random_sign(&mut rng) * in_range(&mut rng, a, b, n % 2 == 1);
            let Some(parts) = fast_parts1(i, x) else {
                continue;
            };
            let (narrow_dir, narrow_near) = narrow(parts);
            let narrow_dir = narrow_dir && (i != ATAN || x.abs() >= TINY_HYP);
            if !narrow_dir && !narrow_near {
                continue;
            }
            dir += usize::from(narrow_dir);
            near += usize::from(narrow_near);
            check_stages(i, x);
        }
    }
    for branch in BRANCHES2 {
        let (swap, neg, lo, _) = branch;
        if lo < -60 && (swap || neg) {
            continue;
        }
        let (mut dir, mut near, mut n) = (0, 0, 0);
        while dir < 40 || near < 40 {
            n += 1;
            assert!(
                n <= 1_000_000,
                "atan2 on {branch:?}: {dir} narrow passes of the directed tests and {near} of \
                 the test to nearest of the first stage in 1000000 arguments"
            );
            let (y, x) = in_branch2(&mut rng, branch, n % 2 == 1);
            let Some(Some(parts)) = fast_parts1_2(y, x) else {
                continue;
            };
            let (narrow_dir, narrow_near) = narrow(parts);
            if !narrow_dir && !narrow_near {
                continue;
            }
            dir += usize::from(narrow_dir);
            near += usize::from(narrow_near);
            check2_stages(y, x);
        }
    }
}

// The branches of stage 0 of asin and acos, as (function, a, b) for the arguments x with |x| in
// [a, b) of each, which both signs of x take: `fast_asin_poly` takes asin t for t = |x| up to 1/2
// and acos t above it, from `TINY_ASIN` on (below it, acos takes π/2 - x, as its second stage
// does). 0.5000000000000001 is the `f64` after 1/2.
const BRANCHES0: [(usize, f64, f64); 4] = [
    (ASIN, TINY_ASIN, 0.5000000000000001),
    (ASIN, 0.5000000000000001, 1.0),
    (ACOS, TINY_ASIN, 0.5000000000000001),
    (ACOS, 0.5000000000000001, 1.0),
];

// A random t in the branch [a, b) of `BRANCHES0`, as `in_range` draws it, but for a branch above
// 1/2 with `log`, where all of [a, b) has one exponent: there 1 - t is log-uniform in
// [2^-53, 1/2), m 2^e for a random m in [1, 2) and an e uniform in [-53, -2], rounded.
fn in_branch0(rng: &mut Rng, a: f64, b: f64, log: bool) -> f64 {
    if log && a > 0.5 {
        1.0 - log_uniform(rng, -53, -2)
    } else {
        in_range(rng, a, b, log)
    }
}

// The same as `widened1` for stage 0 of asin and acos, at its parts (`fast_parts0`), on each
// branch of `BRANCHES0`, half as `in_range` draws it and half log-uniform (`in_branch0`): where a
// rounding test of stage 0 passes, but would fail with 2^6 err in place of its err, `ERR60` or
// `ERR61` by arm, asin and acos give the same `f64`s with every stage as without stage 0, as the
// kernel and as MPFR (`check_stages`).
#[test]
fn widened0() {
    let mut rng = Rng(1290);
    for (i, a, b) in BRANCHES0 {
        let (mut dir, mut near, mut n) = (0, 0, 0);
        while dir < 40 || near < 40 {
            n += 1;
            assert!(
                n <= 1_000_000,
                "{} on [{a:e}, {b:e}): {dir} narrow passes of the directed tests and {near} of \
                 the test to nearest of stage 0 in 1000000 arguments",
                FUNCTIONS[i].0
            );
            let x = random_sign(&mut rng) * in_branch0(&mut rng, a, b, n % 2 == 1);
            let Some(parts) = fast_parts0(i, x) else {
                continue;
            };
            let (narrow_dir, narrow_near) = narrow(parts);
            if !narrow_dir && !narrow_near {
                continue;
            }
            dir += usize::from(narrow_dir);
            near += usize::from(narrow_near);
            check_stages(i, x);
        }
    }
}

// The sets of arguments on which the instruction counts of atan, asin and acos are taken, as
// (function, name), which `count_arg` draws.
const COUNT_SETS: [(usize, &str); 17] = [
    (ATAN, "cal"),
    (ATAN, "u"),
    (ATAN, "lu"),
    (ATAN, "tiny"),
    (ATAN, "big"),
    (ATAN, "w"),
    (ASIN, "cal"),
    (ASIN, "lu"),
    (ASIN, "n1"),
    (ASIN, "tiny"),
    (ASIN, "w"),
    (ACOS, "cal"),
    (ACOS, "lu"),
    (ACOS, "n1"),
    (ACOS, "tiny"),
    (ACOS, "w"),
    (ACOS, "zero"),
];

// The same for atan2, which `count_args2` draws.
const COUNT_SETS2: [&str; 6] = ["cal", "q4", "far", "tq", "w", "sub"];

// A random argument of the function `i` in the set `name` of `COUNT_SETS`: `cal` uniform in
// [-10, 10) for atan and in [-1, 1) for asin and acos, as `u` for atan, and the others with a
// random sign: `lu` of an exponent in [-30, 29] for atan and in [-30, -1] for asin and acos,
// `tiny` in [-26, -9] for atan and asin and in [-60, -28] for acos, `big` in [0, 53] above 1,
// `w` of any exponent, below 1 for asin and acos, `n1` in (1 - 2^-8, 1], and `zero` of an
// exponent in [-1074, -1000], and 0 for about an eighth of them, at random.
fn count_arg(rng: &mut Rng, i: usize, name: &str) -> f64 {
    let u = rng.below(1 << 53) as f64 / (1u64 << 53) as f64;
    let s = random_sign(rng);
    match (i, name) {
        (ATAN, "cal") => -10.0 + 20.0 * u,
        (ATAN, "u") | (_, "cal") => -1.0 + 2.0 * u,
        (ATAN, "lu") => s * log_uniform(rng, -30, 29),
        (_, "lu") => s * log_uniform(rng, -30, -1),
        (ACOS, "tiny") => s * log_uniform(rng, -60, -28),
        (_, "tiny") => s * log_uniform(rng, -26, -9),
        (ATAN, "big") => s * log_uniform(rng, 0, 53).max(next_up(1.0)),
        (ATAN, "w") => s * log_uniform(rng, -1074, 1023),
        (_, "w") => s * log_uniform(rng, -1074, -1),
        (_, "n1") => s * (1.0 - rng.below(1 << 45) as f64 * pow2(-53)),
        (ACOS, "zero") if rng.below(8) == 0 => 0.0,
        (ACOS, "zero") => s * log_uniform(rng, -1074, -1000),
        _ => unreachable!(),
    }
}

// A random (y, x) in the set `name` of `COUNT_SETS2`: `cal` both uniform in [-10, 10), `q4` at a
// uniform angle and a radius of an exponent in [-4, 3], `far` at |y / x| or |x / y| of an
// exponent in [-60, -28], with random signs, `tq` at x in [1, 2) and y / x of an exponent in
// [-80, -28], `w` both of any exponent, with random signs, and `sub` at x > 0 and |y / x| of an
// exponent in [-1030, -1010], about the subnormal results.
fn count_args2(rng: &mut Rng, name: &str) -> (f64, f64) {
    let unit = |rng: &mut Rng| rng.below(1 << 53) as f64 / (1u64 << 53) as f64;
    match name {
        "cal" => (-10.0 + 20.0 * unit(rng), -10.0 + 20.0 * unit(rng)),
        "q4" => {
            let t = 2.0 * PI * unit(rng);
            let r = log_uniform(rng, -4, 3);
            (r * t.sin(), r * t.cos())
        }
        "far" => {
            let b = random_sign(rng) * log_uniform(rng, -10, 9);
            let q = random_sign(rng) * log_uniform(rng, -60, -28);
            if rng.below(2) == 0 {
                (b * q, b)
            } else {
                (b, b * q)
            }
        }
        "tq" => {
            let x = 1.0 + unit(rng);
            (x * log_uniform(rng, -80, -28), x)
        }
        "w" => (
            random_sign(rng) * log_uniform(rng, -1074, 1023),
            random_sign(rng) * log_uniform(rng, -1074, 1023),
        ),
        "sub" => {
            let x = log_uniform(rng, -10, 9);
            (random_sign(rng) * x * log_uniform(rng, -1030, -1010), x)
        }
        _ => unreachable!(),
    }
}

// How the fast paths took the calls of a set in one rounding: `tested` is the number of calls
// that took a rounding test, `first` the number of those whose first stage computed its parts
// and took its test, `passed` of those whose first stage's test passed, and `kernel` of those
// whose tests all failed, which the kernel computes. A call without a test is settled by a rule
// or sent to the kernel before any test.
#[derive(Default)]
struct Stage1Tally {
    calls: usize,
    tested: usize,
    first: usize,
    passed: usize,
    kernel: usize,
}

impl Stage1Tally {
    // Adds a call at `args`, from the tests that `fast_counts` gives after it, as (passed, failed),
    // and whether the first stage computed its parts. A failed first stage records its failure
    // before the second stage records its own test, if it takes one, so the first stage passed
    // iff no test failed, and then it took the only test.
    fn add(&mut self, args: &str, (passed, failed): (usize, usize), first: bool) {
        self.calls += 1;
        if passed + failed == 0 {
            return;
        }
        self.tested += 1;
        if first {
            assert!(
                (failed == 0 && passed == 1) || (failed > 0 && passed + failed <= 2),
                "{args}: {passed} passed and {failed} failed tests after the first stage"
            );
            self.first += 1;
            self.passed += usize::from(failed == 0);
        } else {
            assert!(
                passed + failed == 1,
                "{args}: {passed} passed and {failed} failed tests of the second stage alone"
            );
        }
        self.kernel += usize::from(passed == 0);
    }

    // Prints the tally of the set `name`, and checks that the first stage passed at least 95% of
    // its tests.
    fn check(&self, name: &str) {
        let rate = |n: usize| 100.0 * n as f64 / self.first.max(1) as f64;
        eprintln!(
            "first stage, {name}: {} calls, {} with a rounding test, {} by the first stage, of \
             which {} passed ({:.2}%), {} to the kernel after failed tests",
            self.calls,
            self.tested,
            self.first,
            self.passed,
            rate(self.passed),
            self.kernel
        );
        assert!(
            100 * self.passed >= 95 * self.first,
            "first stage, {name}: {} of {} tests passed",
            self.passed,
            self.first
        );
    }
}

// The roundings of `roundings`, by name.
const MODES: [&str; 3] = ["rd", "ru", "rn"];

// The first stages of the fast paths of atan and atan2 pass at least 95% of their rounding tests
// on each of their sets of `COUNT_SETS` and on each set of `COUNT_SETS2` in each rounding. The
// test prints, for each set and rounding, how many calls took a rounding test and how many of
// those the first stage answered. asin and acos have stage 0 in place of a first stage, which
// `stage0_pass_rates` counts. atan2 has both, so its stage 0, which `atan2_stage0_pass_rates`
// counts, is disabled here (`set_inv_trig_stage0`).
#[test]
fn first_stage_pass_rates() {
    let mut rng = Rng(1101);
    for (i, set) in COUNT_SETS {
        if i != ATAN {
            continue;
        }
        let (name, f) = FUNCTIONS[i];
        let args: Vec<f64> = (0..3000).map(|_| count_arg(&mut rng, i, set)).collect();
        for (mode, mode_name) in MODES.into_iter().enumerate() {
            let mut tally = Stage1Tally::default();
            for &x in &args {
                reset_fast_counts();
                match mode {
                    0 => f(x, false),
                    1 => f(x, true),
                    _ => NEAR[i](x),
                };
                let counts = fast_counts();
                let first = counts != (0, 0) && fast_parts1(i, x).is_some();
                tally.add(&format!("{name}({x:e}) {mode_name}"), counts, first);
            }
            tally.check(&format!("{name} {set} {mode_name}"));
        }
    }
    set_inv_trig_stage0(false);
    for set in COUNT_SETS2 {
        let args: Vec<(f64, f64)> = (0..3000).map(|_| count_args2(&mut rng, set)).collect();
        for (mode, mode_name) in MODES.into_iter().enumerate() {
            let mut tally = Stage1Tally::default();
            for &(y, x) in &args {
                reset_fast_counts();
                match mode {
                    0 => atan2(y, x, false),
                    1 => atan2(y, x, true),
                    _ => atan2_near(y, x),
                };
                let counts = fast_counts();
                let first = counts != (0, 0) && matches!(fast_parts1_2(y, x), Some(Some(_)));
                tally.add(&format!("atan2({y:e}, {x:e}) {mode_name}"), counts, first);
            }
            tally.check(&format!("atan2 {set} {mode_name}"));
        }
    }
    set_inv_trig_stage0(true);
}

// The sets of `atan2_stage0_pass_rates`: `cal` as in `COUNT_SETS2`, `100` with y and x uniform in
// [-100, 100), and `ratio` with x of an exponent in [-100, 99] and |y / x| in about
// [2^-26, 2^26), of an exponent uniform in [-26, 25], with random signs.
const STAGE0_SETS2: [&str; 3] = ["cal", "100", "ratio"];

// A random (y, x) in the set `name` of `STAGE0_SETS2`.
fn stage0_set_args2(rng: &mut Rng, name: &str) -> (f64, f64) {
    let unit = |rng: &mut Rng| rng.below(1 << 53) as f64 / (1u64 << 53) as f64;
    match name {
        "cal" => count_args2(rng, name),
        "100" => (-100.0 + 200.0 * unit(rng), -100.0 + 200.0 * unit(rng)),
        "ratio" => {
            let x = random_sign(rng) * log_uniform(rng, -100, 99);
            (random_sign(rng) * x * log_uniform(rng, -26, 25), x)
        }
        _ => unreachable!(),
    }
}

// Stage 0 of atan2 answers at least 99% of the calls that `row_range` takes on each set of
// `STAGE0_SETS2`, in each rounding. Every such call takes its rounding test first: it returns
// after that test alone iff `fast_atan2_dir0` or `fast_atan2_near0` gives a result there, and
// after a failed one takes only the test of the second stage, not that of the first, so at most 2
// tests in all. The test prints, for each set and rounding, how many calls took the test of stage
// 0 and how many passed.
#[test]
fn atan2_stage0_pass_rates() {
    let mut rng = Rng(2181);
    for set in STAGE0_SETS2 {
        let args: Vec<(f64, f64)> = (0..20_000)
            .map(|_| stage0_set_args2(&mut rng, set))
            .collect();
        for (mode, mode_name) in MODES.into_iter().enumerate() {
            let (mut tested, mut answered) = (0, 0);
            for &(y, x) in &args {
                reset_fast_counts();
                let stage0 = match mode {
                    0 => fast_atan2_dir0::<HAS_FMA>(y, x, false),
                    1 => fast_atan2_dir0::<HAS_FMA>(y, x, true),
                    _ => fast_atan2_near0::<HAS_FMA>(y, x),
                };
                let what = format!("atan2({y:e}, {x:e}) {mode_name}");
                let in_range = row_range(y.abs(), x.abs());
                assert_eq!(stage0.is_some(), in_range, "{what}: stage 0 took the call");
                let Some(stage0) = stage0 else { continue };
                let first = (usize::from(stage0.is_some()), usize::from(stage0.is_none()));
                assert_eq!(fast_counts(), first, "{what}: the tests of stage 0 alone");
                reset_fast_counts();
                match mode {
                    0 => atan2(y, x, false),
                    1 => atan2(y, x, true),
                    _ => atan2_near(y, x),
                };
                let (passed, failed) = fast_counts();
                assert!(
                    if stage0.is_some() {
                        (passed, failed) == (1, 0)
                    } else {
                        failed >= 1 && passed + failed == 2
                    },
                    "{what}: {passed} passed and {failed} failed tests, where stage 0 alone gave \
                     {stage0:?}"
                );
                tested += 1;
                answered += usize::from(stage0.is_some());
            }
            eprintln!(
                "stage 0, atan2 {set} {mode_name}: {} calls, {tested} with its test, {answered} \
                 answered ({:.2}%)",
                args.len(),
                100.0 * answered as f64 / tested as f64
            );
            assert!(
                100 * tested >= 99 * args.len(),
                "stage 0, atan2 {set} {mode_name}: it took {tested} of {} calls",
                args.len()
            );
            assert!(
                100 * answered >= 99 * tested,
                "stage 0, atan2 {set} {mode_name}: {answered} of {tested} tests passed"
            );
        }
    }
}

// Checks stage 0 of atan2 at (y, x), y and x with either sign, in range or not: atan2 gives the
// same `f64`s, in both directions and to nearest, with stage 0 (`atan2_dir_with` and
// `atan2_near_with`) as by the rules and the other stages alone (`atan2_dir_rest` and
// `atan2_near_rest`), in the copies without an FMA and with one, and `check2_stages`, which
// compares them with the kernel and with MPFR, and `check2_copies` hold.
fn check2_stage0(y: f64, x: f64) {
    fn rest<const FMA: bool>(y: f64, x: f64) -> [f64; 3] {
        [
            atan2_dir_rest::<FMA, false>(y, x),
            atan2_dir_rest::<FMA, true>(y, x),
            atan2_near_rest::<FMA>(y, x),
        ]
    }
    let with = [bodies2::<false>(y, x), bodies2::<true>(y, x)];
    let without = [rest::<false>(y, x), rest::<true>(y, x)];
    let bits = |a: [[f64; 3]; 2]| a.map(|r| r.map(f64::to_bits));
    assert!(
        bits(with) == bits(without),
        "atan2({y:e}, {x:e}): {with:?} with stage 0 != {without:?} without it"
    );
    check2_stages(y, x);
    check2_copies(y, x);
}

// Whether 2^-256 <= a, b < 2^256 and 2^-27 < a / b < 2^27, as the comment on `row_range` says,
// for a and b that are not negative, or NaN. The products are exact for a and b in the first
// range.
fn in_row_range(a: f64, b: f64) -> bool {
    let range = pow2(-256)..pow2(256);
    range.contains(&a) && range.contains(&b) && a * pow2(27) > b && b * pow2(27) > a
}

// A random (y, x) that `row_range` takes: the greater magnitude of any exponent in [-256, 255],
// the quotient of the lesser by it of any exponent in [-27, -1], y or x the greater, and random
// signs.
fn row_args2(rng: &mut Rng) -> (f64, f64) {
    loop {
        let d = log_uniform(rng, -256, 255);
        let n = d * log_uniform(rng, -27, -1);
        let (y, x) = if rng.below(2) == 0 { (n, d) } else { (d, n) };
        if in_row_range(y, x) {
            return (random_sign(rng) * y, random_sign(rng) * x);
        }
    }
}

// The (y, x), y and x above 0, at the edges of the range of stage 0 of atan2, on both sides:
// - |y| and |x| next to 2^-256 and 2^256, with each other, and each with the other at quotients
//   from 2^-26 to 2^26;
// - y / x at 2^±27 and next to it, for x a power of 2, where y / x is exact, and for others;
// - |y| = |x|, and next to it.
fn row_edges() -> Vec<(f64, f64)> {
    let mut args = vec![];
    let ends = [around(pow2(-256), 2), around(pow2(256), 2)].concat();
    for &a in &ends {
        args.extend(ends.iter().map(|&b| (a, b)));
        for q in [pow2(-26), 0.3, 1.0, 2.7, pow2(26)] {
            args.extend([(a, a * q), (a * q, a)]);
        }
    }
    for d in [
        1.0,
        next_up(1.0),
        1.5,
        PI,
        next_down(2.0),
        pow2(-229),
        pow2(-220),
        pow2(228),
        pow2(200),
    ] {
        for n in around(d * pow2(-27), 3) {
            args.extend([(n, d), (d, n)]);
        }
        for n in around(d, 3) {
            args.extend([(n, d), (d, n)]);
        }
    }
    args
}

// `row_range` is what the comment on it says (`in_row_range`), at the edges of the range
// (`row_edges`), at the pairs of the magnitudes of `SPECIAL`, at random arguments in the range
// (`row_args2`), and at random ones of any exponent.
#[test]
fn row_range_is_its_definition() {
    let check = |a: f64, b: f64| {
        assert_eq!(
            row_range(a, b),
            in_row_range(a, b),
            "row_range({a:e}, {b:e})"
        );
    };
    let edges = row_edges();
    assert!(edges.iter().any(|&(y, x)| row_range(y, x)));
    assert!(edges.iter().any(|&(y, x)| !row_range(y, x)));
    for (y, x) in edges {
        check(y, x);
    }
    for y in SPECIAL {
        for x in SPECIAL {
            check(y, x);
        }
    }
    let mut rng = Rng(2182);
    for _ in 0..20_000 {
        let (y, x) = row_args2(&mut rng);
        assert!(row_range(y.abs(), x.abs()));
        let a = log_uniform(&mut rng, -300, 300);
        check(a, a * log_uniform(&mut rng, -30, 30));
        check(a, log_uniform(&mut rng, -1074, 1023));
    }
}

// Stage 0 of atan2 agrees with the path without it, with the kernel and with MPFR
// (`check2_stage0`): on random arguments in its range (`row_args2`), at the edges of the range
// (`row_edges`) and at quotients at the points i / 128 of `ATAN_ROW_TABLE`, at the ties
// (2i + 1) / 256 of its index, and next to them, all three in every octant, and at
// `HARD_CASES2`, with both signs of y.
#[test]
fn atan2_stage0_agrees() {
    let mut rng = Rng(2183);
    for _ in 0..10_000 {
        let (y, x) = row_args2(&mut rng);
        check2_stage0(y, x);
    }
    let mut args = row_edges();
    for j in 1..=256 {
        // j / 256 is a point for even j and a tie for odd j. It is exact at d = 256, and rounded
        // at a random d.
        let d = log_uniform(&mut rng, -200, 200);
        for (n, d) in [(f64::from(j), 256.0), (f64::from(j) / 256.0 * d, d)] {
            args.extend(around(n, 1).into_iter().map(|n| (n, d)));
        }
    }
    for (n, d) in args {
        for (sy, sx) in QUADRANTS {
            check2_stage0(sy * n, sx * d);
            check2_stage0(sy * d, sx * n);
        }
    }
    for (y, x) in HARD_CASES2 {
        check2_stage0(y, x);
        check2_stage0(-y, x);
    }
}

// The sets of `stage0_pass_rates`, as (name, a, b): `u` is x uniform in [-1, 1), and the others x
// with a random sign and 1 - |x| in [a, b), half uniform and half of any exponent in it
// (`in_range`): the decades of 1 - |x| into which 95.6% of the arguments of solidcore's acos
// calls fall, by a sample of one call in 10,000 (fushimi issue #2).
const STAGE0_SETS: [(&str, f64, f64); 6] = [
    ("u", -1.0, 1.0),
    ("1e-1", 1e-1, 1.0),
    ("1e-2", 1e-2, 1e-1),
    ("1e-3", 1e-3, 1e-2),
    ("1e-4", 1e-4, 1e-3),
    ("1e-5", 1e-5, 1e-4),
];

// Stage 0 of asin answers at least 98% of the calls on each set of `STAGE0_SETS`, in each
// rounding, and that of acos at least 99%, as its arms from π/2 and π test with `ERR61`
// (`octant0e`): at 10d9a80e, with `ERR60` on them, it answered 98.83% of `u` to nearest. Stage 0
// takes the first rounding test of every call that has its parts (`fast_parts0`), so it answers
// a call iff that call took one test, which passed. The test prints, for each function, set and
// rounding, how many calls took the test and how many passed.
#[test]
fn stage0_pass_rates() {
    let mut rng = Rng(1291);
    for i in [ASIN, ACOS] {
        let (name, f) = FUNCTIONS[i];
        for (set, a, b) in STAGE0_SETS {
            let args: Vec<f64> = (0..3000)
                .map(|n| {
                    if set == "u" {
                        a + (b - a) * (rng.below(1 << 53) as f64 / (1u64 << 53) as f64)
                    } else {
                        random_sign(&mut rng) * (1.0 - in_range(&mut rng, a, b, n % 2 == 1))
                    }
                })
                .collect();
            for (mode, mode_name) in MODES.into_iter().enumerate() {
                let (mut tested, mut passed) = (0, 0);
                for &x in &args {
                    reset_fast_counts();
                    match mode {
                        0 => f(x, false),
                        1 => f(x, true),
                        _ => NEAR[i](x),
                    };
                    let counts = fast_counts();
                    if counts != (0, 0) && fast_parts0(i, x).is_some() {
                        tested += 1;
                        passed += usize::from(counts == (1, 0));
                    }
                }
                let calls = args.len();
                eprintln!(
                    "stage 0, {name} {set} {mode_name}: {calls} calls, {tested} with its test, \
                     {passed} answered ({:.2}%)",
                    100.0 * passed as f64 / calls as f64
                );
                let floor = if i == ACOS { 99 } else { 98 };
                assert!(
                    100 * passed >= floor * calls,
                    "stage 0, {name} {set} {mode_name}: {passed} of {calls} calls answered"
                );
            }
        }
    }
}

// `pair_dyadic` of the accurate stage (`src/dyadic/atan/acc.rs`) gives what `round::<2>` gives
// for the same number and rounding, of both signs and in both directions: at 0, at each power of
// 2 below 2^256 and each pair of all ones, where rounding up carries, and at random pairs of
// every bit length.
#[test]
fn pair_dyadic_rounds() {
    let mut rng = Rng(209);
    let mut pairs: Vec<(u128, u128)> = vec![(0, 0)];
    for k in 0..256 {
        // 2^k, and 2^(k + 1) - 1.
        if k < 128 {
            pairs.push((0, 1 << k));
            pairs.push((0, u128::MAX >> (127 - k)));
        } else {
            pairs.push((1 << (k - 128), 0));
            pairs.push((u128::MAX >> (255 - k), u128::MAX));
        }
    }
    for _ in 0..100_000 {
        let mut half = || u128::from(rng.next()) << 64 | u128::from(rng.next());
        let (hi, lo) = (half(), half());
        // (hi, lo) shifted right by s bits, for s from 0 to 255.
        let s = rng.below(256) as u32;
        pairs.push(if s >= 128 {
            (0, hi >> (s - 128))
        } else if s > 0 {
            (hi >> s, hi << (128 - s) | lo >> s)
        } else {
            (hi, lo)
        });
    }
    for p in pairs {
        for neg in [false, true] {
            for up in [false, true] {
                assert!(
                    acc::pair_dyadic_is_round(neg, p, up),
                    "pair_dyadic({neg}, {p:?}, {up}) is not round::<2>'s"
                );
            }
        }
    }
}

#[cfg(all(
    target_pointer_width = "64",
    any(target_os = "linux", target_os = "macos")
))]
mod mpfr {
    use super::super::acc::check_failures;
    use super::super::acc_table::{ACC_ATAN, ACC_PIO2};
    use super::*;
    use crate::{
        dyadic::{consts::PI, reset_ziv_level, wide::mul_wide, ziv_level},
        mpfr_calls::mpfr::*,
    };
    use rug::{
        float::{Constant, Round},
        Float,
    };

    type Mpfr = fn(f64) -> f64;

    const MPFR: [(Mpfr, Mpfr); 3] = [(atan_rd, atan_ru), (asin_rd, asin_ru), (acos_rd, acos_ru)];

    fn same(a: f64, b: f64) -> bool {
        a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
    }

    // `lo` and `hi`, which the function `i` gave at `x`, are MPFR's roundings, or NaN where
    // MPFR gives NaN.
    pub(super) fn check(i: usize, x: f64, lo: f64, hi: f64) {
        let (want_lo, want_hi) = (MPFR[i].0(x), MPFR[i].1(x));
        assert!(
            same(lo, want_lo) && same(hi, want_hi),
            "{}({:e}): ({:e}, {:e}) != MPFR's ({:e}, {:e})",
            FUNCTIONS[i].0,
            x,
            lo,
            hi,
            want_lo,
            want_hi
        );
    }

    // The same for atan2 at (y, x), against `atan2_rd(y, x)` and `atan2_ru(y, x)`, whose first
    // argument is y, as for `mpfr_atan2`.
    pub(super) fn check2(y: f64, x: f64, lo: f64, hi: f64) {
        let (want_lo, want_hi) = (atan2_rd(y, x), atan2_ru(y, x));
        assert!(
            same(lo, want_lo) && same(hi, want_hi),
            "atan2({:e}, {:e}): ({:e}, {:e}) != MPFR's ({:e}, {:e})",
            y,
            x,
            lo,
            hi,
            want_lo,
            want_hi
        );
    }

    const MPFR_NEAR: [Mpfr; 3] = [atan_rn, asin_rn, acos_rn];

    // `near`, which the function `i` gave at `x` rounded to nearest, is MPFR's rounding to
    // nearest, or NaN where MPFR gives NaN.
    pub(super) fn check_near(i: usize, x: f64, near: f64) {
        let want = MPFR_NEAR[i](x);
        assert!(
            same(near, want),
            "{}({:e}): {:e} to nearest != MPFR's {:e}",
            FUNCTIONS[i].0,
            x,
            near,
            want
        );
    }

    // The same for atan2 at (y, x), against `atan2_rn(y, x)`, whose first argument is y, as for
    // `mpfr_atan2`.
    pub(super) fn check2_near(y: f64, x: f64, near: f64) {
        let want = atan2_rn(y, x);
        assert!(
            same(near, want),
            "atan2({:e}, {:e}): {:e} to nearest != MPFR's {:e}",
            y,
            x,
            near,
            want
        );
    }

    // The highest level, in limbs, at which `ziv_near` returned in `atan2_near(y, x)`, as
    // `ziv_level` gives it: 0 where a rule settled it. `ziv_level` has the `cfg` of this module.
    pub(super) fn near_level2(y: f64, x: f64) -> usize {
        reset_ziv_level();
        atan2_near(y, x);
        ziv_level().0
    }

    // The function `i` at `x`, toward +∞ if `up` is `Some(true)`, toward -∞ if it is
    // `Some(false)` and to nearest if it is `None`, with the levels that `ziv` and `ziv_near`
    // used in it, `(level, failed)` as `ziv_level` gives them: level 0 where a rule or the fast
    // path settled it.
    fn with_level(i: usize, x: f64, up: Option<bool>) -> (f64, (usize, usize)) {
        reset_ziv_level();
        let r = match up {
            Some(up) => FUNCTIONS[i].1(x, up),
            None => NEAR[i](x),
        };
        (r, ziv_level())
    }

    // The same for atan2 at (y, x).
    fn with_level2(y: f64, x: f64, up: Option<bool>) -> (f64, (usize, usize)) {
        reset_ziv_level();
        let r = match up {
            Some(up) => atan2(y, x, up),
            None => atan2_near(y, x),
        };
        (r, ziv_level())
    }

    // The roundings that a case "to nearest" or "in the directions" takes, as `with_level` and
    // `with_level2` take them.
    fn roundings(near: bool) -> &'static [Option<bool>] {
        if near {
            &[None]
        } else {
            &[Some(false), Some(true)]
        }
    }

    // One argument per call of `ziv` and `ziv_near` in atan, asin and acos, each of which starts
    // at 2 limbs there, as (function, to nearest, x): for each function, one at which its fast
    // path fails in both directions, so that it reaches `ziv` in both, and one at which it fails
    // to nearest, so that it reaches `ziv_near`. Each is, of the arguments of that function in
    // `src/cr/tests/mpfr/hard_cases.wc` at which it reaches that call and the test at 2 limbs
    // passes, with and without an FMA, the one with the highest h, the hardness that its
    // comment there gives.
    const START_2_CASES: [(usize, bool, f64); 6] = [
        (ATAN, false, 8.940696716310023e-7),  // h=126
        (ATAN, true, 2.7702853127535985e0),   // h=116
        (ASIN, false, 1.7881393432608611e-6), // h=126
        (ASIN, true, 1.0763481001671434e-4),  // h=111
        (ACOS, false, 9.717008771394217e-4),  // h=115
        (ACOS, true, 8.298723566019295e-2),   // h=111
    ];

    // Each argument of `START_2_CASES` reaches its call of `ziv` or `ziv_near`, which starts at
    // 2 limbs, and the first test that it makes passes: `ziv_level` gives (2, 0). With a start at
    // 1 limb it gave (2, 1), as the test at 1 limb failed, with and without an FMA. The
    // function gives MPFR's roundings there, in both directions and to nearest (`check`).
    #[test]
    fn hard_cases_start_at_2() {
        // With the accurate stage off, which settles some of these before `ziv`.
        set_inv_trig_acc(false);
        for (i, near, x) in START_2_CASES {
            for &up in roundings(near) {
                let (_, level) = with_level(i, x, up);
                assert!(
                    level == (2, 0),
                    "{}({x:e}), up = {up:?}: `ziv` at level {} after {} failed tests, not at \
                     2 after none",
                    FUNCTIONS[i].0,
                    level.0,
                    level.1
                );
            }
            super::check(i, x);
        }
    }

    // Arguments of atan2 in `src/cr/tests/mpfr/hard_cases.wc`, as (y, x, to nearest, the
    // levels that `ziv_level` gives there, with and without an FMA), at which atan2, with its
    // accurate stage off, reaches `ziv` or `ziv_near`, which start at 1 limb (the comment above
    // `acos_start` in `src/dyadic/atan.rs`): each returns at 2^k limbs after k failed tests.
    const ATAN2_START_CASES: [(f64, f64, bool, (usize, usize)); 6] = [
        // The test at 1 limb fails, and that at 2 passes. Of the arguments there at which atan2
        // reaches `ziv_near` and |y| / x is at least 2^-1021, the one whose test at 2 limbs
        // passes (h=71): the others need 4 limbs. With a start at 2 limbs it gave (2, 0).
        (-3.807414545556393e-38, 1.0709840812221617e-35, true, (2, 1)),
        // The tests at 1 and 2 limbs fail, and that at 4 passes. Of the arguments there at
        // which atan2 reaches `ziv` in both directions and |y| / x is at least 2^-1021, all of
        // which return at 4 limbs, the one with the highest h (h=148) whose result lies nearest
        // an `f64`. With a start at 2 limbs it gave (4, 1).
        (4.130752478399212e15, 4.554893044143375e15, false, (4, 2)),
        // x > 0 and |y| / x is below 2^-1021, so that the fast path returns `None` without a
        // test, and the test at 1 limb passes in all three roundings.
        (-1.5046327690525283e-36, 4.646927838993072e282, true, (1, 0)),
        (
            -1.5046327690525283e-36,
            4.646927838993072e282,
            false,
            (1, 0),
        ),
        // The same, but to nearest the test at 1 limb fails and that at 2 passes.
        (2.1519593904791226e-283, 9.671406556917032e24, true, (2, 1)),
        (2.1519593904791226e-283, 9.671406556917032e24, false, (1, 0)),
    ];

    // atan2 starts `ziv` and `ziv_near` at 1 limb, so that at each argument of
    // `ATAN2_START_CASES` it returns at the level that the case gives, 2^k limbs after k failed
    // tests, and gives MPFR's roundings there (`check2`).
    #[test]
    fn atan2_hard_cases_start() {
        // With the accurate stages off, as in `hard_cases_start_at_2`: that of atan2
        // (`src/dyadic/atan/acc_atan2.rs`) settles the first two cases before `ziv` and
        // `ziv_near` (`ACC2_PINS`), and the others go past it.
        set_inv_trig_acc(false);
        for (y, x, near, want) in ATAN2_START_CASES {
            assert_eq!(
                want.0,
                1 << want.1,
                "atan2({y:e}, {x:e}): the levels of the case are not those of a start at 1 limb"
            );
            for &up in roundings(near) {
                let (_, level) = with_level2(y, x, up);
                assert!(
                    level == want,
                    "atan2({y:e}, {x:e}), up = {up:?}: `ziv` at level {} after {} failed \
                     tests, not at {} after {}",
                    level.0,
                    level.1,
                    want.0,
                    want.1
                );
            }
            super::check2(y, x);
        }
    }

    // Stage 0 of atan2 agrees with the path without it, with the kernel and with MPFR at
    // `ATAN2_START_CASES` too (`check2_stage0`), in every quadrant: it takes the first two, whose
    // rounding tests fail, and none of the others, whose |y / x| is below 2^-1021.
    #[test]
    fn atan2_stage0_start_cases() {
        for (y, x, near, _) in ATAN2_START_CASES {
            let taken = [
                fast_atan2_dir0::<HAS_FMA>(y, x, false),
                fast_atan2_dir0::<HAS_FMA>(y, x, true),
                fast_atan2_near0::<HAS_FMA>(y, x),
            ];
            let tiny = (y / x).abs() < pow2(-1021);
            for r in if near { &taken[2..] } else { &taken[..2] } {
                assert_eq!(
                    *r,
                    if tiny { None } else { Some(None) },
                    "stage 0 of atan2({y:e}, {x:e}), to nearest: {near}"
                );
            }
            for (sy, sx) in QUADRANTS {
                check2_stage0(sy * y, sx * x);
            }
        }
    }

    // acos 1 = 0, at which the fast path returns `None` without a test, reaches `ziv` and
    // `ziv_near`, which start at 1 limb there (`acos_start`), and the exact enclosure [0, 0]
    // settles it at that level in all three roundings.
    #[test]
    fn acos_one_starts_at_1() {
        // With the accurate stage off, as in `hard_cases_start_at_2`: it declines at x = 1.
        set_inv_trig_acc(false);
        for up in [Some(false), Some(true), None] {
            let (r, level) = with_level(ACOS, 1.0, up);
            assert!(
                r.to_bits() == 0 && level == (1, 0),
                "acos(1), up = {up:?}: {r:e} at level {} after {} failed tests, not +0 at 1 \
                 after none",
                level.0,
                level.1
            );
        }
    }

    // `PI` is floor(π 2^4222): the floors of π 2^4222 rounded down and up to 4,300 bits are
    // equal, so they are that of π 2^4222.
    #[test]
    fn pi_table() {
        use rug::integer::Order;
        let floor = |r| {
            let (f, _) = Float::with_val_round(4300, Constant::Pi, r);
            (f << 4222u32).to_integer_round(Round::Down).unwrap().0
        };
        let t = floor(Round::Down);
        assert_eq!(t, floor(Round::Up));
        assert_eq!(t.significant_bits(), 4224);
        let mut limbs = [0; 66];
        t.write_digits(&mut limbs, Order::Lsf);
        let rows: String = limbs
            .iter()
            .map(|l| {
                let h = format!("{:016x}", l);
                format!(
                    "    0x{}_{}_{}_{},\n",
                    &h[..4],
                    &h[4..8],
                    &h[8..12],
                    &h[12..]
                )
            })
            .collect();
        assert!(limbs == PI, "PI should be\n{}", rows);
    }

    // The precision of the values that the table and the constants of the fast path are checked
    // against, far above that of the bounds checked.
    const PREC: u32 = 300;

    // `pair` is the bits of [h, l] with h = RN(v), l = RN(v - h) and |h + l - v| <= 2^n.
    fn check_pair(name: &str, pair: [u64; 2], v: &Float, n: i32) {
        let (h, l) = (f64::from_bits(pair[0]), f64::from_bits(pair[1]));
        assert_eq!(h.to_bits(), v.to_f64().to_bits(), "{name}: {h:e} != RN(v)");
        let rest = Float::with_val(PREC, v - h);
        let mut err = Float::with_val(PREC, &rest - l);
        err.abs_mut();
        assert!(
            l.to_bits() == rest.to_f64().to_bits() && err <= pow2(n),
            "{name}: {l:e} != RN(v - h) = {:e}, or |h + l - v| = {:e} is above 2^{n}",
            rest.to_f64(),
            err.to_f64()
        );
    }

    // The table and the constants of the fast path of `atan.rs` are what the comments on them
    // say, with the bounds that `fast_atan_table_correct`, `fast_pio2_correct` and
    // `fast_atan_consts` in `rocq/theories/FastAtanTables.v` prove (the last with 2^-109 for
    // `A3`, below the 2^-108 of its comment).
    #[test]
    fn fast_atan_table_and_constants() {
        // Entry 0 is never read.
        assert_eq!(ATAN_TABLE[0], [0, 0], "ATAN_TABLE[0]");
        for (i, &pair) in ATAN_TABLE.iter().enumerate().skip(1) {
            let name = format!("ATAN_TABLE[{i}]");
            // atan(i / 64), with i / 64 exact.
            let mut v = Float::with_val(PREC, u32::try_from(i).unwrap());
            v /= 64;
            v.atan_mut();
            check_pair(&name, pair, &v, -104);
            // 2^-7 <= h <= 4/5 and |l| <= 2^-53 h, as `fast_atan_table_correct` states. h is at
            // most RN(π/4), and so below 4/5.
            let (h, l) = (f64::from_bits(pair[0]), f64::from_bits(pair[1]));
            assert!(
                pow2(-7) <= h && h <= std::f64::consts::FRAC_PI_4 && l.abs() <= pow2(-53) * h,
                "{name}: [{h:e}, {l:e}]"
            );
        }
        let pio2 = Float::with_val(PREC, Constant::Pi) / 2;
        check_pair("PIO2", PIO2, &pio2, -107);
        check_pair("A3", A3, &Float::with_val(PREC, 3).recip(), -108);
        for (name, a, n) in [
            ("A5", A5, 5),
            ("A7", A7, 7),
            ("A9", A9, 9),
            ("A11", A11, 11),
        ] {
            let want = Float::with_val(PREC, n).recip().to_f64();
            assert_eq!(
                a,
                want.to_bits(),
                "{name}: {:e} != RN(1/{n}) = {want:e}",
                f64::from_bits(a)
            );
        }
    }

    // The bounds that `pi_bounds` gives for k = 1/4, 1/2, 3/4 and 1 are k π rounded toward -∞
    // and toward +∞, and the first is also k π rounded to nearest, as the comment on them says.
    // It is `FRAC_PI_4`, `FRAC_PI_2` and the `f64` `PI` of `std` for k = 1/4, 1/2 and 1, and
    // k π lies 0.28 of an ulp above it for those k, and 0.21 for k = 3/4, to 2 decimals.
    #[test]
    fn pi_bounds_are_roundings() {
        let consts = [
            (
                "PI_QUARTER",
                0.25,
                PI_QUARTER,
                Some(std::f64::consts::FRAC_PI_4),
                28.0,
            ),
            (
                "PI_HALF",
                0.5,
                PI_HALF,
                Some(std::f64::consts::FRAC_PI_2),
                28.0,
            ),
            ("PI_THREE_QUARTERS", 0.75, PI_THREE_QUARTERS, None, 21.0),
            ("PI_ONE", 1.0, PI_ONE, Some(std::f64::consts::PI), 28.0),
        ];
        for (name, k, bits, named, hundredths) in consts {
            assert_eq!(pi_bounds(k), Some(bits), "pi_bounds({k})");
            // k π to `PREC` bits.
            let v = Float::with_val(PREC, Constant::Pi) * k;
            let (lo, hi) = (f64::from_bits(bits[0]), f64::from_bits(bits[1]));
            assert_eq!(
                bits,
                [
                    v.to_f64_round(Round::Down).to_bits(),
                    v.to_f64_round(Round::Up).to_bits()
                ],
                "{name}: [{lo:e}, {hi:e}] != [RD({k} π), RU({k} π)]"
            );
            assert_eq!(bits[0], v.to_f64().to_bits(), "{name}: {lo:e} != RN({k} π)");
            if let Some(named) = named {
                assert_eq!(bits[0], named.to_bits(), "{name}: {lo:e} != {named:e}");
            }
            // (k π - lo) / (hi - lo), with hi - lo, an ulp, exact.
            let above = (Float::with_val(PREC, &v - lo) / (hi - lo)).to_f64();
            assert_eq!(
                (above * 100.0).round(),
                hundredths,
                "{name}: k π lies {above} of an ulp above {lo:e}"
            );
        }
    }

    // The Taylor coefficients c_0, ..., c_deg at s_j = j / 256 of the sum of the first `terms`
    // terms of F(s) = asin(√s) / √s = Σ a_n s^n, exactly: c_k = Σ a_n C(n, k) s_j^(n - k) over
    // k <= n < `terms`, with a_n = b_n / (2n + 1), b_0 = 1 and b_{n+1} = b_n (2n + 1) / (2n + 2).
    fn asin_shifted(j: u32, terms: u32, deg: u32) -> Vec<rug::Rational> {
        use rug::{Integer, Rational};
        let s = Rational::from((j, 256));
        let mut a = Vec::new();
        let mut b = Rational::from(1);
        for n in 0..terms {
            a.push(Rational::from(&b / (2 * n + 1)));
            b *= Rational::from((2 * n + 1, 2 * n + 2));
        }
        (0..=deg)
            .map(|k| {
                // Horner in s_j over n from terms - 1 down to k.
                let mut c = Rational::new();
                for n in (k..terms).rev() {
                    let binom = Integer::from(Integer::binomial_u(n, k));
                    c = c * &s + Rational::from(&a[n as usize] * binom);
                }
                c
            })
            .collect()
    }

    // `ASIN_TABLE[j]` as the comment on it says: [c0h, c0l, c1, ..., c6] with c0h = RN(c_0),
    // c0l = RN(c_0 - c0h) and the others RN(c_k), for the Taylor coefficients c_k of F at
    // j / 256, summed to 400 terms, past which the terms are below 2^-700 at 1/4.
    fn asin_entry(j: u32, deg: u32) -> Vec<u64> {
        let c = asin_shifted(j, 400, deg);
        let rn = |r: &rug::Rational| Float::with_val(53, r).to_f64();
        let c0h = rn(&c[0]);
        let c0l = rn(&(&c[0] - rug::Rational::from_f64(c0h).unwrap()));
        let mut e = vec![c0h.to_bits(), c0l.to_bits()];
        e.extend(c[1..].iter().map(|ck| rn(ck).to_bits()));
        e
    }

    // max over j of Σ_k |E_k| R^k, for R = 2^-9 + 2^-55, a bound on |τ|, and E_k the Taylor
    // coefficients at j / 256 of the sum of the first 34 terms of F less the polynomial of
    // `table[j]`, (c0h + c0l) + c1 τ + ... + c6 τ^6: the bound that
    // `rocq/theories/FastAsinTable.v` proves (`asin_table_close`) for `ASIN_TABLE`.
    fn asin_table_bound(table: &[Vec<u64>]) -> Float {
        let r = rug::Rational::from(((1u64 << 46) + 1, 1u64 << 55));
        let mut max = Float::with_val(PREC, 0);
        for (j, entry) in (0u32..).zip(table.iter()) {
            let c = asin_shifted(j, 34, 33);
            let t: Vec<_> = entry
                .iter()
                .map(|&b| rug::Rational::from_f64(f64::from_bits(b)).unwrap())
                .collect();
            let mut sum = rug::Rational::new();
            let mut rk = rug::Rational::from(1);
            for (k, ck) in c.iter().enumerate() {
                let tk = match k {
                    0 => rug::Rational::from(&t[0] + &t[1]),
                    _ if k + 1 < t.len() => t[k + 1].clone(),
                    _ => rug::Rational::new(),
                };
                sum += (ck - tk).abs() * &rk;
                rk *= &r;
            }
            let sum = Float::with_val(PREC, &sum);
            if sum > max {
                max = sum;
            }
        }
        max
    }

    // The text of `src/dyadic/atan/asin_table.rs` with the rows `rows`, laid out as rustfmt lays
    // it out.
    fn asin_table_rs(rows: &[Vec<u64>]) -> String {
        let mut s = String::from(
            "// Generated by the test `write_asin_table` of `src/dyadic/atan/tests.rs`, as is\n\
             // `rocq/theories/ModelAsinTable.v`, which transcribes it: change that test, not \
             this file.\n\n",
        );
        s += &format!(
            "/// The Taylor coefficients of F(s) = asin(√s) / √s at s_j = j / 256 for j from 0 \
             to {}, each a\n\
             /// row [c0h, c0l, c1, c2, c3, c4, c5, c6] of the bits of `f64`s, which \
             `ModelAsinTable.v`\n\
             /// transcribes as `Z`s: c0h + c0l is F(s_j) in double-double and c_k is \
             F^(k)(s_j) / k!,\n\
             /// each rounded to nearest from the sum of the first 400 terms of the series of \
             F, whose rest\n\
             /// is below 2^-700. `rocq/theories/FastAsinTable.v` proves that the polynomial \
             of row j,\n\
             /// c0h + c0l + c1 τ + ... + c6 τ^6, is within 11 2^-68 of the sum of the first \
             34 terms of the\n\
             /// series at s_j + τ for |τ| <= 2^-9 + 2^-55 (`asin_table_close`), and the test\n\
             /// `fast_asin_table` checks the rows against MPFR.\n\
             pub(super) const ASIN_TABLE: [[u64; 8]; {}] = [\n",
            rows.len() - 1,
            rows.len()
        );
        for row in rows {
            s += "    [\n";
            for b in row {
                s += &format!("        {b:#018x},\n");
            }
            s += "    ],\n";
        }
        s + "];\n"
    }

    // The text of `rocq/theories/ModelAsinTable.v` with the rows `rows`.
    fn model_asin_table_v(rows: &[Vec<u64>]) -> String {
        let mut s = format!(
            "(** Generated by the test [write_asin_table] of [src/dyadic/atan/tests.rs],\n    \
             as is [src/dyadic/atan/asin_table.rs]: change that test, not this file.\n    \
             The test [asin_table_in_rocq] checks that this file transcribes\n    \
             [ASIN_TABLE] of [asin_table.rs], the Taylor coefficients of\n    \
             asin(√s) / √s at j / 256 for j from 0 to {}, each row\n    \
             [[c0h; c0l; c1; c2; c3; c4; c5; c6]] a list of 8. [Model.v] reads it as\n    \
             [DyadicAtan.ASIN_TABLE]. *)\n\n\
             From Stdlib Require Import ZArith List.\n\
             Import ListNotations.\n\
             Open Scope Z_scope.\n\n\
             Definition ASIN_TABLE : list (list Z) := [",
            rows.len() - 1
        );
        for (j, row) in rows.iter().enumerate() {
            let end = if j + 1 == rows.len() { "]]." } else { "];" };
            s += &format!(
                "\n  [{:#018x}; {:#018x}; {:#018x}; {:#018x};\n   {:#018x}; {:#018x}; \
                 {:#018x}; {:#018x}{end}",
                row[0], row[1], row[2], row[3], row[4], row[5], row[6], row[7]
            );
        }
        s + "\n"
    }

    // `rocq/theories/ModelAsinTable.v`, which the proofs read the rows of `ASIN_TABLE` from, is
    // what `model_asin_table_v` makes of them. `rocq/` is not in the package that
    // `cargo package` makes, so where the file is missing there is nothing to check.
    #[test]
    fn asin_table_in_rocq() {
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/rocq/theories/ModelAsinTable.v"
        );
        let Ok(file) = std::fs::read_to_string(path) else {
            return;
        };
        let rows: Vec<_> = ASIN_TABLE.iter().map(|e| e.to_vec()).collect();
        assert!(
            file == model_asin_table_v(&rows),
            "rocq/theories/ModelAsinTable.v does not transcribe `ASIN_TABLE`: run the test \
             `write_asin_table`"
        );
    }

    // Writes `src/dyadic/atan/asin_table.rs` and `rocq/theories/ModelAsinTable.v` with the rows
    // `asin_entry(j, 6)` for j from 0 to 64, and prints the bound of `asin_table_bound` at
    // degrees 6 and 7, and the range of each coefficient over j, which the Gappa lemmas of
    // `rocq/theories/FastAsinPolyGappa.v` take. Run by hand, with `--ignored --nocapture`.
    #[test]
    #[ignore]
    fn write_asin_table() {
        for deg in [6, 7] {
            let table: Vec<_> = (0..65).map(|j| asin_entry(j, deg)).collect();
            let b = asin_table_bound(&table);
            println!("degree {deg}: bound 2^{:.3}", b.log2().to_f64());
        }
        let rows: Vec<_> = (0..65).map(|j| asin_entry(j, 6)).collect();
        for k in 0..8 {
            let v = rows.iter().map(|e| f64::from_bits(e[k]));
            let lo = v.clone().fold(f64::INFINITY, f64::min);
            let hi = v.fold(f64::NEG_INFINITY, f64::max);
            println!("entry[{k}] in [{lo:e}, {hi:e}]");
        }
        let root = env!("CARGO_MANIFEST_DIR");
        std::fs::write(
            format!("{root}/src/dyadic/atan/asin_table.rs"),
            asin_table_rs(&rows),
        )
        .unwrap();
        std::fs::write(
            format!("{root}/rocq/theories/ModelAsinTable.v"),
            model_asin_table_v(&rows),
        )
        .unwrap();
    }

    // `ASIN_TABLE` is what the comment on it says, and its polynomials are within 11 2^-68 of
    // the sum of the first 34 terms of F on |τ| <= 2^-9 + 2^-55, as `asin_table_close` in
    // `rocq/theories/FastAsinTable.v` states. c0h is also RN(asin(√s_j) / √s_j) by MPFR, for
    // j > 0, and 1 = F(0) for j = 0.
    #[test]
    fn fast_asin_table() {
        for (j, entry) in (0u32..).zip(ASIN_TABLE.iter()) {
            assert_eq!(entry[..], asin_entry(j, 6)[..], "ASIN_TABLE[{j}]");
            let want = if j == 0 {
                1.0
            } else {
                let mut r = Float::with_val(PREC, j);
                r /= 256;
                r.sqrt_mut();
                let mut v = r.clone();
                v.asin_mut();
                (v / r).to_f64()
            };
            assert_eq!(entry[0], want.to_bits(), "ASIN_TABLE[{j}][0]");
        }
        let table: Vec<_> = ASIN_TABLE.iter().map(|e| e.to_vec()).collect();
        assert!(
            asin_table_bound(&table) <= 11.0 * pow2(-68),
            "asin_table_bound"
        );
    }

    // `ATAN_ROW_TABLE` as the comment on it says, row i at c = i / 128: [k0, ..., k10] with
    // k0 = RN(atan c), k1 = RN(atan c - k0), k2 = RN(b_0), k3 = RN(b_0 - k2) and
    // k_(n + 3) = RN(b_n / (n + 1)) for n from 1 to 7, for the Taylor coefficients b_n at c of
    // 1 / (1 + t^2), the derivative of atan: b_0 = 1 / (1 + c^2), b_1 = -2 c b_0 / (1 + c^2) and
    // b_(n + 1) = -(2 c b_n + b_(n - 1)) / (1 + c^2), as (1 + t^2) Σ b_n (t - c)^n = 1. The b_n
    // are exact, and atan c is by MPFR.
    fn atan_rows() -> Vec<[u64; 11]> {
        use rug::Rational;
        let rn = |r: &Rational| Float::with_val(53, r).to_f64();
        (0..=128u32)
            .map(|i| {
                let c = Rational::from((i, 128));
                let s = Rational::from(&c * &c) + 1u32;
                let c2 = Rational::from(&c * 2u32);
                let mut b = vec![Rational::from(s.recip_ref())];
                b.push(-Rational::from(&c2 * &b[0]) / &s);
                for n in 1..7 {
                    let t = Rational::from(&c2 * &b[n]) + &b[n - 1];
                    b.push(-t / &s);
                }
                let mut v = Float::with_val(PREC, i) / 128u32;
                v.atan_mut();
                let k0 = v.to_f64();
                let k1 = Float::with_val(PREC, &v - k0).to_f64();
                let k2 = rn(&b[0]);
                let k3 = rn(&(&b[0] - Rational::from_f64(k2).unwrap()));
                let mut row = [0; 11];
                for (e, k) in row.iter_mut().zip([k0, k1, k2, k3]) {
                    *e = k.to_bits();
                }
                for (n, bn) in (1u32..).zip(&b[1..]) {
                    row[n as usize + 3] = rn(&Rational::from(bn / (n + 1))).to_bits();
                }
                row
            })
            .collect()
    }

    // The text of `src/dyadic/atan/row_table.rs` with the rows `rows`, laid out as rustfmt lays
    // it out.
    fn atan_row_table_rs(rows: &[[u64; 11]]) -> String {
        let mut s = String::from(
            "// Generated by the test `write_atan_row_table` of `src/dyadic/atan/tests.rs`, as \
             is\n\
             // `rocq/theories/ModelAtanRowTable.v`, which transcribes it: change that test, \
             not this file.\n\n",
        );
        s += &format!(
            "/// The rows of stage 0 of atan2, for c = i / 128 with i from 0 to {}, each a row\n\
             /// [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10] of the bits of `f64`s, which\n\
             /// `ModelAtanRowTable.v` transcribes as `Z`s: k0 + k1 is atan c and k2 + k3 is \
             1 / (1 + c^2),\n\
             /// both in double-double, and k_(n + 2), for n from 2 to 8, is the coefficient \
             of h^n in the\n\
             /// Taylor series of atan(c + h) at h = 0, each rounded to nearest. \
             `rocq/theories/AtanRowTable.v`\n\
             /// proves how close the rows are to these (`atan_row_table_ok`), and the test \
             `atan_row_table`\n\
             /// computes them again.\n\
             pub(super) const ATAN_ROW_TABLE: [[u64; 11]; {}] = [\n",
            rows.len() - 1,
            rows.len()
        );
        for row in rows {
            s += "    [\n";
            for b in row {
                s += &format!("        {b:#018x},\n");
            }
            s += "    ],\n";
        }
        s + "];\n"
    }

    // The text of `rocq/theories/ModelAtanRowTable.v` with the rows `rows`.
    fn model_atan_row_table_v(rows: &[[u64; 11]]) -> String {
        let mut s = format!(
            "(** Generated by the test [write_atan_row_table] of [src/dyadic/atan/tests.rs],\n    \
             as is [src/dyadic/atan/row_table.rs]: change that test, not this file.\n    \
             The test [atan_row_table_in_rocq] checks that this file transcribes\n    \
             [ATAN_ROW_TABLE] of [row_table.rs], the rows of stage 0 of atan2 at\n    \
             i / 128 for i from 0 to {}, each row\n    \
             [[k0; k1; k2; k3; k4; k5; k6; k7; k8; k9; k10]] a list of 11. [Model.v]\n    \
             reads it as [DyadicAtan.ATAN_ROW_TABLE]. *)\n\n\
             From Stdlib Require Import ZArith List.\n\
             Import ListNotations.\n\
             Open Scope Z_scope.\n\n\
             Definition ATAN_ROW_TABLE : list (list Z) := [",
            rows.len() - 1
        );
        for (i, row) in rows.iter().enumerate() {
            let k = row.map(|b| format!("{b:#018x}"));
            let end = if i + 1 == rows.len() { "]]." } else { "];" };
            s += &format!(
                "\n  [{};\n   {};\n   {}{end}",
                k[..4].join("; "),
                k[4..8].join("; "),
                k[8..].join("; ")
            );
        }
        s + "\n"
    }

    // `rocq/theories/ModelAtanRowTable.v`, which the proofs read the rows of `ATAN_ROW_TABLE`
    // from, is what `model_atan_row_table_v` makes of them, unless it is missing, as in
    // `asin_table_in_rocq`.
    #[test]
    fn atan_row_table_in_rocq() {
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/rocq/theories/ModelAtanRowTable.v"
        );
        let Ok(file) = std::fs::read_to_string(path) else {
            return;
        };
        assert!(
            file == model_atan_row_table_v(&ATAN_ROW_TABLE),
            "rocq/theories/ModelAtanRowTable.v does not transcribe `ATAN_ROW_TABLE`: run the \
             test `write_atan_row_table`"
        );
    }

    // `ATAN_ROW_TABLE` is what the comment on it says (`atan_rows`), entry by entry, and
    // `src/dyadic/atan/row_table.rs` is what `atan_row_table_rs` makes of the rows.
    #[test]
    fn atan_row_table() {
        let rows = atan_rows();
        assert_eq!(rows.len(), ATAN_ROW_TABLE.len());
        for (i, (row, want)) in ATAN_ROW_TABLE.iter().zip(&rows).enumerate() {
            assert_eq!(row, want, "ATAN_ROW_TABLE[{i}]");
        }
        let root = env!("CARGO_MANIFEST_DIR");
        let rs = std::fs::read_to_string(format!("{root}/src/dyadic/atan/row_table.rs")).unwrap();
        assert!(
            rs == atan_row_table_rs(&rows),
            "src/dyadic/atan/row_table.rs is not what `write_atan_row_table` writes"
        );
    }

    // Writes `src/dyadic/atan/row_table.rs` and `rocq/theories/ModelAtanRowTable.v` with the
    // rows of `atan_rows`. Run by hand, with `--ignored`.
    #[test]
    #[ignore]
    fn write_atan_row_table() {
        let rows = atan_rows();
        let root = env!("CARGO_MANIFEST_DIR");
        std::fs::write(
            format!("{root}/src/dyadic/atan/row_table.rs"),
            atan_row_table_rs(&rows),
        )
        .unwrap();
        std::fs::write(
            format!("{root}/rocq/theories/ModelAtanRowTable.v"),
            model_atan_row_table_v(&rows),
        )
        .unwrap();
    }

    // The angles of stage 0 of atan2 are within the bounds of the proofs, against MPFR, on every
    // row of `ATAN_ROW_TABLE`: the pair of `atan_row` from `row_quot`, for n and d in the range
    // of `row_range` with n <= d, within 21/16 2^-64 of atan(n / d) relatively (`atan_row_correct`
    // in `rocq/theories/AtanRow.v`), and that of `fast_atan2_pos0` within 175/128 2^-64 h of the
    // angle in each octant (`row_octant_correct` in `rocq/theories/AtanRowLast.v`), with and
    // without an FMA alike. For row i they are at quotients next to i / 128 and to both ends
    // (2i ± 1) / 256 of the row, from 2^-27 up to 1, and at random ones in the row, and for the
    // row 0 of any exponent, with a random d of any exponent from -229 to 255, so that n = q d is
    // in range too. The test prints the greatest errors.
    #[test]
    fn atan_row_bound() {
        let mut rng = Rng(2184);
        let pio2 = Float::with_val(PREC, Constant::Pi) / 2u32;
        let (mut max, mut max_octant) = (0.0f64, 0.0f64);
        for i in 0..=128 {
            let c = f64::from(i) / 128.0;
            let (lo, hi) = (
                (c - 1.0 / 256.0).max(next_up(pow2(-27))),
                (c + 1.0 / 256.0).min(1.0),
            );
            let mut qs = vec![lo, hi, c.max(lo)];
            for _ in 0..100 {
                qs.push(in_range(&mut rng, lo, hi, false));
                if i == 0 {
                    qs.push(in_range(&mut rng, lo, hi, true));
                }
            }
            for q in qs {
                let d = log_uniform(&mut rng, -229, 255);
                for n in around(q * d, 1) {
                    if n > d || !row_range(n, d) {
                        continue;
                    }
                    let pair = |fma: bool| {
                        if fma {
                            let (q, ql) = row_quot::<true>(n, d);
                            atan_row::<true>(q, ql)
                        } else {
                            let (q, ql) = row_quot::<false>(n, d);
                            atan_row::<false>(q, ql)
                        }
                    };
                    let bits = |(h, l): (f64, f64)| (h.to_bits(), l.to_bits());
                    let (rh, rl) = pair(false);
                    assert_eq!(
                        bits((rh, rl)),
                        bits(pair(true)),
                        "atan_row at {n:e} / {d:e} with and without an FMA"
                    );
                    let mut v = Float::with_val(PREC, n) / d;
                    v.atan_mut();
                    let err = Float::with_val(PREC, Float::with_val(PREC, &v - rh) - rl).abs();
                    let e = (err / &v * pow2(64)).to_f64();
                    assert!(e <= 21.0 / 16.0, "atan_row at {n:e} / {d:e}: {e} 2^-64");
                    max = max.max(e);

                    for (swap, neg) in [(false, false), (false, true), (true, false), (true, true)]
                    {
                        let (y, x) = if swap { (d, n) } else { (n, d) };
                        let x = if neg { -x } else { x };
                        let (h, l) = fast_atan2_pos0::<false>(y, x).unwrap();
                        assert_eq!(
                            bits((h, l)),
                            bits(fast_atan2_pos0::<true>(y, x).unwrap()),
                            "fast_atan2_pos0({y:e}, {x:e}) with and without an FMA"
                        );
                        assert!(h == h + l, "fast_atan2_pos0({y:e}, {x:e}): ({h:e}, {l:e})");
                        let v = match (swap, neg) {
                            (false, false) => v.clone(),
                            (false, true) => Float::with_val(PREC, &pio2 * 2u32) - &v,
                            (true, false) => Float::with_val(PREC, &pio2 - &v),
                            (true, true) => Float::with_val(PREC, &pio2 + &v),
                        };
                        let err = Float::with_val(PREC, Float::with_val(PREC, &v - h) - l).abs();
                        let e = (err / h * pow2(64)).to_f64();
                        assert!(
                            e <= 175.0 / 128.0,
                            "fast_atan2_pos0({y:e}, {x:e}): {e} 2^-64 h"
                        );
                        max_octant = max_octant.max(e);
                    }
                }
            }
        }
        println!("atan_row: at most {max} 2^-64, fast_atan2_pos0: at most {max_octant} 2^-64 h");
    }

    // `fast_asin_poly` is within the 7 2^-64 of `fast_asin_poly_correct` in
    // `rocq/theories/FastAsinPoly.v` of asin t up to 1/2 and of acos t above it, relatively, on
    // t log-uniform in [2^-27, 1), uniform in [0, 1), and next to 1/2 and 1, with and without
    // an FMA alike.
    #[test]
    fn fast_asin_poly_bound() {
        let mut rng = Rng(129);
        let mut ts: Vec<f64> = (0..20_000)
            .map(|_| log_uniform(&mut rng, -27, -1))
            .collect();
        ts.extend((0..20_000).map(|_| rng.below(1 << 53) as f64 / pow2(53)));
        for k in 1..=53 {
            ts.extend([0.5 - pow2(-k - 1), 0.5 + pow2(-k), 1.0 - pow2(-k)]);
        }
        let mut max = 0.0f64;
        for &t in ts.iter().filter(|&&t| t >= pow2(-27) && t < 1.0) {
            let (ch, cl) = fast_asin_poly::<false>(t);
            assert_eq!(
                (ch.to_bits(), cl.to_bits()),
                {
                    let (h, l) = fast_asin_poly::<true>(t);
                    (h.to_bits(), l.to_bits())
                },
                "fast_asin_poly with and without an FMA at {t:e}"
            );
            let mut v = Float::with_val(PREC, t);
            if t <= 0.5 {
                v.asin_mut();
            } else {
                v.acos_mut();
            }
            let err = Float::with_val(PREC, Float::with_val(PREC, &v - ch) - cl).abs() / &v;
            let e = (err * pow2(64)).to_f64();
            assert!(e <= 7.0, "fast_asin_poly({t:e}): {e} 2^-64");
            max = max.max(e);
        }
        println!("fast_asin_poly: at most {max} 2^-64");
    }

    // `stage0_sqrt(u)` = (s, c) meets the bounds of `stage0_sqrt_correct` in
    // `rocq/theories/FastDdSqrt.v`, |s + c - √u| <= 2^-100 √u, |c| <= 2^-53 s and
    // 2^-28 <= s <= 2, and is the same with and without an FMA (`stage0_sqrt_fma`); and s + c is
    // sh + sl exactly for (sh, sl) = `dd_sqrt(u, 0)`, which normalizes the same pair. On u at 2^-52
    // and 1 and the `f64` inside each, at 4^k and the 3 `f64`s on each side of it for k in
    // [-26, 0], those in [2^-52, 1], as u = 4^k (1 + 2^-52) gives s = 2^k and c = 2^-53 s, so
    // that the bound on c is tight there, at u = 2 - 2t, as `fast_asin_poly` takes it, for t
    // uniform in [1/2, 1) and with 1 - t of any exponent in [-53, -2], and at u in [2^-52, 1),
    // uniform and log-uniform. It checks that c = 2^-53 s at u = 4^k (1 + 2^-52) for k in
    // [-26, -1], where that u is in [2^-52, 1].
    #[test]
    fn stage0_sqrt_bound() {
        let mut rng = Rng(1293);
        let mut us = vec![pow2(-52), next_up(pow2(-52)), 1.0, next_down(1.0)];
        for k in -26..=0 {
            us.extend(around(pow2(2 * k), 3));
        }
        for n in 0..10_000 {
            let t = if n % 2 == 0 {
                0.5 + 0.5 * (rng.below(1 << 53) as f64 / pow2(53))
            } else {
                1.0 - log_uniform(&mut rng, -53, -2)
            };
            // 2t and 2 - 2t are exact for t in [1/2, 1].
            us.push(2.0 - 2.0 * t);
            us.push(in_range(&mut rng, pow2(-52), 1.0, n % 2 == 1));
        }
        let mut max = 0.0f64;
        for &u in us.iter().filter(|&&u| (pow2(-52)..=1.0).contains(&u)) {
            let (s, c) = stage0_sqrt::<false>(u);
            assert_eq!(
                (s.to_bits(), c.to_bits()),
                {
                    let (s, c) = stage0_sqrt::<true>(u);
                    (s.to_bits(), c.to_bits())
                },
                "stage0_sqrt with and without an FMA at {u:e}"
            );
            let (sh, sl) = dd_sqrt::<HAS_FMA>(u, 0.0);
            // Exact at `PREC` bits: u and s^2 are multiples of ulp(s)^2, so c is 0 or at least
            // 2^-107 s in magnitude, and s + c spans fewer than 170 bits.
            let pair = Float::with_val(PREC, s) + c;
            let same = pair == Float::with_val(PREC, sh) + sl;
            let r = Float::with_val(PREC, u).sqrt();
            let d = Float::with_val(PREC, &pair - &r).abs();
            let close = d <= Float::with_val(PREC, &r >> 100);
            let err = (d / &r * pow2(100)).to_f64();
            assert!(
                close && c.abs() <= pow2(-53) * s && (pow2(-28)..=2.0).contains(&s) && same,
                "stage0_sqrt({u:e}) = ({s:e}, {c:e}), with |s + c - √u| = {err} 2^-100 √u, and \
                 dd_sqrt's ({sh:e}, {sl:e})"
            );
            max = max.max(err);
        }
        // u = 4^k (1 + 2^-52) is in [2^-52, 1] for k in [-26, -1].
        for k in -26..=-1 {
            let u = next_up(pow2(2 * k));
            let (s, c) = stage0_sqrt::<false>(u);
            assert!(
                s == pow2(k) && c == pow2(-53) * s,
                "stage0_sqrt({u:e}) = ({s:e}, {c:e}), not (2^{k}, 2^-53 2^{k})"
            );
        }
        println!("stage0_sqrt: at most {max} 2^-100 √u");
    }

    // `fast_acos_val0(x)` = (h, l, e, err) meets the bounds of `fast_acos_val0_correct` in
    // `rocq/theories/FastAsin.v`, h = RN(h + l), e in [-1021, 1022], err = 2^-p for p in
    // [55, 105] and |acos x 2^-e - (h + l)| <= err, and is the same with and without an FMA
    // (`fast_acos_val0_fma`), for |x| <= 1 but at 1, where it is `None`. On x of both signs at
    // `TINY_ASIN`, below which it takes π/2 - x, at 1/2, where it takes the angle from π/2 at and
    // below, and at 1, and the 3 `f64`s on each side of each, at 0 and 2^k for k in [-1074, -1],
    // and at random x, uniform in [-1, 1) and of any exponent in [-1074, -1] with a random sign.
    // It prints, for each err, the number of arguments and the largest
    // |acos x 2^-e - (h + l)| / err.
    #[test]
    fn fast_acos_val0_bound() {
        let mut rng = Rng(1294);
        let mut xs = vec![0.0];
        for t in [TINY_ASIN, 0.5, 1.0] {
            xs.extend(around(t, 3));
        }
        xs.extend((-1074..=-1).map(pow2));
        for _ in 0..10_000 {
            xs.push(-1.0 + 2.0 * (rng.below(1 << 53) as f64 / pow2(53)));
            xs.push(random_sign(&mut rng) * log_uniform(&mut rng, -1074, -1));
        }
        assert!(fast_acos_val0::<false>(1.0).is_none() && fast_acos_val0::<true>(1.0).is_none());
        let mut worst = std::collections::BTreeMap::new();
        for x in xs.into_iter().flat_map(|x| [x, -x]) {
            if x.abs() > 1.0 || x == 1.0 {
                continue;
            }
            let Some((h, l, e, err)) = fast_acos_val0::<false>(x) else {
                panic!("fast_acos_val0({x:e}): None");
            };
            let bits = |p: Option<(f64, f64, i64, f64)>| {
                p.map(|(h, l, e, err)| (h.to_bits(), l.to_bits(), e, err.to_bits()))
            };
            assert_eq!(
                bits(Some((h, l, e, err))),
                bits(fast_acos_val0::<true>(x)),
                "fast_acos_val0 with and without an FMA at {x:e}"
            );
            // err = 2^-p iff it is pow2(-p) for p from its exponent bits.
            let p = 1023 - i32::try_from(err.to_bits() >> 52).unwrap();
            let v = Float::with_val(PREC, x).acos() >> i32::try_from(e).unwrap();
            let d = Float::with_val(PREC, Float::with_val(PREC, &v - h) - l).abs();
            let close = d <= err;
            let ratio = (d / err).to_f64();
            assert!(
                h + l == h
                    && (-1021..=1022).contains(&e)
                    && (55..=105).contains(&p)
                    && err.to_bits() == pow2(-p).to_bits()
                    && close,
                "fast_acos_val0({x:e}) = ({h:e}, {l:e}, {e}, {err:e}), with \
                 |acos x 2^-e - (h + l)| = {ratio} err"
            );
            let w = worst.entry(err.to_bits()).or_insert((0, 0.0f64));
            *w = (w.0 + 1, w.1.max(ratio));
        }
        for (err, (n, ratio)) in worst {
            println!(
                "fast_acos_val0, err = 2^{}: {n} arguments, at most {ratio} err",
                f64::from_bits(err).log2()
            );
        }
    }

    // The `f64` that `s` names, rounded to nearest, ties to even, as C's `strtod` reads it: a
    // hexadecimal float such as `0x1.ffffffffffdcp-1`, `0x.fffffffffffffp-1022` or `0x4p-1076`,
    // a decimal such as `2`, `inf`, `nan` or `snan` (here a quiet NaN), each with an optional
    // sign. These are the forms of CORE-MATH's files of worst cases, read as `parse` in
    // `src/cr/tests/mpfr/hard_cases.rs` reads them.
    fn parse(s: &str) -> f64 {
        let (neg, t) = match s.as_bytes().first() {
            Some(b'-') => (true, &s[1..]),
            Some(b'+') => (false, &s[1..]),
            _ => (false, s),
        };
        let v = if let Some(h) = t.strip_prefix("0x") {
            parse_hex(h)
        } else if t == "snan" {
            f64::NAN
        } else {
            t.parse().unwrap_or_else(|_| panic!("cannot parse {s}"))
        };
        if neg {
            -v
        } else {
            v
        }
    }

    // The `f64` nearest m 2^e, ties to even, where m is the integer of the hexadecimal digits of
    // `s` = `<digits>p<e'>` or `<digits>` (e' = 0) and e = e' - 4k for k digits after the point.
    // m 2^e is exact at the precision of m, and MPFR rounds it to an `f64`, to a subnormal too.
    fn parse_hex(s: &str) -> f64 {
        let (digits, exp) = s.split_once('p').unwrap_or((s, "0"));
        let (int, frac) = digits.split_once('.').unwrap_or((digits, ""));
        let m = rug::Integer::from_str_radix(&format!("{int}{frac}"), 16)
            .unwrap_or_else(|_| panic!("cannot parse 0x{s}"));
        let e = exp
            .parse::<i32>()
            .unwrap_or_else(|_| panic!("cannot parse 0x{s}"))
            - 4 * i32::try_from(frac.len()).unwrap();
        (Float::with_val(m.significant_bits().max(1), m) << e).to_f64()
    }

    // asin (i = `ASIN`) or acos at x toward -∞, toward +∞ and to nearest by its stage 0, with
    // `FMA` for the products, or `None` where stage 0 leaves x to the second stage.
    fn stage0<const FMA: bool>(i: usize, x: f64) -> [Option<f64>; 3] {
        match i {
            ASIN => [
                fast_asin_dir0::<FMA>(x, false),
                fast_asin_dir0::<FMA>(x, true),
                fast_asin_near0::<FMA>(x),
            ],
            ACOS => [
                fast_acos_dir0::<FMA>(x, false),
                fast_acos_dir0::<FMA>(x, true),
                fast_acos_near0::<FMA>(x),
            ],
            _ => unreachable!(),
        }
    }

    // For each copy of `stage0`, without and with an FMA, and each rounding of `MODES`: the
    // arguments at which it answered, and the mismatches with MPFR among them.
    type Stage0Counts = [[(usize, usize); 3]; 2];

    // Stage 0 of asin and acos (`fast_asin_dir0`, `fast_asin_near0`, `fast_acos_dir0` and
    // `fast_acos_near0`), without and with an FMA, give MPFR's roundings wherever they answer,
    // at every argument in [-1, 1] of CORE-MATH's worst cases of the function,
    // `src/binary64/asin/asin.wc` and `acos/acos.wc` of the clone of CORE-MATH at `$CORE_MATH`,
    // after repeated arguments are removed, but for those of asin below `TINY_ASIN`, which its
    // rules take: `CORE_MATH=<clone> cargo test --release --lib stage0_hard_cases -- --ignored
    // --nocapture`. It prints the number of arguments and, for each copy and rounding, how many
    // the stage answered and how many of those differ from MPFR. Each of those goes into
    // `regressions`.
    #[test]
    #[ignore]
    fn stage0_hard_cases() {
        // `parse` at each form of the files, and at ties of the rounding to 53 bits.
        for (s, v) in [
            ("+1", 1.0),
            ("-2", -2.0),
            ("0x1p+0", 1.0),
            ("0x1.ffffffffffdcp-1", 1.0 - 9.0 * pow2(-47)),
            ("0x8p-972", pow2(-969)),
            ("0x4p-1076", 5e-324),
            ("-0x.fffffffffffffp-1022", -(f64::MIN_POSITIVE - 5e-324)),
            ("0x1.00000000000008p+0", 1.0),
            ("0x1.00000000000018p+0", 1.0 + pow2(-51)),
            ("0x2p-1076", 0.0),
        ] {
            assert_eq!(parse(s).to_bits(), v.to_bits(), "parse({s})");
        }
        let root = std::env::var("CORE_MATH").expect("CORE_MATH, a clone of CORE-MATH");
        let mut errs = vec![];
        for (i, file) in [(ASIN, "asin"), (ACOS, "acos")] {
            let name = FUNCTIONS[i].0;
            let path = format!("{root}/src/binary64/{file}/{file}.wc");
            let src = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
            let lo = if i == ASIN { TINY_ASIN } else { 0.0 };
            let mut seen = std::collections::HashSet::new();
            // The first word of each line before any `#`, as `args` in `hard_cases.rs` reads it.
            let xs: Vec<f64> = src
                .lines()
                .filter_map(|line| {
                    let word = line.split('#').next()?.split_whitespace().next()?;
                    let x = parse(word);
                    ((lo..=1.0).contains(&x.abs()) && seen.insert(x.to_bits())).then_some(x)
                })
                .collect();
            // Split over 16 threads, as `check_all` in `hard_cases.rs` does.
            let chunk = xs.len().div_ceil(16).max(1);
            let parts: Vec<(Stage0Counts, Vec<String>)> = std::thread::scope(|s| {
                let threads: Vec<_> = xs
                    .chunks(chunk)
                    .map(|part| {
                        s.spawn(move || {
                            let mut counts = Stage0Counts::default();
                            let mut errs = vec![];
                            for &x in part {
                                let want = [MPFR[i].0(x), MPFR[i].1(x), MPFR_NEAR[i](x)];
                                let copies = [stage0::<false>(i, x), stage0::<true>(i, x)];
                                for (fma, got) in copies.into_iter().enumerate() {
                                    for (r, g) in got.into_iter().enumerate() {
                                        let Some(g) = g else { continue };
                                        counts[fma][r].0 += 1;
                                        if !same(g, want[r]) {
                                            counts[fma][r].1 += 1;
                                            errs.push(format!(
                                                "{name}({x:e}) {}, FMA {}: {g:e} != MPFR's {:e}",
                                                MODES[r],
                                                fma == 1,
                                                want[r]
                                            ));
                                        }
                                    }
                                }
                            }
                            (counts, errs)
                        })
                    })
                    .collect();
                threads
                    .into_iter()
                    .map(|t| t.join().unwrap_or_else(|e| std::panic::resume_unwind(e)))
                    .collect()
            });
            let mut counts = Stage0Counts::default();
            for (c, es) in parts {
                for (row, part) in counts.iter_mut().zip(c) {
                    for (n, p) in row.iter_mut().zip(part) {
                        *n = (n.0 + p.0, n.1 + p.1);
                    }
                }
                errs.extend(es);
            }
            for (fma, row) in counts.iter().enumerate() {
                for (r, (answered, bad)) in row.iter().enumerate() {
                    println!(
                        "stage 0, {name} at the {} arguments of {file}.wc, {}, FMA {}: \
                         {answered} answered, {bad} mismatches",
                        xs.len(),
                        MODES[r],
                        fma == 1
                    );
                }
            }
        }
        assert!(
            errs.is_empty(),
            "{} mismatches with MPFR:\n{}",
            errs.len(),
            errs.join("\n")
        );
    }

    // floor(v 2^190) for the v that `at` gives rounded down and up at 400 bits, as the three
    // 64-bit limbs of `ACC_ATAN` and `ACC_PIO2`, from the lowest: the floors of the two
    // roundings are equal, so they are that of v 2^190.
    fn floor_190(at: impl Fn(Round) -> Float) -> [u64; 3] {
        use rug::integer::Order;
        let floor = |r| (at(r) << 190u32).to_integer_round(Round::Down).unwrap().0;
        let t = floor(Round::Down);
        assert_eq!(t, floor(Round::Up));
        assert!(t.significant_bits() <= 192);
        let mut limbs = [0; 3];
        t.write_digits(&mut limbs, Order::Lsf);
        limbs
    }

    // The table of `src/dyadic/atan/acc_table.rs` as its comments define it, from MPFR's
    // values: `ACC_ATAN[i]` = floor(atan(i / 64) 2^190) for i from 0 to 64, and `ACC_PIO2` =
    // floor(π/2 2^190).
    fn acc_atan_rows() -> (Vec<[u64; 3]>, [u64; 3]) {
        let rows = (0..=64u32)
            .map(|i| {
                floor_190(|r| {
                    // i / 64 is exact.
                    let q = Float::with_val(400, i) / 64u32;
                    Float::with_val_round(400, q.atan_ref(), r).0
                })
            })
            .collect();
        let pio2 = floor_190(|r| Float::with_val_round(400, Constant::Pi, r).0 >> 1u32);
        (rows, pio2)
    }

    // The text of `src/dyadic/atan/acc_table.rs` with the rows `rows` and the limbs `pio2`,
    // laid out as rustfmt lays it out.
    fn acc_table_rs(rows: &[[u64; 3]], pio2: [u64; 3]) -> String {
        let limbs = |l: &[u64; 3]| format!("[{:#018x}, {:#018x}, {:#018x}]", l[0], l[1], l[2]);
        let mut s = String::from(
            "// Generated by the test `write_acc_atan_table` of `src/dyadic/atan/tests.rs`, as \
             is\n\
             // `rocq/theories/ModelAccAtanTable.v`, which transcribes it: change that test, \
             not this file.\n\n",
        );
        s += &format!(
            "/// floor(atan(i / 64) 2^190) for i from 0 to {}, the table of the accurate stage \
             of atan, asin\n\
             /// and acos in `src/dyadic/atan/acc.rs`, and of that of atan2 (`wide_angle` in\n\
             /// `src/dyadic/atan/acc_atan2.rs`), each as its three 64-bit limbs from the \
             lowest:\n\
             /// atan(i / 64) is in [T, T + 1] at 2^-190 for the entry T. \
             `ModelAccAtanTable.v` transcribes\n\
             /// it, for the proofs of `acc_angle_correct` in `rocq/theories/AccAtanAngle.v` \
             and of\n\
             /// `wide_angle_correct` in `rocq/theories/AccAtan2.v`, and the test \
             `acc_atan_table` checks it\n\
             /// against MPFR.\n\
             pub(super) const ACC_ATAN: [[u64; 3]; {}] = [\n",
            rows.len() - 1,
            rows.len()
        );
        for row in rows {
            s += &format!("    {},\n", limbs(row));
        }
        s += "];\n\n";
        s += &format!(
            "/// floor(π/2 2^190), as the entries of `ACC_ATAN`: π/2 is in [P, P + 1] at \
             2^-190.\n\
             pub(super) const ACC_PIO2: [u64; 3] = {};\n",
            limbs(&pio2)
        );
        s
    }

    // The text of `rocq/theories/ModelAccAtanTable.v` with the rows `rows` and the limbs
    // `pio2`.
    fn model_acc_atan_table_v(rows: &[[u64; 3]], pio2: [u64; 3]) -> String {
        let limbs = |l: &[u64; 3]| format!("[{:#018x}; {:#018x}; {:#018x}]", l[0], l[1], l[2]);
        let mut s = format!(
            "(** Generated by the test [write_acc_atan_table] of [src/dyadic/atan/tests.rs],\n    \
             as is [src/dyadic/atan/acc_table.rs]: change that test, not this file.\n    \
             The test [acc_atan_table] checks that this file transcribes\n    \
             [ACC_ATAN] and [ACC_PIO2] of [acc_table.rs]: floor(atan(i / 64) 2^190)\n    \
             for i from 0 to {}, and floor(π/2 2^190), each a list [[l0; l1; l2]]\n    \
             of its 64-bit limbs from the lowest, for l0 + l1 2^64 + l2 2^128.\n    \
             [Model.v] reads them as [DyadicAtan.ACC_ATAN] and\n    \
             [DyadicAtan.ACC_PIO2]. *)\n\n\
             From Stdlib Require Import ZArith List.\n\
             Import ListNotations.\n\
             Open Scope Z_scope.\n\n\
             Definition ACC_ATAN : list (list Z) := [",
            rows.len() - 1
        );
        for (i, row) in rows.iter().enumerate() {
            let end = if i + 1 == rows.len() { "]." } else { ";" };
            s += &format!("\n  {}{end}", limbs(row));
        }
        s + &format!("\n\nDefinition ACC_PIO2 : list Z :=\n  {}.\n", limbs(&pio2))
    }

    // `ACC_ATAN` and `ACC_PIO2` are those of `acc_atan_rows`, from MPFR, and
    // `src/dyadic/atan/acc_table.rs` and `rocq/theories/ModelAccAtanTable.v`, which the proofs
    // read them from, are what `acc_table_rs` and `model_acc_atan_table_v` make of them.
    // `rocq/` is not in the package that `cargo package` makes, so where the second file is
    // missing there is nothing to check in it.
    #[test]
    fn acc_atan_table() {
        let (rows, pio2) = acc_atan_rows();
        assert!(ACC_ATAN[..] == rows[..] && ACC_PIO2 == pio2);
        let root = env!("CARGO_MANIFEST_DIR");
        let rs = std::fs::read_to_string(format!("{root}/src/dyadic/atan/acc_table.rs")).unwrap();
        assert!(
            rs == acc_table_rs(&rows, pio2),
            "src/dyadic/atan/acc_table.rs is not what `write_acc_atan_table` writes"
        );
        let Ok(file) = std::fs::read_to_string(format!("{root}/rocq/theories/ModelAccAtanTable.v"))
        else {
            return;
        };
        assert!(
            file == model_acc_atan_table_v(&rows, pio2),
            "rocq/theories/ModelAccAtanTable.v does not transcribe `ACC_ATAN` and `ACC_PIO2`: \
             run the test `write_acc_atan_table`"
        );
    }

    // The functions of `FUNCTIONS` that have an accurate stage (`src/dyadic/atan/acc.rs`).
    const ACC_FUNCTIONS: [usize; 3] = [ATAN, ASIN, ACOS];

    // The bounds of the accurate stage of the function `i` at x, at 2^-190 on |f(x)|, and
    // whether f(x) < 0, or `None` where it declines.
    type AccRaw = ((u128, u128), (u128, u128), bool);

    fn acc_raw(i: usize, x: f64) -> Option<AccRaw> {
        match i {
            ATAN => acc::acc_atan(x),
            ASIN => acc::acc_asin(x),
            ACOS => acc::acc_acos(x).map(|(rl, rh)| (rl, rh, false)),
            _ => unreachable!(),
        }
    }

    // The roundings of the accurate stage of the function `i` at x, as `roundings` orders
    // them: toward -∞, toward +∞ and to nearest.
    fn acc_rounded(i: usize, x: f64) -> [Option<f64>; 3] {
        match i {
            ATAN => [
                acc_atan_dir(x, false),
                acc_atan_dir(x, true),
                acc_atan_near(x),
            ],
            ASIN => [
                acc_asin_dir(x, false),
                acc_asin_dir(x, true),
                acc_asin_near(x),
            ],
            ACOS => [
                acc_acos_dir(x, false),
                acc_acos_dir(x, true),
                acc_acos_near(x),
            ],
            _ => unreachable!(),
        }
    }

    // Whether x is in the domain of the accurate stage of the function `i`, outside which it
    // declines.
    fn in_acc_domain(i: usize, x: f64) -> bool {
        let t = x.abs();
        match i {
            ATAN => (TINY_ASIN..HUGE_ATAN).contains(&t),
            ASIN => (TINY_ASIN..1.0).contains(&t),
            _ => (pow2(-74)..1.0).contains(&t),
        }
    }

    // The function `i` at x rounded down and up at 400 bits by MPFR.
    fn mpfr_value(i: usize, x: f64) -> (Float, Float) {
        let x = Float::with_val(400, x);
        let at = |r| match i {
            ATAN => Float::with_val_round(400, x.atan_ref(), r).0,
            ASIN => Float::with_val_round(400, x.asin_ref(), r).0,
            _ => Float::with_val_round(400, x.acos_ref(), r).0,
        };
        (at(Round::Down), at(Round::Up))
    }

    // Checks the accurate stage of the function `i` at x: its bounds hold f(x), by MPFR, and
    // each of its roundings is MPFR's where it gives one. Returns log2 of the relative width
    // of the bounds, or `None` where the stage declined, and then in every rounding.
    fn check_acc(i: usize, x: f64) -> Option<f64> {
        let what = format!("the accurate stage of {}({x:e})", FUNCTIONS[i].0);
        let got = acc_rounded(i, x);
        let Some((rl, rh, neg)) = acc_raw(i, x) else {
            assert!(got == [None; 3], "{what}: declined, but rounded");
            return None;
        };
        let float = |(hi, lo): (u128, u128)| {
            ((Float::with_val(400, hi) << 128u32) + Float::with_val(400, lo)) >> 190u32
        };
        let (fl, fh) = (float(rl), float(rh));
        let (vl, vh) = mpfr_value(i, x);
        let (vl, vh) = if neg { (-vh, -vl) } else { (vl, vh) };
        assert!(
            neg == (x < 0.0 && i != ACOS) && fl <= vl && vh <= fh,
            "{what}: [{fl}, {fh}] does not hold |f(x)| in [{vl}, {vh}]"
        );
        let want = [MPFR[i].0(x), MPFR[i].1(x), MPFR_NEAR[i](x)];
        for (r, (g, w)) in got.iter().zip(want).enumerate() {
            assert!(
                g.is_none_or(|g| same(g, w)),
                "{what}, {}: {g:?} != MPFR's {w:e}",
                MODES[r]
            );
        }
        let w = Float::with_val(400, &fh - &fl) / &fl;
        Some(w.to_f64().log2())
    }

    // The arguments of the function `i` in `src/cr/tests/mpfr/hard_cases.wc`, each once, in
    // the order of the file.
    fn hard_case_args(i: usize) -> Vec<f64> {
        let src = include_str!("../../cr/tests/mpfr/hard_cases.wc");
        let mut seen = std::collections::HashSet::new();
        let mut name = "";
        let mut xs = vec![];
        for line in src.lines() {
            if let Some(rest) = line.strip_prefix("@ ") {
                name = rest.split_whitespace().next().unwrap_or("");
            } else if name == FUNCTIONS[i].0 {
                let Some(word) = line
                    .split('#')
                    .next()
                    .and_then(|w| w.split_whitespace().next())
                else {
                    continue;
                };
                let x = parse(word);
                if seen.insert(x.to_bits()) {
                    xs.push(x);
                }
            }
        }
        assert!(
            !xs.is_empty(),
            "no arguments of {} in hard_cases.wc",
            FUNCTIONS[i].0
        );
        xs
    }

    // The accurate stage of each function holds f(x) and gives MPFR's roundings, at random
    // arguments over its domain and at the hard cases of `src/cr/tests/mpfr/hard_cases.wc`.
    // Its bounds are at most 2^-121 of f(x) apart, it gives bounds at every hard case in its
    // domain, and no exact check of the stage fails at these arguments (`check_failures`).
    #[test]
    fn acc_bounds_hold() {
        let mut rng = Rng(208);
        check_failures();
        for i in ACC_FUNCTIONS {
            let mut args = hard_case_args(i);
            let hard = args.len();
            for n in 0..20_000 {
                // In [-1, 1), uniform.
                let u = (rng.below(1 << 54) as f64 / (1u64 << 53) as f64) - 1.0;
                let x = match (i, n % 4) {
                    (ATAN, 0) => 10.0 * u,
                    (ATAN, _) => random_sign(&mut rng) * log_uniform(&mut rng, -27, 53),
                    (_, 0) => u,
                    // Down to the smallest magnitude of the domain of the stage.
                    (ASIN, 1) => random_sign(&mut rng) * log_uniform(&mut rng, -27, -1),
                    (_, 1) => random_sign(&mut rng) * log_uniform(&mut rng, -74, -1),
                    _ => random_sign(&mut rng) * (1.0 - log_uniform(&mut rng, -53, -2)),
                };
                args.push(x);
            }
            let (mut declined, mut widest) = (0, f64::NEG_INFINITY);
            for (n, &x) in args.iter().enumerate() {
                match check_acc(i, x) {
                    Some(w) => widest = widest.max(w),
                    // The hard cases in the domain of the stage.
                    None if n < hard && in_acc_domain(i, x) => {
                        declined += 1;
                    }
                    None => {}
                }
            }
            println!(
                "{}: {} arguments, {declined} hard cases declined, widest 2^{widest:.2}",
                FUNCTIONS[i].0,
                args.len()
            );
            assert!(
                widest <= -121.0,
                "{}: bounds 2^{widest:.2} wide",
                FUNCTIONS[i].0
            );
            assert_eq!(
                declined, 0,
                "{}: the stage declined hard cases in its domain",
                FUNCTIONS[i].0
            );
            assert_eq!(
                check_failures(),
                0,
                "{}: an exact check failed",
                FUNCTIONS[i].0
            );
        }
    }

    // For the function `i` and each rounding of `MODES`, the arguments in
    // `src/cr/tests/mpfr/hard_cases.wc` at which the fast path fails, so that the call reaches
    // the accurate stage, as (x, whether the stage settles it): with the stage off, `ziv` or
    // `ziv_near` computes f(x) (`ziv_level` is not (0, 0)), and with it on, it settles x where
    // `ziv_level` gives (0, 0), and otherwise the same level as with it off. The function gives
    // MPFR's roundings at each (`check`).
    fn acc_settles(i: usize) -> [Vec<(f64, bool)>; 3] {
        let mut out: [Vec<(f64, bool)>; 3] = Default::default();
        for x in hard_case_args(i) {
            for (r, up) in [Some(false), Some(true), None].into_iter().enumerate() {
                set_inv_trig_acc(false);
                let (off, level_off) = with_level(i, x, up);
                set_inv_trig_acc(true);
                let (on, level_on) = with_level(i, x, up);
                assert!(same(on, off), "{}({x:e}), {}", FUNCTIONS[i].0, MODES[r]);
                if level_off != (0, 0) {
                    assert!(level_on == (0, 0) || level_on == level_off);
                    out[r].push((x, level_on == (0, 0)));
                }
            }
            super::check(i, x);
        }
        out
    }

    // For each function of `ACC_FUNCTIONS` and each rounding of `MODES`, in that order, as
    // (function, rounding, n, left): of the arguments in `src/cr/tests/mpfr/hard_cases.wc`, the
    // n that reach the accurate stage, and those at which it declines, so that `ziv` or
    // `ziv_near` computes f(x), with and without an FMA. It settles the others.
    const ACC_PINS: [(usize, usize, usize, &[f64]); 9] = [
        (ATAN, 0, 14, &[]),
        // h=126.
        (ATAN, 1, 14, &[8.940696716310023e-7]),
        (ATAN, 2, 9, &[]),
        // h=126.
        (ASIN, 0, 36, &[1.7881393432608611e-6]),
        (ASIN, 1, 36, &[]),
        (ASIN, 2, 20, &[]),
        (ACOS, 0, 21, &[]),
        (ACOS, 1, 21, &[]),
        (ACOS, 2, 24, &[]),
    ];

    // Of the hard cases, as many reach the accurate stage as `ACC_PINS` says, and the stage
    // leaves to `ziv` and `ziv_near` those that it lists, and only those, as `acc_settles` finds
    // them.
    #[test]
    fn acc_settle_pins() {
        let mut found = vec![];
        for i in ACC_FUNCTIONS {
            for (r, cases) in acc_settles(i).iter().enumerate() {
                let left: Vec<_> = cases.iter().filter(|c| !c.1).map(|c| c.0).collect();
                println!(
                    "{} {}: {} reach the stage, {} settled, left {left:?}",
                    FUNCTIONS[i].0,
                    MODES[r],
                    cases.len(),
                    cases.len() - left.len()
                );
                found.push((i, r, cases.len(), left));
            }
        }
        let pins: Vec<_> = ACC_PINS
            .iter()
            .map(|&(i, r, n, left)| (i, r, n, left.to_vec()))
            .collect();
        assert!(found == pins, "not as `ACC_PINS` has it: found {found:?}");
    }

    // `ACC_C67` of `src/dyadic/atan/acc.rs` is floor(2^67 / (2k + 1)) for k = j + 5 and j from 0
    // to 3: c (2k + 1) <= 2^67 < (c + 1) (2k + 1) for each entry c, in `rug`'s integers.
    #[test]
    fn acc_c67_exact() {
        use rug::Integer;
        let top = Integer::from(1) << 67u32;
        for (j, &c) in acc::ACC_C67.iter().enumerate() {
            let d = 2 * j as u32 + 11;
            let c = Integer::from(c);
            assert!(
                Integer::from(&c * d) <= top && (Integer::from(&c + 1u32) * d) > top,
                "ACC_C67[{j}] = {c} is not floor(2^67 / {d})"
            );
        }
    }

    // `mul64_dn` and `mul64_up` of `src/dyadic/atan/acc.rs` give floor(a b / 2^s) and
    // ceil(a b / 2^s), as `rug`'s integers compute them, at the shifts 17 and 77 of `acc_q`, at
    // the ends 1 and 127 of their range and at random ones, for a and b of 0, 1, 2^62,
    // 2^63 + 2^44, the largest `wh` of `acc_q`, and 2^64 - 1, and at random. Where a b is a
    // multiple of 2^s, both are a b / 2^s, with no 1 added.
    #[test]
    fn mul64_exact() {
        use rug::Integer;
        let check = |a: u64, b: u64, s: u32| {
            let p = Integer::from(a) * b;
            let floor = Integer::from(&p >> s);
            let ceil = (p + ((Integer::from(1) << s) - 1u32)) >> s;
            let (dn, up) = (acc::mul64_dn(a, b, s), acc::mul64_up(a, b, s));
            assert!(
                floor == dn && ceil == up,
                "mul64_dn and mul64_up({a:#x}, {b:#x}, {s}) = {dn}, {up}, not {floor}, {ceil}"
            );
            (dn, up)
        };
        let mut rng = Rng(217);
        let ends = [0, 1, 1 << 62, (1 << 63) + (1 << 44), u64::MAX];
        let mut args: Vec<(u64, u64)> = ends
            .iter()
            .flat_map(|&a| ends.iter().map(move |&b| (a, b)))
            .collect();
        for _ in 0..20_000 {
            let (a, b) = (rng.next(), rng.next());
            let end = ends[rng.below(5) as usize];
            args.extend([(a, b), (a >> rng.below(64), b >> rng.below(64)), (a, end)]);
        }
        for (a, b) in args {
            for s in [17, 77, 1, 127, 1 + rng.below(127) as u32] {
                check(a, b, s);
            }
            // a and b with their low i and j bits cleared: a b is a multiple of 2^(i + j).
            let (i, j) = (rng.below(64) as u32, 1 + rng.below(63) as u32);
            let (dn, up) = check(a >> i << i, b >> j << j, i + j);
            assert!(dn == up, "mul64_up adds 1 to an exact {dn}");
        }
    }

    // `u128_f64` of `src/dyadic/atan/acc.rs` is within 2^-52 (1 + 2^-40) x of each x, as `rug`'s
    // integers compute it, and x itself below 2^53: at the ends of the ranges of its two halves
    // and at random x of random lengths.
    #[test]
    fn u128_f64_close() {
        use rug::Integer;
        let mut rng = Rng(218);
        let mut args = vec![
            0,
            1,
            (1 << 53) - 1,
            1 << 53,
            u128::from(u64::MAX),
            1 << 64,
            1 << 127,
            u128::MAX,
        ];
        for _ in 0..100_000 {
            let x = u128::from(rng.next()) << 64 | u128::from(rng.next());
            args.push(x >> rng.below(128));
        }
        for x in args {
            let f = acc::u128_f64(x);
            assert!(f.fract() == 0.0, "u128_f64({x:#x}) = {f:e} is no integer");
            let v = Integer::from_f64(f).expect("u128_f64 is finite");
            let x = Integer::from(x);
            let err = Integer::from(&v - &x).abs();
            assert!(
                err.clone() << 52u32 <= Integer::from(&x >> 40u32) + &x,
                "u128_f64({x:#x}) = {f:e} is {err} away"
            );
            assert!(
                err == 0 || x >= 1u64 << 53,
                "u128_f64({x:#x}) = {f:e} is not exact"
            );
        }
        assert_eq!(acc::u128_f64(u128::MAX), TWO_128);
    }

    // `f64_u128` of `src/dyadic/atan/acc.rs` gives the integer part of c for c in [0, 2^128), as
    // `rug`'s integers compute it, below 1 included, and elsewhere m 2^75 with m the significand
    // of c with the leading 1, as its comment says: 2^127 at 2^128 and at +∞, and the same for
    // -0.0, for negative c and for a NaN. At the ends of these ranges and at random c of random
    // exponents.
    #[test]
    fn f64_u128_exact() {
        use rug::Integer;
        let mut rng = Rng(219);
        // c in [0, 2^128) has a biased exponent up to 1150.
        let mut inside = vec![
            0.0,
            f64::from_bits(1),
            f64::MIN_POSITIVE,
            0.5,
            next_down(1.0),
            1.0,
            next_down(2.0),
            (1u64 << 52) as f64,
            (1u64 << 53) as f64,
            (1u64 << 63) as f64,
            (1u128 << 64) as f64,
            (1u128 << 127) as f64,
            next_down(TWO_128),
        ];
        let mut outside = vec![
            (TWO_128, 1 << 127),
            (f64::INFINITY, 1 << 127),
            (-0.0, 1 << 127),
            (-1.0, 1 << 127),
            (-1.5, 3 << 126),
            (f64::NEG_INFINITY, 1 << 127),
            (f64::MAX, ((1 << 53) - 1) << 75),
            (f64::NAN, 3 << 126),
        ];
        for _ in 0..50_000 {
            let m = rng.next() >> 12;
            inside.push(f64::from_bits(rng.below(1151) << 52 | m));
            inside.push(f64::from_bits((1020 + rng.below(131)) << 52 | m));
            // From 2^128 up, NaNs included, and with the sign bit set.
            let e = [1151 + rng.below(897), 2048 + rng.below(2048)][rng.below(2) as usize];
            outside.push((f64::from_bits(e << 52 | m), u128::from(1 << 52 | m) << 75));
        }
        for c in inside {
            let got = acc::f64_u128(c);
            // `from_f64` rounds toward 0.
            let want = Integer::from_f64(c).expect("c is finite");
            assert!(want == got, "f64_u128({c:e}) = {got}, not {want}");
        }
        for (c, want) in outside {
            let got = acc::f64_u128(c);
            assert!(got == want, "f64_u128({c:e}) = {got:#x}, not {want:#x}");
        }
    }

    // `WIDE_C` of `src/dyadic/atan/acc_atan2.rs` is floor(2^255 / (2k + 1)) for k from 0 to 3:
    // c (2k + 1) <= 2^255 < (c + 1) (2k + 1) for each entry c, with the products by `mul_wide`.
    #[test]
    fn wide_c_exact() {
        // c d as a pair, or `None` where it is 2^256 or above.
        let times = |(hi, lo): (u128, u128), d: u128| {
            let (h, l) = mul_wide(lo, d);
            Some((hi.checked_mul(d)?.checked_add(h)?, l))
        };
        let top = (1 << 127, 0);
        for (k, &c) in acc_atan2::WIDE_C.iter().enumerate() {
            let d = 2 * k as u128 + 1;
            let (lo, carry) = c.1.overflowing_add(1);
            let c1 = (c.0 + u128::from(carry), lo);
            assert!(
                times(c, d).is_some_and(|p| p <= top) && times(c1, d).is_none_or(|p| p > top),
                "WIDE_C[{k}] = {c:?} is not floor(2^255 / {d})"
            );
        }
    }

    // `HIGH_C` of `src/dyadic/atan/acc_atan2.rs` is floor(2^131 / (2k + 1)) for k = j + 4 and j
    // from 0 to 8: c (2k + 1) <= 2^131 < (c + 1) (2k + 1) for each entry c, in `rug`'s integers.
    #[test]
    fn high_c_exact() {
        use rug::Integer;
        let top = Integer::from(1) << 131u32;
        for (j, &c) in acc_atan2::HIGH_C.iter().enumerate() {
            let d = 2 * j as u32 + 9;
            let c = Integer::from(c);
            assert!(
                Integer::from(&c * d) <= top && (Integer::from(&c + 1u32) * d) > top,
                "HIGH_C[{j}] = {c} is not floor(2^131 / {d})"
            );
        }
    }

    // `wide_q_high` of `src/dyadic/atan/acc_atan2.rs` gives [l, h] at 2^-255 that hold S(v) =
    // sum_{j=0}^{8} (-v)^j / (2j + 9) for each v in [vl, vh] at 2^-128, as `rug`'s integers
    // compute it: S decreases with v there, so that l <= S(vh) and S(vl) <= h. At vh = vl + 1,
    // the closest that `wide_q` passes, l and h are at most 3 units at 2^-131 apart. For vh up to
    // 2^114 + 2^95 + 1, the largest that `wide_q` passes, at random and at the ends of the range.
    #[test]
    fn wide_q_high_exact() {
        use rug::Integer;
        let int = |(hi, lo): (u128, u128)| (Integer::from(hi) << 128u32) + lo;
        // d = 9 * 11 * ... * 25, and S(v) d 2^1024 for v at 2^-128, by Horner's scheme.
        let d: u64 = (0..9).map(|j| 2 * j + 9).product();
        let s = |v: u128| {
            (0..8u32).rev().fold(Integer::from(d / 25), |s, j| {
                (Integer::from(d / (2 * u64::from(j) + 9)) << (128 * (8 - j))) - s * v
            })
        };
        let top = (1u128 << 114) + (1 << 95) + 1;
        let mut args = vec![(0, 0), (0, 1), (0, top), (top - 1, top), (top, top)];
        let mut rng = Rng(216);
        for _ in 0..20_000 {
            let mut random = || {
                let r = u128::from(rng.next()) << 64 | u128::from(rng.next());
                (r % top) >> rng.below(115)
            };
            let (v, w) = (random(), random());
            args.extend([(v, v + 1), (v.min(w), v.max(w))]);
        }
        for (vl, vh) in args {
            let what = format!("wide_q_high({vl:#x}, {vh:#x})");
            let (l, h) = acc_atan2::wide_q_high(vl, vh);
            let (l, h) = (int(l), int(h));
            if vh == vl + 1 {
                let w = Integer::from(&h - &l);
                assert!(w <= Integer::from(3) << 124u32, "{what}: {w} wide");
            }
            // l d 2^1024 / 2^255 <= S(vh) d 2^1024, and the same for h.
            assert!(
                (l * d) << 769u32 <= s(vh) && s(vl) <= (h * d) << 769u32,
                "{what} does not hold S"
            );
        }
    }

    // `mul_hi` of `src/dyadic/atan/acc_atan2.rs` gives floor(a b / 2^256), and ceil(a b / 2^256)
    // up, and `sqr_hi` floor(a^2 / 2^256), as `rug`'s integers compute them, at pairs of extreme
    // halves and at random pairs of random lengths.
    #[test]
    fn mul_hi_exact() {
        use rug::Integer;
        let int = |(hi, lo): (u128, u128)| (Integer::from(hi) << 128u32) + lo;
        let halves = [
            0,
            1,
            u128::from(u64::MAX),
            1 << 64,
            (1 << 127) - 1,
            1 << 127,
            u128::MAX - 1,
            u128::MAX,
        ];
        let mut pairs: Vec<(u128, u128)> = halves
            .iter()
            .flat_map(|&hi| halves.iter().map(move |&lo| (hi, lo)))
            .collect();
        let mut rng = Rng(213);
        let random = |rng: &mut Rng| {
            let hi = (u128::from(rng.next()) << 64 | u128::from(rng.next())) >> rng.below(128);
            let lo = u128::from(rng.next()) << 64 | u128::from(rng.next());
            (hi, lo)
        };
        for _ in 0..20_000 {
            pairs.push(random(&mut rng));
        }
        let ones = (Integer::from(1) << 256u32) - 1u32;
        for (n, &a) in pairs.iter().enumerate() {
            let square = (int(a) * int(a)) >> 256u32;
            let got = acc_atan2::sqr_hi(a);
            assert!(int(got) == square, "sqr_hi({a:?}) = {got:?}, not {square}");
            // Each pair with the next, and with itself.
            for b in [a, pairs[(n + 1) % pairs.len()]] {
                let p = int(a) * int(b);
                let floor = Integer::from(&p >> 256u32);
                let ceil = (p + &ones) >> 256u32;
                for (up, want) in [(false, floor), (true, ceil)] {
                    let got = acc_atan2::mul_hi(a, b, up);
                    assert!(
                        int(got) == want,
                        "mul_hi({a:?}, {b:?}, {up}) = {got:?}, not {want}"
                    );
                }
            }
        }
    }

    // Whether n 2^127 / b >= 2^128 - 3 2^74 - 2^65, where the `f64` quotient of n and b may be
    // 2^128, as the comment in `quot` of `src/dyadic/atan/acc.rs` says, so that `quot_mid` and
    // `wide_quot` of `src/dyadic/atan/acc_atan2.rs` may be `None`.
    fn near_end(n: rug::Integer, b: u128) -> bool {
        let least = (rug::Integer::from(1) << 128u32) - (3u128 << 74) - (1u128 << 65);
        n << 127u32 >= least * b
    }

    // `quot_mid` of `src/dyadic/atan/acc_atan2.rs` gives a q with (q - 2^28) b <= a 2^127 <=
    // (q + 2^28) b, as `rug`'s integers compute them, and no exact check of it fails
    // (`check_failures`), for b of [2^127, 2^128), at random and near 2^127, and a below 2^128:
    // 0 (which gives q = 0) and 1, at random, of random lengths and below 2^30, and near 2^128 and
    // near 2 b. It may be `None` only where a 2^127 / b is near 2^128 (`near_end`). Some q are
    // below 2^28, where `wide_quot` takes the lower bound at 0, and some from 2^128 - 2^100 up,
    // which the arguments of the test `wide_quot_exact` do not give.
    #[test]
    fn quot_mid_exact() {
        use rug::Integer;
        let (one, max) = (1 << 127, u128::MAX);
        let err = 1u128 << 28;
        let mut rng = Rng(220);
        let random = |rng: &mut Rng| u128::from(rng.next()) << 64 | u128::from(rng.next());
        let short = |rng: &mut Rng| random(rng) >> rng.below(128);
        let mut args = vec![];
        for n in 0..40_000 {
            // b = 2^127 + t.
            let t = random(&mut rng) >> 1 >> if n % 2 == 0 { 0 } else { rng.below(127) };
            let b = one + t;
            // 2 b - 1 less a random number, or 2^128 - 1 where that is not below 2^128.
            let near = max - short(&mut rng).saturating_sub(2 * t);
            args.extend([
                (0, b),
                (1, b),
                (short(&mut rng), b),
                (random(&mut rng) >> 98, b),
                (max - short(&mut rng), b),
                (near, b),
            ]);
        }
        let (mut low, mut high, mut declined) = (0, 0, 0);
        check_failures();
        for (a, b) in args {
            let what = format!("quot_mid({a:#x}, {b:#x})");
            let got = acc_atan2::quot_mid(a, b);
            let failures = check_failures();
            let Some(q) = got else {
                assert!(
                    near_end(Integer::from(a), b),
                    "{what} is `None`, with {failures} failed checks"
                );
                declined += 1;
                continue;
            };
            assert_eq!(failures, 0, "{what}: an exact check failed");
            let n = Integer::from(a) << 127u32;
            assert!(
                (Integer::from(q) - err) * b <= n && n <= (Integer::from(q) + err) * b,
                "{what} = {q:#x} is not within 2^28 of a 2^127 / b"
            );
            assert!(a != 0 || q == 0, "{what} = {q:#x}, not 0");
            low += usize::from(a != 0 && q < err);
            high += usize::from(max - q < 1 << 100);
        }
        println!("quot_mid: {low} below 2^28, {high} near 2^128, {declined} declined");
        assert!(low > 0, "no a > 0 gives a result below 2^28");
        assert!(high > 0, "no result is from 2^128 - 2^100 up");
    }

    // `wide_quot` of `src/dyadic/atan/acc_atan2.rs` gives [ql, qh] with ql b <= a 2^254 <= qh b, as
    // `rug`'s integers compute them, with qh = ql + 2^29 or, where the second digit q2 is below
    // 2^28, with ql a multiple of 2^127 and qh = ql + q2 + 2^28, and no exact check of it fails
    // (`check_failures`), for a and b of [2^127, 2^128): m 2^75 for the 53-bit m of `f64`s, and
    // with all their bits random, each at random, with a = b, with a = 2^127 and with
    // b = 2^128 - 1, at the ends of the range, and with a chosen to give r = a 2^127 mod b: a small
    // r, where q2 is 0, below 2^28 or above, and an r near b, or near 0 with b near 2^128. It may
    // be `None` only as the comment on `wide_quot` says: where the quotient of one of its two
    // divisions, a 2^127 / b or r 2^127 / b, is near 2^128 (`near_end`), and, with a failed check,
    // where a 2^127 / b is within 2^-23, for the 2^-24 or so of that comment, of an integer above
    // it, or of one below it with r + b >= 2^128. The test takes a = 2^128 - 1 with b = 2^127,
    // where it is `None`, and other a and b on both sides of the ends of the ranges where that can
    // happen.
    #[test]
    fn wide_quot_exact() {
        use rug::Integer;
        let int = |(hi, lo): (u128, u128)| (Integer::from(hi) << 128u32) + lo;
        let (one, max) = (1 << 127, u128::MAX);
        let mut args = vec![(one, one), (one, max), (max, one), (max, max)];
        let mut rng = Rng(215);
        for n in 0..20_000 {
            let mut random = || {
                let r = u128::from(rng.next()) << 64 | u128::from(rng.next());
                let r = if n % 2 == 0 { r >> 75 << 75 } else { r };
                r | one
            };
            let (a, b) = (random(), random());
            args.extend([(a, b), (a, a), (one, b), (a, max)]);
        }
        // `u128_f64` takes a to 2^128 from 2^128 - 2^74 up, and b to 2^127 below
        // 2^127 + 2^74 + 2^64.
        let (a_end, b_end) = (max - (1 << 74) + 1, one + (1 << 74) + (1 << 64));
        for a in [a_end - 1, a_end, max] {
            args.extend([(a, one), (a, b_end - 1), (a, b_end)]);
        }
        for _ in 0..1_000 {
            let mut random = || (u128::from(rng.next()) << 64 | u128::from(rng.next())) >> 53;
            args.push((max - random(), one + random()));
        }
        // From `given` on, a = r (2^127)^-1 mod b, or b more to be at least 2^127, so that
        // a 2^127 mod b = r, for odd b.
        let given = args.len();
        let random = |rng: &mut Rng| u128::from(rng.next()) << 64 | u128::from(rng.next());
        // Below 2^81 to 2^112, on both sides of the 2^103 to 2^104 of 2^-24 b.
        let part = |rng: &mut Rng| random(rng) >> (16 + rng.below(32));
        for n in 0..50_000 {
            let b = random(&mut rng) | one | 1;
            let (b, r) = match n % 5 {
                0 => (b, random(&mut rng) >> 124),
                1 => (b, random(&mut rng) >> 100),
                2 => (b, random(&mut rng) >> 98),
                3 => (b, b - 1 - part(&mut rng)),
                _ => ((max - part(&mut rng)) | 1, part(&mut rng)),
            };
            let inv = Integer::from(one).invert(&Integer::from(b)).unwrap();
            let a = (inv * r % b).to_u128().unwrap();
            if let Some(a) = if a < one { a.checked_add(b) } else { Some(a) } {
                args.push((a, b));
            }
        }
        let mut declined = vec![];
        // At the given r, the number of second digits of 0, below 2^28 and from 2^28 up, and that
        // of the `None`s with a 2^127 / b just below an integer and just above one.
        let (mut digits, mut off) = ([0; 3], [0; 2]);
        check_failures();
        for (n, (a, b)) in args.into_iter().enumerate() {
            let what = format!("wide_quot({a:#x}, {b:#x})");
            let got = acc_atan2::wide_quot(a, b);
            let failures = check_failures();
            let Some((ql, qh)) = got else {
                // The remainder of the first digit is this r, or b more where that is one less
                // than the integer part.
                let r = (Integer::from(a) << 127u32) % b;
                // Whether a 2^127 / b is just below an integer, or just above one with
                // r + b >= 2^128.
                let below = r > b - (b >> 23);
                let above = r < b >> 23 && Integer::from(&r + b) > max;
                assert!(
                    near_end(Integer::from(a), b)
                        || near_end(r + b, b)
                        || failures == 1 && (below || above),
                    "{what} is `None`, with {failures} failed checks"
                );
                if n >= given {
                    off[0] += usize::from(below);
                    off[1] += usize::from(above);
                }
                declined.push((a, b));
                continue;
            };
            assert_eq!(failures, 0, "{what}: an exact check failed");
            let (ql, qh) = (int(ql), int(qh));
            let w = Integer::from(&qh - &ql);
            // The distance at a second digit of 0, and that from 2^28 up.
            let (least, most) = (1u32 << 28, 1u32 << 29);
            assert!(
                w == most || (least..most).contains(&w) && ql.is_divisible_2pow(127),
                "{what}: [{ql}, {qh}]"
            );
            if n >= given {
                digits[usize::from(w != least) + usize::from(w == most)] += 1;
            }
            let q = Integer::from(a) << 254u32;
            assert!(
                ql * b <= q && q <= qh * b,
                "{what} does not hold a 2^254 / b"
            );
        }
        println!("wide_quot: second digits {digits:?}, declined {off:?}");
        assert!(
            !digits.contains(&0),
            "no second digit of a kind: {digits:?}"
        );
        assert!(
            !off.contains(&0),
            "no `None` with a 2^127 / b near an integer, below or above: {off:?}"
        );
        assert!(
            declined.contains(&(max, one)),
            "`wide_quot` gives bounds at 2^128 - 1 and 2^127: then allow it no `None`"
        );
    }

    // The arguments of atan2 in `src/cr/tests/mpfr/hard_cases.wc`, as (y, x), each once, in the
    // order of the file.
    fn hard_case_args2() -> Vec<(f64, f64)> {
        let src = include_str!("../../cr/tests/mpfr/hard_cases.wc");
        let mut seen = std::collections::HashSet::new();
        let mut name = "";
        let mut args = vec![];
        for line in src.lines() {
            if let Some(rest) = line.strip_prefix("@ ") {
                name = rest.split_whitespace().next().unwrap_or("");
            } else if name == "atan2" {
                let Some((y, x)) = line.split('#').next().and_then(|w| w.split_once(',')) else {
                    continue;
                };
                let (y, x) = (parse(y.trim()), parse(x.trim()));
                if seen.insert((y.to_bits(), x.to_bits())) {
                    args.push((y, x));
                }
            }
        }
        assert!(!args.is_empty(), "no arguments of atan2 in hard_cases.wc");
        args
    }

    // Checks the accurate stage of atan2 at (y, x), as `check_acc` checks that of the function
    // `i`: its bounds hold atan2(y, x), by MPFR at 400 bits, and each of its roundings is MPFR's
    // where it gives one. Returns log2 of the relative width of the bounds where |atan2(y, x)| is
    // at least 2^-7, -∞ where it is below, and `None` where the stage declined, and then in every
    // rounding: also where its lower bound is 0, at which `wide_dyadic` declines.
    fn check_acc2(y: f64, x: f64) -> Option<f64> {
        let what = format!("the accurate stage of atan2({y:e}, {x:e})");
        let got = [
            acc_atan2_dir(y, x, false),
            acc_atan2_dir(y, x, true),
            acc_atan2_near(y, x),
        ];
        let raw = acc_atan2::acc_atan2(y, x);
        let Some((rl, rh, neg)) = raw.filter(|r| r.0 != (0, 0)) else {
            assert!(got == [None; 3], "{what}: declined, but rounded");
            return None;
        };
        let float = |(hi, lo): (u128, u128)| {
            ((Float::with_val(400, hi) << 128u32) + Float::with_val(400, lo)) >> 190u32
        };
        let (fl, fh) = (float(rl), float(rh));
        let (yf, xf) = (Float::with_val(400, y), Float::with_val(400, x));
        let at = |r| Float::with_val_round(400, yf.atan2_ref(&xf), r).0;
        let (vl, vh) = (at(Round::Down), at(Round::Up));
        let (vl, vh) = if neg { (-vh, -vl) } else { (vl, vh) };
        assert!(
            neg == (y < 0.0) && fl <= vl && vh <= fh,
            "{what}: [{fl}, {fh}] does not hold |atan2(y, x)| in [{vl}, {vh}]"
        );
        let want = [atan2_rd(y, x), atan2_ru(y, x), atan2_rn(y, x)];
        for (r, (g, w)) in got.iter().zip(want).enumerate() {
            assert!(
                g.is_none_or(|g| same(g, w)),
                "{what}, {}: {g:?} != MPFR's {w:e}",
                MODES[r]
            );
        }
        if vl < pow2(-7) {
            return Some(f64::NEG_INFINITY);
        }
        let w = Float::with_val(400, &fh - &fl) / &fl;
        Some(w.to_f64().log2())
    }

    // The accurate stage of atan2 holds atan2(y, x) and gives MPFR's roundings, at random
    // arguments of both signs with |y| / |x| log-uniform from 2^-60 to 2^61, or uniform from 1/2
    // to 2, where the reduction takes i up to 64 and turns over at |y| = |x|, and at the hard
    // cases of atan2 in `src/cr/tests/mpfr/hard_cases.wc`. Its bounds are at most 2^-180 of
    // atan2(y, x) apart where |atan2(y, x)| is at least 2^-7, it gives bounds at every hard case
    // with |y| and |x| normal and |y| / |x| at least 2^-180, and no exact check of the stage
    // fails at these arguments (`check_failures`).
    #[test]
    fn acc_atan2_bounds_hold() {
        let mut rng = Rng(213);
        check_failures();
        let mut args = hard_case_args2();
        let hard = args.len();
        for n in 0..20_000 {
            let x = random_sign(&mut rng) * log_uniform(&mut rng, -300, 300);
            let q = if n % 4 == 0 {
                0.5 + rng.below(1 << 53) as f64 / (1u64 << 53) as f64 * 1.5
            } else {
                log_uniform(&mut rng, -60, 60)
            };
            args.push((random_sign(&mut rng) * x.abs() * q, x));
        }
        let normal = f64::MIN_POSITIVE..=f64::MAX;
        let (mut declined, mut widest) = (0, f64::NEG_INFINITY);
        for (n, &(y, x)) in args.iter().enumerate() {
            match check_acc2(y, x) {
                Some(w) => widest = widest.max(w),
                None if n < hard
                    && normal.contains(&y.abs())
                    && normal.contains(&x.abs())
                    && (y / x).abs() >= pow2(-180) =>
                {
                    declined += 1;
                }
                None => {}
            }
        }
        println!(
            "atan2: {} arguments, {declined} hard cases declined, widest 2^{widest:.2}",
            args.len()
        );
        assert!(widest <= -180.0, "atan2: bounds 2^{widest:.2} wide");
        assert_eq!(
            declined, 0,
            "atan2: the stage declined hard cases in its domain"
        );
        assert_eq!(check_failures(), 0, "atan2: an exact check failed");
    }

    // For each rounding of `MODES`, the arguments of atan2 in `src/cr/tests/mpfr/hard_cases.wc`
    // at which the test of the second stage of the fast path fails, so that the call reaches the
    // accurate stage, as ((y, x), whether the stage settles it), as `acc_settles` finds them:
    // with the stage off, `ziv` or `ziv_near` computes atan2(y, x), and with it on, it settles
    // (y, x) where `ziv_level` gives (0, 0), and otherwise the same level as with it off. Those
    // at which the first stage sends atan2 to `ziv` or `ziv_near` at once (`Some(None)`), past
    // the stage, reach it at the same level with the stage on and off, and are not listed.
    // atan2 gives MPFR's roundings at each (`check2`).
    fn acc2_settles() -> [Vec<((f64, f64), bool)>; 3] {
        let mut out: [Vec<((f64, f64), bool)>; 3] = Default::default();
        for (y, x) in hard_case_args2() {
            for (r, up) in [Some(false), Some(true), None].into_iter().enumerate() {
                set_inv_trig_acc(false);
                let (off, level_off) = with_level2(y, x, up);
                set_inv_trig_acc(true);
                let (on, level_on) = with_level2(y, x, up);
                let what = format!("atan2({y:e}, {x:e}), {}", MODES[r]);
                assert!(same(on, off), "{what}");
                if level_off == (0, 0) {
                    continue;
                }
                let first = match up {
                    Some(up) => fast_atan2_dir1::<false>(y, x, up),
                    None => fast_atan2_near1::<false>(y, x),
                };
                if first == Some(None) {
                    assert!(level_on == level_off, "{what}: past the stage");
                } else {
                    assert!(level_on == (0, 0) || level_on == level_off, "{what}");
                    out[r].push(((y, x), level_on == (0, 0)));
                }
            }
            super::check2(y, x);
        }
        out
    }

    // For each rounding of `MODES`, in that order, as (n, left): of the arguments of atan2 in
    // `src/cr/tests/mpfr/hard_cases.wc`, the n that reach the accurate stage, and those at which
    // it declines, so that `ziv` or `ziv_near` computes atan2(y, x), with and without an FMA.
    // It settles the others.
    const ACC2_PINS: [(usize, &[(f64, f64)]); 3] = [(11, &[]), (11, &[]), (14, &[])];

    // Of the hard cases of atan2, as many reach the accurate stage as `ACC2_PINS` says, and the
    // stage leaves to `ziv` and `ziv_near` those that it lists, and only those, as
    // `acc2_settles` finds them.
    #[test]
    fn acc_atan2_settle_pins() {
        let mut found = vec![];
        for (r, cases) in acc2_settles().iter().enumerate() {
            let left: Vec<_> = cases.iter().filter(|c| !c.1).map(|c| c.0).collect();
            println!(
                "atan2 {}: {} reach the stage, {} settled, left {left:?}",
                MODES[r],
                cases.len(),
                cases.len() - left.len()
            );
            found.push((cases.len(), left));
        }
        let pins: Vec<_> = ACC2_PINS
            .iter()
            .map(|&(n, left)| (n, left.to_vec()))
            .collect();
        assert!(found == pins, "not as `ACC2_PINS` has it: found {found:?}");
    }

    // Writes `src/dyadic/atan/acc_table.rs` and `rocq/theories/ModelAccAtanTable.v` with the
    // rows of `acc_atan_rows`. Run by hand, with `--ignored`.
    #[test]
    #[ignore]
    fn write_acc_atan_table() {
        let (rows, pio2) = acc_atan_rows();
        let root = env!("CARGO_MANIFEST_DIR");
        std::fs::write(
            format!("{root}/src/dyadic/atan/acc_table.rs"),
            acc_table_rs(&rows, pio2),
        )
        .unwrap();
        std::fs::write(
            format!("{root}/rocq/theories/ModelAccAtanTable.v"),
            model_acc_atan_table_v(&rows, pio2),
        )
        .unwrap();
    }
}

mod exact_div;
mod exact_div_cases;
mod levels;
mod mpfr_cases;
