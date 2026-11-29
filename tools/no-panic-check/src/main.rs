//! `#[no_panic]` wrappers of the operations of fushimi that README.md lists. `cargo build
//! --release` fails to link, naming the wrapper, if the optimizer has left in one of them a
//! call that can unwind, such as one on a path to a panic. The program does nothing when it
//! runs.

// `#[no_panic]` sees only panics that unwind. Where they abort, every wrapper would pass.
#[cfg(panic = "abort")]
compile_error!("the check needs `panic = \"unwind\"`: with `panic = \"abort\"` it would pass");

use fushimi::{cr, DecInterval, Decoration, Interval, Overlap, Result};
use no_panic::no_panic;
use std::hint::black_box;

/// Defines each wrapper, `#[no_panic]` and out of line, and a function `keep` that passes the
/// address of each to `black_box`. So each wrapper is compiled and linked, and the optimizer
/// knows nothing of its arguments.
macro_rules! wrappers {
    ($($name:ident($($arg:ident: $ty:ty),*) -> $ret:ty { $body:expr })*) => {
        $(
            #[no_panic]
            #[inline(never)]
            fn $name($($arg: $ty),*) -> $ret {
                $body
            }
        )*

        pub fn keep() {
            $(black_box($name as fn($($ty),*) -> $ret);)*
        }
    };
}

mod interval {
    use super::*;

    wrappers! {
        iv_add(x: Interval, y: Interval) -> Interval { x + y }
        iv_sub(x: Interval, y: Interval) -> Interval { x - y }
        iv_mul(x: Interval, y: Interval) -> Interval { x * y }
        iv_div(x: Interval, y: Interval) -> Interval { x / y }
        iv_neg(x: Interval) -> Interval { -x }
        iv_abs(x: Interval) -> Interval { x.abs() }
        iv_max(x: Interval, y: Interval) -> Interval { x.max(y) }
        iv_min(x: Interval, y: Interval) -> Interval { x.min(y) }
        iv_intersection(x: Interval, y: Interval) -> Interval { x.intersection(y) }
        iv_convex_hull(x: Interval, y: Interval) -> Interval { x.convex_hull(y) }
        iv_cancel_minus(x: Interval, y: Interval) -> Interval { x.cancel_minus(y) }
        iv_cancel_plus(x: Interval, y: Interval) -> Interval { x.cancel_plus(y) }
        iv_mul_add(x: Interval, y: Interval, z: Interval) -> Interval { x.mul_add(y, z) }
        iv_mul_rev_to_pair(x: Interval, y: Interval) -> [Interval; 2] { x.mul_rev_to_pair(y) }
        iv_recip(x: Interval) -> Interval { x.recip() }
        iv_sqr(x: Interval) -> Interval { x.sqr() }
        iv_sqrt(x: Interval) -> Interval { x.sqrt() }
        iv_ceil(x: Interval) -> Interval { x.ceil() }
        iv_floor(x: Interval) -> Interval { x.floor() }
        iv_round(x: Interval) -> Interval { x.round() }
        iv_round_ties_even(x: Interval) -> Interval { x.round_ties_even() }
        iv_sign(x: Interval) -> Interval { x.sign() }
        iv_trunc(x: Interval) -> Interval { x.trunc() }
        iv_inf(x: Interval) -> f64 { x.inf() }
        iv_sup(x: Interval) -> f64 { x.sup() }
        iv_mag(x: Interval) -> f64 { x.mag() }
        iv_mig(x: Interval) -> f64 { x.mig() }
        iv_mid(x: Interval) -> f64 { x.mid() }
        iv_rad(x: Interval) -> f64 { x.rad() }
        iv_wid(x: Interval) -> f64 { x.wid() }
        iv_contains(x: Interval, y: f64) -> bool { x.contains(y) }
        iv_disjoint(x: Interval, y: Interval) -> bool { x.disjoint(y) }
        iv_interior(x: Interval, y: Interval) -> bool { x.interior(y) }
        iv_less(x: Interval, y: Interval) -> bool { x.less(y) }
        iv_precedes(x: Interval, y: Interval) -> bool { x.precedes(y) }
        iv_strict_less(x: Interval, y: Interval) -> bool { x.strict_less(y) }
        iv_strict_precedes(x: Interval, y: Interval) -> bool { x.strict_precedes(y) }
        iv_subset(x: Interval, y: Interval) -> bool { x.subset(y) }
        iv_is_common_interval(x: Interval) -> bool { x.is_common_interval() }
        iv_is_empty(x: Interval) -> bool { x.is_empty() }
        iv_is_entire(x: Interval) -> bool { x.is_entire() }
        iv_is_singleton(x: Interval) -> bool { x.is_singleton() }
        iv_overlap(x: Interval, y: Interval) -> Overlap { x.overlap(y) }
        iv_eq(x: Interval, y: Interval) -> bool { x == y }
        iv_try_from(a: f64, b: f64) -> Result<Interval> { Interval::try_from((a, b)) }
        iv_to_be_bytes(x: Interval) -> [u8; 16] { x.to_be_bytes() }
        iv_to_le_bytes(x: Interval) -> [u8; 16] { x.to_le_bytes() }
        iv_to_ne_bytes(x: Interval) -> [u8; 16] { x.to_ne_bytes() }
        iv_try_from_be_bytes(b: [u8; 16]) -> Option<Interval> { Interval::try_from_be_bytes(b) }
        iv_try_from_le_bytes(b: [u8; 16]) -> Option<Interval> { Interval::try_from_le_bytes(b) }
        iv_try_from_ne_bytes(b: [u8; 16]) -> Option<Interval> { Interval::try_from_ne_bytes(b) }
    }
}

mod dec_interval {
    use super::*;

    wrappers! {
        dec_new(x: Interval) -> DecInterval { DecInterval::new(x) }
        dec_set_dec(x: Interval, d: Decoration) -> DecInterval { DecInterval::set_dec(x, d) }
        dec_interval(x: DecInterval) -> Option<Interval> { x.interval() }
        dec_decoration(x: DecInterval) -> Decoration { x.decoration() }
        dec_is_nai(x: DecInterval) -> bool { x.is_nai() }
        dec_add(x: DecInterval, y: DecInterval) -> DecInterval { x + y }
        dec_sub(x: DecInterval, y: DecInterval) -> DecInterval { x - y }
        dec_mul(x: DecInterval, y: DecInterval) -> DecInterval { x * y }
        dec_div(x: DecInterval, y: DecInterval) -> DecInterval { x / y }
        dec_neg(x: DecInterval) -> DecInterval { -x }
        dec_abs(x: DecInterval) -> DecInterval { x.abs() }
        dec_max(x: DecInterval, y: DecInterval) -> DecInterval { x.max(y) }
        dec_min(x: DecInterval, y: DecInterval) -> DecInterval { x.min(y) }
        dec_intersection(x: DecInterval, y: DecInterval) -> DecInterval { x.intersection(y) }
        dec_convex_hull(x: DecInterval, y: DecInterval) -> DecInterval { x.convex_hull(y) }
        dec_cancel_minus(x: DecInterval, y: DecInterval) -> DecInterval { x.cancel_minus(y) }
        dec_cancel_plus(x: DecInterval, y: DecInterval) -> DecInterval { x.cancel_plus(y) }
        dec_mul_add(x: DecInterval, y: DecInterval, z: DecInterval) -> DecInterval {
            x.mul_add(y, z)
        }
        dec_mul_rev_to_pair(x: DecInterval, y: DecInterval) -> [DecInterval; 2] {
            x.mul_rev_to_pair(y)
        }
        dec_recip(x: DecInterval) -> DecInterval { x.recip() }
        dec_sqr(x: DecInterval) -> DecInterval { x.sqr() }
        dec_sqrt(x: DecInterval) -> DecInterval { x.sqrt() }
        dec_ceil(x: DecInterval) -> DecInterval { x.ceil() }
        dec_floor(x: DecInterval) -> DecInterval { x.floor() }
        dec_round(x: DecInterval) -> DecInterval { x.round() }
        dec_round_ties_even(x: DecInterval) -> DecInterval { x.round_ties_even() }
        dec_sign(x: DecInterval) -> DecInterval { x.sign() }
        dec_trunc(x: DecInterval) -> DecInterval { x.trunc() }
        dec_inf(x: DecInterval) -> f64 { x.inf() }
        dec_sup(x: DecInterval) -> f64 { x.sup() }
        dec_mag(x: DecInterval) -> f64 { x.mag() }
        dec_mig(x: DecInterval) -> f64 { x.mig() }
        dec_mid(x: DecInterval) -> f64 { x.mid() }
        dec_rad(x: DecInterval) -> f64 { x.rad() }
        dec_wid(x: DecInterval) -> f64 { x.wid() }
        dec_contains(x: DecInterval, y: f64) -> bool { x.contains(y) }
        dec_disjoint(x: DecInterval, y: DecInterval) -> bool { x.disjoint(y) }
        dec_interior(x: DecInterval, y: DecInterval) -> bool { x.interior(y) }
        dec_less(x: DecInterval, y: DecInterval) -> bool { x.less(y) }
        dec_precedes(x: DecInterval, y: DecInterval) -> bool { x.precedes(y) }
        dec_strict_less(x: DecInterval, y: DecInterval) -> bool { x.strict_less(y) }
        dec_strict_precedes(x: DecInterval, y: DecInterval) -> bool { x.strict_precedes(y) }
        dec_subset(x: DecInterval, y: DecInterval) -> bool { x.subset(y) }
        dec_is_common_interval(x: DecInterval) -> bool { x.is_common_interval() }
        dec_is_empty(x: DecInterval) -> bool { x.is_empty() }
        dec_is_entire(x: DecInterval) -> bool { x.is_entire() }
        dec_is_singleton(x: DecInterval) -> bool { x.is_singleton() }
        dec_overlap(x: DecInterval, y: DecInterval) -> Option<Overlap> { x.overlap(y) }
        dec_eq(x: DecInterval, y: DecInterval) -> bool { x == y }
        dec_try_from(a: f64, b: f64) -> Result<DecInterval> { DecInterval::try_from((a, b)) }
        dec_to_be_bytes(x: DecInterval) -> [u8; 17] { x.to_be_bytes() }
        dec_to_le_bytes(x: DecInterval) -> [u8; 17] { x.to_le_bytes() }
        dec_to_ne_bytes(x: DecInterval) -> [u8; 17] { x.to_ne_bytes() }
        dec_try_from_be_bytes(b: [u8; 17]) -> Option<DecInterval> {
            DecInterval::try_from_be_bytes(b)
        }
        dec_try_from_le_bytes(b: [u8; 17]) -> Option<DecInterval> {
            DecInterval::try_from_le_bytes(b)
        }
        dec_try_from_ne_bytes(b: [u8; 17]) -> Option<DecInterval> {
            DecInterval::try_from_ne_bytes(b)
        }
    }
}

/// The functions of `fushimi::cr` that do not call the kernel of the elementary functions.
/// `hypot_*` do, where the fast path fails (`hypot_odd`), and are not checked (README.md).
mod cr_fns {
    use super::*;

    wrappers! {
        cr_sqrt_rn(x: f64) -> f64 { cr::sqrt_rn(x) }
        cr_sqrt_rd(x: f64) -> f64 { cr::sqrt_rd(x) }
        cr_sqrt_ru(x: f64) -> f64 { cr::sqrt_ru(x) }
    }
}

/// The `*_with` operations of `Interval` and of `DecInterval` at the token type `$s`, under the
/// names that follow it, as a module `$m`. `#[no_panic]` names a wrapper by its name alone, so
/// each token's wrappers have names of their own.
macro_rules! with_token {
    (
        $m:ident, $s:ty,
        $add:ident, $sub:ident, $mul:ident, $div:ident,
        $mul_add:ident, $recip:ident, $sqr:ident, $sqrt:ident,
        $dadd:ident, $dsub:ident, $dmul:ident, $ddiv:ident,
        $dmul_add:ident, $drecip:ident, $dsqr:ident, $dsqrt:ident
    ) => {
        mod $m {
            use super::*;

            wrappers! {
                $add(s: $s, x: Interval, y: Interval) -> Interval { x.add_with(s, y) }
                $sub(s: $s, x: Interval, y: Interval) -> Interval { x.sub_with(s, y) }
                $mul(s: $s, x: Interval, y: Interval) -> Interval { x.mul_with(s, y) }
                $div(s: $s, x: Interval, y: Interval) -> Interval { x.div_with(s, y) }
                $mul_add(s: $s, x: Interval, y: Interval, z: Interval) -> Interval {
                    x.mul_add_with(s, y, z)
                }
                $recip(s: $s, x: Interval) -> Interval { x.recip_with(s) }
                $sqr(s: $s, x: Interval) -> Interval { x.sqr_with(s) }
                $sqrt(s: $s, x: Interval) -> Interval { x.sqrt_with(s) }
                $dadd(s: $s, x: DecInterval, y: DecInterval) -> DecInterval { x.add_with(s, y) }
                $dsub(s: $s, x: DecInterval, y: DecInterval) -> DecInterval { x.sub_with(s, y) }
                $dmul(s: $s, x: DecInterval, y: DecInterval) -> DecInterval { x.mul_with(s, y) }
                $ddiv(s: $s, x: DecInterval, y: DecInterval) -> DecInterval { x.div_with(s, y) }
                $dmul_add(s: $s, x: DecInterval, y: DecInterval, z: DecInterval) -> DecInterval {
                    x.mul_add_with(s, y, z)
                }
                $drecip(s: $s, x: DecInterval) -> DecInterval { x.recip_with(s) }
                $dsqr(s: $s, x: DecInterval) -> DecInterval { x.sqr_with(s) }
                $dsqrt(s: $s, x: DecInterval) -> DecInterval { x.sqrt_with(s) }
            }
        }
    };
}

with_token!(
    baseline,
    fushimi::simd::Baseline,
    baseline_iv_add,
    baseline_iv_sub,
    baseline_iv_mul,
    baseline_iv_div,
    baseline_iv_mul_add,
    baseline_iv_recip,
    baseline_iv_sqr,
    baseline_iv_sqrt,
    baseline_dec_add,
    baseline_dec_sub,
    baseline_dec_mul,
    baseline_dec_div,
    baseline_dec_mul_add,
    baseline_dec_recip,
    baseline_dec_sqr,
    baseline_dec_sqrt
);

#[cfg(target_arch = "x86_64")]
with_token!(
    v2,
    fushimi::simd::V2,
    v2_iv_add,
    v2_iv_sub,
    v2_iv_mul,
    v2_iv_div,
    v2_iv_mul_add,
    v2_iv_recip,
    v2_iv_sqr,
    v2_iv_sqrt,
    v2_dec_add,
    v2_dec_sub,
    v2_dec_mul,
    v2_dec_div,
    v2_dec_mul_add,
    v2_dec_recip,
    v2_dec_sqr,
    v2_dec_sqrt
);

#[cfg(target_arch = "x86_64")]
with_token!(
    v3,
    fushimi::simd::V3,
    v3_iv_add,
    v3_iv_sub,
    v3_iv_mul,
    v3_iv_div,
    v3_iv_mul_add,
    v3_iv_recip,
    v3_iv_sqr,
    v3_iv_sqrt,
    v3_dec_add,
    v3_dec_sub,
    v3_dec_mul,
    v3_dec_div,
    v3_dec_mul_add,
    v3_dec_recip,
    v3_dec_sqr,
    v3_dec_sqrt
);

#[cfg(all(target_arch = "x86_64", feature = "avx512"))]
with_token!(
    v4,
    fushimi::simd::V4,
    v4_iv_add,
    v4_iv_sub,
    v4_iv_mul,
    v4_iv_div,
    v4_iv_mul_add,
    v4_iv_recip,
    v4_iv_sqr,
    v4_iv_sqrt,
    v4_dec_add,
    v4_dec_sub,
    v4_dec_mul,
    v4_dec_div,
    v4_dec_mul_add,
    v4_dec_recip,
    v4_dec_sqr,
    v4_dec_sqrt
);

/// The constructors of the tokens, which detect the CPU's target features.
#[cfg(target_arch = "x86_64")]
mod try_new {
    use super::*;
    use fushimi::simd::{V2, V3};

    wrappers! {
        v2_try_new() -> Option<V2> { V2::try_new() }
        v3_try_new() -> Option<V3> { V3::try_new() }
    }

    #[cfg(feature = "avx512")]
    pub mod v4 {
        use super::*;
        use fushimi::simd::V4;

        wrappers! {
            v4_try_new() -> Option<V4> { V4::try_new() }
        }
    }
}

fn main() {
    interval::keep();
    dec_interval::keep();
    cr_fns::keep();
    baseline::keep();
    #[cfg(target_arch = "x86_64")]
    {
        v2::keep();
        v3::keep();
        try_new::keep();
    }
    #[cfg(all(target_arch = "x86_64", feature = "avx512"))]
    {
        v4::keep();
        try_new::v4::keep();
    }
}
