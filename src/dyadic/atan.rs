// The inverse trigonometric functions atan, asin, acos and atan2 with the dyadic kernel, each
// rounded to an `f64` toward +∞ if `up` and toward -∞ otherwise, and, as `atan_near` and the
// others, to nearest, ties to even, as MPFR rounds them (`src/dyadic.rs` says what `ziv` and
// `ziv_near` return at their caps). `src/mpfr_calls/kernel.rs` makes the first the `atan_rd`,
// `atan_ru` and the others that `src/elementary.rs` calls, `src/cr.rs` makes both the
// `atan_rn`, `atan_rd`, `atan_ru` and the others of `fushimi::cr`, and the tests on 64-bit Linux
// and macOS compare them with those of MPFR, `src/mpfr_calls/mpfr.rs`.
//
// Each function first settles some arguments by rules (atan2 after its stage 0, below, which
// takes none of them but some of the tiny quotients): NaN, ±∞, the arguments outside the
// domains of asin and acos, the arguments of atan and asin of magnitude below 2^-26 and 2^-27,
// whose results are within an ulp of x, those of atan of magnitude at least 2^54, whose results
// round as ±π/2 do, and those of atan2 at which it is a zero, ±π/4, ±π/2, ±3π/4 or ±π, or, for
// x > 0, within an ulp of a quotient y / x that is an `f64` of magnitude below 2^-26, or, to
// nearest, within 2^-3000 of a quotient midway between two `f64`s below 2^-1021, which Ziv's
// strategy would settle only at 32 or 64 limbs, all as MPFR gives them. Ziv's strategy cannot
// settle an argument whose result is an `f64` unless an enclosure has that `f64` as its bound
// in the direction of the rounding (the header of `src/dyadic/exp.rs` says why). The only
// other argument with such a result is 1 for acos, for which the evaluations below give the
// exact enclosure [0, 0]. `ziv` computes the rest from an `Eval`. The functions rounded to
// nearest have the same rules, with 2^-27 (`TINY_NEAR`) for atan and for the quotients of
// atan2, below which the results are less than half an ulp from x and from y / x, and the
// rule of the midway quotients (`midpoint_quotient`). `ziv_near` computes the rest from the
// same `Eval`s.
//
// The evaluations reduce every function to atan w for an enclosure of numbers w >= 0
// (`atan_encl`), which takes atan w = atan u for u = w if w <= `T1`,
// π/4 - atan((1 - w) / (1 + w)) if w < 1, π/4 + atan((w - 1) / (w + 1)) if w <= `T2`, and
// π/2 - atan(1 / w) otherwise, so that |u| <= 0.4144 for an exact w, and then, unless u is at
// most `NO_HALVE`, halves u once, atan u = 2 atan v for v = u / (1 + √(1 + u^2)), so that
// |v| <= 0.199 (`atan_series`). The series atan v = Σ_{k >= 0} (-1)^k v^(2k + 1) / (2k + 1) is
// alternating, so Horner's scheme starts from the enclosure [0, 1 / (2n + 1)] of the scaled
// remainder of the n terms that it leaves out (`series`), where n follows from the exponent of
// v^2 (`terms`). asin and acos take atan(t / √(1 - t^2)) or atan(√(1 - t^2) / t), which
// avoids the cancellation of π/2 - asin t near 1, and atan2 takes atan of |y| / |x| or of
// |x| / |y|, whichever is at most 1. Every quotient is by an enclosure of positive numbers, for
// which `Encl::div` takes 2 quotients of bounds rather than 8.
//
// `rocq/theories/Model.v` transcribes each function of this file except the tests, so it has
// to be updated along with them. The drivers of atan, asin and acos try the accurate stage of
// `src/dyadic/atan/acc.rs` (`acc_atan_dir`, `acc_atan_near` and the others) after the fast
// path and before `ziv` and `ziv_near`: atan and acos in their slow branches `atan_slow_dir`,
// `atan_slow_near`, `acos_slow_dir` and `acos_slow_near`, which `Model.v` transcribes as
// `DyadicAtan.atan_slow_dir_with`, `atan_slow_near_with`, `acos_slow_dir_with` and
// `acos_slow_near_with`, each with the `ziv` or `ziv_near` that the transcriptions of the
// drivers take as a parameter, and asin inline, in `asin_dir_with` and `asin_near_with`. The
// drivers of atan2 try their own accurate stage, of `src/dyadic/atan/acc_atan2.rs`
// (`acc_atan2_dir` and `acc_atan2_near`), after the fast path: in the directions in
// `fast_acc_atan2_dir2`, and to nearest in the slow branch `acc_ziv_atan2_near`, which `Model.v`
// transcribes as `DyadicAtan.acc_ziv_atan2_near_with`. They reach both from stage 0, where its
// rounding test fails, and from `atan2_dir_rest` and `atan2_near_rest`, which take the calls that
// stage 0 does not.
// `rocq/theories/DyAtan.v` and `rocq/theories/DyAsin.v` prove that each of the four functions,
// at finite arguments in its domain (y != 0 or x > 0 for atan2), returns, wherever it returns,
// a value on the side of its result that the rounding is on, and, where a rule settles the
// arguments or a rounding test of `ziv` passes, its result rounded as `mpfr_round` in
// `rocq/theories/Mpfr.v` says. The rules that return
// ±π/4, ±π/2, ±3π/4 or ±π rounded, among them that of atan at |x| >= `HUGE_ATAN`, whose
// result rounds as ±π/2 does (`atan_huge_post` in `DyAtan.v`), take the rounded multiple of π
// from the constants of `pi_times`, not from `ziv`. `DyAtan.v` and `DyAsin.v` build on
// `rocq/theories/DyAtanCore.v` for `series`, `atan_series`, `atan_encl` and `asin_parts`,
// `rocq/theories/AtanSeries.v` for the bounds of the series and the halving,
// `rocq/theories/AtanIdent.v` for the identities that the evaluations use,
// `rocq/theories/DyConstPi.v` for π, `rocq/theories/AtanPiConst.v` for the constants of
// `pi_times` and `pi_times_near`, c π rounded in both directions and to nearest, and
// `rocq/theories/DyAtanTiny.v` for the rules of atan, asin and atan2 at tiny arguments and
// quotients, with `rocq/theories/AtanExactDiv.v` for the quotients that `exact_div` decides in
// `f64`. `rocq/theories/DyAtanNear.v` proves that each of the four functions rounded to
// nearest, at the same arguments, where a rule settles the arguments or a rounding
// test of `ziv_near` passes, returns its result rounded to nearest as `near_round` in
// `rocq/theories/NearF64.v` says, from the same enclosures, bounds and constants and the cells
// of `rocq/theories/NearCells.v`. It builds on
// `rocq/theories/DyAtanMidQ.v` for `midpoint_quotient`, which uses `AtanExactDiv.v` and
// `rocq/theories/MidQuot.v` for its quotient, `rocq/theories/MidRound.v` for its rounding
// toward zero and `rocq/theories/NearAtanMid.v` for atan at the midway quotients.
// `DyAtan.v`, `DyAsin.v` and `DyAtanNear.v` take the arm of the accurate stage from
// `rocq/theories/AccAtan.v`, `rocq/theories/AccAtanAsin.v` and `rocq/theories/AccAtanAcos.v`
// (`acc_atan_dir_correct`, `acc_atan_near_correct` and the same of asin and acos), and
// `DyAtan.v` takes the fast path and the accurate stage of atan2 together from
// `rocq/theories/AccAtan2.v` (`fast_acc_atan2_dir_correct`, of `fast_acc_atan2_dir`, and, after
// stage 0, `fast_acc_atan2_dir2_correct`, of `fast_acc_atan2_dir2`), and
// `DyAtanNear.v` the stage alone (`acc_atan2_near_correct`), so that their theorems hold where
// the stage returns too; the headers of `src/dyadic/atan/acc.rs` and
// `src/dyadic/atan/acc_atan2.rs` name the files that these build on. Both take stage 0 of atan2
// from `rocq/theories/FastAtan2Row.v` (`fast_atan2_dir0_correct`, `fast_atan2_near0_correct`).
// `rocq/theories/DyAtanExact.v` proves that each of the four functions returns its result, in
// both directions, at every finite argument in its domain at which it is an `f64`. These are
// ±0 for atan and asin, y = ±0 with x > 0 for atan2, and 1 for acos: at a result r that is an
// `f64`, cos 2r is rational, (1 - x^2) / (1 + x^2) for atan x, 1 - 2 x^2 for asin x and
// (x^2 - y^2) / (x^2 + y^2) for atan2(y, x), and so is cos r = x for acos x, and
// `cos_irrational` in `rocq/theories/CosIrrational.v` shows that cos r is irrational for every
// rational r other than 0. Other than that, it is not proved that a test passes by the cap of
// `ziv` or of `ziv_near`.
//
// `rocq/theories/DyAtanEvWidth.v` and `rocq/theories/DyAsinEvWidth.v` prove that the
// enclosures of the four evaluations at N limbs, at the arguments at which the drivers take
// them, are at most 2^(7 - 64 N) |f| wide for the result f, from the widths of the operations
// of `Encl` in `rocq/theories/DyWidth.v`, of π in `rocq/theories/DyPiWidth.v`, of `series` and
// `atan_series` in `rocq/theories/DySeriesWidth.v`, of `atan_encl` in
// `rocq/theories/DyAtanWidth.v` and of `asin_parts` in `rocq/theories/DyAsinWidth.v`. With
// `rocq/theories/DyZivGap.v`, a test would pass by the cap at an argument whose result is
// farther than 2^-4089 |f| from every `f64` and, to nearest, from every midpoint of two
// adjacent `f64`s too, but no theorem states that, and it is not proved of any argument that
// its result is that far.
//
// `rocq/theories/DyAtanSome.v` and `rocq/theories/DyAsinSome.v` prove that the models of the
// four functions, in both directions and to nearest, return at every argument, so that they do
// not panic at an `assert!` or `expect` of this file, of `src/dyadic.rs` or of `src/limbs.rs`.
// They build on `rocq/theories/DyNoPanic.v` for the operations of `Encl`, π and `ziv` and
// `ziv_near`, and on `rocq/theories/DyAtanEnclSome.v` for `series`, `atan_series` and
// `atan_encl`, which also shows that `terms` divides by a positive `e`. For the accurate stage,
// `DyAtanSome.v` builds on `acc_atan_dir_some` and `acc_atan_near_some` of `AccAtan.v`, and
// `DyAsinSome.v` on the same of asin and acos of `AccAtanAsin.v` and `AccAtanAcos.v`; for
// atan2, `DyAtanSome.v` builds on `fast_acc_atan2_dir_some` of `AccAtan2.v`, of its fast path
// and stage together, on `fast_acc_atan2_dir2_some` there, of the second stage of the fast path
// and the stage, and on `acc_atan2_near_some` there, of the stage.
// `rocq/theories/FastAtanIndex.v` and `rocq/theories/FastAsinIndex.v` prove that the indices of
// `ATAN_TABLE` and `ASIN_TABLE` are in bounds where `fast_atan_core` and `fast_atan1` are given
// a `th` in [2^-61, 129/128] and `fast_asin_poly` a `t` in [2^-27, 1), and
// `rocq/theories/AtanRowQuot.v` proves that the index of `ATAN_ROW_TABLE` is in bounds where
// `atan_row` is given a `q` in [2^-28, 1], as `row_quot` gives it (`row_index` and
// `row_quot_correct`). That the fast path gives `fast_atan_core`, `fast_atan1` and
// `fast_asin_poly` only arguments in those ranges, that the copy with `FMA` true does not panic
// either, and, as for the rest of the kernel, that the slices of limbs are indexed in bounds
// and that, with overflow checks, the integer arithmetic that `Model.v` computes without a check
// does not overflow, are checked by reading.
//
// atan2 first tries its stage 0 (`fast_atan2_dir0` and `fast_atan2_near0`), before its rules. It
// takes the y and x with |y| and |x| in [2^-256, 2^256) and |y / x| in (2^-27, 2^27)
// (`row_range`), a range in which none of its steps overflows or underflows, so that it scales
// nothing. With one division, it computes the quotient n / d of n = min(|y|, |x|) by
// d = max(|y|, |x|) as a pair q + ql (`row_quot`), atan(q + ql) from the Taylor polynomial of
// degree 8 of atan at c = i / 128, with i the integer nearest 128 q, whose coefficients are a
// row of a table (`atan_row`, `ATAN_ROW_TABLE` of `src/dyadic/atan/row_table.rs`), within
// 21/16 2^-64 of atan(n / d) relatively, and the angle of the octant from that (`row_octant`).
// It rounds that with tests of its own, relative to the angle at 3/2 2^-64 (`row_round_dir` and
// `row_round_near`), and puts the sign of y back. Where the test fails, the call goes to the
// second stage of the fast path below, and past the rules and the first stage: the second stage
// and those after it are right at every finite y and x other than 0. A call that stage 0 does not
// take goes to the rules (`atan2_dir_rest` and `atan2_near_rest`).
//
// atan, asin, acos and atan2 try a fast path after their rules and before `ziv` and `ziv_near`
// (`fast_atan_dir`, `fast_atan_near` and the others), with the rounding tests of
// `src/dyadic/fast.rs` (`round_dir_err` and `round_near_err`), which take a positive result:
// atan, asin and atan2 apply them to |f| and put the sign back. The fast path has two stages: a
// first stage, and, where that returns `None` or its test fails, a second stage in double-double
// (`fast_atan_pos` and the others), whose test takes 2^-70. The first stage of atan and atan2
// (`fast_atan_pos1` and `fast_atan2_pos1`) computes the angles of the second stage by the same
// identities, a part of them in plain `f64`. That of asin and acos is stage 0 (`fast_asin_pos0`
// and `fast_acos_val0`), which computes them from `fast_asin_poly`, without atan, and with no
// division but that of `stage0_sqrt` above 1/2.
// Where the second stage's test fails too, or the fast path declines the argument, atan, asin
// and acos try the accurate stage of `src/dyadic/atan/acc.rs`, whose header says what it
// computes, and call `ziv` or `ziv_near` where it declines too. atan2 tries its own accurate
// stage, of `src/dyadic/atan/acc_atan2.rs`, at 2^-190, where the second stage's test fails
// (`fast_acc_atan2_dir2` and `acc_ziv_atan2_near`), and calls `ziv` or `ziv_near` where it
// declines too, and at once where the first stage declines a result below 2^-1021.
// Those of atan, asin and acos start at 2 limbs, as a test at 1 limb almost never passes after
// a failed test of the second stage, but at 1 limb for acos at 1, which the fast path and the
// accurate stage decline as its result is exact, and those of atan2 start at 1 limb (the
// comment above `acos_start`).
// The core of the second stage (`fast_atan_core`) takes atan t, for a double-double
// t = th + tl in [2^-61, 129/128], as atan c + atan u for c = i / 64,
// with i the integer nearest 64 th, and u = (t - c) / (1 + t c), with atan c in double-double
// from a table (`ATAN_TABLE` of `src/dyadic/atan/tables.rs`), u from `dd_div`, so that
// |u| <= 2^-7, and atan u from the odd Taylor polynomial of degree 11 (`fast_atan_poly`), within
// 2^-74 of atan t relatively. atan takes the core at |x| up to 1 and π/2 - atan(1 / |x|) above it.
// atan2 takes atan of the quotient of the smaller of |y| and |x| by the larger, and then atan q,
// π - atan q, π/2 - atan q or π/2 + atan q by the octant, as the kernel's `Atan2` does
// (`octant`). asin and acos take atan(t / r) up to `ASIN_S` and atan(r / t) above it, for
// r = √(1 - t^2) in double-double (`fast_sqrt1m`, with `dd_sqrt`), as the kernel's
// `asin_parts` does with its own split, and acos takes π/2 - x in double-double at
// |x| < 2^-27, where no rule settles it. The fast path declines atan2 where its result is below
// 2^-1021, as the rounding tests scale by 2^e only for e >= -1021, acos at 1, whose result 0
// the kernel settles exactly, and the arguments at which the core meets 0 < |t - c| < 2^-80, a
// numerator that `dd_div` does not take. The table's points are rational, unlike the
// tan(j π / 256) of CORE-MATH's `atan` [CORE-MATH], so that each c is an `f64` and the table
// is checked from partial sums of the series of atan at rationals. The first stage of atan and
// atan2 does the same with `fast_atan1` in place of the core: the core's c, n = t - c,
// d = 1 + t c and table entry, and then, in plain `f64`, uh = RN(nh / dh) and the rest of the
// quotient from the remainder nh - uh dh, as in `dd_div`, and atan u from the odd Taylor
// polynomial of degree 9, within 2^-64 of atan t relatively, or `None` where |t - c| < 2^-80,
// t = c among them, which it leaves to the second stage. In place of `dd_div`, it takes 1 / |x|
// for atan from `fast_recip`, and the quotient of the significands for atan2 from `fast_quot`. It
// gives its test 2^-62 (`ERR62`) where it calls `fast_atan1`, and 2^-70 on its other arms. Stage
// 0 of asin and acos takes asin t for t <= 1/2 and acos t above it, for t = |x| in [2^-27, 1),
// from `fast_asin_poly`, by the reduction of CORE-MATH's `asin` and `acos` [CORE-MATH] with a
// table of our own (`ASIN_TABLE` of `src/dyadic/atan/asin_table.rs`), within 7 2^-64 of it
// relatively. It takes the angle from that by `octant`, as the second stage does, and gives its
// test 2^-60 (`ERR60`) there, but 2^-61 (`ERR61`) where acos takes the angle from π/2 or π
// (`octant0e`), and 2^-70 on its other arms.
// `rocq/theories/FastAtanCore.v` bounds the error of `fast_atan_core`, from
// `rocq/theories/FastAtanTables.v` for the table and the constants,
// `rocq/theories/FastAtanPoly.v` for the polynomial and `rocq/theories/FastAtanIdent.v` for
// atan c + atan u, and `rocq/theories/FastAtan1.v` that of `fast_atan1`, from
// `rocq/theories/FastAtan1Poly.v` for its polynomial and `rocq/theories/FastAtan1Div.v` and
// `rocq/theories/FastAtan1Rem.v` for its quotient. `rocq/theories/FastAtan1Quot.v` bounds
// `fast_quot` and `fast_recip`, with `rocq/theories/FastAtan1Mid.v`, and
// `rocq/theories/FastAtanAsm.v` proves `pio2_add`, `split` and `octant`, and bounds `octant`
// for an input within a given error d, which the first stages need (`octant_bound`, and
// `octant_wide` for the angles up to 21/20 of stage 0 of asin and acos).
// `rocq/theories/FastAsinPoly.v` bounds the error of `fast_asin_poly`, from
// `rocq/theories/AsinSeries.v` for the series of asin(√s) / √s,
// `rocq/theories/FastAsinTable.v` for the table (which `rocq/theories/ModelAsinTable.v`
// transcribes), `rocq/theories/FastAsinPolyGappa.v` for the round-off of its polynomial, and
// `rocq/theories/FastAsinPolyTail.v`, `rocq/theories/FastAsinPolyRed.v` and
// `rocq/theories/FastAsinPolyB.v` for the steps.
// `rocq/theories/FastAtan.v` proves that the fast paths of atan and atan2 return their results
// rounded, from either stage, with and without an FMA, with `rocq/theories/FastAtanQuot.v` for
// the quotients of the second stage. `rocq/theories/FastAtan2Row.v` proves the same of stage 0
// of atan2, from `rocq/theories/AtanRowQuot.v` for its range and its quotient,
// `rocq/theories/AtanRow.v` for the pair of `atan_row`, and `rocq/theories/AtanRowLast.v` for the
// octant and the rounding tests. `AtanRow.v` builds on `rocq/theories/AtanRowTable.v` for the
// table (which `rocq/theories/ModelAtanRowTable.v` transcribes), `rocq/theories/AtanRowTaylor.v`
// for the series, and `rocq/theories/AtanRowLow.v` and `rocq/theories/AtanRowHigh.v` for the
// round-off at the rows 0 to 2 and at the others.
// `rocq/theories/FastAsin.v` proves the same of asin and acos, from
// `rocq/theories/FastDdSqrt.v` for `dd_sqrt` and `stage0_sqrt`, and
// `rocq/theories/FastAsinSqrt.v`, `rocq/theories/FastAsinQuot.v`,
// `rocq/theories/FastAsinAngle.v` and `rocq/theories/FastAsinReal.v` for the steps of the second
// stage. As those are correct roundings, the theorems of `DyAtan.v`, `DyAsin.v` and
// `DyAtanNear.v` above hold where the fast path returns too.
//
// [CORE-MATH] P. Zimmermann et al., the CORE-MATH project, `src/binary64/atan/atan.c` (MIT
// license), from which no constant or table is copied, and `src/binary64/asin/asin.c` and
// `src/binary64/acos/acos.c` by A. Sibidanov (MIT license), at commit 660067d, whose reduction
// `fast_asin_poly` takes; its table, `ASIN_TABLE`, is our own.

#[cfg(test)]
use super::fast::{fast_enabled, record_fast};
use super::{
    consts::pi,
    exp::{away, toward_zero, two_pow, SHIFTER, TINY_HYP, TINY_NEAR},
    fast::{
        dd_div, dd_sqrt, fast_two_sum, normalize, round_dir_err, round_near_err, two_sum, xor_sign,
    },
    level::level_entry,
    ziv, ziv_near, Dyadic, Encl, Eval,
};
use crate::simd::two_prod_err;
use acc::{acc_acos_dir, acc_acos_near, acc_asin_dir, acc_asin_near, acc_atan_dir, acc_atan_near};
use acc_atan2::{acc_atan2_dir, acc_atan2_near};
use asin_table::ASIN_TABLE;
use row_table::ATAN_ROW_TABLE;
use tables::ATAN_TABLE;

mod acc;
mod acc_atan2;
mod acc_table;
mod asin_table;
mod row_table;
mod tables;
#[cfg(test)]
mod tests;

// 53/128 and 309/128, just below tan(π/8) = √2 - 1 = 0.41421... and 1 + √2 = 2.41421...: the
// bounds of the four cases of `atan_encl`, which keep the argument of the series at most
// (1 - T1) / (1 + T1) = 0.41437 for an exact w.
const T1: f64 = 0.4140625;
const T2: f64 = 2.4140625;

// 3/4: asin and acos take atan(t / √(1 - t^2)) up to it, whose divisor is then at least 0.66,
// and atan(√(1 - t^2) / t) above it.
const ASIN_SPLIT: f64 = 0.75;

// 2^-27: the arguments of smaller magnitude have results within an ulp of x for asin. atan
// takes `TINY_HYP`, 2^-26.
const TINY_ASIN: f64 = 1.0 / 134_217_728.0;

// 2^54: for x >= 2^54, atan x = π/2 - atan(1 / x) is above π/2 - 2^-54, as
// 0 < atan(1 / x) < 1 / x, and so above 1.5707963267948966, the `f64` below π/2, which is
// π/2 - 6.1e-17 (2^-54 is 5.6e-17). atan x and π/2 then lie between the same two adjacent
// `f64`s, and round alike in both directions.
const HUGE_ATAN: f64 = 18_014_398_509_481_984.0;

// 2^-3: `atan_series` takes the series at u itself if the upper bound of u is at most this. For
// u in [0, 2^-3], z = u^2 <= 2^-6 gives at least 5 bits a term, so that `terms` gives at most
// 14 at one limb, and the halving, which costs a square root and a quotient, would save at most
// five of them. z <= 2^-6 is below the 0.0396 and 1/24 up to which the caps of `terms` suffice,
// which 2^-2 would not be. On CORE-MATH's hard cases, 2^-3 takes up to 2,753 fewer instructions
// per call than 2^-8 for asin, 2,229 for acos, 1,480 for atan2 and 430 for atan (5,506 for
// `Interval::asin` of a point), while 3/16 and 105/512 take up to 88 more than 2^-3 for atan2,
// in a crate that links `cr`, built for haswell, cachegrind chase=no (2026-11-21, against
// 53fa1fe).
const NO_HALVE: f64 = 1.0 / 8.0;

// The terms of `series` at `N` limbs for the enclosure `z` of v^2: 1 if z is [0, 0], where
// the series is exact, and otherwise, for z < 2^-e, 14 N, or ceil(64 N / e) if that is fewer,
// at N >= 2, and 16, or ceil(68 / e) if that is fewer, at N = 1. The upper bound of z is
// m 2^exp for a mantissa m of 64 N bits, so that it is below 2^(exp + 64 N), and
// e = -(exp + 64 N) if that is positive. ceil(64 N / e) makes z^n < 2^-(64 N), and so does
// 14 N for z <= 1/24, which gives 4.58 bits a term: v^2 for v = u / (1 + √(1 + u^2)) and
// |u| <= 0.4144 is at most that, and so is u^2 for |u| <= `NO_HALVE`. At N = 1,
// ceil(68 / e) makes z^n < 2^-68, and so does 16 for z <= 0.0396 (4.65 bits a term): one
// limb keeps these 4 extra bits, as with 14 terms and ceil(64 / e) the `atan2` calls that end
// at one limb took up to 1.1 more branch misses per call, up to 0.6 of them in `round::<1>`,
// built for haswell and x86-64, cachegrind chase=no (2026-12-06). `sw_terms` in
// `rocq/theories/DySeriesWidth.v` proves h^n <= 2^-(64 N) for the upper bound h of z where it
// is in [0, 1/24]. At N >= 2 it took 14 N + 2, or ceil((64 N + 4) / e), before. On
// CORE-MATH's hard cases, in a crate that links `cr`, built for haswell, the fewer terms took
// 32.82 to 139.49 fewer instructions per call of atan, asin and acos, or 0.45 to 1.46 % of
// them, in all three roundings, and 33.11 to 140.83 fewer, or 0.44 to 1.46 %, built for x86-64
// with and without an FMA (cachegrind chase=no, 2026-12-06, against 4bb14dc3 with `ziv`
// started at 2 limbs). Together with `pi` read from its table, they took 1,604.38 to 2,005.11
// fewer per call of atan2, which starts at 1 limb, or 6.46 to 8.72 %, built for haswell, and
// 1,667.51 to 2,082.06, or 6.48 to 8.78 %, built for x86-64 (against 4bb14dc3).
fn terms<const N: usize>(z: &Encl<N>) -> u64 {
    let cap = if N == 1 { 16 } else { 14 * N as u64 };
    let bits = 64 * N as i64;
    if z.hi.is_zero() {
        1
    } else if z.hi.exp >= -bits {
        cap
    } else {
        // -bits - exp > 0 does not overflow, as -bits < 0. So e > 0 and the `/` below does not
        // panic (`terms_div_pos` in `rocq/theories/DyAtanEnclSome.v`).
        let e = (-bits - z.hi.exp) as u64;
        // ceil((64 N + 4) / e) at N = 1 and ceil(64 N / e) otherwise, in the form that
        // `rocq/theories/Model.v` transcribes.
        if N == 1 {
            cap.min((64 * N as u64 + 3 + e) / e)
        } else {
            cap.min((64 * N as u64 - 1 + e) / e)
        }
    }
}

// atan v for every v of `v`, by Horner's scheme on the scaled remainders of the series of
// atan v, T_k = (-1)^k (atan v - Σ_{i < k} (-1)^i v^(2i + 1) / (2i + 1)) / v^(2k + 1), with
// T_k = 1 / (2k + 1) at v = 0. They satisfy T_k = 1 / (2k + 1) - v^2 T_(k + 1), and
// atan v = v T_0. The series is alternating with terms that decrease in magnitude, so each T_k
// is in [0, 1 / (2k + 1)], from which the scheme starts at k = `terms`.
fn series<const N: usize>(v: &Encl<N>) -> Encl<N> {
    let one = Encl::point(1.0);
    let z = v.mul(v);
    let n = terms(&z);
    let mut t = Encl {
        lo: Dyadic::ZERO,
        hi: Dyadic::from_f64(1.0).div_u64(2 * n + 1, true),
    };
    for k in (0..n).rev() {
        t = one.div_u64(2 * k + 1).sub(&z.mul(&t));
    }
    v.mul(&t)
}

// atan u for every u of `u`: the series at u if the upper bound of u is at most `NO_HALVE`, and
// otherwise one halving, atan u = 2 atan v for v = u / (1 + √(1 + u^2)), as
// tan(2 atan v) = 2 v / (1 - v^2) = u for that v, and |v| < 1, and the series at v.
fn atan_series<const N: usize>(u: &Encl<N>) -> Encl<N> {
    if u.hi <= Dyadic::from_f64(NO_HALVE) {
        series(u)
    } else {
        let one = Encl::point(1.0);
        series(&u.div(&one.add(&one.add(&u.mul(u)).sqrt()))).shl(1)
    }
}

// atan w for every w of `w`, whose numbers have to be at least 0, by the case of the header
// that the bounds of `w` choose: atan w = π/4 - atan((1 - w) / (1 + w)) and
// π/4 + atan((w - 1) / (w + 1)) for w > -1, and π/2 - atan(1 / w) for w > 0. Each result
// other than that of the series is above π/8 - 2^-12, and atan u is below π/8 + 2^-12, as
// |u| <= 0.4144 for an exact w, so that the sums cancel at most about a bit.
fn atan_encl<const N: usize>(w: &Encl<N>) -> Encl<N> {
    assert!(!w.lo.neg, "atan of a negative enclosure");
    let one = Encl::point(1.0);
    if w.hi <= Dyadic::from_f64(T1) {
        atan_series(w)
    } else if w.hi < one.hi {
        let u = one.sub(w).div(&one.add(w));
        pi::<N>().shl(-2).sub(&atan_series(&u))
    } else if w.lo <= Dyadic::from_f64(T2) {
        let u = w.sub(&one).div(&w.add(&one));
        pi::<N>().shl(-2).add(&atan_series(&u))
    } else {
        pi::<N>().shl(-1).sub(&atan_series(&one.div(w)))
    }
}

// (a, below) for t in [0, 1], where a encloses atan(t / r) = asin t if `below`, that is, if
// t <= `ASIN_SPLIT`, and atan(r / t) = acos t otherwise, for r = √(1 - t^2). 1 - t^2 is
// (1 - t)(1 + t), where 1 - t is exact for t in [1/2, 1], so that r keeps its relative
// precision near t = 1, where it is 0. At t = 1, r and atan(r / t) are the exact [0, 0].
fn asin_parts<const N: usize>(t: f64) -> (Encl<N>, bool) {
    let x = Encl::point(t);
    let one = Encl::point(1.0);
    let r = one.sub(&x).mul(&one.add(&x)).sqrt();
    if t <= ASIN_SPLIT {
        (atan_encl(&x.div(&r)), true)
    } else {
        (atan_encl(&r.div(&x)), false)
    }
}

// c π, for an `f64` c.
struct PiMul(f64);

impl Eval for PiMul {
    fn eval<const N: usize>(&self) -> Encl<N> {
        Encl::point(self.0).mul(&pi::<N>())
    }
}

// k π rounded toward -∞ and toward +∞, as the bits of `f64`s, for k = 1/4, 1/2, 3/4 and 1: the
// `f64`s just below and just above k π. k π lies 0.28 of an ulp above the first for k = 1/4, 1/2
// and 1, where it is `FRAC_PI_4`, `FRAC_PI_2` and `PI`, and 0.21 of an ulp for k = 3/4, so that
// the first is also k π rounded to nearest. `rocq/theories/AtanPiConst.v` proves that the bits
// that `rocq/theories/Model.v` transcribes are these roundings, and the test
// `pi_bounds_are_roundings` checks those here against MPFR.
const PI_QUARTER: [u64; 2] = [0x3fe921fb54442d18, 0x3fe921fb54442d19];
const PI_HALF: [u64; 2] = [0x3ff921fb54442d18, 0x3ff921fb54442d19];
const PI_THREE_QUARTERS: [u64; 2] = [0x4002d97c7f3321d2, 0x4002d97c7f3321d3];
const PI_ONE: [u64; 2] = [0x400921fb54442d18, 0x400921fb54442d19];

// The bounds of k π above for k = 1/4, 1/2, 3/4 and 1, and `None` for any other k.
fn pi_bounds(k: f64) -> Option<[u64; 2]> {
    if k == 0.25 {
        Some(PI_QUARTER)
    } else if k == 0.5 {
        Some(PI_HALF)
    } else if k == 0.75 {
        Some(PI_THREE_QUARTERS)
    } else if k == 1.0 {
        Some(PI_ONE)
    } else {
        None
    }
}

// c π rounded toward +∞ if `up` and toward -∞ otherwise, for an `f64` c != 0, which makes c π
// irrational: from `pi_bounds` for |c| = 1/4, 1/2, 3/4 and 1, the c that `atan` and `atan2`
// pass up to their signs, and from `ziv` for any other c.
//
// Always inlined, as `pi_times_near`, so that `pi_bounds` folds to the two bounds of a constant
// |c| with no call. The two attributes alone make `atan2` take 7.24 (toward -∞) and 6.26 (toward
// +∞) fewer instructions per call on arguments of which half have a finite y != 0 and x = ±0
// (|c| = 1/2), a quarter y = ±0 and x <= -0, and a quarter a finite y != 0 and x = -∞ (|c| = 1
// in both), in a crate that links `cr`, built for haswell, cachegrind chase=no (2026-11-21,
// against 53fa1fe).
#[inline(always)]
fn pi_times(c: f64, up: bool) -> f64 {
    match pi_bounds(c.abs()) {
        // c π lies between lo and hi for c > 0, and between -hi and -lo for c < 0.
        Some([lo, hi]) => {
            f64::from_bits(if up == c.is_sign_positive() { hi } else { lo }).copysign(c)
        }
        None => ziv(&PiMul(c), up, 1),
    }
}

// c π rounded to nearest, ties to even, for an `f64` c != 0: the lower bound of `pi_bounds`, with
// the sign of c, for |c| = 1/4, 1/2, 3/4 and 1, and `ziv_near` otherwise.
//
// Always inlined, as `pi_times`: the two attributes alone make `atan2_near` take 5.50 fewer
// instructions per call on the arguments named there, in a crate that links `cr`, built for
// haswell, cachegrind chase=no (2026-11-21, against 53fa1fe).
#[inline(always)]
fn pi_times_near(c: f64) -> f64 {
    match pi_bounds(c.abs()) {
        Some([lo, _]) => f64::from_bits(lo).copysign(c),
        None => ziv_near(&PiMul(c), 1),
    }
}

// atan x, for a finite x, from atan t for t = |x|, as atan is odd.
struct Atan(f64);

impl Eval for Atan {
    fn eval<const N: usize>(&self) -> Encl<N> {
        let r = atan_encl(&Encl::point(self.0.abs()));
        if self.0 < 0.0 {
            r.neg()
        } else {
            r
        }
    }
}

// atan2(y, x), for finite y != 0 and x != 0, by the octant of (|x|, |y|): atan2(|y|, x) is
// atan(|y| / |x|) for x > 0 and π - atan(|y| / |x|) for x < 0 if |y| <= |x|, and
// π/2 - atan(|x| / |y|) for x > 0 and π/2 + atan(|x| / |y|) for x < 0 otherwise, and
// atan2(-|y|, x) = -atan2(|y|, x). The argument of atan is then in (0, 1].
struct Atan2(f64, f64);

impl Eval for Atan2 {
    fn eval<const N: usize>(&self) -> Encl<N> {
        let (y, x) = (self.0, self.1);
        let (a, b) = (Encl::point(y.abs()), Encl::point(x.abs()));
        let r = if y.abs() <= x.abs() {
            let t = atan_encl(&a.div(&b));
            if x > 0.0 {
                t
            } else {
                pi::<N>().sub(&t)
            }
        } else {
            let t = atan_encl(&b.div(&a));
            let h = pi::<N>().shl(-1);
            if x > 0.0 {
                h.sub(&t)
            } else {
                h.add(&t)
            }
        };
        if y < 0.0 {
            r.neg()
        } else {
            r
        }
    }
}

// asin x, for x in [-1, 1], from asin t for t = |x|, as asin is odd: asin t = π/2 - acos t
// for t above `ASIN_SPLIT`.
struct Asin(f64);

impl Eval for Asin {
    fn eval<const N: usize>(&self) -> Encl<N> {
        let (a, below) = asin_parts(self.0.abs());
        let r = if below { a } else { pi::<N>().shl(-1).sub(&a) };
        if self.0 < 0.0 {
            r.neg()
        } else {
            r
        }
    }
}

// acos x, for x in [-1, 1], from acos t for t = |x|, as acos(-t) = π - acos t:
// acos t = π/2 - asin t for t up to `ASIN_SPLIT`.
struct Acos(f64);

impl Eval for Acos {
    fn eval<const N: usize>(&self) -> Encl<N> {
        let (a, below) = asin_parts(self.0.abs());
        let r = if below { pi::<N>().shl(-1).sub(&a) } else { a };
        if self.0 < 0.0 {
            pi::<N>().sub(&r)
        } else {
            r
        }
    }
}

// 2^25 and 2^1021, by which `tiny_quotient` and `midpoint_quotient` scale |y| to compare it
// with x in `f64`, before they divide.
const TWO_25: f64 = 33_554_432.0;
const TWO_1021: f64 = 0.5 / f64::MIN_POSITIVE;

// 2^-968, 2^128 and 2^996, the bound below which `exact_div` scales y, the scale, and the
// bound on x from which `tiny_quotient` and `midpoint_quotient` divide with `Dyadic`s, and
// 2^-1021, below which the `f64`s are the multiples of 2^-1074.
const TWO_M968: f64 = f64::MIN_POSITIVE * 18_014_398_509_481_984.0;
const TWO_128: f64 = 340_282_366_920_938_463_463_374_607_431_768_211_456.0;
const TWO_996: f64 = TWO_1021 / TWO_25;
const TWO_M1021: f64 = 2.0 * f64::MIN_POSITIVE;

// y / x if it is an `f64`, and `None` otherwise, for finite y != 0 and |y| < x < 2^996.
// q = y / x rounded to nearest is y / x if that is an `f64`, so that y / x is an `f64` exactly
// when q x = y. The function checks q s x = y s for s = 2^128 if |y| < 2^-968 and s = 1
// otherwise, which scales both sides exactly, as |q| <= 1, and |y| < 2^-968 where s = 2^128:
// the product p = qs x rounded to nearest is ys = y s, and the error qs x - p of the product
// is 0, which `two_prod_err` computes exactly where p = ys (T. J. Dekker, A floating-point
// technique for extending the available precision, Numer. Math. 18, 1971, without an FMA).
// There |p| = |ys| is in [2^-968, 2^996), since 2^-1074 2^128 = 2^-946, |qs| <= 2^128 and
// x < 2^996, which are the conditions of `two_prod_is_exact` in `src/simd/generic.rs`. Where
// p != ys, qs x != ys, as ys is an `f64` and would be p. Without the scale, the error of a
// product below 2^-968 can be below the subnormals: y = 2^-1073 and x = 1 + 2^-52 give
// q = 2^-1073, and q x - y = 2^-1125 rounds to 0, while y / x is not an `f64`.
// `rocq/theories/AtanExactDiv.v` proves that an `f64` that the function returns is y / x
// (`exact_div_correct`), and that the function returns the same with and without an FMA
// (`exact_div_fma`).
#[inline(always)]
fn exact_div<const FMA: bool>(y: f64, x: f64) -> Option<f64> {
    let q = y / x;
    let s = if y.abs() < TWO_M968 { TWO_128 } else { 1.0 };
    let (qs, ys) = (q * s, y * s);
    let p = qs * x;
    if p == ys && two_prod_err::<FMA>(qs, x, p) == 0.0 {
        Some(q)
    } else {
        None
    }
}

// y / x, for finite y != 0 and x > 0, if it is an `f64` of magnitude below `TINY_HYP`. The
// first check leaves out, in `f64`, the y and x with |y| 2^25 >= x, at which |y / x| >= 2^-25,
// above `TINY_HYP`, so that the last check gives `None` too: |y| 2^25 is exact for
// |y| < 2^999, subnormal or not, and +∞ otherwise, where |y / x| > 2^999 / 2^1024. Then
// |y| < x, and `exact_div` decides the quotient for x < 2^996, and `tiny_quotient_dyadic`
// from 2^996 on. `rocq/theories/DyAtanTiny.v` proves that an `f64` that the function returns
// is y / x, below `TINY_HYP` in magnitude (`tiny_quotient_correct`), on both paths, with
// `exact_div_correct` for the first; that the function returns every such quotient, the same
// map as the `Dyadic` division alone, the tests check and Rocq does not prove.
//
// `exact_div`, `tiny_quotient` and `midpoint_quotient` are always inlined, and
// `tiny_quotient_dyadic` and `midpoint_quotient_dyadic` never: the `f64` checks then run in
// `atan2` and `atan2_near` without a stack frame of their own, which LLVM by itself builds for
// the `Dyadic`s in every call, so that atan2 takes 10 to 14 fewer instructions per call than
// without the attributes (cachegrind at b626bcf, 4,096 arguments on uniform angles with
// log-uniform radii in [2^-4, 2^4)). The attributes keep that layout if the `Dyadic` parts
// change.
#[inline(always)]
fn tiny_quotient<const FMA: bool>(y: f64, x: f64) -> Option<f64> {
    if y.abs() * TWO_25 >= x {
        return None;
    }
    if x >= TWO_996 {
        return tiny_quotient_dyadic(y, x);
    }
    match exact_div::<FMA>(y, x) {
        Some(q) if q.abs() < TINY_HYP => Some(q),
        _ => None,
    }
}

// `tiny_quotient` with `Dyadic`s, for finite y != 0 and x > 0. q = `lo.to_f64(false)` <= `lo`
// <= y / x <= `hi` <= `hi.to_f64(true)`, so that y / x = q if the two `f64`s are equal. Two
// `f64`s whose quotient is a dyadic number have one of at most 53 bits, which 64 bits hold
// exactly, so that the check finds every such quotient that is an `f64`.
#[inline(never)]
fn tiny_quotient_dyadic(y: f64, x: f64) -> Option<f64> {
    let (a, b) = (Dyadic::<1>::from_f64(y), Dyadic::<1>::from_f64(x));
    let (lo, hi) = (a.div(&b, false), a.div(&b, true));
    let q = lo.to_f64(false);
    if q == hi.to_f64(true) && q.abs() < TINY_HYP {
        Some(q)
    } else {
        None
    }
}

// y / x rounded toward zero to an `f64`, for finite y != 0 and x > 0, if it is an odd multiple
// of 2^-1075, which, for two `f64`s, is below 2^-1022 in magnitude (see
// `midpoint_quotient_dyadic`). The `f64`s below 2^-1021 are the multiples of 2^-1074, so that
// such a quotient q is the midpoint between the two `f64`s q - 2^-1075 and q + 2^-1075. For
// q > 0, atan q is in (q - q^3 / 3, q), and q^3 / 3 < 2^-3000 is less than half an ulp,
// 2^-1075, so that atan q is between q and the `f64` f next to q toward zero, and rounds to
// nearest to f, as it does for q < 0, since atan is odd. Ziv's strategy settles that only at an
// enclosure of atan q narrower than q^3 / 3, which is q^2 / 3, 2^-2045 to 2^-2150, relative to
// q, at 32 or 64 limbs.
//
// The first check leaves out, in `f64`, the y and x with |y| 2^1021 >= x, at which
// |y / x| >= 2^-1021: |y| 2^1021 is exact for |y| < 8, subnormal or not, and +∞ otherwise,
// where |y / x| > 2^3 / 2^1024. For x < 2^996 the function then decides the quotient in `f64`:
// 2y is exact, |2y| < x, and y / x is an odd multiple m 2^-1075 of 2^-1075 below 2^-1022
// exactly when 2y / x, of magnitude below 2^-1020, is an `f64` q (`exact_div`) below 2^-1021
// whose bits are odd: below 2^-1021 the bits of |q| are the integer |q| / 2^-1074. The `f64` with
// the bits of q minus 1 is then (m - 1) 2^-1074 with the sign of y, -0 for m = 1 and y < 0, and
// its product by 0.5, exact as m - 1 is even, the `f64` next to y / x toward zero, with that
// sign. `midpoint_quotient_dyadic` decides it for x >= 2^996. `rocq/theories/DyAtanMidQ.v`
// proves that an `f64` that the function returns is atan(y / x) rounded to nearest
// (`midpoint_quotient_correct`), on both paths, with `exact_div_correct` for the first; that
// the function returns every such quotient, the same map as the `Dyadic` division alone, the
// tests check and Rocq does not prove.
#[inline(always)]
fn midpoint_quotient<const FMA: bool>(y: f64, x: f64) -> Option<f64> {
    if y.abs() * TWO_1021 >= x {
        return None;
    }
    if x >= TWO_996 {
        return midpoint_quotient_dyadic(y, x);
    }
    match exact_div::<FMA>(2.0 * y, x) {
        Some(q) if q.abs() < TWO_M1021 && q.to_bits() & 1 == 1 => {
            Some(f64::from_bits(q.to_bits() - 1) * 0.5)
        }
        _ => None,
    }
}

// `midpoint_quotient` with `Dyadic`s, for finite y != 0 and x > 0.
//
// The mantissas of `a` and `b` are in [2^63, 2^64), so that |y / x| < 2^(a.exp - b.exp + 1),
// which is at most 2^-1021 if a.exp - b.exp <= -1022. The quotients that this check leaves out
// are above 2^(a.exp - b.exp - 1) >= 2^-1022, where no quotient of two `f64`s is a midpoint
// between two `f64`s: for y = Y 2^i and x = X 2^j with odd Y and X, y / x = m 2^c with an odd m
// needs Y = m X, so that m <= |Y| < 2^53, and q = m 2^-1075 < 2^-1022 here, while the midpoints
// above 2^-1022 are the m 2^c with odd m in [2^53, 2^54). Every other quotient q is more than
// |q| 2^-108 from each such midpoint M within a factor 2 of it (|M| >= |q| / 2 gives
// 2^c > |q| 2^-55): q - M = (Y 2^i - m X 2^(j + c)) / (X 2^j), whose numerator is a nonzero
// multiple of 2^min(i, j + c), so that |q - M| >= 2^c / |X| > |q| 2^-108 if j + c <= i, and
// |q - M| >= 2^(i - j) / |X| = |q| / |Y| > |q| 2^-53 otherwise. atan q, within |q|^3 / 3 of
// q, is then more than |q| 2^-109 from every midpoint for |q| < 2^-54, which few limbs settle.
//
// The quotient at 1 limb is exact, `lo` = `hi`, if it is a multiple of 2^-1075 below 2^-1021,
// which has at most 54 bits. `lo` is then m 2^exp for its mantissa m = o 2^t, with o odd and t
// its trailing zeros, so that y / x is an odd multiple of 2^-1075 exactly when exp + t = -1075.
// `lo.to_f64(lo.neg)` rounds it toward -∞ if it is positive and toward +∞ if it is negative.
//
// The first check of `midpoint_quotient` leaves out, in `f64` and before the `Dyadic`s, the y
// and x with |y| 2^1021 >= x, which the check of the exponents leaves out too, so that on this
// path it only saves the `Dyadic`s: that check passes only where |y| < 2^(a.exp + 64) <=
// 2^(b.exp + 63 - 1021) <= x 2^-1021, and so |y| < 8, as x < 2^1024, at which |y| 2^1021 is
// exact, subnormal or not. The tests check this, and Rocq does not prove it:
// `midpoint_quotient_dyadic_correct` of `rocq/theories/DyAtanMidQ.v` uses only the check of
// the exponents.
#[inline(never)]
fn midpoint_quotient_dyadic(y: f64, x: f64) -> Option<f64> {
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

// 2^-70: the bound on |y - (h + l)| of the second stage of every fast path below, for the result
// y scaled by 2^-e, with slack over the 2^-74 relative bound of `fast_atan_core`, and of the arms
// of the first stages and of stage 0 that call neither `fast_atan1` nor `fast_asin_poly`, which
// the second stages have too.
const ERR70: f64 = f64::EPSILON / 262_144.0;

// 2^-62: the same bound for the first stages of atan and atan2 where they call `fast_atan1`, with
// slack over the 2^-64 relative bound of `fast_atan1`.
const ERR62: f64 = f64::EPSILON / 1024.0;

// 2^-80: the smallest numerator that `dd_div` takes.
const TWO_M80: f64 = f64::EPSILON / 268_435_456.0;

// 181/256, just below 1/√2: the fast paths of asin and acos take atan(t / √(1 - t^2)) up to it,
// whose quotient is then at most 0.9998, and atan(√(1 - t^2) / t) above it, whose quotient is
// below 1.0003.
const ASIN_S: f64 = 0.70703125;

// π/2 in double-double, [RN(π/2), RN(π/2 - RN(π/2))], within 2^-107 of it, as the bits of
// `f64`s. π is 2 (π/2), exactly.
const PIO2: [u64; 2] = [0x3ff921fb54442d18, 0x3c91a62633145c07];

// The coefficients of the odd Taylor polynomial of atan, as the bits of `f64`s: `A3` is 1/3 in
// double-double, [RN(1/3), RN(1/3 - RN(1/3))], within 2^-108 of it, and `A<n>` = RN(1/n) for
// n = 5, 7, 9 and 11.
const A3: [u64; 2] = [0x3fd5555555555555, 0x3c75555555555555];
const A5: u64 = 0x3fc999999999999a;
const A7: u64 = 0x3fc2492492492492;
const A9: u64 = 0x3fbc71c71c71c71c;
const A11: u64 = 0x3fb745d1745d1746;

// atan u in double-double for u = uh + ul with 2^-82 <= |uh| <= 2^-7 and |ul| <= 2^-53 |uh|, as
// (ph, pl) with ph = RN(ph + pl): the odd Taylor polynomial u - u^3 B of degree 11, with
// B = 1/3 - v (1/5 - v (1/7 - v (1/9 - v / 11))) for v = u^2, whose truncation is below
// |u|^13 / 13 < 2^-87 |u|, as the series alternates with terms that decrease in magnitude. v and
// u^3 are double-doubles from `two_prod_err` [Dekker], B is 1/3 in double-double less v times
// the rest in plain `f64`, where Fast2Sum applies as v < 2^-14, and u^3 B is the exact product of
// the high parts plus the cross products. u^3 / 3 rounded alone would cost 2^-68.6 of atan u at
// |u| = 2^-7. `rocq/theories/FastAtanPoly.v` proves that ph + pl is within 2^-78 |u| of atan u,
// and that it is the same with and without an FMA (`fast_atan_poly_correct` and
// `fast_atan_poly_fma`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_atan_poly<const FMA: bool>(uh: f64, ul: f64) -> (f64, f64) {
    let vh = uh * uh;
    let vl = two_prod_err::<FMA>(uh, uh, vh) + 2.0 * (uh * ul);
    let a = f64::from_bits(A5)
        - vh * (f64::from_bits(A7) - vh * (f64::from_bits(A9) - vh * f64::from_bits(A11)));
    let (bh, b0) = fast_two_sum(f64::from_bits(A3[0]), -(vh * a));
    let bl = b0 + f64::from_bits(A3[1]);
    let wh = uh * vh;
    let wl = two_prod_err::<FMA>(uh, vh, wh) + (uh * vl + ul * vh);
    let ch = wh * bh;
    let cl = two_prod_err::<FMA>(wh, bh, ch) + (wh * bl + wl * bh);
    // ch is about u^3 / 3, below |u| 2^-15, so that Fast2Sum applies, twice.
    let (sh, s0) = fast_two_sum(uh, -ch);
    fast_two_sum(sh, (s0 + ul) - cl)
}

// atan t in double-double for t = th + tl with 2^-61 <= th <= 129/128 and |tl| <= 2^-53 th, as
// (ah, al) with ah = RN(ah + al) and |ah + al - atan t| <= 2^-74 atan t, or `None` where
// 0 < |t - c| < 2^-80 for the c below, which no t with tl = 0 gives. For c = i / 64, with i
// = 64 th rounded to an integer, atan t = atan c + atan u for u = (t - c) / (1 + t c), with
// |u| <= 2^-7, atan c in double-double from `ATAN_TABLE`, and atan u from `fast_atan_poly`.
// Where i = 0, t <= 1/128, and the polynomial takes t itself. th - c is exact and th c is
// exact as a pair, as the comments below say.
// `rocq/theories/FastAtanCore.v` proves the bound, and that the result is the same with and
// without an FMA (`fast_atan_core_correct` and `fast_atan_core_fma`).
//
// Always inlined: under `cfg(fushimi_kernel_dispatch)` as the dispatch of `level.rs` requires,
// and in the other builds too, where LLVM, left to itself, kept it out of line for haswell.
// There, inlining it makes `atan2` take 7.83 (toward -∞ and +∞) to 8.91 (to nearest)
// and `atan` 2.03 (to nearest) to 3.23 (toward -∞ and +∞) fewer instructions per call on
// CORE-MATH's hard cases, and no more on any other set of arguments counted, in a crate that
// links `cr`, built for haswell, cachegrind chase=no (2026-11-21, against 53fa1fe with the two
// tests of `nh` below merged). The other targets were not counted.
#[inline(always)]
fn fast_atan_core<const FMA: bool>(th: f64, tl: f64) -> Option<(f64, f64)> {
    // 64 th < 2^51, so adding and subtracting `SHIFTER` rounds it to an integer, within 1/2, and
    // i is in [0, 64]. ks is the integer SHIFTER + i, so its low 32 bits are i. For th in
    // [2^-61, 129/128], `fast_atan_index` in `rocq/theories/FastAtanIndex.v` proves that the
    // index is in [0, 64], here and in `fast_atan1`.
    let ks = th * 64.0 + SHIFTER;
    let kf = ks - SHIFTER;
    let i = ks.to_bits() as i32 as i64;
    if i == 0 {
        return Some(fast_atan_poly::<FMA>(th, tl));
    }
    let [gh, gl] = ATAN_TABLE[i as usize];
    let (gh, gl) = (f64::from_bits(gh), f64::from_bits(gl));
    let c = kf * (1.0 / 64.0);
    // n = t - c = nh + nl exactly: th - c is exact by Sterbenz's lemma, as c / 2 <= th <= 2 c,
    // and a multiple of ulp(th), so that it is 0 or above |tl| in magnitude and Fast2Sum
    // applies [Dekker].
    let (nh, nl) = fast_two_sum(th - c, tl);
    if nh.abs() < TWO_M80 {
        // t = c where nh = 0.
        return if nh == 0.0 { Some((gh, gl)) } else { None };
    }
    // d = 1 + t c = dh + dl up to 2^-104 d: th c = p + pe exactly [Dekker], and 1 + p = s + s0
    // exactly by TwoSum [Knuth], as p may exceed 1.
    let p = th * c;
    let pe = two_prod_err::<FMA>(th, c, p);
    let (s, s0) = two_sum(1.0, p);
    let (dh, dl) = fast_two_sum(s, s0 + (pe + tl * c));
    // u = n / d, by `dd_div`, which takes a positive numerator.
    let (uh, ul) = if nh > 0.0 {
        dd_div::<FMA>(nh, nl, dh, dl)
    } else {
        let (qh, ql) = dd_div::<FMA>(-nh, -nl, dh, dl);
        (-qh, -ql)
    };
    let (ph, pl) = fast_atan_poly::<FMA>(uh, ul);
    // atan c >= atan(1/64) > 2^-7 >= |atan u|, so that Fast2Sum applies, twice.
    let (sh, s1) = fast_two_sum(gh, ph);
    Some(fast_two_sum(sh, s1 + (gl + pl)))
}

// atan t in double-double for t = th + tl as `fast_atan_core` takes it, with the same c, n and
// d, but in plain `f64` past them, as (ah, al) with ah = RN(ah + al) and
// |ah + al - atan t| <= 2^-64 atan t, or `None` where |t - c| < 2^-80, also at t = c, where the
// core returns atan c from its table. u = n / d is uh = RN(nh / dh) and ul, the rest of the
// quotient from the remainder nh - uh dh, which is an `f64` [Boldo-Daumas] and exact as in
// `dd_div`, without its sign split. atan u is u - u^3 B for the odd Taylor polynomial of degree
// 9, with B = 1/3 - v (1/5 - v (1/7 - v / 9)) for v = uh^2, all in `f64`, whose truncation is
// below |u|^11 / 11 < 2^-80 for |u| <= 2^-7. Where i = 0, the polynomial takes th itself.
// `rocq/theories/FastAtan1.v` proves the bound, and that the result is the same with and
// without an FMA (`fast_atan1_correct` and `fast_atan1_fma`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_atan1<const FMA: bool>(th: f64, tl: f64) -> Option<(f64, f64)> {
    // ks is the integer SHIFTER + i, so its low 32 bits are i.
    let ks = th * 64.0 + SHIFTER;
    let kf = ks - SHIFTER;
    let i = ks.to_bits() as i32 as i64;
    if i == 0 {
        // th <= 2^-7, and th^3 B < 2^-15 th, so that Fast2Sum applies.
        let v = th * th;
        let b = f64::from_bits(A3[0])
            - v * (f64::from_bits(A5) - v * (f64::from_bits(A7) - v * f64::from_bits(A9)));
        return Some(fast_two_sum(th, tl - (th * v) * b));
    }
    let [gh, gl] = ATAN_TABLE[i as usize];
    let (gh, gl) = (f64::from_bits(gh), f64::from_bits(gl));
    let c = kf * (1.0 / 64.0);
    // n = t - c = nh + nl and d = 1 + t c = dh + dl as in `fast_atan_core`.
    let (nh, nl) = fast_two_sum(th - c, tl);
    if nh.abs() < TWO_M80 {
        return None;
    }
    let p = th * c;
    let pe = two_prod_err::<FMA>(th, c, p);
    let (s, s0) = two_sum(1.0, p);
    let (dh, dl) = fast_two_sum(s, s0 + (pe + tl * c));
    // (nh - q) - qe = nh - uh dh exactly: q + qe = uh dh exactly [Dekker], and nh - q is exact
    // by Sterbenz's lemma.
    let uh = nh / dh;
    let q = uh * dh;
    let qe = two_prod_err::<FMA>(uh, dh, q);
    let ul = ((((nh - q) - qe) + nl) - uh * dl) / dh;
    let v = uh * uh;
    let b = f64::from_bits(A3[0])
        - v * (f64::from_bits(A5) - v * (f64::from_bits(A7) - v * f64::from_bits(A9)));
    // atan c >= atan(1/64) > 2^-7 >= |uh|, so that Fast2Sum applies, twice.
    let (sh, s1) = fast_two_sum(gh, uh);
    Some(fast_two_sum(sh, s1 + (gl + (ul - (uh * v) * b))))
}

// n / d in double-double for n and d in [1, 2), as (qh, ql) with qh = RN(n / d) and
// |ql| <= 2^-53 qh: p + pe = qh d exactly [Dekker], n - p is exact by Sterbenz's lemma, and
// the remainder n - qh d is an `f64` [Boldo-Daumas], so that n / d = qh + (n - qh d) / d.
// `rocq/theories/FastAtan1Quot.v` proves that qh + ql is within 2^-105 of n / d relatively
// (`fast_quot_correct`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_quot<const FMA: bool>(n: f64, d: f64) -> (f64, f64) {
    let qh = n / d;
    let p = qh * d;
    let pe = two_prod_err::<FMA>(qh, d, p);
    (qh, ((n - p) - pe) / d)
}

// 1 / t in double-double for t in (1, 2^54), as `fast_quot` with n = 1, but with the remainder
// r = 1 - qh t times qh in place of r / t: 1 / t = qh + r / t, and r / t - r qh = r^2 / t.
// `rocq/theories/FastAtan1Quot.v` proves that qh + ql is within 2^-104 of 1 / t relatively
// (`fast_recip_correct`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_recip<const FMA: bool>(t: f64) -> (f64, f64) {
    let qh = 1.0 / t;
    let p = qh * t;
    let pe = two_prod_err::<FMA>(qh, t, p);
    (qh, ((1.0 - p) - pe) * qh)
}

// f π/2 + (rh + rl) in double-double, for f = 1/2 or 1, |rh| <= 3/2 f and |rl| <= 2^-52, as
// (h, l) with h = RN(h + l) within 2^-102 of it: f `PIO2` is within 2^-107 of f π/2, and its high
// part is above |rh|, so that Fast2Sum applies, twice [Dekker]. `rocq/theories/FastAtanAsm.v`
// proves it (`pio2_add_wide`, and `pio2_add_correct` for |rh| <= f). Stage 0 of asin passes
// |rh| up to π/3 with f = 1.
fn pio2_add(f: f64, rh: f64, rl: f64) -> (f64, f64) {
    let (s, s0) = fast_two_sum(f64::from_bits(PIO2[0]) * f, rh);
    fast_two_sum(s, (s0 + f64::from_bits(PIO2[1]) * f) + rl)
}

// (m, e) with v = m 2^e exactly and m in [1, 2), for a finite v > 0 (`split_correct` in
// `rocq/theories/FastAtanAsm.v`).
fn split(v: f64) -> (f64, i64) {
    let (mut b, mut e) = (v.to_bits(), 0);
    if b < 1 << 52 {
        // A subnormal v: v 2^52 is exact and normal.
        b = (v * two_pow(52)).to_bits();
        e = -52;
    }
    e += (b >> 52) as i64 - 1023;
    (
        f64::from_bits((b & 0x000f_ffff_ffff_ffff) | 0x3ff0_0000_0000_0000),
        e,
    )
}

// The result of every fast path below but stage 0 of atan2, which has `row_octant`, from
// r = rh + rl in [0, 4/5], an angle in double-double, or in [0, π/3] from stage 0 of asin and
// acos at t > 1/2, which takes acos t there, in the arm (true, false) for asin and the arms
// (false, false) and (false, true) for acos:
// (h, l, e, err) with |f 2^-e - (h + l)| <= err for f = r if not `swap` and not `neg`, π - r
// if `neg` only, π/2 - r if `swap` only, and π/2 + r if both, as in the octants of atan2. Each
// sum other than r is at least π/2 - π/3 = π/6 > 1/2, and those that reach above 2 are halved, so
// that h is in (1/2, 2), as the rounding tests take it. `rocq/theories/FastAtanAsm.v` proves the
// bound with err = 2^-70 for r within 2^-73 of an angle in (0, 4/5], and within 2^-73 of it
// relatively, with the angle at least 2^-1020, where f is that angle itself (`octant_correct`),
// and bounds |f 2^-e - (h + l)| by 3 d for r within d of the angle in the same senses, for
// 2^-100 <= d <= 2^-60, which the first stages need (`octant_bound`), and bounds it in the same
// way for angles up to 21/20, which stage 0 of asin and acos needs (`octant_wide`).
//
// Always inlined: LLVM by itself called it out of line from the first stage that `acos_dir` had
// before stage 0, at 15 to 19 more instructions per directed `acos` on x uniform in [-1, 1), on
// x of either sign with |x| log-uniform in [2^-30, 1) or with 1 - 2^-8 < |x| <= 1, and on
// CORE-MATH's hard cases, in a crate that links `cr` (cachegrind). For |x| < 2^-27, where acos
// does not reach it, the attribute costs up to 1 more, and 0.56 more on |x| log-uniform over
// every exponent below 0, most of which are below 2^-27. These counts were taken before stage 0.
#[inline(always)]
fn octant(swap: bool, neg: bool, rh: f64, rl: f64) -> (f64, f64, i64, f64) {
    match (swap, neg) {
        (false, false) => {
            let (h, l, k) = normalize(rh, rl);
            (h, l, k, ERR70)
        }
        // π - r = 2 (π/2 - r / 2), in [2π/3, π].
        (false, true) => {
            let (h, l) = pio2_add(1.0, -0.5 * rh, -0.5 * rl);
            (h, l, 1, ERR70)
        }
        // π/2 - r, in [π/6, π/2].
        (true, false) => {
            let (h, l) = pio2_add(1.0, -rh, -rl);
            (h, l, 0, ERR70)
        }
        // π/2 + r = 2 (π/4 + r / 2), in [π/2, π/2 + 4/5].
        (true, true) => {
            let (h, l) = pio2_add(0.5, 0.5 * rh, 0.5 * rl);
            (h, l, 1, ERR70)
        }
    }
}

// atan t as (h, l, e, err), with |atan t 2^-e - (h + l)| <= err, for t in [2^-27, 2^54), or
// `None` where the core returns `None`: the core at t itself up to 1, and π/2 - atan(1 / t)
// above it, with 1 / t in double-double from `dd_div` at m in [1, 2), for t = m 2^k, scaled
// by 2^-k, which is exact but for the low part where it is subnormal.
// `rocq/theories/FastAtan.v` proves the bound, with err = 2^-p for a p in [55, 105] and e in
// [-1021, 1022], and that the result is the same with and without an FMA
// (`fast_atan_pos_correct` and `fast_atan_pos_fma`), and the same of `fast_atan2_pos` below
// (`fast_atan2_pos_correct` and `fast_atan2_pos_fma`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_atan_pos<const FMA: bool>(t: f64) -> Option<(f64, f64, i64, f64)> {
    if t <= 1.0 {
        let (ah, al) = fast_atan_core::<FMA>(t, 0.0)?;
        Some(octant(false, false, ah, al))
    } else {
        let (m, k) = split(t);
        let (qh, ql) = dd_div::<FMA>(1.0, 0.0, m, 0.0);
        let p = two_pow(-k);
        let (ah, al) = fast_atan_core::<FMA>(qh * p, ql * p)?;
        Some(octant(true, false, ah, al))
    }
}

// atan2(a, x) as (h, l, e, err) for a = |y| and b = |x|, finite and nonzero, and neg = x < 0, or
// `None` where the result is below 2^-1021 or the core returns `None`. For n = min(a, b),
// d = max(a, b) and q = n / d in (0, 1], atan2(a, x) is atan q, π - atan q, π/2 - atan q or
// π/2 + atan q, by the octant, as in the kernel's `Atan2`. q is (mn / md) 2^(en - ed) for
// n = mn 2^en and d = md 2^ed with mn and md in [1, 2), whose quotient `dd_div` takes.
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_atan2_pos<const FMA: bool>(a: f64, b: f64, neg: bool) -> Option<(f64, f64, i64, f64)> {
    let swap = a > b;
    let (n, d) = if swap { (b, a) } else { (a, b) };
    let (mn, en) = split(n);
    let (md, ed) = split(d);
    let e = en - ed;
    let (qh, ql) = dd_div::<FMA>(mn, 0.0, md, 0.0);
    let (rh, rl) = if e >= -60 {
        // q >= 2^-61, scaled as in `fast_atan_pos`.
        let p = two_pow(e);
        fast_atan_core::<FMA>(qh * p, ql * p)?
    } else if swap || neg {
        // q < 2^-59, and atan q is within q^3 / 3 + 2^-53 q + 2^-1075 < 2^-110 of RN(n / d), which
        // only adds to π/2 or π.
        (n / d, 0.0)
    } else {
        // atan q is within q^3 / 3 < 2^-118 q of q. The results below 2^-1021 fall through to
        // the kernel: the rounding tests scale by 2^e only for e >= -1021.
        let (h, l, k) = normalize(qh, ql);
        return if e + k < -1021 {
            None
        } else {
            Some((h, l, e + k, ERR70))
        };
    };
    Some(octant(swap, neg, rh, rl))
}

// √(1 - t^2) in double-double for t in [2^-27, 1): t^2 = p + pe exactly [Dekker], 1 - p = s + s0
// exactly by Fast2Sum, and m = 1 - t^2 within 2^-106 of it, with m >= 2^-53 and |ml| <= 2^-53 mh,
// which `dd_sqrt` takes. Where p >= 1/2, 1 - p is exact by Sterbenz's lemma, and so is m.
// `rocq/theories/FastAsinSqrt.v` proves that the result is within 2^-99 of √(1 - t^2)
// relatively (`fast_sqrt1m_correct`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_sqrt1m<const FMA: bool>(t: f64) -> (f64, f64) {
    let p = t * t;
    let pe = two_prod_err::<FMA>(t, t, p);
    let (s, s0) = fast_two_sum(1.0, -p);
    let (mh, ml) = fast_two_sum(s, s0 - pe);
    dd_sqrt::<FMA>(mh, ml)
}

// atan(t / r), which is asin t, for t <= `ASIN_S`, and atan(r / t), which is acos t, above it,
// for r = √(1 - t^2) and t in [2^-27, 1), as the kernel's `asin_parts`, in double-double.
// `rocq/theories/FastAsin.v` proves that it is within 2^-73 of that relatively
// (`fast_asin_atan_correct`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_asin_atan<const FMA: bool>(t: f64) -> Option<(f64, f64)> {
    let (rh, rl) = fast_sqrt1m::<FMA>(t);
    let (qh, ql) = if t <= ASIN_S {
        dd_div::<FMA>(t, 0.0, rh, rl)
    } else {
        dd_div::<FMA>(rh, rl, t, 0.0)
    };
    fast_atan_core::<FMA>(qh, ql)
}

// asin t as (h, l, e, err), for t in [2^-27, 1], or `None` where the core returns `None`:
// asin 1 = π/2, and π/2 - acos t above `ASIN_S`.
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_asin_pos<const FMA: bool>(t: f64) -> Option<(f64, f64, i64, f64)> {
    if t == 1.0 {
        return Some((f64::from_bits(PIO2[0]), f64::from_bits(PIO2[1]), 0, ERR70));
    }
    let (ch, cl) = fast_asin_atan::<FMA>(t)?;
    Some(octant(t > ASIN_S, false, ch, cl))
}

// acos x as (h, l, e, err), for |x| <= 1, or `None` at x = 1, whose result 0 the kernel settles,
// and where the core returns `None`. For |x| < 2^-27, acos x = π/2 - asin x is within
// |x|^3 < 2^-81 of π/2 - x, as x < asin x <= x + x^3 for 0 < x < 2^-27. Otherwise, for
// t = |x|, acos t is π/2 - asin t up to `ASIN_S`, and acos(-t) = π - acos t.
// `rocq/theories/FastAsin.v` proves the bounds of this function and of `fast_asin_pos`, as
// `fast_atan_pos` has them, and that they are the same with and without an FMA
// (`fast_asin_pos_correct`, `fast_acos_val_correct`, `fast_asin_pos_fma` and
// `fast_acos_val_fma`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_acos_val<const FMA: bool>(x: f64) -> Option<(f64, f64, i64, f64)> {
    if x == 1.0 {
        return None;
    }
    if x.abs() < TINY_ASIN {
        let (h, l) = pio2_add(1.0, -x, 0.0);
        return Some((h, l, 0, ERR70));
    }
    if x == -1.0 {
        // π.
        return Some((f64::from_bits(PIO2[0]), f64::from_bits(PIO2[1]), 1, ERR70));
    }
    // π/2 - asin t and π/2 + asin t up to `ASIN_S`, and acos t and π - acos t above it.
    let t = x.abs();
    let (ch, cl) = fast_asin_atan::<FMA>(t)?;
    Some(octant(t <= ASIN_S, x < 0.0, ch, cl))
}

// The first stage of `fast_atan_pos`: the same, from `fast_atan1` in place of the core, with
// err = `ERR62`, and with 1 / t from `fast_recip` above 1. `rocq/theories/FastAtan.v` proves it
// as `fast_atan_pos` (`fast_atan_pos1_correct` and `fast_atan_pos1_fma`), and the same of the
// first stages of `fast_atan2_pos` below (`fast_atan2_pos1_correct` and `fast_atan2_pos1_fma`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_atan_pos1<const FMA: bool>(t: f64) -> Option<(f64, f64, i64, f64)> {
    if t <= 1.0 {
        let (ah, al) = fast_atan1::<FMA>(t, 0.0)?;
        let (h, l, e, _) = octant(false, false, ah, al);
        Some((h, l, e, ERR62))
    } else {
        let (qh, ql) = fast_recip::<FMA>(t);
        let (ah, al) = fast_atan1::<FMA>(qh, ql)?;
        let (h, l, e, _) = octant(true, false, ah, al);
        Some((h, l, e, ERR62))
    }
}

// The first stage of `fast_atan2_pos`: the same, from `fast_atan1` in place of the core, with
// err = `ERR62` where it is taken, and with the quotient of the significands from `fast_quot`,
// as `Some(Some(..))`. The results below 2^-1021 are `Some(None)`: the second stage would send
// them to the kernel too. `None` is where `fast_atan1` returns `None`.
// Always inlined: LLVM by itself keeps it out of line, with a stack frame of its own and its
// result through memory, at which atan2 takes 26.75 (rn) and 23.75 (rd, ru) more instructions
// per call, 255.9, 262.1 and 262.1 against 229.2, 238.4 and 238.4, on y and x uniform in
// [-10, 10), 26.74 and 23.77 more, 256.4, 264.6 and 264.6 against 229.6, 240.9 and 240.9, on
// uniform angles with log-uniform radii in [2^-4, 2^4), up to 28.65 more on the other random
// sets and 20.85 to 22.28 more on CORE-MATH's hard cases, with about 2 more conditional
// branches per call, in a crate that links `cr`, built for haswell, cachegrind chase=no, 4,096
// arguments per set (2026-11-21, against 53fa1fe).
#[inline(always)]
fn fast_atan2_pos1<const FMA: bool>(
    a: f64,
    b: f64,
    neg: bool,
) -> Option<Option<(f64, f64, i64, f64)>> {
    let swap = a > b;
    let (n, d) = if swap { (b, a) } else { (a, b) };
    let (mn, en) = split(n);
    let (md, ed) = split(d);
    let e = en - ed;
    let (qh, ql) = fast_quot::<FMA>(mn, md);
    if e >= -60 {
        let p = two_pow(e);
        let (rh, rl) = fast_atan1::<FMA>(qh * p, ql * p)?;
        let (h, l, k, _) = octant(swap, neg, rh, rl);
        Some(Some((h, l, k, ERR62)))
    } else if swap || neg {
        Some(Some(octant(swap, neg, n / d, 0.0)))
    } else {
        let (h, l, k) = normalize(qh, ql);
        if e + k < -1021 {
            Some(None)
        } else {
            Some(Some((h, l, e + k, ERR70)))
        }
    }
}

// 3/2 2^-64: the bound of the rounding tests of stage 0 of atan2, relative to h, with slack
// over the 175/128 2^-64 h within which `row_octant` gives the angle.
const ROW_TEST: f64 = 1.5 * f64::EPSILON / 4096.0;

// 0, π/2, π and π/2 in double-double, which stage 0 of atan2 adds ±atan(n / d) to, by the index
// `swap` + 2 `neg` of the octant. The products by 2 are exact.
const ROW_BASE: [(f64, f64); 4] = {
    let (h, l) = (f64::from_bits(PIO2[0]), f64::from_bits(PIO2[1]));
    [(0.0, 0.0), (h, l), (2.0 * h, 2.0 * l), (h, l)]
};

// Whether stage 0 of atan2 takes a = |y| and b = |x|: 2^-256 <= a, b < 2^256 and
// 2^-27 < a / b < 2^27, from their bits. The first holds iff both exponent fields are in
// [767, 1279), and the second iff the bits of a and b differ by less than 27 2^52, as they are
// linear in the significand between two powers of 2. It is false for the zeros, the
// subnormals, the infinities and NaN. `rocq/theories/AtanRowQuot.v` proves that the arguments
// that it takes are in the range of the proofs of the functions below (`row_range_args`).
#[inline(always)]
fn row_range(a: f64, b: f64) -> bool {
    const K: u64 = 27 << 52;
    const L: u64 = (1023 - 256) << 52;
    let (a, b) = (a.to_bits(), b.to_bits());
    (a.wrapping_sub(L) | b.wrapping_sub(L)) >> 61 == 0
        && a.wrapping_sub(b).wrapping_add(K - 1) < 2 * K - 1
}

// n / d as q + ql, with one division, for n <= d in the range of `row_range`, where no product
// overflows or loses bits below 2^-1074: q = RN(n RN(1 / d)), and the rest n / d - q =
// (n - q d) / d from the same RN(1 / d). p + pe = q d exactly [Dekker], and n - p is exact by
// Sterbenz's lemma, but q is not always RN(n / d), so that n - q d can need 54 bits and the
// subtraction of pe can round, which costs 2^-53 of ql. `rocq/theories/AtanRowQuot.v` proves
// that q + ql is within 2^-102 q of n / d, and q in [2^-28, 1] (`row_quot_correct`).
#[inline(always)]
fn row_quot<const FMA: bool>(n: f64, d: f64) -> (f64, f64) {
    let v = 1.0 / d;
    let q = n * v;
    let p = q * d;
    let pe = two_prod_err::<FMA>(q, d, p);
    (q, ((n - p) - pe) * v)
}

// atan(q + ql) in double-double, as (rh, rl) with rh = RN(rh + rl), for (q, ql) from `row_quot`:
// the Taylor polynomial of degree 8 of atan at c = i / 128 in h = q - c, for the integer i
// nearest 128 q, so that |h| <= 2^-8 and h is exact, with the coefficients from the row i of
// `ATAN_ROW_TABLE`, and the derivative of the terms of degree 1 and 2 times ql. atan c and the
// coefficient of h are the double-doubles k(0) + k(1) and k(2) + k(3), and that of h^n is
// k(n + 2) for n >= 2. h k(2) is exact as p1 + e1 [Dekker]. The rest is in plain `f64`: `tail` is
// the sum of the terms from h^2 on, over h^2. `rocq/theories/AtanRow.v` proves that rh + rl is
// within 21/16 2^-64 of atan(n / d) relatively, for the n and d of `row_quot`
// (`atan_row_correct`), from `rocq/theories/AtanRowTable.v` for the table.
#[inline(always)]
fn atan_row<const FMA: bool>(q: f64, ql: f64) -> (f64, f64) {
    // 128 q is exact, and adding and subtracting `SHIFTER` rounds it to an integer.
    let ks = q * 128.0 + SHIFTER;
    let c = (ks - SHIFTER) * (1.0 / 128.0);
    // ks is the integer SHIFTER + i, so its low 32 bits are i, which is in 0..=128 for q in
    // [2^-28, 1], so that the index is in bounds (`row_index` in `AtanRowQuot.v`).
    let i = ks.to_bits() as i32 as i64;
    let row = &ATAN_ROW_TABLE[i as usize];
    let k = |j: usize| f64::from_bits(row[j]);
    let h = q - c;
    let p1 = h * k(2);
    let e1 = two_prod_err::<FMA>(h, k(2), p1);
    let h2 = h * h;
    let tail = (k(4) + h * k(5)) + h2 * ((k(6) + h * k(7)) + h2 * ((k(8) + h * k(9)) + h2 * k(10)));
    let low = (e1 + (h * k(3) + ql * k(2))) + h * (h * tail + k(4) * (ql + ql));
    // atan c >= atan(1/128) > 2^-8 >= |p1| for i >= 1, and k(0) = 0 for i = 0, so that Fast2Sum
    // applies, twice.
    let (s, e) = fast_two_sum(k(0), p1);
    fast_two_sum(s, e + (k(1) + low))
}

// The angle of stage 0 of atan2 from r = rh + rl, atan(n / d) in [0, 4/5] from `atan_row`, as
// (h, l) with h = RN(h + l): r, π - r if `neg` only, π/2 - r if `swap` only, and π/2 + r if both,
// as `octant` has them, but without a scaling, and with no branch on the octant: a constant of
// `ROW_BASE` plus r or -r. That constant is 0 or above r, so that Fast2Sum applies.
// `rocq/theories/AtanRowLast.v` proves that h + l is within 175/128 2^-64 h of the angle
// (`row_octant_correct`).
#[inline(always)]
fn row_octant(swap: bool, neg: bool, rh: f64, rl: f64) -> (f64, f64) {
    let (bh, bl) = ROW_BASE[usize::from(swap) + 2 * usize::from(neg)];
    let flip = swap != neg;
    let rh = if flip { -rh } else { rh };
    let (s, s0) = fast_two_sum(bh, rh);
    let rl = if flip { -rl } else { rl };
    fast_two_sum(s, (s0 + bl) + rl)
}

// The rounding toward +∞ if `up` and toward -∞ otherwise of an angle within 175/128 2^-64 h of
// h + l, for (h, l) from `row_octant`, or `None` where l cannot decide it. As `round_dir_err`,
// it takes the step from h by the sign bit of l, where |l| is above the bound of the error, but
// that bound is relative to h (`ROW_TEST`), so that h needs no scaling into (1/2, 2) and the
// result none back. `rocq/theories/AtanRowLast.v` proves it (`row_round_dir_correct`).
#[inline(always)]
fn row_round_dir(h: f64, l: f64, up: bool) -> Option<f64> {
    let passed = l.abs() > h * ROW_TEST;
    #[cfg(test)]
    record_fast(passed);
    if passed {
        Some(f64::from_bits(
            h.to_bits() + up as u64 - (l.to_bits() >> 63),
        ))
    } else {
        None
    }
}

// The same to nearest: the angle is between h + (l - t) and h + (l + t) for t = `ROW_TEST` h, and
// where both round to one `f64`, that is its rounding [Ziv]. `rocq/theories/AtanRowLast.v`
// proves it (`row_round_near_correct`).
#[inline(always)]
fn row_round_near(h: f64, l: f64) -> Option<f64> {
    let t = h * ROW_TEST;
    let r = h + (l + t);
    let passed = r == h + (l - t);
    #[cfg(test)]
    record_fast(passed);
    if passed {
        Some(r)
    } else {
        None
    }
}

// atan2(|y|, x) in double-double by stage 0 of atan2, as (h, l) with h = RN(h + l) and h + l
// within 175/128 2^-64 h of it, or `None` where `row_range` does not take |y| and |x|:
// atan(n / d) for n = min(|y|, |x|) and d = max(|y|, |x|), and the angle of the octant from it.
// `rocq/theories/FastAtan2Row.v` proves the two functions below, which round it.
#[inline(always)]
fn fast_atan2_pos0<const FMA: bool>(y: f64, x: f64) -> Option<(f64, f64)> {
    let (a, b) = (y.abs(), x.abs());
    if !row_range(a, b) {
        return None;
    }
    let swap = a > b;
    let (n, d) = if swap { (b, a) } else { (a, b) };
    let (q, ql) = row_quot::<FMA>(n, d);
    let (rh, rl) = atan_row::<FMA>(q, ql);
    Some(row_octant(swap, x < 0.0, rh, rl))
}

// Stage 0 of atan2, which `atan2_dir_with` tries before its rules: atan2(y, x) rounded toward +∞
// if `up` and toward -∞ otherwise, as `Some(Some(r))`, or `None` where `row_range` does not take
// y and x, NaN, zeros and infinities among them, and `Some(None)` where the rounding test failed.
// Here `Some(None)` leaves the call to the second stage, and `None` to the rules and the first
// stage. In `fast_atan2_dir1`, it is `None` that leaves it to the second stage, and `Some(None)`
// to `ziv`. The result has the sign of y, as an `xor_sign`.
// `rocq/theories/FastAtan2Row.v` proves that r is that rounding, for any y and x
// (`fast_atan2_dir0_correct`), and that the result is the same with and without an FMA
// (`fast_atan2_dir0_fma`).
#[inline(always)]
fn fast_atan2_dir0<const FMA: bool>(y: f64, x: f64, up: bool) -> Option<Option<f64>> {
    #[cfg(test)]
    if !stage0_enabled() || !fast_enabled() {
        return None;
    }
    let (h, l) = fast_atan2_pos0::<FMA>(y, x)?;
    Some(row_round_dir(h, l, up != (y < 0.0)).map(|r| xor_sign(r, y)))
}

// The same to nearest, which `atan2_near_with` tries before its rules
// (`fast_atan2_near0_correct` and `fast_atan2_near0_fma` in `rocq/theories/FastAtan2Row.v`).
#[inline(always)]
fn fast_atan2_near0<const FMA: bool>(y: f64, x: f64) -> Option<Option<f64>> {
    #[cfg(test)]
    if !stage0_enabled() || !fast_enabled() {
        return None;
    }
    let (h, l) = fast_atan2_pos0::<FMA>(y, x)?;
    Some(row_round_near(h, l).map(|r| xor_sign(r, y)))
}

// 2^-60: the bound on |y - (h + l)| of stage 0 of asin and acos, where it calls
// `fast_asin_poly`, with slack over the 7 2^-64 relative bound of `fast_asin_poly`.
const ERR60: f64 = f64::EPSILON / 256.0;

// 2^-61: the same bound where stage 0 of acos takes the angle from π/2 or π (acos x for |x| up
// to 1/2, or at x < 0), with slack over the d + 2^-100 that `octant` keeps there of the bound d
// of `fast_asin_poly`, 7 2^-64 times an angle of at most 21/20.
const ERR61: f64 = f64::EPSILON / 512.0;

// √u in double-double for u in [2^-52, 1], as `dd_sqrt` at al = 0 [Dekker] without its `+ al`
// and its Fast2Sum: s = RN(√u), and the correction c = RN((u - s^2) / (2 s)), with u - s^2 =
// (u - p) - pe exact, as in `dd_sqrt`: p + pe = s^2 exactly, u - p is exact by Sterbenz's lemma,
// and the remainder u - s^2 of a square root rounded to nearest is an `f64`. The pair is not
// normalized, but |c| <= 2^-53 s, which the product of `fast_asin_poly` needs.
// `rocq/theories/FastDdSqrt.v` proves that s + c is within 2^-100 √u relatively, with that
// bound on c, and the same with and without an FMA (`stage0_sqrt_correct` and
// `stage0_sqrt_fma`).
// What this saves against `dd_sqrt` is the Fast2Sum. With only the `+ al` left out, rustc 1.98.1
// built the same machine code as with `dd_sqrt` for haswell and for x86-64, where it had already
// left out that add at al = 0. Without the Fast2Sum too, asin and acos take 3 fewer instructions
// per call at 1/2 < |x| < 1, where stage 0 takes this square root, built for haswell and for
// x86-64 on a CPU with FMA, and 4 fewer in the copy without FMA of the build for x86-64, with as
// many conditional branches, and no more instructions on any set counted. Per call, that is 3.00
// fewer (4.00 without FMA) on |x| in (1 - 2^-8, 1] and on the arguments of solidcore's acos
// calls with 1 - |x| below 0.1, 2.75 (3.67) on all of solidcore's arguments, 1.94 (2.59) on
// those with 1 - |x| in [0.1, 1), 1.54 (2.06) on x uniform in [-1, 1) and 1.47 (1.96) on x
// uniform in [0, 1), and twice that for `Interval::asin` and `Interval::acos` of a point, in a
// crate that links `cr`, cachegrind chase=no (2026-11-30, against 10d9a80e).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn stage0_sqrt<const FMA: bool>(u: f64) -> (f64, f64) {
    let s = u.sqrt();
    let p = s * s;
    let pe = two_prod_err::<FMA>(s, s, p);
    (s, ((u - p) - pe) / (2.0 * s))
}

// asin t for t <= 1/2, and acos t above it, in double-double, for t in [2^-27, 1), without atan,
// and with no division but that of `stage0_sqrt` above 1/2, by the reduction of CORE-MATH's
// `cr_asin` and `cr_acos` (Alexei Sibidanov, MIT), with a table of our own: asin t = t F(t^2)
// and acos t = 2 asin √s = √u F(s) for u = 2 - 2t and s = u/4, where F(s) = asin(√s) / √s =
// Σ a_n s^n. Row j of `ASIN_TABLE` holds the Taylor polynomial of F at j/256, rounded, for the
// integer j nearest 256 s, which this evaluates at τ = s - j/256 by Horner's rule.
// `rocq/theories/FastAsinPoly.v` proves that the result is within 7 2^-64 of asin t or acos t
// relatively, and the same with and without an FMA (`fast_asin_poly_correct` and
// `fast_asin_poly_fma`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_asin_poly<const FMA: bool>(t: f64) -> (f64, f64) {
    let (zh, zl, ks, tau) = if t <= 0.5 {
        // s = t^2 = p + pe exactly [Dekker]. 256 p <= 64 is exact, so adding SHIFTER rounds it
        // to SHIFTER + j for the integer j nearest it, and subtracting SHIFTER leaves j. p - j/256
        // is exact: p itself for j = 0, and by Sterbenz's lemma otherwise, as
        // (j - 1/2)/256 <= p <= (j + 1/2)/256. So |τ| <= 2^-9 + 2^-56 after the rounding of the
        // sum with pe.
        let p = t * t;
        let ks = p * 256.0 + SHIFTER;
        let jd = ks - SHIFTER;
        let tau = (p - jd * (1.0 / 256.0)) + two_prod_err::<FMA>(t, t, p);
        (t, 0.0, ks, tau)
    } else {
        // u = 2 - 2t in (0, 1) is exact by Sterbenz's lemma, and so is u/4 - j/256 as above,
        // with the integer j nearest 64 u: |τ| <= 2^-9.
        let u = 2.0 - 2.0 * t;
        let ks = u * 64.0 + SHIFTER;
        let jd = ks - SHIFTER;
        let (zh, zl) = stage0_sqrt::<FMA>(u);
        (zh, zl, ks, 0.25 * u - jd * (1.0 / 256.0))
    };
    // ks is the integer SHIFTER + j, so its low 32 bits are j, in [0, 64] for t in [2^-27, 1)
    // (`fast_asin_index` in `rocq/theories/FastAsinIndex.v`).
    let j = ks.to_bits() as i32 as usize;
    let [c0h, c0l, c1, c2, c3, c4, c5, c6] = ASIN_TABLE[j].map(f64::from_bits);
    let q = c1 + tau * (c2 + tau * (c3 + tau * (c4 + tau * (c5 + tau * c6))));
    let fl = c0l + tau * q;
    // (zh + zl) (c0h + fl): the product of the high parts exactly [Dekker], plus the cross
    // products, the last of which, zl fl, is below 2^-64 relatively and left out.
    let rh = zh * c0h;
    let rl = two_prod_err::<FMA>(zh, c0h, rh) + (zh * fl + zl * c0h);
    fast_two_sum(rh, rl)
}

// `octant` for stage 0 of acos, with err = `ERR60` in the arm that returns r itself and `ERR61`
// in the arms that take the angle from π/2 or π, in place of `ERR70`: a constant per arm, so that
// no select of err is left after the arms. (h, l, e) are `octant`'s. `rocq/theories/FastAsin.v`
// proves the bounds of stage 0 of acos with it (`fast_acos_val0_correct`).
// With `ERR61` in those arms, stage 0 declined about 30% fewer calls of acos, which the second
// stage takes, on the sets of `stage0_pass_rates` (row 184, at ca58fa71). In a crate that links
// `cr`, built for haswell, acos took 0.80 to 1.23 fewer instructions per call than with `octant`
// and `ERR60` on x uniform in [-1, 1) and on x of random sign with |x| log-uniform in
// [2^-30, 1), and `Interval::acos` of a point 1.60 and 1.72 fewer on
// those and 0.97 fewer on 1 - 2^-8 < |x| <= 1, with as many conditional branches or fewer, and no
// more instructions on any set counted. Built for x86-64, the copy without FMA took 1.27 to 1.91
// fewer on the first two sets (`Interval::acos` 1.54 to 2.60 on all three), and the copy with FMA
// 0.52 to 0.95 fewer (0.77 to 1.25), but 1.00 more on |x| < 2^-27, where stage 0 takes acos x
// as π/2 - x (`Interval::acos` 2.00 more), as LLVM no longer copies the first test of the
// rounding into the arms at |x| < 2^-27 and at x = -1, which jump to it instead: 0.98 more on |x|
// log-uniform over every exponent below 0, and 0.83 more to nearest on six hard-to-round
// arguments, five of them below 2^-49. In that copy, `Interval::acos` of a point on the
// log-uniform set in [2^-30, 1) also took 0.09 more mispredicted branches per call, with 1.05
// fewer instructions (cachegrind chase=no, 2026-11-30, against 10d9a80e with `stage0_sqrt`).
#[inline(always)]
fn octant0e(swap: bool, neg: bool, rh: f64, rl: f64) -> (f64, f64, i64, f64) {
    match (swap, neg) {
        (false, false) => {
            let (h, l, k) = normalize(rh, rl);
            (h, l, k, ERR60)
        }
        // π - r = 2 (π/2 - r / 2), in [2π/3, π].
        (false, true) => {
            let (h, l) = pio2_add(1.0, -0.5 * rh, -0.5 * rl);
            (h, l, 1, ERR61)
        }
        // π/2 - r, in [π/6, π/2].
        (true, false) => {
            let (h, l) = pio2_add(1.0, -rh, -rl);
            (h, l, 0, ERR61)
        }
        // π/2 + r = 2 (π/4 + r / 2), in [π/2, π/2 + 4/5].
        (true, true) => {
            let (h, l) = pio2_add(0.5, 0.5 * rh, 0.5 * rl);
            (h, l, 1, ERR61)
        }
    }
}

// Stage 0 of `fast_asin_pos` and `fast_acos_val`, which the fast paths of asin and acos try in
// place of a first stage: the same, from `fast_asin_poly`, which takes acos above 1/2 in place of
// `ASIN_S`, with err = `ERR60` where it is taken, but `ERR61` where acos takes the angle from
// π/2 or π (`octant0e`), and never `None` but at acos 1. Above 1/2, acos t < π/3 is beyond the
// 4/5 that `octant` takes otherwise, which `octant_wide` in `rocq/theories/FastAtanAsm.v` covers
// in every arm.
// `rocq/theories/FastAsin.v` proves them as those (`fast_asin_pos0_correct`,
// `fast_acos_val0_correct`, `fast_asin_pos0_fma` and `fast_acos_val0_fma`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_asin_pos0<const FMA: bool>(t: f64) -> (f64, f64, i64, f64) {
    if t == 1.0 {
        return (f64::from_bits(PIO2[0]), f64::from_bits(PIO2[1]), 0, ERR70);
    }
    let (ch, cl) = fast_asin_poly::<FMA>(t);
    let (h, l, e, _) = octant(t > 0.5, false, ch, cl);
    (h, l, e, ERR60)
}

// Always inlined, as `fast_acos_dir0`, where the rest of stage 0 is always inlined only under
// `cfg(fushimi_kernel_dispatch)`, under which the two attributes are the same: built for haswell
// with that `cfg_attr` in place of this attribute, LLVM by itself keeps this function out of
// line, at which acos takes 23.48 to 26.25 more instructions per call and `Interval::acos` of a
// point 48.33 to 50.77 more per call, on random arguments, on CORE-MATH's hard cases and on the
// arguments of solidcore's acos calls, in a crate that links `cr`, cachegrind chase=no
// (2026-11-25, against ca58fa71).
#[inline(always)]
fn fast_acos_val0<const FMA: bool>(x: f64) -> Option<(f64, f64, i64, f64)> {
    if x == 1.0 {
        return None;
    }
    if x.abs() < TINY_ASIN {
        let (h, l) = pio2_add(1.0, -x, 0.0);
        return Some((h, l, 0, ERR70));
    }
    if x == -1.0 {
        return Some((f64::from_bits(PIO2[0]), f64::from_bits(PIO2[1]), 1, ERR70));
    }
    let t = x.abs();
    let (ch, cl) = fast_asin_poly::<FMA>(t);
    Some(octant0e(t <= 0.5, x < 0.0, ch, cl))
}

#[cfg(test)]
thread_local! {
    // Whether stage 0 of asin, acos and atan2 is enabled on this thread.
    static STAGE0: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
    // Whether the first stages of atan and atan2 are enabled on this thread.
    static STAGE1: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
    // Whether the accurate stages of atan, asin, acos and atan2 are enabled on this thread.
    static ACC: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

/// Enables or disables the accurate stages of atan, asin and acos (`src/dyadic/atan/acc.rs`) and
/// of atan2 (`src/dyadic/atan/acc_atan2.rs`) on this thread. Disabled, `acc_atan_dir`,
/// `acc_atan2_dir` and the others return `None`, so that every call that the fast path leaves
/// reaches `ziv` or `ziv_near`, as it also does where the fast path is disabled
/// (`set_fast_path`). Only the tests that compare with MPFR call it, so it exists only where
/// they do: on 64-bit Linux and macOS, where `rug` is a dev-dependency.
#[cfg(all(
    test,
    target_pointer_width = "64",
    any(target_os = "linux", target_os = "macos")
))]
pub(crate) fn set_inv_trig_acc(enabled: bool) {
    ACC.with(|s| s.set(enabled));
}

#[cfg(test)]
fn acc_enabled() -> bool {
    ACC.with(|s| s.get())
}

/// Enables or disables stage 0 of asin, acos and atan2 on this thread. Disabled,
/// `fast_asin_dir0`, `fast_atan2_dir0` and the others return `None`, so that every fast path of
/// asin and acos starts at its second stage, and atan2 with its rules and the first stage.
/// Stage 0 of atan2 returns `None` where the fast path is disabled too (`set_fast_path`).
#[cfg(test)]
pub(crate) fn set_inv_trig_stage0(enabled: bool) {
    STAGE0.with(|s| s.set(enabled));
}

#[cfg(test)]
fn stage0_enabled() -> bool {
    STAGE0.with(|s| s.get())
}

/// Enables or disables the first stages of the fast paths of atan and atan2 on this thread.
/// Disabled, `fast_atan_dir1` and the others return `None`, so that the fast paths of atan and
/// atan2 take their second stages (`fast_atan_dir2` and the others), atan2 where its stage 0
/// does not take the call (`set_inv_trig_stage0`).
#[cfg(test)]
pub(crate) fn set_atan_stage1(enabled: bool) {
    STAGE1.with(|s| s.set(enabled));
}

#[cfg(test)]
fn stage1_enabled() -> bool {
    STAGE1.with(|s| s.get())
}

// atan x, asin x, acos x and atan2(y, x) rounded toward +∞ if `up` and toward -∞ otherwise, and
// to nearest, by the fast paths, or `None` where the rounding test fails or the fast path does
// not apply. atan and asin are odd, and atan2 has the sign of y: for x < 0, f(x) rounded up is
// -f(-x) rounded down. atan's direction and the sign of its result, and those of asin's stage 0
// rounded down or up, come from the sign bit of x, with no jump on it (`xor_sign`). That differs
// from x < 0 only at x = -0, which the rules for a tiny |x| take before the fast paths, and at a
// NaN, which the rules take first. Stage 0 of atan2 puts the sign bit of y on its result in the
// same way, in the directions and to nearest, and takes no zero and no NaN (`row_range`).
// In a crate that links `cr`, built for Haswell, atan rounded down or up then took one
// conditional branch, about half a mispredicted branch and 1.51 instructions fewer per call than
// with a jump on x < 0, on sets of 4,096 calls of random sign in [-10, 10) and [-1, 1) and
// log-uniform in [2^-26, 2^-8) and (1, 2^54), and 0.93 branches, 0.46 mispredicted ones and 1.41
// instructions fewer of random sign log-uniform in [2^-30, 2^30). On x in [0, 10) it took one
// branch and 1.00 instruction fewer. atan to nearest took 2.00 fewer instructions per call on
// each of those sets (1.90 on the last of random sign), with as many branches, as the select it
// replaced took no jump either. Built for x86-64 with the dispatch, rounded down or up went the
// same in its copies with and without FMA, and to nearest took 1.00 fewer with FMA and 4.00
// fewer without, where Haswell took 2.00 fewer (cachegrind, row 193).
// In that crate, built for Haswell, asin rounded down or up took 0.99 conditional branches and
// about half a mispredicted branch fewer per call than with a jump on x < 0 in stage 0, with 1.49
// instructions fewer on 4,096 calls of random x in [-1, 1) and 1.50 fewer of random sign in
// (1 - 2^-8, 1] and log-uniform in [2^-26, 2^-8), and 0.89 branches, 0.44 to 0.45 mispredicted
// ones and 1.34 instructions fewer of random sign log-uniform in [2^-30, 1). On x in [0, 1) and
// on the 42,020 arguments of solidcore's acos calls, 1,292 of them negative, it took about one
// branch and 0.99 instruction fewer. Built for x86-64 with the dispatch, its copies with and
// without FMA took the same steps, to 0.01 per call in instructions and branches and to 0.02 in
// mispredicted ones. One set went the other way in the copy without FMA only: on the last six
// arguments of `HARD_CASES` in `atan/tests.rs`, cycled (one that stage 0 rounds, and five below
// 2^-27 in absolute value, one of them negative), `Interval::asin` of a point took 0.33 more
// mispredicted branches per call, all in `asin_dir`, with 0.33 fewer instructions and branches;
// the other builds took 0.33 to 0.34 fewer instructions, 0.33 fewer branches and as many
// mispredicted ones as before. A timing run is to decide what that costs (cachegrind, row 193).
// Stage 2 of asin, asin to nearest and atan2 keep the comparison. With `xor_sign` in asin's
// stage 2 too, in both copies of the build for x86-64 with the dispatch, LLVM computed the sign
// mask above stage 0's rounding tests, so also on calls where they fail, and stage 0 jumped to a
// tail that it shared with the restore of stage 2: asin rounded down or up took 0.97 more
// instructions per call on CORE-MATH's hard cases, and `Interval::asin` of a point 1.95 more.
// With it to nearest, in the FMA copy of that build, LLVM moved the restore of stage 0 into a
// tail that it shared with the case |x| = 1 (±π/2), which the fast path reaches by a jump, and
// asin to nearest took 1.97 more instructions per call on random x in [-1, 1), and up to 1.99
// more on the other sets that were counted. atan2, with the sign bit of y, built for Haswell,
// took one branch and about half a mispredicted branch fewer per call rounded down or up on
// random y and x in [-10, 10), but 2.17 to 4.25 more mispredicted branches per call on its hard
// cases rounded up: more than two layouts of the same code differed by, in code that the change
// left as it was, which a timing run is to decide (cachegrind, row 193).
// `rocq/theories/FastAtan.v` and `rocq/theories/FastAsin.v` prove that they
// return those roundings, for 2^-27 <= |x| < 2^54 for atan, finite y and x other than 0 for
// atan2, 2^-27 <= |x| <= 1 for asin and |x| <= 1 for acos (`fast_atan_dir_correct` and the
// others), and the same with and without an FMA (`fast_atan_dir_fma` and the others). Each
// tries its first stage (`fast_atan_dir1` and `fast_atan2_dir1` for atan and atan2, from
// `fast_atan_pos1` and `fast_atan2_pos1`, and stage 0 `fast_asin_dir0` and `fast_acos_dir0` for
// asin and acos, from `fast_asin_pos0` and `fast_acos_val0`), and its second stage
// (`fast_atan_dir2` and the others, from `fast_atan_pos` and the others) where that returns
// `None`. The comment of the second stages says which of them are inlined.
//
// Always inlined, as `fast_acos_dir`, the first stage `fast_atan_dir1` and stage 0
// `fast_acos_dir0`, so that `up` is a constant in `atan_dir` and `acos_dir`: in a test build,
// LLVM called the first stages there with `up` in a register. With the attributes (and
// `octant`'s), the two copies of `atan` and of `acos` take 4.8 to 6.4 and 4.5 to 6 fewer
// instructions per directed call than one copy with `up` at run time, on random arguments and on
// CORE-MATH's hard cases, in a crate that links `cr` (cachegrind). The counts of `acos` were
// taken before stage 0, with the first stage that it replaced; the comment of `fast_acos_dir0`
// gives the counts of its own attribute.
#[inline(always)]
fn fast_atan_dir<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    if let Some(r) = fast_atan_dir1::<FMA>(x, up) {
        return Some(r);
    }
    fast_atan_dir2::<FMA>(x, up)
}

// Always inlined, so that `up` is a constant in `asin_dir`: in a test build, LLVM called it there
// with `up` in a register. With the attribute, the two copies of `asin` take 4.5 to 6.4 fewer
// instructions per directed call than one copy with `up` at run time, on random arguments and on
// CORE-MATH's hard cases, in a crate that links `cr` (cachegrind). These counts were taken before
// stage 0, with the first stage that it replaced.
#[inline(always)]
fn fast_asin_dir<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    if let Some(r) = fast_asin_dir0::<FMA>(x, up) {
        return Some(r);
    }
    fast_asin_dir2::<FMA>(x, up)
}

// Always inlined, as `fast_atan_dir`.
#[inline(always)]
fn fast_acos_dir<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    if let Some(r) = fast_acos_dir0::<FMA>(x, up) {
        return Some(r);
    }
    fast_acos_dir2::<FMA>(x, up)
}

// The fast path of atan2, and where its second stage's test fails, the accurate stage
// (`acc_atan2_dir`); the results below 2^-1021 that its first stage sends on (`Some(None)`) go
// to `ziv` at once, at no cost. `atan2_dir_rest` calls it at the arguments that stage 0 does not
// take. The second stage and the accurate stage run out of line, in `fast_acc_atan2_dir2`, where
// the second stage alone did before the accurate stage (`fast_atan2_dir2`, the comment above
// `fast_atan_dir2`).
// Both return early, and `fast_acc_atan2_dir2` rebuilds the `Some` of the accurate stage, where
// `fast_atan2_dir2(y, x, up).or_else(|| acc_atan2_dir(y, x, up))` has the same value: with
// `or_else`, LLVM no longer merged the first stage's `Some(None)` with the `None` of the stages
// after it. atan2 then took up to 2.36 more instructions per call in rd and ru than before the
// accurate stage built for haswell, and 3.02 to 7.23 more in the FMA copy built for x86-64, on
// seven sets of random arguments (y and x uniform in [-10, 10) and in [0, 10), uniform angles
// with log-uniform radii in [2^-4, 2^4), |y / x| or |x / y| log-uniform in [2^-60, 2^-27), x in
// [1, 2) with y / x log-uniform in [2^-80, 2^-27), y and x log-uniform over every exponent, and
// x > 0 with |y / x| log-uniform in [2^-1030, 2^-1009)), in a crate that links `cr`, cachegrind
// chase=no, 4,096 arguments per set (2026-12-23, against cfdb9144). As here, it takes as many
// on those sets as before the stage, or up to 0.03 fewer in that FMA copy (against 3fc21ab9).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_acc_atan2_dir<const FMA: bool>(y: f64, x: f64, up: bool) -> Option<f64> {
    if let Some(r) = fast_atan2_dir1::<FMA>(y, x, up) {
        return r;
    }
    fast_acc_atan2_dir2::<FMA>(y, x, up)
}

// The second stage of atan2 in the directions (`fast_atan2_dir2`, inline here), and where its
// test fails, the accurate stage, as `fast_acc_atan2_dir` says. Its callers are
// `fast_acc_atan2_dir`, after the first stage, and `atan2_dir_with`, where the rounding test of
// stage 0 fails. Never inlined, as the comment above `fast_atan_dir2` says of `fast_atan2_dir2`.
// In the build with the dispatch, this stays out of line too, without the target feature `fma`,
// so that its copy with `FMA` computes `two_prod_err` with a call of the library's `fma`.
#[inline(never)]
fn fast_acc_atan2_dir2<const FMA: bool>(y: f64, x: f64, up: bool) -> Option<f64> {
    if let Some(r) = fast_atan2_dir2::<FMA>(y, x, up) {
        return Some(r);
    }
    if let Some(r) = acc_atan2_dir(y, x, up) {
        return Some(r);
    }
    None
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_atan_near<const FMA: bool>(x: f64) -> Option<f64> {
    if let Some(r) = fast_atan_near1::<FMA>(x) {
        return Some(r);
    }
    fast_atan_near2::<FMA>(x)
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_asin_near<const FMA: bool>(x: f64) -> Option<f64> {
    if let Some(r) = fast_asin_near0::<FMA>(x) {
        return Some(r);
    }
    fast_asin_near2::<FMA>(x)
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_acos_near<const FMA: bool>(x: f64) -> Option<f64> {
    if let Some(r) = fast_acos_near0::<FMA>(x) {
        return Some(r);
    }
    fast_acos_near2::<FMA>(x)
}

// Stage 0 of asin and acos, in place of a first stage: the same as `fast_atan_dir1` and
// `fast_atan_near1` below, from `fast_asin_pos0` and `fast_acos_val0`, but for how asin takes
// the sign of x (the comment above `fast_atan_dir`).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_asin_dir0<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    #[cfg(test)]
    if !stage0_enabled() {
        return None;
    }
    let (h, l, e, err) = fast_asin_pos0::<FMA>(x.abs());
    let r = round_dir_err(h, l, e, err, up != x.is_sign_negative())?;
    Some(xor_sign(r, x))
}

// Always inlined, as `fast_atan_dir` and `fast_acos_val0`: built for haswell with the `cfg_attr`
// of `fast_asin_dir0` in place of this attribute, LLVM keeps this function out of line, one copy
// for both directions, at which acos takes 6.17 to 12.98 more instructions per directed call and
// `Interval::acos` of a point, which makes one directed call each way, 6.50 to 18.98 more per
// call, on the arguments named at `fast_acos_val0`, in a crate that links `cr`, cachegrind
// chase=no (2026-11-25, against ca58fa71).
#[inline(always)]
fn fast_acos_dir0<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    #[cfg(test)]
    if !stage0_enabled() {
        return None;
    }
    let (h, l, e, err) = fast_acos_val0::<FMA>(x)?;
    round_dir_err(h, l, e, err, up)
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_asin_near0<const FMA: bool>(x: f64) -> Option<f64> {
    #[cfg(test)]
    if !stage0_enabled() {
        return None;
    }
    let (h, l, e, err) = fast_asin_pos0::<FMA>(x.abs());
    let r = round_near_err(h, l, e, err)?;
    Some(if x < 0.0 { -r } else { r })
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_acos_near0<const FMA: bool>(x: f64) -> Option<f64> {
    #[cfg(test)]
    if !stage0_enabled() {
        return None;
    }
    let (h, l, e, err) = fast_acos_val0::<FMA>(x)?;
    round_near_err(h, l, e, err)
}

// Always inlined, as `fast_atan_dir`.
#[inline(always)]
fn fast_atan_dir1<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    #[cfg(test)]
    if !stage1_enabled() {
        return None;
    }
    let (h, l, e, err) = fast_atan_pos1::<FMA>(x.abs())?;
    let r = round_dir_err(h, l, e, err, up != x.is_sign_negative())?;
    Some(xor_sign(r, x))
}

// `Some(r)` is the answer of the fast path, where r = `None` sends atan2 to the kernel, and
// `None` is the second stage's turn, also where the rounding test fails.
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_atan2_dir1<const FMA: bool>(y: f64, x: f64, up: bool) -> Option<Option<f64>> {
    #[cfg(test)]
    if !stage1_enabled() {
        return None;
    }
    let (h, l, e, err) = match fast_atan2_pos1::<FMA>(y.abs(), x.abs(), x < 0.0)? {
        Some(v) => v,
        None => return Some(None),
    };
    let r = round_dir_err(h, l, e, err, up != (y < 0.0))?;
    Some(Some(if y < 0.0 { -r } else { r }))
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_atan_near1<const FMA: bool>(x: f64) -> Option<f64> {
    #[cfg(test)]
    if !stage1_enabled() {
        return None;
    }
    let (h, l, e, err) = fast_atan_pos1::<FMA>(x.abs())?;
    let r = round_near_err(h, l, e, err)?;
    Some(xor_sign(r, x))
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_atan2_near1<const FMA: bool>(y: f64, x: f64) -> Option<Option<f64>> {
    #[cfg(test)]
    if !stage1_enabled() {
        return None;
    }
    let (h, l, e, err) = match fast_atan2_pos1::<FMA>(y.abs(), x.abs(), x < 0.0)? {
        Some(v) => v,
        None => return Some(None),
    };
    let r = round_near_err(h, l, e, err)?;
    Some(Some(if y < 0.0 { -r } else { r }))
}

// The second stages. Built for haswell, LLVM inlines them into the dir and near functions,
// which then call `fast_atan_pos`, `fast_asin_atan`, `fast_acos_val` and `fast_atan2_pos` out
// of line, and these hold `fast_atan_core` inline, but for `fast_acos_val`, which calls
// `fast_asin_atan`. Under `cfg(fushimi_kernel_dispatch)` they and those four are always inlined.
// The exception is `fast_atan2_dir2`, which runs out of line, inlined only into
// `fast_acc_atan2_dir2`, which is never inlined: inlined, it made atan2 take 0.88
// more instructions per call in rd and ru on y and x of random signs, log-uniform over every
// exponent, 0.55 more on x > 0 with |y / x| about 2^-1030 to 2^-1010 and at most 0.35 more on
// the other random sets, but 4.46 fewer on CORE-MATH's hard cases, in a crate that links `cr`,
// built for haswell, cachegrind chase=no, 4,096 arguments per set (2026-11-21, against
// 53fa1fe). Never inlined, the others would cost more too: atan 3.5 to 8.8 per call on x
// uniform in [-10, 10) and [-1, 1) and |x| log-uniform in [2^-30, 2^30), and asin 3.4 to 4.1
// on x uniform in [-1, 1) and |x| log-uniform in [2^-30, 1) and [2^-26, 2^-8). acos would cost
// 2.9 to 4.9 more, on x uniform in [-1, 1), on 1 - 2^-8 < |x| <= 1 and on 2^-60 <= |x| < 2^-27,
// and atan2 3.0 more in rn, on y and x uniform in [-10, 10) and on uniform angles with
// log-uniform radii in [2^-4, 2^4). These counts of the others were made in the lib's test
// binary, before rule M5, built for haswell without the tests module of this file, and before
// stage 0 of asin and acos, with the first stages that it replaced. Either way, built for
// haswell, the first stage of atan and atan2 runs in a stack frame, which its call of
// `fast_atan1` needs, as its result comes back through memory.
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_atan_dir2<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    let (h, l, e, err) = fast_atan_pos::<FMA>(x.abs())?;
    let r = round_dir_err(h, l, e, err, up != x.is_sign_negative())?;
    Some(xor_sign(r, x))
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_asin_dir2<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    let (h, l, e, err) = fast_asin_pos::<FMA>(x.abs())?;
    let r = round_dir_err(h, l, e, err, up != (x < 0.0))?;
    Some(if x < 0.0 { -r } else { r })
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_acos_dir2<const FMA: bool>(x: f64, up: bool) -> Option<f64> {
    let (h, l, e, err) = fast_acos_val::<FMA>(x)?;
    round_dir_err(h, l, e, err, up)
}

// Always inlined, into `fast_acc_atan2_dir2`, which runs it out of line in every build, as the
// comment on that says.
#[inline(always)]
fn fast_atan2_dir2<const FMA: bool>(y: f64, x: f64, up: bool) -> Option<f64> {
    let (h, l, e, err) = fast_atan2_pos::<FMA>(y.abs(), x.abs(), x < 0.0)?;
    let r = round_dir_err(h, l, e, err, up != (y < 0.0))?;
    Some(if y < 0.0 { -r } else { r })
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_atan_near2<const FMA: bool>(x: f64) -> Option<f64> {
    let (h, l, e, err) = fast_atan_pos::<FMA>(x.abs())?;
    let r = round_near_err(h, l, e, err)?;
    Some(xor_sign(r, x))
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_asin_near2<const FMA: bool>(x: f64) -> Option<f64> {
    let (h, l, e, err) = fast_asin_pos::<FMA>(x.abs())?;
    let r = round_near_err(h, l, e, err)?;
    Some(if x < 0.0 { -r } else { r })
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_acos_near2<const FMA: bool>(x: f64) -> Option<f64> {
    let (h, l, e, err) = fast_acos_val::<FMA>(x)?;
    round_near_err(h, l, e, err)
}

#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn fast_atan2_near2<const FMA: bool>(y: f64, x: f64) -> Option<f64> {
    let (h, l, e, err) = fast_atan2_pos::<FMA>(y.abs(), x.abs(), x < 0.0)?;
    let r = round_near_err(h, l, e, err)?;
    Some(if y < 0.0 { -r } else { r })
}

// The first level of `ziv` and `ziv_near` at the arguments that the rules and the fast path
// leave: 2 limbs for atan, asin and acos, but 1 for acos at 1 (`acos_start`), and 1 limb for
// atan2, as below. A test that passes gives the correct rounding at any level, so that a start
// at 2 limbs can change the result only of a call whose test passes at 1 limb
// and fails at each of 2 to 32 limbs, which `ziv_cap` or `ziv_near_cap` then computes at 64
// limbs. Nearly every call that reaches `ziv` or `ziv_near` comes after the test of the second
// stage of the fast path failed, with its error 2^-70 (`ERR70`): with 1/2 < h < 2, that puts
// the result f within about 2^-68 |f| of a rounding boundary, an `f64` in the directions
// (`round_dir_err`) and a midpoint between two `f64`s to nearest (`round_near_err`). The bounds
// of an enclosure at 1 limb have 64-bit mantissas and the boundary at most 54 significant bits,
// so that no bound lies strictly between f and the boundary, and the test at 1 limb passes only
// where the bound on the side of the boundary is the boundary itself. When every call started
// at 1 limb, none of the 231 calls that came after a failed test at the arguments of
// `hard_cases` in `src/cr/tests/mpfr/hard_cases.rs` returned at 1 limb, in a build for the CPU
// of the host (a Zen 2, with an FMA) and in one without an FMA: all of them returned at 2
// limbs, but 35 of atan2, at 4. That is measured, not proved. The arguments at which the core
// of the second stage meets 0 < |t - c| < 2^-80, which the fast path declines without a test,
// start at 2 limbs too. On CORE-MATH's hard cases in `src/cr/tests/mpfr/hard_cases.wc`, the
// start at 2 limbs took 1,267.39 to 6,085.12 fewer instructions per call of atan, asin and
// acos, or 31.84 to 36.03 % of them, in all three roundings, in a crate that links `cr`, built
// for haswell, and 1,272.42 to 6,082.76 fewer, or 31.22 to 35.90 %, built for x86-64 with and
// without an FMA, cachegrind chase=no (2026-12-06, against 4bb14dc3).
// atan2 starts at 1 limb all the same. Its fast path also declines, without a test, the
// arguments with x > 0 and a quotient |y| / x below 2^-1021, as the rounding tests scale by 2^e
// only for e >= -1021 (`fast_atan2_pos1` and `fast_atan2_pos`), most of which return at 1
// limb: of those in `ATAN2_START_CASES` of the tests, one returns at 2 limbs to nearest. With a
// start at 2 limbs but at 1 where x > 0 and |y| < 2^-1000 x, which holds those, atan2 took 0.73
// to 3.79 more instructions per call on five sets of arguments, for that test and for |y| kept
// across the fast path, in a crate that links `cr`, built for haswell, cachegrind chase=no
// (2026-12-06, against 4bb14dc3). Those go to `ziv` and `ziv_near` at once, past the accurate
// stage of atan2 (`fast_acc_atan2_dir` and `atan2_fast_near`), which takes the calls at
// which the second stage's test fails, and which settles every such call at the arguments of
// atan2 in `hard_cases.wc` (`ACC2_PINS` of the tests). The levels of atan2 above, and those of
// `ATAN2_START_CASES`, are those with that stage off, as atan2 had none when they were taken.
//
// `rocq/theories/Model.v` transcribes `acos_start`. The proofs need of it only that
// `acos_start(1.0)` is at most 64, in `acos_dir_exact_with` of `rocq/theories/DyAtanExact.v`:
// the theorems of the drivers hold at every start.

// The first level for acos x: 1 at x = 1, and 2 elsewhere. At 1, the fast path returns `None`
// without a test, and the exact enclosure [0, 0] of acos 1, the one result of acos that is an
// `f64`, settles it at the first level that `ziv` or `ziv_near` tries. Taken as 1 plus a 0 or 1
// from the comparison, not as a choice of 1 or 2.
fn acos_start(x: f64) -> usize {
    1 + usize::from(x != 1.0)
}

// atan2(y, x) rounded to nearest by the fast path, or where its second stage's test fails, by
// the accurate stage or `ziv_near` (`acc_ziv_atan2_near`); the results below 2^-1021 that its
// first stage sends on (`Some(None)`) go to `ziv_near` at once. `atan2_near_rest` calls it at the
// arguments that stage 0 does not take. The second stage is inline here, not out of line as in
// the directions (`fast_acc_atan2_dir`): out of line with the accurate stage, it made atan2 take
// 3.01 to 5.34 more instructions and 1.00 more branch per call to nearest on the sets of the
// comment on `fast_acc_atan2_dir`, built for haswell (counted as there).
#[cfg_attr(fushimi_kernel_dispatch, inline(always))]
fn atan2_fast_near<const FMA: bool>(y: f64, x: f64) -> f64 {
    match fast_atan2_near1::<FMA>(y, x) {
        Some(Some(r)) => r,
        // At 1 limb, as the comment on the first level, above `acos_start`, says.
        Some(None) => ziv_near(&Atan2(y, x), 1),
        None => match fast_atan2_near2::<FMA>(y, x) {
            Some(r) => r,
            None => acc_ziv_atan2_near(y, x),
        },
    }
}

// The slow branch of `atan2_fast_near`, and of `atan2_near_with` where the tests of stage 0 and of
// the second stage fail: the accurate stage, and `ziv_near` where it declines.
// Cold and out of line, so that the driver holds one call for both, with y and x by value, as
// `atan_slow_dir` says of atan. With the call of the stage in the driver, and one call of
// `ziv_near` for its `None` and the first stage's `Some(None)`, `atan2_fast_near` kept y in its
// stack frame from its entry on, and atan2 took 1.45 more instructions per call to nearest than
// before the accurate stage on x > 0 with |y / x| log-uniform in [2^-1030, 2^-1009), built for
// haswell (counted as the comment on `fast_acc_atan2_dir` says).
#[cold]
#[inline(never)]
fn acc_ziv_atan2_near(y: f64, x: f64) -> f64 {
    match acc_atan2_near(y, x) {
        Some(r) => r,
        // At 1 limb, as in `atan2_fast_near`.
        None => ziv_near(&Atan2(y, x), 1),
    }
}

/// atan x rounded toward +∞ if `up` and toward -∞ otherwise.
#[inline(always)]
pub(crate) fn atan(x: f64, up: bool) -> f64 {
    // A copy per direction, where `up` is a constant.
    if up {
        atan_dir::<true>(x)
    } else {
        atan_dir::<false>(x)
    }
}

level_entry! {
    // `atan` toward +∞ if `UP` and toward -∞ otherwise.
    fn atan_dir<const UP: bool>(x: f64) -> f64 = atan_dir_with;
}

// The body of `atan_dir`, with `FMA` for the products (`level_entry!`).
#[inline(always)]
fn atan_dir_with<const FMA: bool, const UP: bool>(x: f64) -> f64 {
    if x.is_nan() {
        x
    } else if x.abs() >= HUGE_ATAN {
        // ±∞ among them, where atan is ±π/2.
        pi_times(0.5_f64.copysign(x), UP)
    } else if x.abs() < TINY_HYP {
        // x - x^3 / 3 <= atan x < x for x in (0, 1], and atan is odd.
        toward_zero(x, UP)
    } else if let Some(r) = fast_atan_dir::<FMA>(x, UP) {
        r
    } else {
        atan_slow_dir::<UP>(x)
    }
}

// The slow branch of `atan_dir`: the accurate stage, and `ziv` where it declines. Out of line,
// so that the slow branch of the driver stays one call with x by value, as `ziv` alone was
// before the stage. With the call of the stage in the driver, beside that of `ziv`, the fast
// path of `atan_dir` took 2 more instructions per call built for x86-64, in its copies with
// and without an FMA, and that of `atan_near` in its copy without one (cachegrind chase=no,
// 2026-12-07). Outside `level_entry!`, as neither the stage nor `ziv` calls `two_prod_err`,
// whose FMA is all that the two copies of an entry differ in.
#[inline(never)]
fn atan_slow_dir<const UP: bool>(x: f64) -> f64 {
    if let Some(r) = acc_atan_dir(x, UP) {
        r
    } else {
        // At 2 limbs, as the comment on the first level, above `acos_start`, says.
        ziv(&Atan(x), UP, 2)
    }
}

level_entry! {
    /// atan x rounded to nearest, ties to even.
    pub(crate) fn atan_near(x: f64) -> f64 = atan_near_with;
}

// The body of `atan_near`, with `FMA` for the products (`level_entry!`).
#[inline(always)]
fn atan_near_with<const FMA: bool>(x: f64) -> f64 {
    if x.is_nan() {
        x
    } else if x.abs() >= HUGE_ATAN {
        // π/2 - 2^-54 < atan x < π/2 for x >= 2^54, and both ends round to the `f64`
        // π/2 - 6.12... 10^-17, whose half-ulp is 2^-53.
        pi_times_near(0.5_f64.copysign(x))
    } else if x.abs() < TINY_NEAR {
        // x - x^3 / 3 <= atan x < x for x in (0, 1], and atan is odd.
        x
    } else if let Some(r) = fast_atan_near::<FMA>(x) {
        r
    } else {
        atan_slow_near(x)
    }
}

// The slow branch of `atan_near`, out of line as `atan_slow_dir` says.
#[inline(never)]
fn atan_slow_near(x: f64) -> f64 {
    if let Some(r) = acc_atan_near(x) {
        r
    } else {
        // At 2 limbs, as in `atan_slow_dir`.
        ziv_near(&Atan(x), 2)
    }
}

/// asin x rounded toward +∞ if `up` and toward -∞ otherwise.
#[inline(always)]
pub(crate) fn asin(x: f64, up: bool) -> f64 {
    // A copy per direction, where `up` is a constant.
    if up {
        asin_dir::<true>(x)
    } else {
        asin_dir::<false>(x)
    }
}

level_entry! {
    // `asin` toward +∞ if `UP` and toward -∞ otherwise.
    fn asin_dir<const UP: bool>(x: f64) -> f64 = asin_dir_with;
}

// The body of `asin_dir`, with `FMA` for the products (`level_entry!`).
#[inline(always)]
fn asin_dir_with<const FMA: bool, const UP: bool>(x: f64) -> f64 {
    if x.is_nan() {
        x
    } else if x.abs() > 1.0 {
        f64::NAN
    } else if x.abs() < TINY_ASIN {
        // x < asin x <= x / √(1 - x^2) <= x + x^3 for x in (0, 1/2], and asin is odd.
        away(x, UP)
    } else if let Some(r) = fast_asin_dir::<FMA>(x, UP) {
        r
    } else if let Some(r) = acc_asin_dir(x, UP) {
        r
    } else {
        // At 2 limbs, as in `atan_slow_dir`.
        ziv(&Asin(x), UP, 2)
    }
}

level_entry! {
    /// asin x rounded to nearest, ties to even.
    pub(crate) fn asin_near(x: f64) -> f64 = asin_near_with;
}

// The body of `asin_near`, with `FMA` for the products (`level_entry!`).
#[inline(always)]
fn asin_near_with<const FMA: bool>(x: f64) -> f64 {
    if x.is_nan() {
        x
    } else if x.abs() > 1.0 {
        f64::NAN
    } else if x.abs() < TINY_ASIN {
        // x < asin x <= x + x^3 for x in (0, 1/2], and asin is odd.
        x
    } else if let Some(r) = fast_asin_near::<FMA>(x) {
        r
    } else if let Some(r) = acc_asin_near(x) {
        r
    } else {
        // At 2 limbs, as in `atan_slow_dir`.
        ziv_near(&Asin(x), 2)
    }
}

/// acos x rounded toward +∞ if `up` and toward -∞ otherwise.
#[inline(always)]
pub(crate) fn acos(x: f64, up: bool) -> f64 {
    // A copy per direction, where `up` is a constant.
    if up {
        acos_dir::<true>(x)
    } else {
        acos_dir::<false>(x)
    }
}

level_entry! {
    // `acos` toward +∞ if `UP` and toward -∞ otherwise.
    fn acos_dir<const UP: bool>(x: f64) -> f64 = acos_dir_with;
}

// The body of `acos_dir`, with `FMA` for the products (`level_entry!`).
#[inline(always)]
fn acos_dir_with<const FMA: bool, const UP: bool>(x: f64) -> f64 {
    if x.is_nan() {
        x
    } else if x.abs() > 1.0 {
        f64::NAN
    } else if let Some(r) = fast_acos_dir::<FMA>(x, UP) {
        r
    } else {
        acos_slow_dir::<UP>(x)
    }
}

// The slow branch of `acos_dir`: the accurate stage, and `ziv` where it declines. Out of line
// as `atan_slow_dir` says: with the call of the stage in the driver, the fast paths of
// `acos_dir` and `acos_near` took 2 more instructions per call built for x86-64, in their
// copies with and without an FMA (cachegrind chase=no, 2026-12-07).
#[inline(never)]
fn acos_slow_dir<const UP: bool>(x: f64) -> f64 {
    if let Some(r) = acc_acos_dir(x, UP) {
        r
    } else {
        ziv(&Acos(x), UP, acos_start(x))
    }
}

level_entry! {
    /// acos x rounded to nearest, ties to even.
    pub(crate) fn acos_near(x: f64) -> f64 = acos_near_with;
}

// The body of `acos_near`, with `FMA` for the products (`level_entry!`).
#[inline(always)]
fn acos_near_with<const FMA: bool>(x: f64) -> f64 {
    if x.is_nan() {
        x
    } else if x.abs() > 1.0 {
        f64::NAN
    } else if let Some(r) = fast_acos_near::<FMA>(x) {
        r
    } else {
        acos_slow_near(x)
    }
}

// The slow branch of `acos_near`, out of line as `acos_slow_dir` says.
#[inline(never)]
fn acos_slow_near(x: f64) -> f64 {
    if let Some(r) = acc_acos_near(x) {
        r
    } else {
        ziv_near(&Acos(x), acos_start(x))
    }
}

/// atan2(y, x) rounded toward +∞ if `up` and toward -∞ otherwise, with the values of MPFR's
/// `mpfr_atan2` at the zeros and infinities.
#[inline(always)]
pub(crate) fn atan2(y: f64, x: f64, up: bool) -> f64 {
    // A copy per direction, where `up` is a constant.
    if up {
        atan2_dir::<true>(y, x)
    } else {
        atan2_dir::<false>(y, x)
    }
}

level_entry! {
    // `atan2` toward +∞ if `UP` and toward -∞ otherwise.
    fn atan2_dir<const UP: bool>(y: f64, x: f64) -> f64 = atan2_dir_with;
}

// The body of `atan2_dir`, with `FMA` for the products (`level_entry!`): stage 0, and where its
// rounding test fails, the second stage, the accurate stage and `ziv`, each of which is right at
// every finite y and x other than 0. So those calls need no rule, and skip the first stage. The
// calls that stage 0 does not take go to `atan2_dir_rest`.
#[inline(always)]
fn atan2_dir_with<const FMA: bool, const UP: bool>(y: f64, x: f64) -> f64 {
    match fast_atan2_dir0::<FMA>(y, x, UP) {
        Some(Some(r)) => r,
        Some(None) => match fast_acc_atan2_dir2::<FMA>(y, x, UP) {
            Some(r) => r,
            // At 1 limb, as in `atan2_fast_near`.
            None => ziv(&Atan2(y, x), UP, 1),
        },
        None => atan2_dir_rest::<FMA, UP>(y, x),
    }
}

// atan2(y, x) toward +∞ if `UP` and toward -∞ otherwise at any y and x, without stage 0: by the
// rules, the first stage of the fast path and the stages after it. `atan2_dir_with` calls it
// where stage 0 does not take y and x.
#[inline(always)]
fn atan2_dir_rest<const FMA: bool, const UP: bool>(y: f64, x: f64) -> f64 {
    if y.is_nan() || x.is_nan() {
        f64::NAN
    } else if y == 0.0 {
        // y for x >= +0, and π with the sign of y for x <= -0.
        if x.is_sign_positive() {
            y
        } else {
            pi_times(1.0_f64.copysign(y), UP)
        }
    } else if y.is_infinite() {
        // A constant |c| in each call, so that every call folds to its two bounds. Against one
        // call with c from the three cases, in a crate that links `cr`, cachegrind chase=no
        // (2026-11-21, on 53fa1fe with the attributes of `pi_times` and `pi_times_near`), this
        // makes `atan2` take 15.74 (toward -∞) and 13.74 (toward +∞) fewer instructions per call
        // on arguments with y = ±∞ of which a quarter have x = +∞, a quarter x = -∞ and half a
        // finite x != 0, built for haswell and in the FMA copy built for x86-64, and 20.62 and
        // 18.62 fewer in the Dekker copy. The library built for haswell has 8,037 fewer bytes of
        // code and no `ziv::<PiMul>`. `atan2_near_rest` keeps one call: in the FMA copy built for
        // x86-64, three there made `atan2_near` take 11.75 fewer on those arguments but 2.00 and
        // 2.89 more on two sets with x > 0 and |y / x| below 2^-27, and 0.74 more on CORE-MATH's
        // hard cases.
        if x == f64::INFINITY {
            pi_times(0.25_f64.copysign(y), UP)
        } else if x == f64::NEG_INFINITY {
            pi_times(0.75_f64.copysign(y), UP)
        } else {
            pi_times(0.5_f64.copysign(y), UP)
        }
    } else if x == f64::INFINITY {
        0.0_f64.copysign(y)
    } else if x == f64::NEG_INFINITY {
        pi_times(1.0_f64.copysign(y), UP)
    } else if x == 0.0 {
        pi_times(0.5_f64.copysign(y), UP)
    } else {
        // atan2(y, x) = atan(y / x) for x > 0, which the rule of `atan` settles for a tiny
        // `f64` quotient.
        let q = if x > 0.0 {
            tiny_quotient::<FMA>(y, x)
        } else {
            None
        };
        match q {
            Some(q) => toward_zero(q, UP),
            None => match fast_acc_atan2_dir::<FMA>(y, x, UP) {
                Some(r) => r,
                // At 1 limb, as in `atan2_fast_near`.
                None => ziv(&Atan2(y, x), UP, 1),
            },
        }
    }
}

level_entry! {
    /// atan2(y, x) rounded to nearest, ties to even, with the values of MPFR's `mpfr_atan2` at
    /// the zeros and infinities.
    pub(crate) fn atan2_near(y: f64, x: f64) -> f64 = atan2_near_with;
}

// The body of `atan2_near`, with `FMA` for the products (`level_entry!`), as `atan2_dir_with`.
#[inline(always)]
fn atan2_near_with<const FMA: bool>(y: f64, x: f64) -> f64 {
    match fast_atan2_near0::<FMA>(y, x) {
        Some(Some(r)) => r,
        Some(None) => match fast_atan2_near2::<FMA>(y, x) {
            Some(r) => r,
            None => acc_ziv_atan2_near(y, x),
        },
        None => atan2_near_rest::<FMA>(y, x),
    }
}

// atan2(y, x) to nearest at any y and x, without stage 0, as `atan2_dir_rest`.
#[inline(always)]
fn atan2_near_rest<const FMA: bool>(y: f64, x: f64) -> f64 {
    if y.is_nan() || x.is_nan() {
        f64::NAN
    } else if y == 0.0 {
        // y for x >= +0, and π with the sign of y for x <= -0.
        if x.is_sign_positive() {
            y
        } else {
            pi_times_near(1.0_f64.copysign(y))
        }
    } else if y.is_infinite() {
        let c: f64 = if x == f64::INFINITY {
            0.25
        } else if x == f64::NEG_INFINITY {
            0.75
        } else {
            0.5
        };
        pi_times_near(c.copysign(y))
    } else if x == f64::INFINITY {
        0.0_f64.copysign(y)
    } else if x == f64::NEG_INFINITY {
        pi_times_near(1.0_f64.copysign(y))
    } else if x == 0.0 {
        pi_times_near(0.5_f64.copysign(y))
    } else if x > 0.0 {
        // atan2(y, x) = atan(y / x) for x > 0, which `midpoint_quotient` settles for a
        // quotient midway between two `f64`s below 2^-1021, and the rule of `atan_near` for an
        // `f64` quotient below 2^-27.
        match midpoint_quotient::<FMA>(y, x) {
            Some(f) => f,
            None => match tiny_quotient::<FMA>(y, x) {
                Some(q) if q.abs() < TINY_NEAR => q,
                _ => atan2_fast_near::<FMA>(y, x),
            },
        }
    } else {
        atan2_fast_near::<FMA>(y, x)
    }
}
