// Operations on unsigned integers of 128 bits and their products of 256 bits, as pairs (hi, lo)
// of `u128`s for hi 2^128 + lo, rounded down or up where they drop bits: the arithmetic of the
// accurate phase of x^y in `src/dyadic/pow/acc.rs`, of the accurate stage of atan, asin and
// acos in `src/dyadic/atan/acc.rs` and of that of atan2 in `src/dyadic/atan/acc_atan2.rs`,
// which compute lower and upper bounds in integers at fixed powers of 2.
//
// `rocq/theories/Model.v` transcribes each constant and function of this file in its module
// `Wide`, so it has to be updated along with them. The comment on each names its transcription
// and the proofs, other than `Local` lemmas, that name it.

// The low 64 bits of a `u128`. `rocq/theories/Model.v` transcribes it (`Wide.m64`) for the
// proof of `mul_wide_correct` in `rocq/theories/AccPowArith.v`.
const M64: u128 = u64::MAX as u128;

// a b = hi 2^128 + lo, as (hi, lo), by schoolbook multiplication of the 64-bit halves of a and
// b. `mid`, the sum of the bits from 2^64 up of the low product and of the low halves of the
// two middle ones, is below 3 2^64, and `hi` takes its bits from 2^128 up.
// `rocq/theories/Model.v` transcribes it (`Wide.mul_wide`) for the proofs of
// `mul_wide_correct`, `mul_dn_correct` and `mul_up_correct` in `rocq/theories/AccPowArith.v`,
// `term_bounds` and `acc_t_correct` in `rocq/theories/AccPowLn.v`, `acc_exp_correct` in
// `rocq/theories/AccPowExp.v`, `mul_wide_pair` in `rocq/theories/AccAtanArith.v`,
// `atan_small_correct` in `rocq/theories/AccAtanPoly.v`, `sqrt1m_correct` in
// `rocq/theories/AccAtanFront.v`, `mul_hi_correct` and `wide_quot_correct` in
// `rocq/theories/AccAtan2Arith.v` and `wide_q_high_correct` in
// `rocq/theories/AccAtan2Poly.v`.
#[inline(always)]
pub(super) fn mul_wide(a: u128, b: u128) -> (u128, u128) {
    let (a0, a1, b0, b1) = (a & M64, a >> 64, b & M64, b >> 64);
    let (p00, p01, p10, p11) = (a0 * b0, a0 * b1, a1 * b0, a1 * b1);
    let mid = (p00 >> 64) + (p01 & M64) + (p10 & M64);
    // `mid << 64` drops the bits of `mid` from 2^64 up, which `hi` takes.
    let lo = mid << 64 | p00 & M64;
    let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    (hi, lo)
}

// floor((hi 2^128 + lo) / 2^s) for any s, where it is below 2^128, and `None` otherwise. For
// s < 0 it is the exact (hi 2^128 + lo) 2^-s. `rocq/theories/Model.v` transcribes it
// (`Wide.shr_dn`) for the proofs of `shr_dn_correct` and `shr_up_correct` in
// `rocq/theories/AccPowArith.v`, `term_bounds` and `acc_t_correct` in
// `rocq/theories/AccPowLn.v`, `to_bounds_correct` in `rocq/theories/AccAtanArith.v`,
// `atan_small_correct` in `rocq/theories/AccAtanPoly.v` and `pair_dyadic_correct` in
// `rocq/theories/AccAtan.v` (through its `Local` lemma `shr_top`).
#[inline(always)]
pub(super) fn shr_dn((hi, lo): (u128, u128), s: i64) -> Option<u128> {
    if s >= 256 {
        // hi 2^128 + lo < 2^256 <= 2^s.
        Some(0)
    } else if s >= 128 {
        // floor((hi + lo 2^-128) / 2^(s - 128)) = floor(hi / 2^(s - 128)), as lo 2^-128 < 1.
        Some(hi >> (s - 128))
    } else if s > 0 {
        if hi >> s != 0 {
            None
        } else {
            Some(hi << (128 - s) | lo >> s)
        }
    } else if hi != 0 {
        None
    } else if s == 0 {
        Some(lo)
    } else if s > -128 && lo >> (128 + s) == 0 {
        Some(lo << -s)
    } else if lo == 0 {
        Some(0)
    } else {
        None
    }
}

// ceil((hi 2^128 + lo) / 2^s) for any s, where it is below 2^128, and `None` otherwise:
// `shr_dn` plus 1 where a bit that it drops is set. `rocq/theories/Model.v` transcribes it
// (`Wide.shr_up`) for the proofs of `shr_up_correct` in `rocq/theories/AccPowArith.v`,
// `term_bounds` and `acc_t_correct` in `rocq/theories/AccPowLn.v`, `to_bounds_correct` in
// `rocq/theories/AccAtanArith.v`, `atan_small_correct` in `rocq/theories/AccAtanPoly.v` and
// `pair_dyadic_correct` in `rocq/theories/AccAtan.v` (through its `Local` lemma `shr_top`).
#[inline(always)]
pub(super) fn shr_up((hi, lo): (u128, u128), s: i64) -> Option<u128> {
    let q = shr_dn((hi, lo), s)?;
    let dropped = if s >= 256 {
        hi | lo != 0
    } else if s >= 128 {
        lo != 0 || hi & ((1 << (s - 128)) - 1) != 0
    } else if s > 0 {
        lo & ((1 << s) - 1) != 0
    } else {
        false
    };
    q.checked_add(u128::from(dropped))
}

// floor(a b / 2^s) for 0 < s < 128 and a b < 2^(128 + s), so that the high half of the
// product is below 2^s and nothing overflows. `rocq/theories/Model.v` transcribes it
// (`Wide.mul_dn`) for the proofs of `mul_dn_correct` in `rocq/theories/AccPowArith.v`,
// `mul_63`, `log_q_step` and `log_q_inv` in `rocq/theories/AccPowLn.v`, `acc_exp_correct` in
// `rocq/theories/AccPowExp.v` and `mul_127`, `acc_q_step`, `mul_scaled`, `mul64_dn_eq`,
// `acc_q67_step`, `acc_q_join` and `acc_q_last` in `rocq/theories/AccAtanPoly.v`.
#[inline(always)]
pub(super) fn mul_dn(a: u128, b: u128, s: u32) -> u128 {
    let (hi, lo) = mul_wide(a, b);
    hi << (128 - s) | lo >> s
}

// ceil(a b / 2^s) for 0 < s < 128 and a b < 2^(128 + s) - 2^s, so that the sum does not
// overflow: `mul_dn` plus 1 where a bit that it drops is set. `rocq/theories/Model.v`
// transcribes it (`Wide.mul_up`) for the proofs of `mul_up_correct` in
// `rocq/theories/AccPowArith.v`, `mul_63`, `log_q_step` and `log_q_inv` in
// `rocq/theories/AccPowLn.v`, `acc_exp_correct` in `rocq/theories/AccPowExp.v` and `mul_127`,
// `acc_q_step`, `mul_scaled`, `mul64_up_eq`, `acc_q67_step`, `acc_q_join` and `acc_q_last` in
// `rocq/theories/AccAtanPoly.v`.
#[inline(always)]
pub(super) fn mul_up(a: u128, b: u128, s: u32) -> u128 {
    let (hi, lo) = mul_wide(a, b);
    (hi << (128 - s) | lo >> s) + u128::from(lo & ((1 << s) - 1) != 0)
}

// The bounds [lo, hi] on a magnitude, of the sign of -1 if `neg`, as `i128`s: [-hi, -lo] if
// `neg` and [lo, hi] otherwise, and `None` where a bound is 2^127 or above.
// `rocq/theories/Model.v` transcribes it (`Wide.signed`) for the proofs of `signed_correct`
// in `rocq/theories/AccPowArith.v`, `term_bounds` and `acc_t_correct` in
// `rocq/theories/AccPowLn.v` and `acc_exp_correct` in `rocq/theories/AccPowExp.v`.
#[inline(always)]
pub(super) fn signed(neg: bool, lo: u128, hi: u128) -> Option<(i128, i128)> {
    let (lo, hi) = (i128::try_from(lo).ok()?, i128::try_from(hi).ok()?);
    Some(if neg { (-hi, -lo) } else { (lo, hi) })
}
