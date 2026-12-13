(** * The widths of ln 2 and ln 10 in the dyadic kernel

    [DyadicConsts.ln2 n] and [DyadicConsts.ln10 n] of [Model.v] split
    each constant into a point [h] and an enclosure [l] of the rest
    ([ln2_correct], [ln10_correct] of [DyConst.v]). At level [n], [l] is
    at most [2^(-40 - dprec n)] wide and [2^(12 - dprec n)] in magnitude
    for ln 2 ([ln2_width]), and at most [2^(-8 - dprec n)] wide and
    [2^(55 - dprec n)] in magnitude for ln 10 ([ln10_width]). As
    [pi_width] of [DyPiWidth.v] does, the proofs check each of the 64
    levels by [vm_compute]. [ln2_sum_width] and [ln10_sum_width] bound
    the enclosure [[h, h] + l] of the whole constant. *)

From Stdlib Require Import ZArith Reals Lra Lia List Bool.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary DyRound DyConv DyOps DyDriver DyGrow
  AtanhSeries DyConst DyExpCore DyExpRules DyExp DyWidth DyWidthMore.

Open Scope Z_scope.

(** At level [n], the bounds of the rest [l] of the constant [f n] are
    dyadic numbers that [dc_dy_okb] accepts, [0 <= lo <= hi], [hi - lo <=
    2^(cw - 64 n)] and [hi <= 2^(cm - 64 n)], in units of [2^-dc_K]. *)
Definition cw_level_okb
  (f : nat -> option (Dyadic.dyadic * Dyadic.encl)) (cw cm : Z) (n : nat) : bool :=
  match f n with
  | Some (_, l) =>
      dc_dy_okb n (Dyadic.en_lo l) && dc_dy_okb n (Dyadic.en_hi l) &&
      (0 <=? dc_scaled (Dyadic.en_lo l)) &&
      (dc_scaled (Dyadic.en_lo l) <=? dc_scaled (Dyadic.en_hi l)) &&
      (dc_scaled (Dyadic.en_hi l) - dc_scaled (Dyadic.en_lo l) <=? 2 ^ (dc_K + cw - 64 * Z.of_nat n)) &&
      (dc_scaled (Dyadic.en_hi l) <=? 2 ^ (dc_K + cm - 64 * Z.of_nat n))
  | None => true
  end.

Lemma cw_ln2_levels_ok : forallb (cw_level_okb DyadicConsts.ln2 (-40) 12) (seq 1 64) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma cw_ln10_levels_ok : forallb (cw_level_okb DyadicConsts.ln10 (-8) 55) (seq 1 64) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(** What [cw_level_okb] checks, as [pi_width] of [DyPiWidth.v] reads it. *)
Lemma cw_width :
  forall f cw cm n h l,
  level_ok n -> forallb (cw_level_okb f cw cm) (seq 1 64) = true -> -40 <= cw -> -40 <= cm ->
  f n = Some (h, l) ->
  (wid l <= bpow radix2 (cw - dprec n))%R /\ (amax l <= bpow radix2 (cm - dprec n))%R.
Proof.
intros f cw cm n h l Hn Hall Hcw Hcm Hf.
assert (Hin : In n (seq 1 64)) by (apply in_seq; unfold level_ok in Hn; lia).
pose proof (proj1 (forallb_forall _ (seq 1 64)) Hall n Hin) as H.
unfold cw_level_okb in H. rewrite Hf in H. cbv beta iota in H.
repeat rewrite andb_true_iff in H.
destruct H as [[[[[H1 H2] H3] H4] H5] H6].
apply Z.leb_le in H3, H4, H5, H6.
destruct (dc_dy_okb_correct _ _ H1) as (_ & E1).
destruct (dc_dy_okb_correct _ _ H2) as (_ & E2).
assert (B : forall c z, -40 <= c -> z <= 2 ^ (dc_K + c - 64 * Z.of_nat n) ->
  (IZR z * bpow radix2 (- dc_K) <= bpow radix2 (c - dprec n))%R).
{ intros c z Hc Hz.
  assert (Hk : 0 <= dc_K + c - 64 * Z.of_nat n) by (unfold dc_K, level_ok in *; lia).
  replace (c - dprec n) with ((dc_K + c - 64 * Z.of_nat n) + - dc_K) by (unfold dprec; ring).
  rewrite bpow_plus. apply Rmult_le_compat_r; [apply bpow_ge_0 |].
  rewrite <- (IZR_pow2 _ Hk). apply IZR_le. exact Hz. }
pose proof (bpow_gt_0 radix2 (- dc_K)) as P.
assert (L0 : (0 <= lo_R l)%R).
{ unfold lo_R. rewrite E1. apply Rmult_le_pos; [apply IZR_le; exact H3 | lra]. }
assert (LH : (lo_R l <= hi_R l)%R).
{ unfold lo_R, hi_R. rewrite E1, E2. apply Rmult_le_compat_r; [lra | apply IZR_le; exact H4]. }
split.
- unfold wid, lo_R, hi_R. rewrite E1, E2.
  rewrite <- Rmult_minus_distr_r, <- minus_IZR. apply B; [exact Hcw | exact H5].
- unfold amax. rewrite (Rabs_pos_eq (lo_R l)) by lra. rewrite (Rabs_pos_eq (hi_R l)) by lra.
  rewrite Rmax_right by lra.
  unfold hi_R. rewrite E2. apply B; [exact Hcm | exact H6].
Qed.

(** The sum [[h, h] + l] of a constant [r] split as in [split_sum] of
    [DyLog.v]: [|h| <= |r| + amax l], as [l] holds [r - h]. *)
Lemma cw_sum :
  forall n h l c r,
  level_ok n -> dy_ok n h -> - 2 ^ 13 <= Dyadic.dy_exp h <= 2 ^ 13 ->
  encl_ok n l -> encl_le (2 ^ 14) l -> encl_has l (r - Dyadic.dy_R h) ->
  Dyadic.encl_add n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} l = Some c ->
  encl_ok n c /\ encl_le (2 ^ 14 + 2 ^ 13) c /\ encl_has c r /\
  (wid c <= wid l + 2 * (Rabs r + 2 * amax l) * eps n)%R.
Proof.
intros n h l c r Hn Hh Heh Hl HEl Hhl Ec.
destruct (hh_correct n h (2 ^ 13) Hh Heh) as (Ohh & Lhh & Hhh).
destruct (add_step n _ l c _ _ Hn Ohh Hl Lhh HEl ltac:(lia) ltac:(lia) Ec) as (Oc & Lc & Hc).
split; [exact Oc |].
split; [unfold encl_le in *; lia |].
specialize (Hc _ _ Hhh Hhl).
replace (Dyadic.dy_R h + (r - Dyadic.dy_R h))%R with r in Hc by ring.
split; [exact Hc |].
assert (Shh : encl_small {| Dyadic.en_lo := h; Dyadic.en_hi := h |})
  by (apply (encl_le_small (2 ^ 13)); [lia | exact Lhh]).
assert (Sl : encl_small l) by (apply (encl_le_small (2 ^ 14)); [lia | exact HEl]).
pose proof (encl_add_width_amax n _ l c Hn Ohh Hl Shh Sl Ec) as W.
assert (W0 : wid {| Dyadic.en_lo := h; Dyadic.en_hi := h |} = 0%R).
{ unfold wid, lo_R, hi_R. cbn [Dyadic.en_lo Dyadic.en_hi]. ring. }
assert (A0 : amax {| Dyadic.en_lo := h; Dyadic.en_hi := h |} = Rabs (Dyadic.dy_R h)).
{ unfold amax, lo_R, hi_R. cbn [Dyadic.en_lo Dyadic.en_hi]. apply Rmax_left, Rle_refl. }
rewrite W0, A0 in W.
assert (Ar : (Rabs (r - Dyadic.dy_R h) <= amax l)%R) by (apply amax_has; exact Hhl).
pose proof (Rabs_le_inv _ _ Ar) as Ar'.
pose proof (Rle_abs r) as R1. pose proof (Rle_abs (- r)) as R2. rewrite Rabs_Ropp in R2.
assert (T : (Rabs (Dyadic.dy_R h) <= Rabs r + amax l)%R) by (apply Rabs_le; lra).
assert (K : ((Rabs (Dyadic.dy_R h) + amax l) * eps n <= (Rabs r + 2 * amax l) * eps n)%R).
{ apply Rmult_le_compat_r; [apply Rlt_le, eps_pos | lra]. }
lra.
Qed.

(** The real bounds that [cw_sum] leaves. *)
Lemma cw_bpow_63 : (bpow radix2 (-63) <= / 1000000)%R.
Proof. cbn [bpow radix_val radix2]. lra. Qed.

Lemma ln2_width :
  forall n h l,
  level_ok n -> DyadicConsts.ln2 n = Some (h, l) ->
  (wid l <= bpow radix2 (- 40 - dprec n))%R /\ (amax l <= bpow radix2 (12 - dprec n))%R.
Proof.
intros n h l Hn Hf.
exact (cw_width DyadicConsts.ln2 (-40) 12 n h l Hn cw_ln2_levels_ok ltac:(lia) ltac:(lia) Hf).
Qed.

Lemma ln10_width :
  forall n h l,
  level_ok n -> DyadicConsts.ln10 n = Some (h, l) ->
  (wid l <= bpow radix2 (- 8 - dprec n))%R /\ (amax l <= bpow radix2 (55 - dprec n))%R.
Proof.
intros n h l Hn Hf.
exact (cw_width DyadicConsts.ln10 (-8) 55 n h l Hn cw_ln10_levels_ok ltac:(lia) ltac:(lia) Hf).
Qed.

(** The enclosure [[h, h] + l] of ln 2, as [ev_exp2] and [ev_log2] form it. *)
Lemma ln2_sum_width :
  forall n h l c,
  level_ok n -> DyadicConsts.ln2 n = Some (h, l) ->
  Dyadic.encl_add n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} l = Some c ->
  encl_ok n c /\ encl_le (2 ^ 14 + 2 ^ 13) c /\ encl_has c (ln 2) /\
  (wid c <= 2 * eps n)%R /\ (69 / 100 <= lo_R c)%R /\ (hi_R c <= 7 / 10)%R.
Proof.
intros n h l c Hn Hf Ec.
destruct (ln2_correct n h l Hn Hf) as (Hh & Heh & Hl & HEl & Hhl).
destruct (ln2_width n h l Hn Hf) as (Wl & Al).
destruct (cw_sum n h l c (ln 2) Hn Hh Heh Hl HEl Hhl Ec) as (Oc & Lc & Hc & W).
split; [exact Oc |]. split; [exact Lc |]. split; [exact Hc |].
pose proof ln2_bounds as L2. pose proof (eps_pos n) as P. pose proof (eps_le n Hn) as P1.
pose proof cw_bpow_63 as P2.
rewrite bpow_eps in Wl.
assert (B1 : (bpow radix2 (- 40 - 1) <= / 1000)%R).
{ change (- 40 - 1) with (-41). cbn [bpow radix_val radix2]. lra. }
assert (Wl' : (wid l <= / 1000 * eps n)%R).
{ apply Rle_trans with (1 := Wl). apply Rmult_le_compat_r; lra. }
assert (Al' : (amax l <= bpow radix2 (-52))%R).
{ apply Rle_trans with (1 := Al). apply bpow_le. unfold dprec, level_ok in *. lia. }
assert (B2 : (bpow radix2 (-52) <= / 1000)%R) by (cbn [bpow radix_val radix2]; lra).
rewrite Rabs_pos_eq in W by lra.
assert (K : ((ln 2 + 2 * amax l) * eps n <= (6932 / 10000 + 2 / 1000) * eps n)%R).
{ apply Rmult_le_compat_r; lra. }
assert (Hc' : (lo_R c <= ln 2 <= hi_R c)%R) by exact Hc.
unfold wid in W, Wl'. unfold wid. split; [| split]; lra.
Qed.

(** The enclosure [[h, h] + l] of ln 10, as [ev_log10] forms it. *)
Lemma ln10_sum_width :
  forall n h l c,
  level_ok n -> DyadicConsts.ln10 n = Some (h, l) ->
  Dyadic.encl_add n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} l = Some c ->
  encl_ok n c /\ encl_le (2 ^ 14 + 2 ^ 13) c /\ encl_has c (ln 10) /\
  (wid c <= 5 * eps n)%R /\ (23 / 10 <= lo_R c)%R /\ (hi_R c <= 231 / 100)%R.
Proof.
intros n h l c Hn Hf Ec.
destruct (ln10_correct n h l Hn Hf) as (Hh & Heh & Hl & HEl & Hhl).
destruct (ln10_width n h l Hn Hf) as (Wl & Al).
destruct (cw_sum n h l c (ln 10) Hn Hh Heh Hl HEl Hhl Ec) as (Oc & Lc & Hc & W).
split; [exact Oc |]. split; [exact Lc |]. split; [exact Hc |].
pose proof ln10_bounds as L10. pose proof (eps_pos n) as P. pose proof (eps_le n Hn) as P1.
pose proof cw_bpow_63 as P2.
rewrite bpow_eps in Wl.
assert (B1 : (bpow radix2 (- 8 - 1) <= / 500)%R).
{ change (- 8 - 1) with (-9). cbn [bpow radix_val radix2]. lra. }
assert (Wl' : (wid l <= / 500 * eps n)%R).
{ apply Rle_trans with (1 := Wl). apply Rmult_le_compat_r; lra. }
assert (Al' : (amax l <= bpow radix2 (-9))%R).
{ apply Rle_trans with (1 := Al). apply bpow_le. unfold dprec, level_ok in *. lia. }
assert (B2 : (bpow radix2 (-9) <= / 500)%R) by (cbn [bpow radix_val radix2]; lra).
rewrite Rabs_pos_eq in W by lra.
assert (K : ((ln 10 + 2 * amax l) * eps n <= (23026 / 10000 + 2 / 500) * eps n)%R).
{ apply Rmult_le_compat_r; lra. }
assert (Hc' : (lo_R c <= ln 10 <= hi_R c)%R) by exact Hc.
unfold wid in W, Wl'. unfold wid. split; [| split]; lra.
Qed.
