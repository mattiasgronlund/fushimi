(** * The width of π in the dyadic kernel

    [DyadicConsts.pi n] of [Model.v] is [[h, h + u]], for the top [n]
    limbs [h] of its table [DyadicConsts.PI] and the unit [u] of the last
    of them. Its enclosure is at most
    [2^(2 - dprec n) = 2 * eps n] wide ([pi_width]). As [pi_correct] of
    [DyConstPi.v] does, the proof checks each of the 64 levels by
    [vm_compute]. *)

From Stdlib Require Import ZArith Reals Lra Lia List Bool.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary DyRound DyConv DyOps DyDriver DyGrow
  AtanhSeries DyConst DyLog AtanSeries DyConstPi DyWidth.

Open Scope Z_scope.

(** At level [n], both bounds of [pi n] are dyadic numbers that
    [dc_dy_okb] accepts, and they are at most [2^(2 - 64 n)] apart, in
    units of [2^-dc_K]. *)
Definition pw_level_okb (n : nat) : bool :=
  match DyadicConsts.pi n with
  | Some p =>
      dc_dy_okb n (Dyadic.en_lo p) && dc_dy_okb n (Dyadic.en_hi p) &&
      (dc_scaled (Dyadic.en_hi p) - dc_scaled (Dyadic.en_lo p) <=? 2 ^ (dc_K + 2 - 64 * Z.of_nat n))
  | None => true
  end.

Lemma pw_levels_ok_true : forallb pw_level_okb (seq 1 64) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma pi_width :
  forall n p,
  level_ok n -> DyadicConsts.pi n = Some p ->
  (wid p <= bpow radix2 (2 - dprec n))%R.
Proof.
intros n p Hn Hp.
assert (Hin : In n (seq 1 64)) by (apply in_seq; unfold level_ok in Hn; lia).
pose proof (proj1 (forallb_forall pw_level_okb (seq 1 64)) pw_levels_ok_true n Hin) as H.
unfold pw_level_okb in H. rewrite Hp in H.
apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
apply Z.leb_le in H3.
destruct (dc_dy_okb_correct _ _ H1) as (_ & E1).
destruct (dc_dy_okb_correct _ _ H2) as (_ & E2).
unfold wid, lo_R, hi_R. rewrite E1, E2.
rewrite <- Rmult_minus_distr_r, <- minus_IZR.
assert (Hk : 0 <= dc_K + 2 - 64 * Z.of_nat n) by (unfold dc_K, level_ok in *; lia).
replace (2 - dprec n) with ((dc_K + 2 - 64 * Z.of_nat n) + - dc_K) by (unfold dprec; ring).
rewrite bpow_plus.
apply Rmult_le_compat_r; [apply bpow_ge_0 |].
rewrite <- (IZR_pow2 _ Hk).
apply IZR_le. exact H3.
Qed.
