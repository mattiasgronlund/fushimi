(** * The table index of stage 0 of asin and acos

    [fast_asin_poly] of [DyadicAtan] in [Model.v] reads [ASIN_TABLE] at
    the row [j], [ks.to_bits() as i32 as usize] in the Rust, with [nth],
    which [Model.v] does not let fail, as for [ATAN_TABLE] in
    [FastAtanIndex.v]. For [t] in [[2^-27, 1)], [j] lies in
    [[0, length ASIN_TABLE)] in both branches ([fast_asin_index], from
    [FastAsinPolyTail.idx] for [t <= 1/2] and [FastAsinPolyRed.reduce_B]
    above). After their rules, [fast_asin_pos0] and [fast_acos_val0] call
    it at such a [t] for the arguments that the drivers pass
    ([asin_t_range] and [acos_t_range] of [FastAsin.v] give the range),
    but the theorem below does not state that. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Encoding Elementary DyDriver FastAsinTable FastAsinPolyTail
  FastAsinPolyRed.
From Stdlib Require Import QArith Qreals.
From Fushimi Require FastExpErr ConstTight.

Open Scope R_scope.

(** [lit w H] adds [H : B2R w = n * / d] for the literal [w], as in
    [FastAtanCore.v]. *)
Local Ltac lit w H :=
  let q := eval vm_compute in (ConstTight.B2Q w) in
  assert (H : B2R w = Q2R q)
    by (rewrite ConstTight.B2Q_correct; f_equal; vm_compute; reflexivity);
  unfold Q2R in H; cbn [Qnum Qden] in H.

Theorem fast_asin_index :
  forall t,
  is_finite t = true -> bpow radix2 (-27) <= B2R t < 1 ->
  let ks :=
    if le t DyadicLog.half
    then add (mul (mul t t) (from_bits 0x4070000000000000)) DyadicExp.shifter
    else add (mul (sub DyadicExp.two (mul DyadicExp.two t)) (from_bits 0x4050000000000000))
           DyadicExp.shifter in
  (0 <= DyadicExp.low_i32 (to_bits ks) < Z.of_nat (length DyadicAtan.ASIN_TABLE))%Z.
Proof.
intros t Ft Ht. cbv zeta.
assert (HL : length DyadicAtan.ASIN_TABLE = 65%nat) by (vm_compute; reflexivity).
rewrite HL.
assert (Fh : is_finite DyadicLog.half = true) by reflexivity.
lit DyadicLog.half Hh.
assert (B : bpow radix2 (-27) = / 134217728 /\ bpow radix2 (-2) = / 4 /\ bpow radix2 8 = 256)
  by (repeat split; reflexivity).
destruct B as (B27 & B2 & B8).
rewrite B27 in Ht.
destruct (Model.le t DyadicLog.half) eqn:L.
- (* [t <= 1/2]: [p = RN (t^2) <= 1/4], as [t^2 <= 1/4] and [1/4] is a
     float, so [0 <= 2^8 p <= 64] and [idx] gives [j] in [[0, 64]]. *)
  assert (Ht' : B2R t <= B2R DyadicLog.half)
    by (apply (proj1 (le_iff t DyadicLog.half Ft Fh)); exact L).
  rewrite Hh in Ht'.
  assert (Ht2 : 0 <= B2R t * B2R t <= / 4) by (split; nra).
  destruct (FastExpErr.mul_e t t Ft Ft) as (Fp & Ep & _).
  { rewrite Rabs_pos_eq; lra. }
  assert (Hp : 0 <= B2R (mul t t) <= / 4).
  { rewrite Ep. split.
    - apply round_ge_generic; [typeclasses eauto .. | apply generic_format_0 | lra].
    - rewrite <- B2. apply round_le_generic; [typeclasses eauto .. | |rewrite B2; lra].
      apply generic_format_bpow. unfold FLT_exp. lia. }
  assert (FW : is_finite (from_bits 0x4070000000000000) = true) by reflexivity.
  lit (from_bits 0x4070000000000000) HW.
  assert (HW' : B2R (from_bits 0x4070000000000000) = bpow radix2 8) by (rewrite HW, B8; lra).
  assert (H8 : (0 <= 8)%Z) by lia.
  assert (Hx : 0 <= B2R (mul t t) * bpow radix2 8 <= 64) by (rewrite B8; lra).
  pose proof (idx (mul t t) _ 8 Fp FW HW' H8 Hx) as I.
  cbv zeta in I. destruct I as (j & Hj & _ & Hlow & _).
  rewrite Hlow. lia.
- (* [t > 1/2]: [reduce_B] gives [j] in [[0, 64]] for this [ks]. *)
  assert (Ht' : / 2 < B2R t).
  { destruct (Rle_or_lt (B2R t) (/ 2)) as [H|H]; [|exact H].
    assert (L' : Model.le t DyadicLog.half = true)
      by (apply (proj2 (le_iff t DyadicLog.half Ft Fh)); rewrite Hh; lra).
    rewrite L' in L. discriminate. }
  assert (Ht1 : / 2 < B2R t < 1) by lra.
  pose proof (reduce_B t Ft Ht1) as R.
  cbv zeta in R. destruct R as (_ & _ & _ & _ & Hj & _).
  lia.
Qed.
