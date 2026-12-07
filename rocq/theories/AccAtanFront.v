(** The front end of the accurate stage of atan
    ([src/dyadic/atan/acc.rs], [DyadicAtan] of [Model.v]).

    [DyadicAtan.acc_split t] reads the bits of a normal t > 0 as t = m
    2^-k with 2^52 <= m < 2^53 ([acc_split_correct]).

    [Assumptions.v] prints the lemmas of this file that
    [rocq/README.md] names. *)

From Stdlib Require Import ZArith Reals Lra Lia.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Encoding AccAtanArith.
From Fushimi Require Limbs.

Open Scope R_scope.

(** ** Helpers *)

(** The bits of a positive finite float, as [FastLogReduce.pos_bits]. *)
Local Lemma pos_bits :
  forall x, is_finite x = true -> 0 < B2R x ->
  exists c, (0 < c < 2047 * 2 ^ 52)%Z /\ to_bits x = c /\ B2R x = magnitude c.
Proof.
  intros x Fx Hx.
  destruct (to_bits_finite x Fx) as (c & Hc & Hb).
  destruct (from_bits_finite (Bsign x) c Hc) as (_ & _ & Hv).
  rewrite <- Hb, from_to_bits in Hv.
  destruct (magnitude_bounds c (proj1 Hc)) as ((H0 & _) & _).
  destruct (Bsign x); cbv iota in Hv.
  - lra.
  - exists c.
    assert (Hc0 : c <> 0%Z) by (intros ->; rewrite magnitude_0 in Hv; lra).
    split; [lia |]. split; [unfold sign_bit in Hb; lia | exact Hv].
Qed.

(** ** [acc_split] *)

Lemma acc_split_correct :
  forall t, is_finite t = true -> bpow radix2 (-1022) <= B2R t ->
  let '(m, k) := DyadicAtan.acc_split t in
  (2 ^ 52 <= m < 2 ^ 53)%Z /\ B2R t = IZR m * bpow radix2 (- k).
Proof.
  intros t Ft Ht.
  assert (Hp : 0 < B2R t) by (pose proof (bpow_gt_0 radix2 (-1022)); lra).
  destruct (pos_bits t Ft Hp) as (c & Hc & Hb & Hv).
  unfold DyadicAtan.acc_split. rewrite Hb.
  (* The float is normal: its biased exponent is not 0. *)
  assert (HE0 : (c / 2 ^ 52 <> 0)%Z).
  { intros E0. destruct (magnitude_bounds c ltac:(lia)) as ((_ & Hlt) & _).
    rewrite E0 in Hlt. change (0 - 1022)%Z with (-1022)%Z in Hlt. lra. }
  destruct (split_52 c ltac:(lia)) as (Hcs & HE & HM).
  rewrite Z.shiftr_div_pow2 by lia.
  replace (2 ^ 52 - 1)%Z with (Z.ones 52) by reflexivity.
  rewrite Z.land_ones by lia.
  set (E := (c / 2 ^ 52)%Z) in *. set (M := (c mod 2 ^ 52)%Z) in *. clearbody E M.
  assert (L : Z.lor M (2 ^ 52) = (M + 2 ^ 52)%Z).
  { rewrite Z.lor_comm. pose proof (Limbs.lor_low 1 M 52 ltac:(lia) HM) as L.
    rewrite Z.mul_1_l in L. rewrite L. ring. }
  rewrite L. split; [lia |].
  rewrite Hv, Hcs, magnitude_split by lia.
  destruct (Z.eqb_spec E 0) as [E0 | E0]; [contradiction |].
  unfold F2R. cbn [Fnum Fexp]. f_equal. f_equal. lia.
Qed.
