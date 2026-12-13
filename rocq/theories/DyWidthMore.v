(** * More widths of the dyadic kernel's operations

    The lemmas of [DyWidth.v] bound the width of an operation's result
    by the widths and magnitudes of its operands, with a rounding term
    relative to the operands. When both operands of an addition or a
    subtraction are points, the result is the rounding of one real
    number, so its width is relative to the result itself
    ([encl_add_point_width], [encl_sub_point_width]): this is what keeps
    [m - 1] in the reduction of the logarithms and [x - 1] in acosh
    relative where they come near 0. [mul_int_width] and
    [mul_int_point_width] bound [DyadicExp.mul_int], the product by an
    integer that the reductions use. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary DyRound DyConv DyOps DyDriver DyGrow
  DyConst DyExpCore DyExpRules DyExp DyWidth.

Open Scope Z_scope.

(** [2^(c - dprec n) = 2^(c - 1) eps n]. *)
Lemma bpow_eps :
  forall n c, bpow radix2 (c - dprec n) = (bpow radix2 (c - 1) * eps n)%R.
Proof.
intros n c. unfold eps. rewrite <- bpow_plus. f_equal. lia.
Qed.

(** The sum of two points is rounded once. *)
Lemma encl_add_point_width :
  forall n a b c,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  wid a = 0%R -> wid b = 0%R -> Dyadic.encl_add n a b = Some c ->
  (wid c <= Rabs (lo_R a + lo_R b) * eps n)%R /\
  (amax c <= Rabs (lo_R a + lo_R b) * (1 + eps n))%R.
Proof.
intros n a b c Hn Ha Hb Sa Sb Wa Wb E.
destruct (encl_add_correct n a b Hn Ha Hb Sa Sb) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
assert (Ea : hi_R a = lo_R a) by (unfold wid in Wa; lra).
assert (Eb : hi_R b = lo_R b) by (unfold wid in Wb; lra).
rewrite Ea, Eb in Vhi.
split.
- unfold wid. rewrite Vlo, Vhi. exact (dround_width n _ Hn).
- apply (amax_round n _ _ _ _ Hn Vlo Vhi); apply Rle_refl.
Qed.

(** The difference of two points is rounded once. *)
Lemma encl_sub_point_width :
  forall n a b c,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  wid a = 0%R -> wid b = 0%R -> Dyadic.encl_sub n a b = Some c ->
  (wid c <= Rabs (lo_R a - lo_R b) * eps n)%R /\
  (amax c <= Rabs (lo_R a - lo_R b) * (1 + eps n))%R.
Proof.
intros n a b c Hn Ha Hb Sa Sb Wa Wb E.
destruct (encl_sub_correct n a b Hn Ha Hb Sa Sb) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
assert (Ea : hi_R a = lo_R a) by (unfold wid in Wa; lra).
assert (Eb : hi_R b = lo_R b) by (unfold wid in Wb; lra).
rewrite Eb in Vlo. rewrite Ea in Vhi.
split.
- unfold wid. rewrite Vlo, Vhi. exact (dround_width n _ Hn).
- apply (amax_round n _ _ _ _ Hn Vlo Vhi); apply Rle_refl.
Qed.

(** [mul_int] is [encl_mul_u64] by [|k|], negated for [k < 0]. *)
Lemma mul_int_width :
  forall n a k c E,
  level_ok n -> encl_ok n a -> encl_le E a -> 0 <= E <= 2 ^ 60 -> - 2 ^ 14 <= k <= 2 ^ 14 ->
  DyadicExp.mul_int n a k = Some c ->
  (wid c <= Rabs (IZR k) * wid a + 2 * (Rabs (IZR k) * amax a) * eps n)%R /\
  (amax c <= Rabs (IZR k) * amax a * (1 + eps n))%R.
Proof.
intros n a k c E Hn Ha La HE Hk M.
assert (Sa : encl_small a) by (apply (encl_le_small E); [lia | exact La]).
assert (Hk' : 0 <= Z.abs k < 2 ^ 64) by lia.
unfold DyadicExp.mul_int in M.
destruct (Dyadic.encl_mul_u64 n a (Z.abs k)) as [p|] eqn:Ep; [| discriminate M].
injection M as <-.
pose proof (encl_mul_u64_width n a _ p Hn Ha Sa Hk' Ep) as W.
pose proof (encl_mul_u64_amax n a _ p Hn Ha Sa Hk' Ep) as A.
rewrite abs_IZR in W, A.
destruct (k <? 0); [| split; assumption].
destruct (mul_u64_step n a _ p E Hn Ha La HE Hk' Ep) as (Op & Lp & _).
assert (Sp : encl_small p) by (apply (encl_le_small (E + 2 ^ 13)); [lia | exact Lp]).
rewrite (encl_neg_width n p Hn Op Sp), (encl_neg_amax n p Hn Op Sp). split; assumption.
Qed.

(** The bounds of [encl_neg n p] are the negated bounds of [p], for any
    [encl_ok n p] ([neg_correct] of [DyRound.v]). *)
Lemma wm_neg_lohi :
  forall n p,
  level_ok n -> encl_ok n p ->
  lo_R (Dyadic.encl_neg n p) = (- hi_R p)%R /\ hi_R (Dyadic.encl_neg n p) = (- lo_R p)%R.
Proof.
intros n p Hn (Hl & Hh & _).
destruct (neg_correct n _ Hn Hl) as (_ & Vl & _).
destruct (neg_correct n _ Hn Hh) as (_ & Vh & _).
unfold Dyadic.encl_neg, lo_R, hi_R; cbn [Dyadic.en_lo Dyadic.en_hi]. split; assumption.
Qed.

(** At a point, [mul_int] rounds the product once. *)
Lemma mul_int_point_width :
  forall n a k c,
  level_ok n -> encl_ok n a -> encl_small a -> - 2 ^ 14 <= k <= 2 ^ 14 ->
  wid a = 0%R -> DyadicExp.mul_int n a k = Some c ->
  (wid c <= Rabs (lo_R a * IZR k) * eps n)%R /\
  (amax c <= Rabs (lo_R a * IZR k) * (1 + eps n))%R.
Proof.
intros n a k c Hn Ha Sa Hk Wa M.
assert (Hk' : 0 <= Z.abs k < 2 ^ 64) by lia.
unfold DyadicExp.mul_int in M.
destruct (encl_mul_u64_correct n a (Z.abs k) Hn Ha Sa Hk') as (p & Ep & Op & Vlo & Vhi & _).
rewrite Ep in M. injection M as <-.
assert (Ea : hi_R a = lo_R a) by (unfold wid in Wa; lra).
rewrite Ea in Vhi.
assert (Wp : (wid p <= Rabs (lo_R a * IZR (Z.abs k)) * eps n)%R).
{ unfold wid. rewrite Vlo, Vhi. exact (dround_width n _ Hn). }
assert (Ap : (amax p <= Rabs (lo_R a * IZR (Z.abs k)) * (1 + eps n))%R).
{ apply (amax_round n _ _ _ _ Hn Vlo Vhi); apply Rle_refl. }
rewrite abs_IZR, Rabs_mult, Rabs_Rabsolu, <- Rabs_mult in Wp, Ap.
destruct (k <? 0); [| split; assumption].
destruct (wm_neg_lohi n p Hn Op) as (L & H).
split.
- unfold wid in *. rewrite L, H. lra.
- unfold amax in *. rewrite L, H, !Rabs_Ropp, Rmax_comm. exact Ap.
Qed.
