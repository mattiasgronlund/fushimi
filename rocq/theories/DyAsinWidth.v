(** * The width of [asin_parts] in the dyadic kernel

    [asin_parts] of [DyadicAtan] in [Model.v] encloses [asin t] or
    [acos t], for [0 <= t <= 1], as [atan] of [t/r] or [r/t] with
    [r = √((1 - t)(1 + t))] ([asin_parts_correct] of [DyAtanCore.v]).
    That quotient is narrow relative to its lower bound and at most
    [6/5], so [atan_encl_width] of [DyAtanWidth.v] bounds the width of
    the result ([asin_parts_width]). [DyAsinEvWidth.v] composes it into
    the widths of [ev_asin] and [ev_acos]. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal AtanReal DyRound DyConv DyOps
  DyDriver DyGrow DyConst DyExpCore DyExpRules DyExp ExpReal DyHyp DyHypRules DyLogRules
  DyLogCore DyLog DyLogHyp AtanSeries AtanIdent DyConstPi DyAtanTiny DyAtanCore DyAtan DyAsin
  DyWidth DyPiWidth DySeriesWidth DyAtanWidth DyAsinRoot DyAsinQuot.

Open Scope Z_scope.

Lemma asin_parts_width :
  forall n t s below,
  level_ok n -> is_finite t = true -> (0 <= B2R t <= 1)%R ->
  DyadicAtan.asin_parts n t = Some (s, below) ->
  (wid s <= 56 * (if below then asin (B2R t) else acos (B2R t)) * eps n)%R /\
  (wid s <= 24 * eps n)%R.
Proof.
intros n t s below Hn Ft Ht01 H. unfold DyadicAtan.asin_parts in H.
destruct (Dyadic.encl_point n t) as [x|] eqn:Ex; [|discriminate H].
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate H].
destruct (Dyadic.encl_sub n one_e x) as [a|] eqn:Ea; [|discriminate H].
destruct (Dyadic.encl_add n one_e x) as [b|] eqn:Eb; [|discriminate H].
destruct (Dyadic.encl_mul n a b) as [p|] eqn:Ep; [|discriminate H].
destruct (Dyadic.encl_sqrt n p) as [r|] eqn:Er; [|discriminate H].
destruct (asin_root n t x one_e a b p r Hn Ft Ht01 Ex E1 Ea Eb Ep Er)
  as (Hr & HrE & Hrh & Hr0 & Hrw).
assert (HE30 : 0 <= 2 ^ 30 <= 2 ^ 30) by lia.
pose proof (eps_pos n) as He.
destruct (Model.le t DyadicAtan.asin_split) eqn:L.
- (* [t <= 3/4]: [q = t / r] *)
  destruct (Dyadic.encl_div n x r) as [q|] eqn:Eq; [|discriminate H].
  destruct (DyadicAtan.atan_encl n q) as [s'|] eqn:Es; [|discriminate H].
  injection H as <- <-.
  pose proof (le_R _ _ Ft ac_split_finite L) as Hl. rewrite ac_split_R in Hl.
  destruct (asin_quot n t x r q true Hn Ft Ht01 Hl Ex Hr HrE Hrh Hr0 Hrw Eq)
    as (Hq & HqE & Hqw & Hq65 & Hqa). cbv iota in Hqa |- *.
  destruct (atan_encl_width n q s' _ Hn Hq HqE HE30 Hqw Es) as (Hs1 & Hs2).
  split; [|exact (Hs2 Hq65)].
  (* [atan (lo q) <= asin t] scales by [56 eps n >= 0] *)
  apply (Rle_trans _ _ _ Hs1). apply Rmult_le_compat_r; [lra|]. lra.
- (* [t > 3/4]: [q = r / t] *)
  destruct (Dyadic.encl_div n r x) as [q|] eqn:Eq; [|discriminate H].
  destruct (DyadicAtan.atan_encl n q) as [s'|] eqn:Es; [|discriminate H].
  injection H as <- <-.
  pose proof (ac_not_le _ _ Ft ac_split_finite L) as Hl. rewrite ac_split_R in Hl.
  destruct (asin_quot n t x r q false Hn Ft Ht01 Hl Ex Hr HrE Hrh Hr0 Hrw Eq)
    as (Hq & HqE & Hqw & Hq65 & Hqa). cbv iota in Hqa |- *.
  destruct (atan_encl_width n q s' _ Hn Hq HqE HE30 Hqw Es) as (Hs1 & Hs2).
  split; [|exact (Hs2 Hq65)].
  (* [atan (lo q) <= acos t] scales by [56 eps n >= 0] *)
  apply (Rle_trans _ _ _ Hs1). apply Rmult_le_compat_r; [lra|]. lra.
Qed.
