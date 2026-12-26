(** * Stage 0 of atan2

    [DyadicAtan.fast_atan2_dir0] and [DyadicAtan.fast_atan2_near0] are
    right where they return a value ([fast_atan2_dir0_correct] and
    [fast_atan2_near0_correct]), and return the same with and without an
    FMA. No theorem here asks anything of [y] and [x]: where the stage
    returns [Some], its range test has made them finite and nonzero, and
    where one of them is not, it returns [None] ([fast_atan2_dir0_none] and
    [fast_atan2_near0_none]). *)

From Stdlib Require Import ZArith Reals Lra Lia.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Elementary TwoSum DyDriver NearF64 FastAtanIdent AtanRowSpec
  AtanRowQuot AtanRowLast AtanRow.
From Fushimi Require FastAtan.

Open Scope R_scope.

(** ** The pair *)

(** [atan (n / d)] is in the range of [row_octant_correct]. *)
Local Lemma row_atan_range :
  forall n d, row_args n d -> bpow radix2 (-28) <= atan (B2R n / B2R d) <= 4 / 5.
Proof.
intros n d (_ & _ & Hn & _ & Hnd & Hd).
pose proof (bpow_gt_0 radix2 (-328)) as P.
assert (Dp : 0 < B2R d) by lra.
assert (Eq : B2R n = B2R n / B2R d * B2R d) by (field; lra).
assert (M27 : bpow radix2 27 * bpow radix2 (-27) = 1) by (rewrite <- bpow_plus; reflexivity).
assert (Q1 : B2R n / B2R d <= 1) by (apply Rmult_le_reg_r with (1 := Dp); lra).
assert (Q2 : bpow radix2 (-27) <= B2R n / B2R d).
{ apply Rmult_le_reg_r with (1 := Dp). rewrite <- Eq.
  apply Rmult_le_reg_l with (bpow radix2 27); [apply bpow_gt_0|].
  rewrite <- Rmult_assoc, M27. lra. }
assert (P27 : bpow radix2 (-27) = 2 * bpow radix2 (-28))
  by (cbn [bpow radix_val radix2]; lra).
pose proof (bpow_gt_0 radix2 (-28)) as P28.
split; [|apply atan_pos_le; lra].
pose proof (atan_lower (B2R n / B2R d) ltac:(lra)). lra.
Qed.

(** The pair is within 175/128 2^-64 of the angle of [(|y|, x)]. *)
Lemma fast_atan2_pos0_correct :
  forall fma y x h l,
  DyadicAtan.fast_atan2_pos0 fma y x = Some (h, l) ->
  is_finite y = true /\ is_finite x = true /\ B2R y <> 0 /\ B2R x <> 0 /\
  AtanRowLast.pair_ok
    (Ratan2 (Rabs (B2R y)) (if lt x zero then - Rabs (B2R x) else Rabs (B2R x))) h l.
Proof.
intros fma y x h l H. unfold DyadicAtan.fast_atan2_pos0 in H. cbv zeta in H.
destruct (DyadicAtan.row_range (fabs y) (fabs x)) eqn:R; cbn [negb] in H; [|discriminate H].
destruct (row_range_args y x R) as (Fy & Fx & Hy & Hx & A).
split; [exact Fy|]. split; [exact Fx|]. split; [exact Hy|]. split; [exact Hx|].
destruct (if gt (fabs y) (fabs x) then (fabs x, fabs y) else (fabs y, fabs x)) as [n d] eqn:End.
specialize (A n d eq_refl).
destruct (DyadicAtan.row_quot fma n d) as [q ql] eqn:Q.
destruct (DyadicAtan.atan_row fma q ql) as [rh rl] eqn:Er.
destruct (atan_row_correct fma n d q ql rh rl A Q Er) as (Fh & Fl & Hn & E).
assert (Eo : DyadicAtan.row_octant (gt (fabs y) (fabs x)) (lt x zero) rh rl = (h, l))
  by congruence.
pose proof (row_octant_correct _ _ _ _ _ _ _ Fh Fl Hn (row_atan_range n d A) E Eo) as P.
assert (Ey : B2R (fabs y) = Rabs (B2R y)) by (unfold fabs; apply B2R_Babs).
assert (Ex : B2R (fabs x) = Rabs (B2R x)) by (unfold fabs; apply B2R_Babs).
rewrite <- Ey, <- Ex.
destruct (FastAtan.atan2_nd (fabs y) (fabs x) (lt x zero) n d) as (_ & _ & _ & V).
- unfold fabs. rewrite is_finite_Babs. exact Fy.
- unfold fabs. rewrite is_finite_Babs. exact Fx.
- rewrite Ey. apply Rabs_pos_lt. exact Hy.
- rewrite Ex. apply Rabs_pos_lt. exact Hx.
- exact End.
- rewrite V. exact P.
Qed.

(** ** Rounded toward -inf and +inf *)

Theorem fast_atan2_dir0_correct :
  forall fma y x up o,
  DyadicAtan.fast_atan2_dir0 fma y x up = Some o ->
  is_finite y = true /\ is_finite x = true /\ B2R y <> 0 /\ B2R x <> 0 /\
  forall v, o = Some v -> rounds up (Ratan2 (B2R y) (B2R x)) v.
Proof.
intros fma y x up o H. unfold DyadicAtan.fast_atan2_dir0 in H.
destruct (DyadicAtan.fast_atan2_pos0 fma y x) as [[h l]|] eqn:E; [|discriminate H].
destruct (fast_atan2_pos0_correct fma y x h l E) as (Fy & Fx & Hy & Hx & P).
split; [exact Fy|]. split; [exact Fx|]. split; [exact Hy|]. split; [exact Hx|].
intros v ->. rewrite <- (FastAtan.atan2_args y x Hy).
apply (row_signed_dir _ h l y up v Fy Hy P). congruence.
Qed.

(** ** Rounded to nearest *)

Theorem fast_atan2_near0_correct :
  forall fma y x o,
  DyadicAtan.fast_atan2_near0 fma y x = Some o ->
  is_finite y = true /\ is_finite x = true /\ B2R y <> 0 /\ B2R x <> 0 /\
  forall v, o = Some v -> near_round (Ratan2 (B2R y) (B2R x)) v.
Proof.
intros fma y x o H. unfold DyadicAtan.fast_atan2_near0 in H.
destruct (DyadicAtan.fast_atan2_pos0 fma y x) as [[h l]|] eqn:E; [|discriminate H].
destruct (fast_atan2_pos0_correct fma y x h l E) as (Fy & Fx & Hy & Hx & P).
split; [exact Fy|]. split; [exact Fx|]. split; [exact Hy|]. split; [exact Hx|].
intros v ->. rewrite <- (FastAtan.atan2_args y x Hy).
apply (row_signed_near _ h l y v Fy Hy P). congruence.
Qed.

(** ** Where the stage does not apply *)

(** At an infinite, NaN or zero argument the stage returns [None], so that
    the drivers go on to their rules. *)
Lemma fast_atan2_dir0_none :
  forall fma y x up,
  ~ (is_finite y = true /\ is_finite x = true /\ B2R y <> 0 /\ B2R x <> 0) ->
  DyadicAtan.fast_atan2_dir0 fma y x up = None.
Proof.
intros fma y x up N.
destruct (DyadicAtan.fast_atan2_dir0 fma y x up) as [o|] eqn:E; [exfalso | reflexivity].
destruct (fast_atan2_dir0_correct fma y x up o E) as (Fy & Fx & Hy & Hx & _).
apply N. repeat split; assumption.
Qed.

Lemma fast_atan2_near0_none :
  forall fma y x,
  ~ (is_finite y = true /\ is_finite x = true /\ B2R y <> 0 /\ B2R x <> 0) ->
  DyadicAtan.fast_atan2_near0 fma y x = None.
Proof.
intros fma y x N.
destruct (DyadicAtan.fast_atan2_near0 fma y x) as [o|] eqn:E; [exfalso | reflexivity].
destruct (fast_atan2_near0_correct fma y x o E) as (Fy & Fx & Hy & Hx & _).
apply N. repeat split; assumption.
Qed.

(** ** With and without an FMA *)

Lemma fast_atan2_pos0_fma :
  forall y x, DyadicAtan.fast_atan2_pos0 true y x = DyadicAtan.fast_atan2_pos0 false y x.
Proof.
intros y x. unfold DyadicAtan.fast_atan2_pos0. cbv zeta.
destruct (DyadicAtan.row_range (fabs y) (fabs x)) eqn:R; cbn [negb]; [|reflexivity].
destruct (row_range_args y x R) as (_ & _ & _ & _ & A).
destruct (if gt (fabs y) (fabs x) then (fabs x, fabs y) else (fabs y, fabs x)) as [n d].
specialize (A n d eq_refl). rewrite (row_quot_fma n d A).
destruct (DyadicAtan.row_quot false n d) as [q ql] eqn:Q.
destruct (row_quot_correct false n d q ql A Q) as (Fq & _ & Bq & _).
rewrite (atan_row_fma q ql Fq Bq). reflexivity.
Qed.

Theorem fast_atan2_dir0_fma :
  forall y x up,
  DyadicAtan.fast_atan2_dir0 true y x up = DyadicAtan.fast_atan2_dir0 false y x up.
Proof.
intros y x up. unfold DyadicAtan.fast_atan2_dir0. rewrite fast_atan2_pos0_fma. reflexivity.
Qed.

Theorem fast_atan2_near0_fma :
  forall y x, DyadicAtan.fast_atan2_near0 true y x = DyadicAtan.fast_atan2_near0 false y x.
Proof.
intros y x. unfold DyadicAtan.fast_atan2_near0. rewrite fast_atan2_pos0_fma. reflexivity.
Qed.
