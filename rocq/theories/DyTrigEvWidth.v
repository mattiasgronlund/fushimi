(** * Widths of the enclosures of sin and cos in the dyadic kernel

    [ev_sin] of [DyadicTrig] in [Model.v] reduces [|x|] to [ρ] in
    [[0, 4/5]] with [|x| = k π/2 ± ρ] ([trig_reduce_width] of
    [DyTrigReduceWidth.v]), takes the series of [sin] at [ρ] for [k] even
    and that of [cos] for [k] odd ([sin_k]), and negates for [x < 0];
    [ev_cos] takes them the other way round ([ev_sin_correct] and
    [ev_cos_correct] of [DyTrig.v]). The series of [sin] is at most
    [2^(63 - min (dprec n) 3199)] wide relative to [sin ρ]
    ([tre_series_sin]), as [ρ >= 2^-61] where the reduction widens [r],
    and that of [cos] at most [2^(7 - min (dprec n) 3199)] relative to
    [cos ρ >= 2/3] ([tre_series_cos]). So the enclosures of [sin x] and
    [cos x] at level [n] are at most [2^(63 - min (dprec n) 3199)] wide
    relative to the result ([ev_sin_width], [ev_cos_width]). These bound
    the model's enclosures; they say nothing of which level passes a
    rounding test. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal DyRound DyConv DyOps DyDriver DyGrow
  DyConst DyExpCore DyExpRules DyExp ExpReal DyHypRules DyLogRules DyLogCore DyLog DyLogHyp
  TrigSeries DyTrigTiny DyCosSmall DySinSmall DyTanSmall DyTrigReduce DyTrigCore MpfrRound DyTrig
  DyTrigSign DyTrigSeriesPos KahanMcDonald DyWidth DyTrigReduceWidth DyTrigSeriesWidth.

Open Scope Z_scope.

(** ** Helpers *)

(** [sin ρ >= ρ - ρ^3/6 >= 8/9 ρ] on [[0, 4/5]]. *)
Lemma tre_sin_ge : forall rho, (0 <= rho <= 4 / 5)%R -> (8 / 9 * rho <= sin rho)%R.
Proof.
intros rho Hr.
pose proof PI2_3_2 as P.
(* Stdlib's [SIN]: [sin ρ] is at least its series to [ρ^7]. *)
destruct (SIN rho ltac:(lra) ltac:(lra)) as [H _].
replace (sin_lb rho) with (rho - rho ^ 3 / 6 + rho ^ 5 / 120 - rho ^ 7 / 5040)%R in H
  by (unfold sin_lb, sin_approx, sin_term; cbn; field).
assert (R2 : (0 <= rho ^ 2 <= 16 / 25)%R) by (split; [apply pow_le|]; nra).
assert (A3 : (rho ^ 3 <= 16 / 25 * rho)%R)
  by (replace (rho ^ 3)%R with (rho * rho ^ 2)%R by ring; nra).
assert (A5 : (0 <= rho ^ 5)%R) by (apply pow_le; lra).
assert (A7 : (rho ^ 7 <= 16 / 25 * rho ^ 5)%R)
  by (replace (rho ^ 7)%R with (rho ^ 5 * rho ^ 2)%R by ring; nra).
lra.
Qed.

(** [cos ρ >= 1 - ρ^2/2 >= 2/3] on [[0, 4/5]]. *)
Lemma tre_cos_ge : forall rho, (0 <= rho <= 4 / 5)%R -> (2 / 3 <= cos rho)%R.
Proof.
intros rho Hr.
pose proof PI2_3_2 as P.
(* Stdlib's [COS]: [cos ρ] is at least its series to [ρ^6]. *)
destruct (COS rho ltac:(lra) ltac:(lra)) as [H _].
replace (cos_lb rho) with (1 - rho ^ 2 / 2 + rho ^ 4 / 24 - rho ^ 6 / 720)%R in H
  by (unfold cos_lb, cos_approx, cos_term; cbn; field).
assert (R2 : (0 <= rho ^ 2 <= 16 / 25)%R) by (split; [apply pow_le|]; nra).
assert (A4 : (0 <= rho ^ 4)%R) by (apply pow_le; lra).
assert (A6 : (rho ^ 6 <= 16 / 25 * rho ^ 4)%R)
  by (replace (rho ^ 6)%R with (rho ^ 4 * rho ^ 2)%R by ring; nra).
lra.
Qed.

(** The series of [sin] at the reduced argument, relative to [sin ρ],
    and in absolute terms. *)
Lemma tre_series_sin :
  forall n t quad neg r s,
  level_ok n -> is_finite t = true -> (0 <= B2R t)%R ->
  DyadicTrig.reduce n t = Some (quad, neg, r) ->
  DyadicTrig.series n r true = Some s ->
  exists k rho,
    k mod 4 = quad /\ encl_has r rho /\ (0 <= rho <= 4 / 5)%R /\
    B2R t = (IZR k * (PI / 2) + (if neg then - rho else rho))%R /\
    (wid s <= sin rho * bpow radix2 (63 - Z.min (dprec n) 3199))%R /\
    (wid s <= bpow radix2 (6 - Z.min (dprec n) 3199))%R.
Proof.
intros n t quad neg r s Hn Ft Pt Er Es.
destruct (trig_reduce_width n t quad neg r Hn Ft Pt Er)
  as (k & rho & Hk & Hr & Hb & Ht & W1 & W2).
destruct (reduce_correct n t quad neg r Hn Ft Pt Er) as (Or & Lr & _).
destruct (reduce_bounds n t quad neg r Hn Ft Pt Er) as (Lo & Hi & _).
pose proof (trs_series_sin_width n r s (2 ^ 15) Hn Or Lr ltac:(lia) Lo Hi Es) as Ws.
exists k, rho. do 4 (split; [assumption|]).
pose proof (tre_sin_ge rho Hb) as Sg.
pose proof (wid_nonneg n r Or) as Wr.
assert (Hh : (hi_R r <= rho + wid r)%R) by (unfold encl_has in Hr; unfold wid, lo_R; lra).
pose proof (dprec_bounds n Hn) as Hp.
pose proof (eps_pos n) as PE. pose proof (eps_le n Hn) as HE63.
set (pm := Z.min (dprec n) 3199) in *.
assert (Hpm : 64 <= pm <= dprec n) by (unfold pm; lia).
set (E := eps n) in *.
set (B := bpow radix2 (- pm)) in *.
set (D := bpow radix2 (62 - pm)) in *.
(* [E <= 2 B], [E <= 2^-10] and [2^11 B <= D]. *)
assert (PB : (0 < B)%R) by apply bpow_gt_0.
assert (HEB : (E <= 2 * B)%R).
{ unfold E, eps, B. change 2%R with (bpow radix2 1). rewrite <- bpow_plus. apply bpow_le. lia. }
assert (HE10 : (E <= / 1024)%R).
{ apply (Rle_trans _ _ _ HE63). change (/ 1024)%R with (bpow radix2 (-10)). apply bpow_le. lia. }
assert (HBD : (2048 * B <= D)%R).
{ unfold B, D. change 2048%R with (bpow radix2 11). rewrite <- bpow_plus. apply bpow_le. lia. }
assert (EE : (E * E <= / 1024 * E)%R) by (apply Rmult_le_compat_r; lra).
assert (ED : (E * D <= / 1024 * D)%R) by (apply Rmult_le_compat_r; lra).
split.
- (* [wid s <= ρ ((4 E + D) (3/2 + 16 E) + 16 E) <= 16/9 ρ D <= 2 D sin ρ]. *)
  assert (S1 : (hi_R r * E <= (rho + wid r) * E)%R) by (apply Rmult_le_compat_r; lra).
  assert (S2 : (wid r * (3 / 2 + 16 * E) <= rho * (4 * E + D) * (3 / 2 + 16 * E))%R)
    by (apply Rmult_le_compat_r; lra).
  assert (S3 : (rho * ((4 * E + D) * (3 / 2 + 16 * E) + 16 * E) <= rho * (16 / 9 * D))%R)
    by (apply Rmult_le_compat_l; lra).
  assert (S4 : (8 / 9 * rho * D <= sin rho * D)%R) by (apply Rmult_le_compat_r; lra).
  assert (H63 : bpow radix2 (63 - pm) = (2 * D)%R).
  { unfold D. replace (63 - pm) with (1 + (62 - pm)) by ring. rewrite bpow_plus. reflexivity. }
  rewrite H63. lra.
- (* [wid s <= 3/2 (16/5 E + 2 B) + 64/5 E <= 64 B]. *)
  assert (A1 : (rho * E <= 4 / 5 * E)%R) by (apply Rmult_le_compat_r; lra).
  assert (A2 : (hi_R r * E <= 4 / 5 * E)%R) by (apply Rmult_le_compat_r; lra).
  assert (H6 : bpow radix2 (6 - pm) = (64 * B)%R).
  { unfold B. replace (6 - pm) with (6 + - pm) by ring. rewrite bpow_plus. reflexivity. }
  rewrite H6. lra.
Qed.

(** The series of [cos] at the reduced argument, relative to [cos ρ]. *)
Lemma tre_series_cos :
  forall n t quad neg r c,
  level_ok n -> is_finite t = true -> (0 <= B2R t)%R ->
  DyadicTrig.reduce n t = Some (quad, neg, r) ->
  DyadicTrig.series n r false = Some c ->
  exists k rho,
    k mod 4 = quad /\ encl_has r rho /\ (0 <= rho <= 4 / 5)%R /\
    B2R t = (IZR k * (PI / 2) + (if neg then - rho else rho))%R /\
    (wid c <= cos rho * bpow radix2 (7 - Z.min (dprec n) 3199))%R.
Proof.
intros n t quad neg r c Hn Ft Pt Er Ec.
destruct (trig_reduce_width n t quad neg r Hn Ft Pt Er)
  as (k & rho & Hk & Hr & Hb & Ht & W1 & _).
destruct (reduce_correct n t quad neg r Hn Ft Pt Er) as (Or & Lr & _).
destruct (reduce_bounds n t quad neg r Hn Ft Pt Er) as (Lo & Hi & _).
pose proof (trs_series_cos_width n r c (2 ^ 15) Hn Or Lr ltac:(lia) Lo Hi Ec) as Wc.
exists k, rho. do 4 (split; [assumption|]).
pose proof (tre_cos_ge rho Hb) as Cg.
pose proof (wid_nonneg n r Or) as Wr.
pose proof (dprec_bounds n Hn) as Hp.
pose proof (eps_pos n) as PE.
set (pm := Z.min (dprec n) 3199) in *.
assert (Hpm : 64 <= pm <= dprec n) by (unfold pm; lia).
set (E := eps n) in *.
set (B := bpow radix2 (- pm)) in *.
assert (PB : (0 < B)%R) by apply bpow_gt_0.
assert (HEB : (E <= 2 * B)%R).
{ unfold E, eps, B. change 2%R with (bpow radix2 1). rewrite <- bpow_plus. apply bpow_le. lia. }
(* [wid c <= 8/5 (16/5 E + 2 B) + 16 E <= 46 B <= 128 B cos ρ]. *)
assert (A1 : (rho * E <= 4 / 5 * E)%R) by (apply Rmult_le_compat_r; lra).
assert (A2 : (hi_R r * wid r <= 4 / 5 * wid r)%R) by (apply Rmult_le_compat_r; lra).
assert (A3 : (2 / 3 * B <= cos rho * B)%R) by (apply Rmult_le_compat_r; lra).
assert (H7 : bpow radix2 (7 - pm) = (128 * B)%R).
{ unfold B. replace (7 - pm) with (7 + - pm) by ring. rewrite bpow_plus. reflexivity. }
rewrite H7. lra.
Qed.

(** [sin_k] at [quad + j], where [reduce] gives [quad]: at most
    [2^(63 - min (dprec n) 3199)] wide relative to [sin (t + j π/2)]. *)
Lemma tre_sin_k :
  forall n t quad neg r j v,
  level_ok n -> is_finite t = true -> (0 <= B2R t)%R ->
  DyadicTrig.reduce n t = Some (quad, neg, r) ->
  DyadicTrig.sin_k n (quad + j) neg r = Some v ->
  encl_ok n v /\ encl_small v /\
  (wid v <= Rabs (sin (B2R t + IZR j * (PI / 2))) * bpow radix2 (63 - Z.min (dprec n) 3199))%R.
Proof.
intros n t quad neg r j v Hn Ft Pt Er Ev.
destruct (reduce_correct n t quad neg r Hn Ft Pt Er) as (Or & Lr & _).
unfold DyadicTrig.sin_k in Ev.
destruct ((quad + j) mod 2 =? 0) eqn:Q.
- (* [k + j] even: the series of [sin], negated or not. *)
  destruct (DyadicTrig.series n r true) as [s|] eqn:Es; [|discriminate Ev].
  injection Ev as <-.
  destruct (tre_series_sin n t quad neg r s Hn Ft Pt Er Es)
    as (k & rho & Hk & Hr & Hb & Ht & Ws & _).
  destruct (DyTrigCore.series_correct n r true s (2 ^ 15) rho Hn Or Lr ltac:(lia) Hr
    ltac:(lra) Es) as (Os & Ls & _).
  assert (Ss : encl_small s) by (apply (encl_le_small (2 ^ 50)); [lia | exact Ls]).
  assert (Hq : (k + j) mod 4 = (quad + j) mod 4)
    by (subst quad; rewrite Z.add_mod_idemp_l by lia; reflexivity).
  assert (Hs : (B2R t + IZR j * (PI / 2) = IZR (k + j) * (PI / 2) + (if neg then - rho else rho))%R)
    by (rewrite Ht, plus_IZR; ring).
  rewrite Hs, (TrigSeries.sin_quad (k + j) (quad + j) neg rho Hq), Q.
  pose proof (tre_sin_ge rho Hb) as Sg.
  destruct (xorb _ _).
  + destruct (neg_step n s (2 ^ 50) Hn Os Ls) as (On & Ln & _).
    split; [exact On|]. split; [apply (encl_le_small (2 ^ 50)); [lia | exact Ln]|].
    rewrite (encl_neg_width n s Hn Os Ss), Rabs_Ropp, Rabs_pos_eq by lra. exact Ws.
  + split; [exact Os|]. split; [exact Ss|].
    rewrite Rabs_pos_eq by lra. exact Ws.
- (* [k + j] odd: the series of [cos], negated or not. *)
  destruct (DyadicTrig.series n r false) as [c|] eqn:Ec; [|discriminate Ev].
  injection Ev as <-.
  destruct (tre_series_cos n t quad neg r c Hn Ft Pt Er Ec)
    as (k & rho & Hk & Hr & Hb & Ht & Wc).
  destruct (DyTrigCore.series_correct n r false c (2 ^ 15) rho Hn Or Lr ltac:(lia) Hr
    ltac:(lra) Ec) as (Oc & Lc & _).
  assert (Sc : encl_small c) by (apply (encl_le_small (2 ^ 50)); [lia | exact Lc]).
  assert (Hq : (k + j) mod 4 = (quad + j) mod 4)
    by (subst quad; rewrite Z.add_mod_idemp_l by lia; reflexivity).
  assert (Hs : (B2R t + IZR j * (PI / 2) = IZR (k + j) * (PI / 2) + (if neg then - rho else rho))%R)
    by (rewrite Ht, plus_IZR; ring).
  rewrite Hs, (TrigSeries.sin_quad (k + j) (quad + j) neg rho Hq), Q.
  pose proof (tre_cos_ge rho Hb) as Cg.
  assert (Wc' : (wid c <= cos rho * bpow radix2 (63 - Z.min (dprec n) 3199))%R).
  { apply (Rle_trans _ _ _ Wc). apply Rmult_le_compat_l; [lra|]. apply bpow_le. lia. }
  destruct ((quad + j) mod 4 =? 3).
  + destruct (neg_step n c (2 ^ 50) Hn Oc Lc) as (On & Ln & _).
    split; [exact On|]. split; [apply (encl_le_small (2 ^ 50)); [lia | exact Ln]|].
    rewrite (encl_neg_width n c Hn Oc Sc), Rabs_Ropp, Rabs_pos_eq by lra. exact Wc'.
  + split; [exact Oc|]. split; [exact Sc|].
    rewrite Rabs_pos_eq by lra. exact Wc'.
Qed.

(** ** The theorems *)

Theorem ev_sin_width :
  forall x n a,
  level_ok n -> is_finite x = true -> DyadicTrig.ev_sin x n = Some a ->
  (wid a <= Rabs (sin (B2R x)) * bpow radix2 (63 - Z.min (dprec n) 3199))%R.
Proof.
intros x n a Hn Fx H. unfold DyadicTrig.ev_sin in H.
destruct (DyadicTrig.reduce n (fabs x)) as [[[quad neg] r]|] eqn:Er; [|discriminate H].
cbv beta iota in H.
destruct (DyadicTrig.sin_k n quad neg r) as [v|] eqn:Ev; [|discriminate H].
cbv beta iota in H. injection H as <-.
rewrite <- (Z.add_0_r quad) in Ev.
destruct (tre_sin_k n (fabs x) quad neg r 0 v Hn (trg_fabs_finite x Fx) (trg_fabs_pos x) Er Ev)
  as (Ov & Sv & Wv).
rewrite trg_fabs_R, Rmult_0_l, Rplus_0_r in Wv.
(* [|sin |x|| = |sin x|], and the negation for [x < 0] keeps the width. *)
assert (Habs : Rabs (sin (Rabs (B2R x))) = Rabs (sin (B2R x))).
{ destruct (Rle_or_lt 0 (B2R x)) as [P|P].
  - rewrite (Rabs_pos_eq (B2R x) P). reflexivity.
  - rewrite (Rabs_left (B2R x) P), sin_neg, Rabs_Ropp. reflexivity. }
rewrite Habs in Wv.
destruct (lt x zero); [rewrite (encl_neg_width n v Hn Ov Sv)|]; exact Wv.
Qed.

Theorem ev_cos_width :
  forall x n a,
  level_ok n -> is_finite x = true -> (0 <= B2R x)%R -> DyadicTrig.ev_cos x n = Some a ->
  (wid a <= Rabs (cos (B2R x)) * bpow radix2 (63 - Z.min (dprec n) 3199))%R.
Proof.
intros x n a Hn Fx Px H. unfold DyadicTrig.ev_cos in H.
destruct (DyadicTrig.reduce n x) as [[[quad neg] r]|] eqn:Er; [|discriminate H].
cbv beta iota in H.
destruct (tre_sin_k n x quad neg r 1 a Hn Fx Px Er H) as (_ & _ & Wa).
(* [cos x = sin (x + π/2)]. *)
rewrite cos_sin. replace (PI / 2 + B2R x)%R with (B2R x + IZR 1 * (PI / 2))%R by ring.
exact Wa.
Qed.
