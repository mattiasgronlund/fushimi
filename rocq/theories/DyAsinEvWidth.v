(** * Widths of the enclosures of asin and acos in the dyadic kernel

    [ev_asin] of [DyadicAtan] in [Model.v] takes the result of
    [asin_parts] at [|x|] ([asin_parts_width] of [DyAsinWidth.v]) or
    subtracts it from π/2, and negates that for [x < 0]; [ev_acos] takes
    it or subtracts it from π/2, and subtracts that from π for [x < 0].
    Each difference stays away from 0, so their enclosures at level [n]
    are at most [2^(7 - dprec n)] wide relative to [asin x] and
    [acos x] ([ev_asin_width], [ev_acos_width]).
    These bound the model's enclosures; they say nothing of which level
    passes a rounding test. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
(* [DyAtanEvWidth] for its [aew_*] helpers. *)
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal AtanReal DyRound DyConv DyOps
  DyDriver DyGrow DyConst DyExpCore DyExpRules DyExp ExpReal DyHyp DyHypRules DyLogRules
  DyLogCore DyLog DyLogHyp AtanSeries AtanIdent DyConstPi DyAtanTiny DyAtanCore DyAtan DyAsin
  DyWidth DyPiWidth DySeriesWidth DyAtanWidth DyAsinWidth DyAtanEvWidth.

Open Scope Z_scope.

(** ** Helpers *)

(** [asin_parts] takes its [asin] branch exactly for [t <= 3/4]. *)
Lemma aev_below :
  forall n t s below,
  is_finite t = true -> DyadicAtan.asin_parts n t = Some (s, below) ->
  (below = true <-> B2R t <= 3 / 4)%R.
Proof.
intros n t s below Ft H. unfold DyadicAtan.asin_parts in H.
destruct (Dyadic.encl_point n t) as [x|]; [|discriminate H].
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|]; [|discriminate H].
destruct (Dyadic.encl_sub n one_e x) as [a|]; [|discriminate H].
destruct (Dyadic.encl_add n one_e x) as [b|]; [|discriminate H].
destruct (Dyadic.encl_mul n a b) as [p|]; [|discriminate H].
destruct (Dyadic.encl_sqrt n p) as [r|]; [|discriminate H].
destruct (Model.le t DyadicAtan.asin_split) eqn:L.
- destruct (Dyadic.encl_div n x r) as [q|]; [|discriminate H].
  destruct (DyadicAtan.atan_encl n q) as [s'|]; [|discriminate H].
  injection H as _ <-.
  pose proof (le_R _ _ Ft ac_split_finite L) as Hl. rewrite ac_split_R in Hl.
  split; [intros _; exact Hl | reflexivity].
- destruct (Dyadic.encl_div n r x) as [q|]; [|discriminate H].
  destruct (DyadicAtan.atan_encl n q) as [s'|]; [|discriminate H].
  injection H as _ <-.
  pose proof (ac_not_le _ _ Ft ac_split_finite L) as Hl. rewrite ac_split_R in Hl.
  split; [discriminate | intros Hc; lra].
Qed.

(** [t <= asin t] on [[0, 1]]: [t = sin (asin t)], and [sin y < y] for
    [y > 0], while [sin y <= 0] for [-π/2 <= y <= 0]. *)
Lemma aev_asin_ge : forall t, (0 <= t <= 1)%R -> (t <= asin t)%R.
Proof.
intros t Ht. assert (D : (-1 <= t <= 1)%R) by lra.
destruct (Rle_or_lt (asin t) 0) as [H|H].
- assert (S : (0 <= sin (- asin t))%R).
  { apply sin_ge_0; pose proof (asin_bound t); pose proof PI2_1; lra. }
  rewrite sin_neg, (sin_asin t D) in S.
  assert (T : t = 0%R) by lra. rewrite T, asin_0. lra.
- pose proof (sin_lt_x _ H) as S. rewrite (sin_asin t D) in S. lra.
Qed.

(** [7/10 <= acos t] for [t <= 3/4]: otherwise [t = cos (acos t)] would
    exceed [cos (7/10) >= 1 - (7/10)^2/2 > 3/4] ([cos_bound]), as [cos]
    decreases on [[0, π]]. ([acos (3/4) = 0.7227...].) *)
Lemma aev_acos_ge : forall t, (-1 <= t <= 3 / 4)%R -> (7 / 10 <= acos t)%R.
Proof.
intros t Ht.
destruct (Rle_or_lt (7 / 10) (acos t)) as [H|H]; [exact H | exfalso].
pose proof (acos_bound t) as B. pose proof PI2_1 as P.
assert (C : (cos (7 / 10) < cos (acos t))%R) by (apply cos_decreasing_1; lra).
rewrite (cos_acos t) in C by lra.
destruct (cos_bound (7 / 10) 0 ltac:(lra) ltac:(lra)) as (C1 & _).
assert (E : cos_approx (7 / 10) (2 * 0 + 1) = (151 / 200)%R).
{ unfold cos_approx, cos_term. cbn [sum_f_R0 pow fact INR Nat.mul Nat.add]. field. }
rewrite E in C1. lra.
Qed.

(** [|asin u| = asin |u|], as [asin] is odd and nonnegative on [[0, 1]]. *)
Lemma aev_abs_asin : forall u, (-1 <= u <= 1)%R -> Rabs (asin u) = asin (Rabs u).
Proof.
intros u D. destruct (Rle_or_lt 0 u) as [H|H].
- rewrite (Rabs_pos_eq u H). apply Rabs_pos_eq.
  pose proof (aev_asin_ge u ltac:(lra)). lra.
- rewrite (Rabs_left u H), asin_opp. apply Rabs_left1.
  pose proof (aev_asin_ge (- u) ltac:(lra)) as G. rewrite asin_opp in G. lra.
Qed.

(** [π/2 - v] by [encl_sub (encl_shl π (-1)) s], for an [s] that holds
    [v] in [[0, π/2]] and is at most [24 eps n] wide, is at most
    [35 eps n] wide: [h], which holds [π/2], is at most [eps n] wide
    ([pi_width]) with bounds of magnitude at most [π/2 + eps n], those of
    [s] are at most
    [π/2 + 24 eps n], so [encl_sub_width_amax] gives at most
    [25 eps n + 2 (π + 1) eps n], and [π <= 4]. *)
Lemma aev_half_pi_sub :
  forall n s p h c v,
  level_ok n -> encl_ok n s -> encl_le (2 ^ 51) s -> encl_has s v ->
  (0 <= v <= PI / 2)%R -> (wid s <= 24 * eps n)%R ->
  DyadicConsts.pi n = Some p -> Dyadic.encl_shl n p (-1) = Some h ->
  Dyadic.encl_sub n h s = Some c ->
  encl_ok n c /\ encl_le (2 ^ 52) c /\ encl_has c (PI / 2 - v) /\ (wid c <= 35 * eps n)%R.
Proof.
intros n s p h c v Hn Os Ls Hs Hv Ws Epi Eh Ec.
destruct (as_half_pi_sub n s p h c v Hn Os Ls Hs Epi Eh Ec) as (Oc & Lc & Hc).
split; [exact Oc|]. split; [exact Lc|]. split; [exact Hc|].
destruct (pi_correct n p Hn Epi) as (Op & Lp & Hp).
assert (Sp : encl_small p) by (apply (encl_le_small (2 ^ 15)); [lia | exact Lp]).
assert (Ss : encl_small s) by (apply (encl_le_small (2 ^ 51)); [lia | exact Ls]).
pose proof PI2_1 as P1. pose proof PI_4 as P4.
pose proof (pi_width n p Hn Epi) as Wp. rewrite aew_bpow_2 in Wp.
pose proof (aew_amax_has n p _ _ Op Hp Wp) as Mp.
rewrite (Rabs_pos_eq PI) in Mp by lra.
destruct (shl_step n p (-1) h _ Hn Op Lp ltac:(lia) ltac:(lia) Eh) as (Oh & Lh & _).
assert (Sh : encl_small h) by (eapply encl_le_small; [|exact Lh]; lia).
pose proof (encl_shl_width n p (-1) h Hn Op Sp ltac:(lia) Eh) as Wh.
pose proof (encl_shl_amax n p (-1) h Hn Op Sp ltac:(lia) Eh) as Mh.
change (bpow radix2 (-1)) with (/ 2)%R in Wh, Mh.
pose proof (encl_sub_width_amax n h s c Hn Oh Os Sh Ss Ec) as Wc.
pose proof (aew_amax_has n s _ _ Os Hs Ws) as Ms.
rewrite (Rabs_pos_eq v) in Ms by lra.
pose proof (eps_pos n) as Ep. pose proof (aew_eps n Hn) as Ee.
assert (S : ((amax h + amax s) * eps n <= (PI + 1) * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (P : (PI * eps n <= 4 * eps n)%R) by (apply Rmult_le_compat_r; lra).
lra.
Qed.

(** ** The widths *)

(** By the branch of [asin_parts] at [t = |x|], as [ev_asin_correct]:
    [asin t] for [t <= 3/4], at most [56 asin t eps n] wide; [π/2 - acos t]
    for [t > 3/4], at most [35 eps n] wide, where [asin t >= t > 3/4];
    then [|asin x| = asin |x|], and [encl_neg] keeps the width. *)
Theorem ev_asin_width :
  forall x n a,
  level_ok n -> is_finite x = true -> (-1 <= B2R x <= 1)%R ->
  DyadicAtan.ev_asin x n = Some a ->
  (wid a <= Rabs (asin (B2R x)) * bpow radix2 (7 - dprec n))%R.
Proof.
intros x n a Hn Fx Dx H. unfold DyadicAtan.ev_asin in H.
destruct (DyadicAtan.asin_parts n (fabs x)) as [[s below]|] eqn:Ep; [|discriminate H].
cbv beta iota in H.
destruct (as_fabs x Fx Dx) as (Ft & Dt).
destruct (asin_parts_correct n (fabs x) s below Hn Ft Dt Ep) as (Os & Ls & Hs).
destruct (asin_parts_width n (fabs x) s below Hn Ft Dt Ep) as (Ws1 & Ws2).
pose proof (aev_below n _ s below Ft Ep) as Bl.
rewrite hyp_fabs in Hs, Ws1, Bl, Dt.
destruct (if below then _ else _) as [r|] eqn:Er in H; [|discriminate H].
cbv beta iota in H. injection H as <-.
assert (Ss : encl_small s) by (apply (encl_le_small (2 ^ 51)); [lia | exact Ls]).
assert (D : (-1 <= Rabs (B2R x) <= 1)%R) by lra.
pose proof (aev_asin_ge _ Dt) as G.
pose proof (acos_bound (Rabs (B2R x))) as Cb.
(* [acos t = π/2 - asin t <= π/2]. *)
assert (Ah : (acos (Rabs (B2R x)) <= PI / 2)%R) by (rewrite (acos_asin _ D); lra).
rewrite bpow_7_eps, (aev_abs_asin _ Dx).
(* [r] is at most [64 asin |x| eps n] wide. *)
assert (Hr : encl_ok n r /\ encl_small r /\
             (wid r <= asin (Rabs (B2R x)) * (64 * eps n))%R).
{ destruct below; cbv iota in Hs, Ws1.
  - injection Er as <-. split; [exact Os|]. split; [exact Ss|].
    apply (aew_scale n _ (56 * asin (Rabs (B2R x)))); [exact Ws1 | lra].
  - assert (Bt : (3 / 4 < Rabs (B2R x))%R).
    { destruct (Rle_or_lt (Rabs (B2R x)) (3 / 4)) as [L|L]; [|exact L].
      apply Bl in L. discriminate L. }
    destruct (DyadicConsts.pi n) as [p|] eqn:Epi; [|discriminate Er].
    cbv beta iota in Er.
    destruct (Dyadic.encl_shl n p (-1)) as [h|] eqn:Eh; [|discriminate Er].
    cbv beta iota in Er.
    destruct (aev_half_pi_sub n s p h r _ Hn Os Ls Hs ltac:(lra) Ws2 Epi Eh Er)
      as (Or & Lr & _ & Wr).
    split; [exact Or|]. split; [eapply encl_le_small; [|exact Lr]; lia|].
    apply (aew_scale n _ 35); [exact Wr | lra]. }
destruct Hr as (Or & Sr & Wr).
destruct (lt x zero); [|exact Wr].
rewrite (encl_neg_width n r Hn Or Sr). exact Wr.
Qed.

(** By the branch of [asin_parts] at [t = |x|], as [ev_acos_correct]:
    [r = π/2 - asin t] for [t <= 3/4], at most [35 eps n] wide, where
    [acos t >= 7/10]; [r = acos t] for [t > 3/4], at most
    [56 acos t eps n] and [24 eps n] wide. For [x >= 0] that is the
    result. For [x < 0], [π - r] is at most
    [2 eps n + 35 eps n + 2 (3π/2 + 1) eps n <= 51 eps n] wide
    ([pi_width], [encl_sub_width_amax], [π <= 4]), where
    [acos x = π - acos t >= π/2 > 1]. *)
Theorem ev_acos_width :
  forall x n a,
  level_ok n -> is_finite x = true -> (-1 <= B2R x <= 1)%R ->
  DyadicAtan.ev_acos x n = Some a ->
  (wid a <= Rabs (acos (B2R x)) * bpow radix2 (7 - dprec n))%R.
Proof.
intros x n a Hn Fx Dx H. unfold DyadicAtan.ev_acos in H.
destruct (DyadicAtan.asin_parts n (fabs x)) as [[s below]|] eqn:Ep; [|discriminate H].
cbv beta iota in H.
destruct (as_fabs x Fx Dx) as (Ft & Dt).
destruct (asin_parts_correct n (fabs x) s below Hn Ft Dt Ep) as (Os & Ls & Hs).
destruct (asin_parts_width n (fabs x) s below Hn Ft Dt Ep) as (Ws1 & Ws2).
pose proof (aev_below n _ s below Ft Ep) as Bl.
rewrite hyp_fabs in Hs, Ws1, Bl, Dt.
destruct (if below then _ else _) as [r|] eqn:Er in H; [|discriminate H].
cbv beta iota in H.
pose proof (eps_pos n) as Ee0. pose proof (aew_eps n Hn) as Ee.
assert (D : (-1 <= Rabs (B2R x) <= 1)%R) by lra.
pose proof (aev_asin_ge _ Dt) as G.
pose proof (asin_bound (Rabs (B2R x))) as Ab.
pose proof (acos_bound (Rabs (B2R x))) as Cb.
pose proof PI2_1 as P1. pose proof PI_4 as P4.
(* [acos t = π/2 - asin t <= π/2]. *)
assert (Ah : (acos (Rabs (B2R x)) <= PI / 2)%R) by (rewrite (acos_asin _ D); lra).
(* [r] holds [acos |x|] and is at most [35 eps n] and
   [64 acos |x| eps n] wide. *)
assert (Hr : encl_ok n r /\ encl_le (2 ^ 52) r /\ encl_has r (acos (Rabs (B2R x))) /\
             (wid r <= 35 * eps n)%R /\
             (wid r <= acos (Rabs (B2R x)) * (64 * eps n))%R).
{ destruct below; cbv iota in Hs, Ws1.
  - assert (Bt : (Rabs (B2R x) <= 3 / 4)%R) by (apply Bl; reflexivity).
    pose proof (aev_acos_ge (Rabs (B2R x)) ltac:(lra)) as Ac.
    destruct (DyadicConsts.pi n) as [p|] eqn:Epi; [|discriminate Er].
    cbv beta iota in Er.
    destruct (Dyadic.encl_shl n p (-1)) as [h|] eqn:Eh; [|discriminate Er].
    cbv beta iota in Er.
    destruct (aev_half_pi_sub n s p h r _ Hn Os Ls Hs ltac:(lra) Ws2 Epi Eh Er)
      as (Or & Lr & Hr & Wr).
    rewrite <- (acos_asin _ D) in Hr.
    split; [exact Or|]. split; [exact Lr|]. split; [exact Hr|]. split; [exact Wr|].
    apply (aew_scale n _ 35); [exact Wr | lra].
  - injection Er as <-. split; [exact Os|].
    split; [eapply encl_le_mono; [|exact Ls]; lia|]. split; [exact Hs|].
    split; [lra|].
    apply (aew_scale n _ (56 * acos (Rabs (B2R x)))); [exact Ws1 | lra]. }
destruct Hr as (Or & Lr & Hr & Wr1 & Wr2).
rewrite bpow_7_eps.
destruct (lt_zero_spec x) as (N1 & N2).
destruct (lt x zero) eqn:Lx.
- (* [x <= 0]: [acos x = π - acos |x|]. *)
  specialize (N1 eq_refl).
  destruct (DyadicConsts.pi n) as [p|] eqn:Epi; [|discriminate H].
  cbv beta iota in H.
  destruct (pi_correct n p Hn Epi) as (Op & Lp & Hp).
  assert (Sp : encl_small p) by (apply (encl_le_small (2 ^ 15)); [lia | exact Lp]).
  assert (Sr : encl_small r) by (apply (encl_le_small (2 ^ 52)); [lia | exact Lr]).
  pose proof (pi_width n p Hn Epi) as Wp. rewrite aew_bpow_2 in Wp.
  pose proof (aew_amax_has n p _ _ Op Hp Wp) as Mp.
  rewrite (Rabs_pos_eq PI) in Mp by lra.
  pose proof (aew_amax_has n r _ _ Or Hr Wr1) as Mr.
  rewrite (Rabs_pos_eq (acos _)) in Mr by lra.
  pose proof (encl_sub_width_amax n p r a Hn Op Or Sp Sr H) as Wa.
  assert (S : ((amax p + amax r) * eps n <= (3 * PI / 2 + 1) * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (P : (PI * eps n <= 4 * eps n)%R) by (apply Rmult_le_compat_r; lra).
  assert (Ax : acos (B2R x) = (PI - acos (Rabs (B2R x)))%R).
  { rewrite (Rabs_left1 _ N1), acos_opp. ring. }
  rewrite Ax, (Rabs_pos_eq (PI - _)) by lra.
  apply (aew_scale n _ 51); lra.
- injection H as <-. specialize (N2 eq_refl).
  rewrite (Rabs_pos_eq (B2R x)) in Wr2 by exact N2.
  rewrite (Rabs_pos_eq (acos (B2R x))) by apply (proj1 (acos_bound _)).
  exact Wr2.
Qed.
