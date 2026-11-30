(** * Widths of the enclosures of atan and atan2 in the dyadic kernel

    [ev_atan] of [DyadicAtan] in [Model.v] is [atan_encl] at the point
    [|x|], negated for [x < 0], and [ev_atan2] is [atan_encl] at the
    smaller of [|y|] and [|x|] over the larger, kept, taken from π, taken
    from π/2 or added to π/2 by the signs and sizes of [y] and [x], and
    negated for [y < 0] ([ev_atan_correct] and [ev_atan2_correct] of
    [DyAtan.v]). By [atan_encl_width] of [DyAtanWidth.v] and [pi_width]
    of [DyPiWidth.v], their enclosures at level [n] are at most
    [2^(7 - dprec n)] wide relative to [atan x] and [atan2(y, x)]
    ([ev_atan_width], [ev_atan2_width]). These bound the model's
    enclosures; they say nothing of which level passes a rounding
    test. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal AtanReal DyRound DyConv DyOps
  DyDriver DyGrow DyConst DyExpCore DyExpRules DyExp ExpReal DyHypRules DyLogRules DyLogCore
  DyLog DyLogHyp AtanSeries AtanIdent DyConstPi DyAtanTiny DyAtanCore DyAtan
  DyWidth DyPiWidth DySeriesWidth DyAtanWidth.

Open Scope Z_scope.

(** ** Helpers *)

Lemma aew_eps : forall n, level_ok n -> (eps n <= / 1024)%R.
Proof.
intros n Hn. apply Rle_trans with (bpow radix2 (-63)); [exact (eps_le n Hn)|].
apply Rle_trans with (bpow radix2 (-10)); [apply bpow_le; lia|].
change (bpow radix2 (-10)) with (/ 1024)%R. apply Rle_refl.
Qed.

(** [2^(2 - dprec n) = 2 eps n], the bound of [pi_width]. *)
Lemma aew_bpow_2 : forall n, bpow radix2 (2 - dprec n) = (2 * eps n)%R.
Proof.
intros n. unfold eps. replace (2 - dprec n) with (1 + (1 - dprec n)) by lia.
rewrite bpow_plus. reflexivity.
Qed.

(** A width [c eps n] is at most [R 2^(7 - dprec n) = 64 R eps n] where
    [c <= 64 R]. *)
Lemma aew_scale :
  forall n w c R, (w <= c * eps n)%R -> (c <= 64 * R)%R -> (w <= R * (64 * eps n))%R.
Proof.
intros n w c R H1 H2. pose proof (eps_pos n) as Ep.
apply Rle_trans with (c * eps n)%R; [exact H1|].
replace (R * (64 * eps n))%R with (64 * R * eps n)%R by ring.
apply Rmult_le_compat_r; lra.
Qed.

(** An enclosure of [r] at most [d] wide has bounds of magnitude at most
    [|r| + d]. *)
Lemma aew_amax_has :
  forall n a r d, encl_ok n a -> encl_has a r -> (wid a <= d)%R -> (amax a <= Rabs r + d)%R.
Proof.
intros n a r d Oa Ha Wa. unfold encl_has in Ha. unfold wid, lo_R, hi_R in Wa.
pose proof (Rle_abs r) as R1. pose proof (Rle_abs (- r)) as R2. rewrite Rabs_Ropp in R2.
apply (amax_le n); [exact Oa | unfold lo_R; lra | unfold hi_R; lra].
Qed.

Lemma aew_atan_le : forall u v, (u <= v)%R -> (atan u <= atan v)%R.
Proof.
intros u v H. destruct (Rle_lt_or_eq_dec u v H) as [H'|H'].
- left. apply atan_increasing, H'.
- rewrite H'. apply Rle_refl.
Qed.

(** [|atan u| = atan |u|], as [atan] is odd and increasing. *)
Lemma aew_abs_atan : forall u, Rabs (atan u) = atan (Rabs u).
Proof.
intros u. destruct (Rle_or_lt 0 u) as [H|H].
- rewrite (Rabs_pos_eq u H). apply Rabs_pos_eq, ar_atan_nonneg, H.
- rewrite (Rabs_left u H), atan_opp. apply Rabs_left1, ar_atan_nonpos, Rlt_le, H.
Qed.

(** [atan] maps [[0, 1]] into [[0, π/4]]. *)
Lemma aew_atan_unit : forall u, (0 <= u)%R -> (u <= 1)%R -> (0 <= atan u <= PI / 4)%R.
Proof.
intros u H0 H1. split; [apply ar_atan_nonneg, H0|].
rewrite <- atan_1. apply aew_atan_le, H1.
Qed.

Lemma aew_div_le_1 : forall u v, (0 < v)%R -> (u <= v)%R -> (u / v <= 1)%R.
Proof.
intros u v Hv H. unfold Rdiv. apply (Rmult_le_reg_r v); [exact Hv|].
rewrite Rmult_assoc, Rinv_l by lra. lra.
Qed.

(** [atan2 (-y) x = - atan2 y x], so the magnitude of [atan2 y x] is that
    of [atan2 |y| x]. *)
Lemma aew_abs_ratan2 :
  forall y x, y <> 0%R -> Rabs (Ratan2 y x) = Rabs (Ratan2 (Rabs y) x).
Proof.
intros y x Hy. destruct (Rle_or_lt 0 y) as [H|H].
- rewrite (Rabs_pos_eq y H). reflexivity.
- rewrite (Rabs_left y H), (Ratan2_opp_y y x Hy), Rabs_Ropp. reflexivity.
Qed.

(** The comparison of [ev_atan2] of the magnitudes of finite [y] and
    [x]. *)
Lemma aew_le_abs :
  forall y x : f64, is_finite y = true -> is_finite x = true ->
  (le (fabs y) (fabs x) = true -> Rabs (B2R y) <= Rabs (B2R x))%R /\
  (le (fabs y) (fabs x) = false -> Rabs (B2R x) < Rabs (B2R y))%R.
Proof.
intros y x Fy Fx. unfold le, fabs.
rewrite Bleb_correct by (rewrite is_finite_Babs; assumption).
rewrite !B2R_Babs.
destruct (Rle_bool_spec (Rabs (B2R y)) (Rabs (B2R x))) as [H|H];
  split; intros E; first [discriminate E | exact H].
Qed.

(** The quotient [q] of the points [u >= 0] and [v > 0] holds [u / v],
    is at most [2 (u / v) eps n] wide ([encl_div_width]), so at most
    [8 lo q eps n] as [lo q >= (u / v) (1 - 2 eps n)], and its upper
    bound is at most [(u / v) (1 + 2 eps n)]. *)
Lemma aew_quot :
  forall n u v a b q,
  level_ok n -> Dyadic.encl_point n u = Some a -> Dyadic.encl_point n v = Some b ->
  (0 <= B2R u)%R -> (0 < B2R v)%R -> Dyadic.encl_div n a b = Some q ->
  encl_ok n q /\ encl_le (2 ^ 15) q /\ encl_has q (B2R u / B2R v) /\
  (wid q <= 8 * lo_R q * eps n)%R /\ (hi_R q <= B2R u / B2R v * (1 + 2 * eps n))%R.
Proof.
intros n u v a b q Hn Ea Eb Hu Hv Eq.
destruct (point_step n u a Hn Ea) as (Oa & La & _ & _ & Fu).
destruct (point_step n v b Hn Eb) as (Ob & Lb & Lbv & _ & Fv).
destruct (point_has n u a Hn Ea) as (_ & _ & Ha).
destruct (point_has n v b Hn Eb) as (_ & _ & Hb).
destruct (div_step n a b q _ _ Hn Oa Ob La Lb ltac:(lia) ltac:(lia) Eq) as (Oq & Lq & Hq).
specialize (Hq _ _ Ha Hb).
assert (Sa : encl_small a) by (apply (encl_le_small (2 ^ 13)); [lia | exact La]).
assert (Sb : encl_small b) by (apply (encl_le_small (2 ^ 13)); [lia | exact Lb]).
assert (Pb : (0 < lo_R b)%R) by (rewrite Lbv; exact Hv).
pose proof (encl_div_width n a b q Hn Oa Ob Sa Sb Pb Eq) as Wq.
rewrite (encl_point_width n u a Hn Fu Ea), (encl_point_width n v b Hn Fv Eb),
  (encl_point_amax n u a Hn Fu Ea), Lbv, (Rabs_pos_eq _ Hu) in Wq.
replace (0 / B2R v + B2R u * 0 / (B2R v * B2R v))%R with 0%R in Wq by (unfold Rdiv; ring).
split; [exact Oq|]. split; [eapply encl_le_mono; [|exact Lq]; lia|]. split; [exact Hq|].
assert (Q0 : (0 <= B2R u / B2R v)%R) by (apply ar_div_nonneg_pos; assumption).
pose proof (eps_pos n) as Ep. pose proof (aew_eps n Hn) as Ee.
assert (Qe : (B2R u / B2R v * eps n <= B2R u / B2R v * / 1024)%R)
  by (apply Rmult_le_compat_l; assumption).
unfold encl_has in Hq. change (Dyadic.dy_R (Dyadic.en_lo q)) with (lo_R q) in Hq.
change (Dyadic.dy_R (Dyadic.en_hi q)) with (hi_R q) in Hq.
unfold wid in Wq |- *.
(* [lo q >= (u / v) (1 - 2 eps n) >= (u / v) / 4]. *)
assert (Lo : (B2R u / B2R v / 4 * eps n <= lo_R q * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
split; lra.
Qed.

(** ** The widths *)

(** [atan |x|] by [atan_encl] at a point, then [|atan x| = atan |x|]. *)
Theorem ev_atan_width :
  forall x n a,
  level_ok n -> is_finite x = true -> DyadicAtan.ev_atan x n = Some a ->
  (wid a <= Rabs (atan (B2R x)) * bpow radix2 (7 - dprec n))%R.
Proof.
intros x n a Hn Fx H. unfold DyadicAtan.ev_atan in H.
destruct (Dyadic.encl_point n (fabs x)) as [t|] eqn:Et; [|discriminate H].
destruct (DyadicAtan.atan_encl n t) as [r|] eqn:Er; [|discriminate H].
cbv beta iota in H. injection H as <-.
destruct (point_step n _ t Hn Et) as (Ot & Lt & Llo & _ & Ft).
destruct (point_has n _ t Hn Et) as (_ & _ & Ht).
unfold fabs in Llo, Ht. rewrite B2R_Babs in Llo, Ht.
destruct (atan_encl_correct n t r _ _ Hn Ot Lt ltac:(lia) Ht Er) as (Or & Lr & _).
pose proof (eps_pos n) as Ep.
assert (Wt : (wid t <= 8 * lo_R t * eps n)%R).
{ rewrite (encl_point_width n _ t Hn Ft Et), Llo.
  apply Rmult_le_pos; [apply Rmult_le_pos; [lra | apply Rabs_pos] | lra]. }
destruct (atan_encl_width n t r _ Hn Ot Lt ltac:(lia) Wt Er) as (Wr & _).
rewrite Llo in Wr.
assert (Wr' : (wid (if lt x zero then Dyadic.encl_neg n r else r) <= wid r)%R).
{ destruct (lt x zero); [|apply Rle_refl].
  rewrite (encl_neg_width n r Hn Or (encl_le_small (2 ^ 51) r ltac:(lia) Lr)).
  apply Rle_refl. }
rewrite bpow_7_eps, aew_abs_atan.
pose proof (ar_atan_nonneg _ (Rabs_pos (B2R x))) as A0.
apply (aew_scale n _ (56 * atan (Rabs (B2R x)))); [|lra].
exact (Rle_trans _ _ _ Wr' Wr).
Qed.

(** By the octant of [(x, |y|)], as [ev_atan2_correct]: [atan q] for
    [|y| <= |x|] and [x > 0], at most [56 atan (lo q) eps n] wide;
    [π - atan q] for [|y| <= |x|] and [x < 0], at most [(28 + 5π/2) eps n]
    wide, where [atan2 |y| x >= 3π/4]; and [π/2 ∓ atan q] for
    [|y| > |x|], at most [(27 + 3π/2) eps n] wide, where
    [atan2 |y| x >= π/4]. *)
Theorem ev_atan2_width :
  forall y x n a,
  level_ok n -> is_finite y = true -> is_finite x = true -> B2R y <> 0%R -> B2R x <> 0%R ->
  DyadicAtan.ev_atan2 y x n = Some a ->
  (wid a <= Rabs (Ratan2 (B2R y) (B2R x)) * bpow radix2 (7 - dprec n))%R.
Proof.
intros y x n a Hn Fy Fx Y0 X0 H. unfold DyadicAtan.ev_atan2 in H.
destruct (Dyadic.encl_point n (fabs y)) as [ea|] eqn:Ea; [|discriminate H].
destruct (Dyadic.encl_point n (fabs x)) as [eb|] eqn:Eb; [|discriminate H].
destruct (if le (fabs y) (fabs x) then _ else _) as [r|] eqn:Er in H; [|discriminate H].
cbv beta iota in H. injection H as <-.
assert (By : B2R (fabs y) = Rabs (B2R y)) by (unfold fabs; apply B2R_Babs).
assert (Bx : B2R (fabs x) = Rabs (B2R x)) by (unfold fabs; apply B2R_Babs).
assert (Py : (0 < Rabs (B2R y))%R) by (apply Rabs_pos_lt; exact Y0).
assert (Px : (0 < Rabs (B2R x))%R) by (apply Rabs_pos_lt; exact X0).
destruct (atn_gt_zero x Fx) as (G1 & G2).
assert (Uy : (0 <= B2R (fabs y))%R) by (rewrite By; apply Rabs_pos).
assert (Ux : (0 <= B2R (fabs x))%R) by (rewrite Bx; apply Rabs_pos).
assert (Vy : (0 < B2R (fabs y))%R) by (rewrite By; exact Py).
assert (Vx : (0 < B2R (fabs x))%R) by (rewrite Bx; exact Px).
pose proof (eps_pos n) as Ep. pose proof (aew_eps n Hn) as Ee.
pose proof PI2_1 as HPI.
rewrite bpow_7_eps, (aew_abs_ratan2 _ _ Y0).
(* [r] is at most [64 |atan2 |y| x| eps n] wide. *)
assert (Hr : encl_ok n r /\ encl_small r /\
             (wid r <= Rabs (Ratan2 (Rabs (B2R y)) (B2R x)) * (64 * eps n))%R).
{ destruct (le (fabs y) (fabs x)) eqn:Le.
  - pose proof (proj1 (aew_le_abs y x Fy Fx) Le) as C1.
    destruct (Dyadic.encl_div n ea eb) as [q|] eqn:Eq; [|discriminate Er].
    destruct (DyadicAtan.atan_encl n q) as [t|] eqn:Et; [|discriminate Er].
    cbv beta iota in Er.
    destruct (aew_quot n (fabs y) (fabs x) ea eb q Hn Ea Eb Uy Vx Eq)
      as (Oq & Lq & Hq & Wq & Uq).
    rewrite By, Bx in Hq, Uq.
    assert (Q0 : (0 <= Rabs (B2R y) / Rabs (B2R x))%R)
      by (apply ar_div_nonneg_pos; [apply Rabs_pos | exact Px]).
    assert (Q1 : (Rabs (B2R y) / Rabs (B2R x) <= 1)%R) by (apply aew_div_le_1; assumption).
    destruct (aew_atan_unit _ Q0 Q1) as (A0 & A1).
    destruct (atan_encl_correct n q t (2 ^ 15) _ Hn Oq Lq ltac:(lia) Hq Et) as (Ot & Lt & Ht).
    destruct (atan_encl_width n q t (2 ^ 15) Hn Oq Lq ltac:(lia) Wq Et) as (Wt1 & Wt2).
    assert (St : encl_small t) by (apply (encl_le_small (2 ^ 51)); [lia | exact Lt]).
    destruct (gt x zero).
    + injection Er as <-. specialize (G1 eq_refl).
      split; [exact Ot|]. split; [exact St|].
      (* [atan (lo q) <= atan (|y| / |x|) = atan2 |y| x]. *)
      rewrite (Ratan2_pos_x _ _ G1).
      replace (Rabs (B2R y) / B2R x)%R with (Rabs (B2R y) / Rabs (B2R x))%R
        by (rewrite (Rabs_pos_eq (B2R x)) by lra; reflexivity).
      rewrite (Rabs_pos_eq _ A0).
      unfold encl_has in Hq. change (Dyadic.dy_R (Dyadic.en_lo q)) with (lo_R q) in Hq.
      pose proof (aew_atan_le _ _ (proj1 Hq)) as Aq.
      apply (aew_scale n _ (56 * atan (lo_R q))); [exact Wt1 | lra].
    + assert (Xn : (B2R x < 0)%R)
        by (destruct (Rle_lt_or_eq_dec _ _ (G2 eq_refl)); [assumption | contradiction]).
      destruct (DyadicConsts.pi n) as [p|] eqn:Ep'; [|discriminate Er].
      cbv beta iota in Er.
      destruct (pi_correct n p Hn Ep') as (Op & Lp & Hp).
      destruct (sub_step n p t r _ _ Hn Op Ot Lp Lt ltac:(lia) ltac:(lia) Er) as (Or & Lr & _).
      split; [exact Or|]. split; [eapply encl_le_small; [|exact Lr]; lia|].
      assert (Sp : encl_small p) by (apply (encl_le_small (2 ^ 15)); [lia | exact Lp]).
      pose proof (encl_sub_width_amax n p t r Hn Op Ot Sp St Er) as Wr.
      pose proof (pi_width n p Hn Ep') as Wp. rewrite aew_bpow_2 in Wp.
      pose proof (aew_amax_has n p _ _ Op Hp Wp) as Mp.
      rewrite (Rabs_pos_eq PI) in Mp by lra.
      (* [hi q <= (|y| / |x|) (1 + 2 eps n) <= 6/5]. *)
      assert (Wt : (wid t <= 24 * eps n)%R).
      { apply Wt2.
        assert (M : (Rabs (B2R y) / Rabs (B2R x) * (1 + 2 * eps n) <= 1 * (1 + 2 * eps n))%R)
          by (apply Rmult_le_compat_r; lra).
        lra. }
      pose proof (aew_amax_has n t _ _ Ot Ht Wt) as Mt.
      rewrite (Rabs_pos_eq _ A0) in Mt.
      assert (S : ((amax p + amax t) * eps n <= (5 * PI / 4 + 1) * eps n)%R)
        by (apply Rmult_le_compat_r; lra).
      (* [atan2 |y| x = π - atan (|y| / |x|) >= 3π/4]. *)
      rewrite (Ratan2_neg_x_ge _ _ Xn (Rlt_le _ _ Py)).
      replace (atan (Rabs (B2R y) / B2R x))%R with (- atan (Rabs (B2R y) / Rabs (B2R x)))%R
        by (rewrite <- atan_opp; f_equal; rewrite (Rabs_left (B2R x) Xn); field; lra).
      rewrite (Rabs_pos_eq (- atan (Rabs (B2R y) / Rabs (B2R x)) + PI)) by lra.
      apply (aew_scale n _ (28 + 5 * PI / 2)); lra.
  - pose proof (proj2 (aew_le_abs y x Fy Fx) Le) as C2.
    destruct (Dyadic.encl_div n eb ea) as [q|] eqn:Eq; [|discriminate Er].
    destruct (DyadicAtan.atan_encl n q) as [t|] eqn:Et; [|discriminate Er].
    destruct (DyadicConsts.pi n) as [p|] eqn:Ep'; [|discriminate Er].
    destruct (Dyadic.encl_shl n p (-1)) as [h|] eqn:Eh; [|discriminate Er].
    cbv beta iota in Er.
    destruct (aew_quot n (fabs x) (fabs y) eb ea q Hn Eb Ea Ux Vy Eq)
      as (Oq & Lq & Hq & Wq & Uq).
    rewrite By, Bx in Hq, Uq.
    assert (Q0 : (0 <= Rabs (B2R x) / Rabs (B2R y))%R)
      by (apply ar_div_nonneg_pos; [apply Rabs_pos | exact Py]).
    assert (Q1 : (Rabs (B2R x) / Rabs (B2R y) <= 1)%R) by (apply aew_div_le_1; lra).
    destruct (aew_atan_unit _ Q0 Q1) as (A0 & A1).
    destruct (atan_encl_correct n q t (2 ^ 15) _ Hn Oq Lq ltac:(lia) Hq Et) as (Ot & Lt & Ht).
    destruct (atan_encl_width n q t (2 ^ 15) Hn Oq Lq ltac:(lia) Wq Et) as (_ & Wt2).
    assert (St : encl_small t) by (apply (encl_le_small (2 ^ 51)); [lia | exact Lt]).
    (* [hi q <= (|x| / |y|) (1 + 2 eps n) <= 6/5]. *)
    assert (Wt : (wid t <= 24 * eps n)%R).
    { apply Wt2.
      assert (M : (Rabs (B2R x) / Rabs (B2R y) * (1 + 2 * eps n) <= 1 * (1 + 2 * eps n))%R)
        by (apply Rmult_le_compat_r; lra).
      lra. }
    pose proof (aew_amax_has n t _ _ Ot Ht Wt) as Mt.
    rewrite (Rabs_pos_eq _ A0) in Mt.
    destruct (pi_correct n p Hn Ep') as (Op & Lp & Hp).
    assert (Sp : encl_small p) by (apply (encl_le_small (2 ^ 15)); [lia | exact Lp]).
    pose proof (pi_width n p Hn Ep') as Wp. rewrite aew_bpow_2 in Wp.
    pose proof (aew_amax_has n p _ _ Op Hp Wp) as Mp.
    rewrite (Rabs_pos_eq PI) in Mp by lra.
    destruct (shl_step n p (-1) h _ Hn Op Lp ltac:(lia) ltac:(lia) Eh) as (Oh & Lh & _).
    assert (Sh : encl_small h) by (eapply encl_le_small; [|exact Lh]; lia).
    pose proof (encl_shl_width n p (-1) h Hn Op Sp ltac:(lia) Eh) as Wh.
    pose proof (encl_shl_amax n p (-1) h Hn Op Sp ltac:(lia) Eh) as Mh.
    change (bpow radix2 (-1)) with (/ 2)%R in Wh, Mh.
    (* [π/2 + atan (|x| / |y|)] and [π/2 - atan (|x| / |y|)] are at most
       [(27 + 3π/2) eps n] wide. *)
    assert (S : ((amax h + amax t) * eps n <= (3 * PI / 4 + 1) * eps n)%R)
      by (apply Rmult_le_compat_r; lra).
    rewrite (ar_up _ _ Py).
    destruct (gt x zero).
    + specialize (G1 eq_refl).
      destruct (sub_step n h t r _ _ Hn Oh Ot Lh Lt ltac:(lia) ltac:(lia) Er) as (Or & Lr & _).
      split; [exact Or|]. split; [eapply encl_le_small; [|exact Lr]; lia|].
      pose proof (encl_sub_width_amax n h t r Hn Oh Ot Sh St Er) as Wr.
      (* [atan2 |y| x = π/2 - atan (|x| / |y|) >= π/4]. *)
      replace (B2R x / Rabs (B2R y))%R with (Rabs (B2R x) / Rabs (B2R y))%R
        by (rewrite (Rabs_pos_eq (B2R x)) by lra; reflexivity).
      rewrite (Rabs_pos_eq (PI / 2 - atan (Rabs (B2R x) / Rabs (B2R y)))) by lra.
      apply (aew_scale n _ (27 + 3 * PI / 2)); lra.
    + assert (Xn : (B2R x < 0)%R)
        by (destruct (Rle_lt_or_eq_dec _ _ (G2 eq_refl)); [assumption | contradiction]).
      destruct (add_step n h t r _ _ Hn Oh Ot Lh Lt ltac:(lia) ltac:(lia) Er) as (Or & Lr & _).
      split; [exact Or|]. split; [eapply encl_le_small; [|exact Lr]; lia|].
      pose proof (encl_add_width_amax n h t r Hn Oh Ot Sh St Er) as Wr.
      (* [atan2 |y| x = π/2 + atan (|x| / |y|) >= π/2]. *)
      replace (atan (B2R x / Rabs (B2R y)))%R with (- atan (Rabs (B2R x) / Rabs (B2R y)))%R
        by (rewrite <- atan_opp; f_equal; rewrite (Rabs_left (B2R x) Xn); field; lra).
      rewrite (Rabs_pos_eq (PI / 2 - - atan (Rabs (B2R x) / Rabs (B2R y)))) by lra.
      apply (aew_scale n _ (27 + 3 * PI / 2)); lra. }
destruct Hr as (Or & Sr & Wr).
destruct (lt y zero); [|exact Wr].
rewrite (encl_neg_width n r Hn Or Sr). exact Wr.
Qed.
