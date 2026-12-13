(** * Widths of the enclosures of asinh, acosh and atanh in the dyadic kernel

    [ev_asinh], [ev_acosh] and [ev_atanh] of [DyadicLog] in [Model.v]
    take [atanh_series] of [|x| / sqrt(x^2 + 1)], [sqrt(x^2 - 1) / x]
    or [|x|] near 0 (near 1 for acosh), and otherwise [ln_encl] of
    [|x| + sqrt(x^2 + 1)], [x + sqrt(x^2 - 1)] or [(1 + |x|)/(1 - |x|)],
    halved for atanh ([ev_asinh_correct], [ev_acosh_correct] and
    [ev_atanh_correct] of [DyLogHyp.v]). [x - 1] and [1 - |x|] are
    differences of points, so the enclosures stay relative near the
    zeros: by [atanh_series_width] and [ln_dy_width] of
    [DyLogCoreWidth.v], they are at most [2^(8 - dprec n)] wide relative
    to [asinh x], [acosh x] and [atanh x] at level [n]
    ([ev_asinh_width], [ev_acosh_width], [ev_atanh_width]). These bound
    the model's enclosures; they say nothing of which level passes a
    rounding test. *)

From Stdlib Require Import ZArith Reals Lra Lia List QArith Qreals.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal DyRound DyConv DyOps DyDriver
  DyGrow DyExpCore DyExpRules DyExp DyHyp DyLogRules DyLogTiny DyLogCore DyLogHyp
  DyWidth DyWidthMore DyLogCoreWidth AtanhSeries.
From Fushimi Require ConstTight.

Open Scope Z_scope.

(** ** Helpers *)

(** [eps n] is positive and at most [2^-63], so below [10^-6]. *)
Lemma lhw_eps : forall n, level_ok n -> (0 < eps n)%R /\ (eps n <= / 1000000)%R.
Proof.
intros n Hn. split; [apply eps_pos|].
apply Rle_trans with (bpow radix2 (-63)); [apply eps_le; exact Hn|].
apply Rle_trans with (bpow radix2 (-20)); [apply bpow_le; lia|].
change (bpow radix2 (-20)) with (/ 1048576)%R.
apply Rinv_le_contravar; lra.
Qed.

(** The point of a finite [x]: [x] itself, of width 0. *)
Lemma lhw_point :
  forall n x t,
  level_ok n -> is_finite x = true -> Dyadic.encl_point n x = Some t ->
  encl_ok n t /\ encl_le (2 ^ 13) t /\ encl_small t /\ wid t = 0%R /\
  amax t = Rabs (B2R x) /\ encl_has t (B2R x) /\ lo_R t = B2R x /\ hi_R t = B2R x.
Proof.
intros n x t Hn Fx H.
destruct (point_has n x t Hn H) as (Ot & Lt & Ht).
pose proof (encl_point_width n x t Hn Fx H) as W.
pose proof (encl_point_amax n x t Hn Fx H) as A.
assert (St : encl_small t) by (apply (encl_le_small (2 ^ 13)); [lia | exact Lt]).
split; [exact Ot|]. split; [exact Lt|]. split; [exact St|]. split; [exact W|].
split; [exact A|]. split; [exact Ht|].
unfold encl_has in Ht. unfold wid, lo_R, hi_R in *. split; lra.
Qed.

(** The comparison [le] of two finite [f64]s is that of their reals. *)
Lemma lhw_le_spec :
  forall x y, is_finite x = true -> is_finite y = true ->
  (Model.le x y = true -> B2R x <= B2R y)%R /\ (Model.le x y = false -> B2R y < B2R x)%R.
Proof.
intros x y Fx Fy. unfold Model.le. rewrite Bleb_correct by assumption.
destruct (Rle_bool_spec (B2R x) (B2R y)); split; intros Hb; (discriminate Hb || lra).
Qed.

Local Ltac lhw_lit w H :=
  let q := eval vm_compute in (ConstTight.B2Q w) in
  assert (H : B2R w = Q2R q) by (apply lit_R; vm_compute; reflexivity);
  unfold Q2R in H; cbn [Qnum Qden] in H.

Lemma lhw_one_finite : is_finite DyadicExp.one = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lhw_series_max_finite : is_finite DyadicLog.series_max = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lhw_series_max_R : B2R DyadicLog.series_max = (11 / 64)%R.
Proof. lhw_lit DyadicLog.series_max Hm. rewrite Hm. lra. Qed.

Lemma lhw_acosh_series_max_finite : is_finite DyadicLog.acosh_series_max = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lhw_acosh_series_max_R : B2R DyadicLog.acosh_series_max = (65 / 64)%R.
Proof. lhw_lit DyadicLog.acosh_series_max Hm. rewrite Hm. lra. Qed.

(** [atanh u >= u] for [0 <= u < 1], by [atanh_sum_bounds] at one term. *)
Lemma lhw_atanh_ge : forall u, (0 <= u < 1)%R -> (u <= Ratanh u)%R.
Proof.
intros u Hu. destruct (atanh_sum_bounds 1 u Hu) as (H & _).
assert (E : atanh_sum 1 u = u) by (simpl; field).
rewrite E in H. lra.
Qed.

(** [ln y >= 1 - 1/y] (as [exp z >= 1 + z]), so [ln y >= 1/8] for [y >= 8/7]. *)
Lemma lhw_ln_lb : forall y, (8 / 7 <= y)%R -> (1 / 8 <= ln y)%R.
Proof.
intros y Hy.
assert (Py : (0 < y)%R) by lra.
pose proof (exp_ineq1_le (- ln y)) as H.
rewrite exp_Ropp, exp_ln in H by exact Py.
assert (I : (/ y <= 7 / 8)%R).
{ apply Rle_trans with (/ (8 / 7))%R; [apply Rinv_le_contravar; lra | right; field]. }
lra.
Qed.

(** [2^(8 - dprec n) = 128 eps n]. *)
Lemma lhw_bpow : forall n, bpow radix2 (8 - dprec n) = (128 * eps n)%R.
Proof. intros n. rewrite bpow_eps. reflexivity. Qed.

(** ** One step each

    The square root of an enclosure [a] of [S >= 0] that is at most
    [5 eps S] wide: [sqrt] halves the relative width and rounds once. *)
Lemma lhw_sqrt :
  forall n a c S,
  level_ok n -> encl_ok n a -> encl_small a -> encl_has a S -> (0 <= S)%R ->
  (wid a <= 5 * eps n * S)%R -> Dyadic.encl_sqrt n a = Some c ->
  (wid c <= 5 * eps n * sqrt S)%R /\ (amax c <= sqrt S * (1 + 7 * eps n))%R.
Proof.
intros n a c S Hn Oa Sa Ha PS Wa H.
destruct (lhw_eps n Hn) as (He0 & He).
pose proof (encl_sqrt_amax n a c Hn Oa Sa H) as Ac.
pose proof (amax_bounds c) as (Bl & Bh).
destruct (Rle_lt_or_eq_dec 0 S PS) as [P | Z].
- unfold encl_has in Ha. unfold wid, lo_R, hi_R in *.
  assert (Hl : (S * (1 - 5 * eps n) <= Dyadic.dy_R (Dyadic.en_lo a))%R) by lra.
  assert (Hh : (Dyadic.dy_R (Dyadic.en_hi a) <= S * (1 + 5 * eps n))%R) by lra.
  assert (Pl : (0 < Dyadic.dy_R (Dyadic.en_lo a))%R).
  { assert (0 < S * (1 - 5 * eps n))%R by (apply Rmult_lt_0_compat; lra). lra. }
  assert (Ph : (0 < hi_R a)%R) by (unfold hi_R; lra).
  pose proof (encl_sqrt_width n a c Hn Oa Sa (Rlt_le _ _ Pl) Ph H) as Wc.
  unfold wid, lo_R, hi_R in Wc.
  set (l := Dyadic.dy_R (Dyadic.en_lo a)) in *.
  set (h := Dyadic.dy_R (Dyadic.en_hi a)) in *.
  set (e := eps n) in *.
  pose proof (sqrt_lt_R0 S P) as Ps.
  pose proof (sqrt_sqrt S PS) as Ss.
  set (s := sqrt S) in *.
  assert (Sl : (s * (1 - 5 * e) <= sqrt l)%R).
  { rewrite <- (sqrt_square (s * (1 - 5 * e))) by (apply Rmult_le_pos; lra).
    apply sqrt_le_1_alt.
    replace (s * (1 - 5 * e) * (s * (1 - 5 * e)))%R
      with (s * s * (1 - 5 * e) * (1 - 5 * e))%R by ring.
    rewrite Ss.
    assert (Q : (S * (1 - 5 * e) * (1 - 5 * e) <= S * (1 - 5 * e) * 1)%R)
      by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
    lra. }
  assert (Sh1 : (s <= sqrt h)%R) by (apply sqrt_le_1_alt; lra).
  assert (Sh2 : (sqrt h <= s * (1 + 5 * e))%R).
  { rewrite <- (sqrt_square (s * (1 + 5 * e))) by (apply Rmult_le_pos; lra).
    apply sqrt_le_1_alt.
    replace (s * (1 + 5 * e) * (s * (1 + 5 * e)))%R
      with (s * s * (1 + 5 * e) * (1 + 5 * e))%R by ring.
    rewrite Ss.
    assert (Q : (S * (1 + 5 * e) * 1 <= S * (1 + 5 * e) * (1 + 5 * e))%R)
      by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
    lra. }
  (* [(h - l) / (sqrt l + sqrt h) <= 5 e S / (s (2 - 5 e)) <= 2.55 e s]. *)
  assert (D0 : (0 < s * (2 - 5 * e))%R) by (apply Rmult_lt_0_compat; lra).
  assert (Id : (/ (sqrt l + sqrt h) <= / (s * (2 - 5 * e)))%R)
    by (apply Rinv_le_contravar; lra).
  assert (X1 : ((h - l) * / (sqrt l + sqrt h) <= (5 * e * (s * s)) * / (s * (2 - 5 * e)))%R).
  { apply Rmult_le_compat; [lra | left; apply Rinv_0_lt_compat; lra | rewrite Ss; lra | exact Id]. }
  assert (X2 : ((5 * e * (s * s)) * / (s * (2 - 5 * e)) = 5 * e * s * / (2 - 5 * e))%R)
    by (field; lra).
  assert (X3 : (/ (2 - 5 * e) <= 51 / 100)%R).
  { apply (Rmult_le_reg_r (2 - 5 * e)); [lra|]. rewrite Rinv_l by lra. lra. }
  assert (X4 : (5 * e * s * / (2 - 5 * e) <= 5 * e * s * (51 / 100))%R)
    by (apply Rmult_le_compat_l; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; lra).
  assert (X5 : (sqrt h * e <= s * (1 + 5 * e) * e)%R) by (apply Rmult_le_compat_r; lra).
  assert (X6 : (s * e * e <= s * e * / 1000000)%R)
    by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
  assert (X7 : (sqrt h * (1 + e) <= s * (1 + 5 * e) * (1 + e))%R)
    by (apply Rmult_le_compat_r; lra).
  unfold Rdiv in Wc.
  split; lra.
- subst S. unfold encl_has in Ha. unfold wid, lo_R, hi_R in *.
  rewrite (sqrt_neg_0 (Dyadic.dy_R (Dyadic.en_hi a))) in Ac by lra.
  rewrite sqrt_0. split; lra.
Qed.

(** The quotient of an enclosure of [A] at most [k eps A] wide by an
    enclosure of [B > 0] at most [5 eps B] wide. *)
Lemma lhw_div :
  forall n a b c A B k,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  (0 <= A)%R -> (0 < B)%R -> encl_has b B -> (0 <= k <= 10)%R ->
  (wid a <= k * eps n * A)%R -> (amax a <= A * (1 + 7 * eps n))%R ->
  (wid b <= 5 * eps n * B)%R -> Dyadic.encl_div n a b = Some c ->
  (wid c <= (k + 8) * eps n * (A / B))%R /\ (amax c <= A / B * (1 + 20 * eps n))%R.
Proof.
intros n a b c A B k Hn Oa Ob Sa Sb PA PB Hb Hk Wa Aa Wb H.
destruct (lhw_eps n Hn) as (He0 & He).
assert (Hm : (B * (1 - 5 * eps n) <= lo_R b)%R)
  by (unfold encl_has in Hb; unfold wid, lo_R, hi_R in *; lra).
assert (M0 : (0 < B * (1 - 5 * eps n))%R) by (apply Rmult_lt_0_compat; lra).
assert (Pm : (0 < lo_R b)%R) by lra.
pose proof (encl_div_width n a b c Hn Oa Ob Sa Sb Pm H) as Wc.
pose proof (encl_div_amax n a b c Hn Oa Ob Sa Sb Pm H) as Ac.
pose proof (wid_nonneg n a Oa) as Wa0. pose proof (wid_nonneg n b Ob) as Wb0.
pose proof (amax_nonneg a) as Aa0.
set (e := eps n) in *. set (m := lo_R b) in *.
(* [1 / m <= (1 + 6 e) / B]. *)
assert (Im : (/ m <= (1 + 6 * e) * / B)%R).
{ apply Rle_trans with (/ (B * (1 - 5 * e)))%R; [apply Rinv_le_contravar; lra|].
  rewrite Rinv_mult.
  replace ((1 + 6 * e) * / B)%R with (/ B * (1 + 6 * e))%R by ring.
  apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; lra|].
  apply (Rmult_le_reg_r (1 - 5 * e)); [lra|]. rewrite Rinv_l by lra.
  assert (e * e <= e * / 1000000)%R by (apply Rmult_le_compat_l; lra).
  lra. }
assert (Im0 : (0 <= / m)%R) by (left; apply Rinv_0_lt_compat; lra).
assert (IB : (0 < / B)%R) by (apply Rinv_0_lt_compat; lra).
set (V := (A * / B)%R).
assert (V0 : (0 <= V)%R) by (unfold V; apply Rmult_le_pos; lra).
unfold Rdiv in Wc, Ac |- *. rewrite Rinv_mult in Wc. fold V.
(* The three terms of [encl_div_width], each against [V]. *)
assert (T1 : (wid a * / m <= k * e * (1 + 6 * e) * V)%R).
{ apply Rle_trans with ((k * e * A) * ((1 + 6 * e) * / B))%R.
  - apply Rmult_le_compat; [lra | lra | exact Wa | exact Im].
  - right. unfold V. ring. }
assert (T2 : (amax a * wid b * (/ m * / m) <= 5 * e * (1 + 7 * e) * (1 + 6 * e) * (1 + 6 * e) * V)%R).
{ apply Rle_trans with
    ((A * (1 + 7 * e)) * (5 * e * B) * (((1 + 6 * e) * / B) * ((1 + 6 * e) * / B)))%R.
  - apply Rmult_le_compat;
      [apply Rmult_le_pos; lra | apply Rmult_le_pos; lra
      | apply Rmult_le_compat; lra | apply Rmult_le_compat; lra].
  - right. unfold V. field. lra. }
assert (T3 : (amax a * / m <= (1 + 7 * e) * (1 + 6 * e) * V)%R).
{ apply Rle_trans with ((A * (1 + 7 * e)) * ((1 + 6 * e) * / B))%R.
  - apply Rmult_le_compat; lra.
  - right. unfold V. ring. }
assert (E2 : (e * e <= e * / 1000000)%R) by (apply Rmult_le_compat_l; lra).
assert (E3 : (e * e * e <= e * e * / 1000000)%R)
  by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
assert (E4 : (e * e * e * e <= e * e * e * / 1000000)%R)
  by (apply Rmult_le_compat_l; [repeat apply Rmult_le_pos|]; lra).
assert (EK : (0 <= (10 - k) * e)%R) by (apply Rmult_le_pos; lra).
assert (EK2 : (0 <= (10 - k) * (e * e))%R) by (apply Rmult_le_pos; [|apply Rmult_le_pos]; lra).
(* The constants: [k (1 + 6 e) + 5 (1 + 7 e) (1 + 6 e)^2 + 2 (1 + 7 e) (1 + 6 e) <= k + 8]. *)
assert (P1 : (k * (1 + 6 * e) + 5 * (1 + 7 * e) * (1 + 6 * e) * (1 + 6 * e)
              + 2 * (1 + 7 * e) * (1 + 6 * e) <= k + 8)%R) by lra.
assert (P2 : ((1 + 7 * e) * (1 + 6 * e) * (1 + e) <= 1 + 20 * e)%R) by lra.
split.
- assert (Q : (e * V * (k * (1 + 6 * e) + 5 * (1 + 7 * e) * (1 + 6 * e) * (1 + 6 * e)
                + 2 * (1 + 7 * e) * (1 + 6 * e)) <= e * V * (k + 8))%R)
    by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
  assert (T3' : (2 * (amax a * / m) * e <= 2 * ((1 + 7 * e) * (1 + 6 * e) * V) * e)%R)
    by (apply Rmult_le_compat_r; lra).
  lra.
- assert (Q : (V * ((1 + 7 * e) * (1 + 6 * e) * (1 + e)) <= V * (1 + 20 * e))%R)
    by (apply Rmult_le_compat_l; lra).
  assert (T3' : (amax a * / m * (1 + e) <= (1 + 7 * e) * (1 + 6 * e) * V * (1 + e))%R)
    by (apply Rmult_le_compat_r; lra).
  lra.
Qed.

(** The sum of a point [A >= 0] and an enclosure of [B >= 0] at most
    [5 eps B] wide. *)
Lemma lhw_add :
  forall n a b c A B,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  wid a = 0%R -> amax a = A -> (0 <= B)%R ->
  (wid b <= 5 * eps n * B)%R -> (amax b <= B * (1 + 7 * eps n))%R ->
  Dyadic.encl_add n a b = Some c ->
  (wid c <= 8 * eps n * (A + B))%R.
Proof.
intros n a b c A B Hn Oa Ob Sa Sb Wa Aa PB Wb Ab H.
destruct (lhw_eps n Hn) as (He0 & He).
pose proof (encl_add_width_amax n a b c Hn Oa Ob Sa Sb H) as W.
pose proof (amax_nonneg a) as PA.
rewrite Wa in W. rewrite Aa in W, PA.
set (e := eps n) in *.
assert (X1 : (amax b * e <= B * (1 + 7 * e) * e)%R) by (apply Rmult_le_compat_r; lra).
assert (X2 : (B * e * e <= B * e * / 1000000)%R)
  by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
assert (X3 : (0 <= A * e)%R) by (apply Rmult_le_pos; lra).
assert (X4 : (0 <= B * e)%R) by (apply Rmult_le_pos; lra).
lra.
Qed.

(** [ln_encl] of an enclosure of [y >= 11/10] at most [k eps y] wide:
    [ln_dy] of its lower bound ([ln_dy_width]) and the rounded-up
    [(hi - lo) / lo] that [ln_encl_correct] adds to its upper bound. *)
Lemma lhw_ln_encl :
  forall n a c E y k,
  level_ok n -> encl_ok n a -> encl_le E a -> 0 <= E <= 2 ^ 30 -> encl_has a y ->
  (0 <= k <= 10)%R -> (11 / 10 <= y)%R -> (wid a <= k * eps n * y)%R ->
  DyadicLog.ln_encl n a = Some c ->
  (wid c <= 50 * eps n * ln y + (k + 1) * eps n)%R.
Proof.
intros n a c E y k Hn Ha HaE HE Hy Hk Y1 Wa H.
destruct (lhw_eps n Hn) as (He0 & He).
unfold DyadicLog.ln_encl in H.
destruct (DyadicLog.ln_dy n (Dyadic.en_lo a)) as [l|] eqn:El; [|discriminate H].
destruct (Dyadic.sub n (Dyadic.en_hi a) (Dyadic.en_lo a) true) as [w1|] eqn:Ew1;
  [|discriminate H].
destruct (Dyadic.div n w1 (Dyadic.en_lo a) true) as [w|] eqn:Ew; [|discriminate H].
destruct (Dyadic.add n (Dyadic.en_hi l) w true) as [hi|] eqn:Ehi; [|discriminate H].
injection H as <-.
pose proof Ha as (Olo & Ohi & Hle). pose proof HaE as (Llo & Lhi).
assert (Slo : exp_small (Dyadic.en_lo a)) by (unfold exp_small; lia).
destruct (ln_dy_correct n _ l Hn Olo Slo El) as (Plo & Ol & Ll & Hl).
pose proof (ln_dy_width n _ l Hn Olo Slo El) as Wl.
assert (HE' : 0 <= E <= 2 ^ 60) by lia.
destruct (lc_dsub n _ _ true w1 E Hn Ohi Olo Lhi Llo HE' Ew1) as (Ow1 & Lw1 & Vw1).
assert (Plo' : Dyadic.dy_R (Dyadic.en_lo a) <> 0%R) by (unfold lo_R in Plo; lra).
assert (HE1 : 0 <= E + 2 ^ 13 <= 2 ^ 60) by lia.
destruct (lc_ddiv n w1 _ true w (E + 2 ^ 13) E Hn Ow1 Olo Lw1 Llo HE1 HE' Plo' Ew)
  as (Ow & Lw & Vw).
pose proof Ol as (Oll & Olh & Hlle). pose proof Ll as (Lll & Llh).
assert (HE45 : 0 <= 2 ^ 45 <= 2 ^ 60) by lia.
assert (HE2 : 0 <= E + 2 ^ 13 + E + 2 ^ 13 <= 2 ^ 60) by lia.
destruct (lc_dadd n _ w true hi (2 ^ 45) (E + 2 ^ 13 + E + 2 ^ 13) Hn Olh Ow Llh Lw
  HE45 HE2 Ehi) as (Ohi' & Lhi' & Vhi').
pose proof (dround_err n true
  (Dyadic.dy_R (Dyadic.en_hi a) - Dyadic.dy_R (Dyadic.en_lo a)) Hn) as R1.
rewrite <- Vw1 in R1.
pose proof (dround_err n true (Dyadic.dy_R w1 / Dyadic.dy_R (Dyadic.en_lo a)) Hn) as R2.
rewrite <- Vw in R2.
pose proof (dround_err n true (Dyadic.dy_R (Dyadic.en_hi l) + Dyadic.dy_R w) Hn) as R3.
rewrite <- Vhi' in R3.
unfold wid, encl_has, lo_R, hi_R in *. cbn [Dyadic.en_lo Dyadic.en_hi].
set (x0 := Dyadic.dy_R (Dyadic.en_lo a)) in *.
set (h0 := Dyadic.dy_R (Dyadic.en_hi a)) in *.
set (ll := Dyadic.dy_R (Dyadic.en_lo l)) in *.
set (hl := Dyadic.dy_R (Dyadic.en_hi l)) in *.
set (v1 := Dyadic.dy_R w1) in *.
set (v := Dyadic.dy_R w) in *.
set (vh := Dyadic.dy_R hi) in *.
set (e := eps n) in *.
(* [x0 >= y (1 - k e) >= 1], so [0 <= ln x0 <= ln y]. *)
assert (K1 : (y * (k * e) <= y * (10 * e))%R)
  by (apply Rmult_le_compat_l; [lra | apply Rmult_le_compat_r; lra]).
assert (K2 : (y * e <= y * / 1000000)%R) by (apply Rmult_le_compat_l; lra).
assert (Hx0 : (y * (1 - 10 * e) <= x0)%R) by lra.
assert (X1 : (1 <= x0)%R) by lra.
pose proof (ln_inc 1 x0 ltac:(lra) X1) as L0. rewrite ln_1 in L0.
pose proof (ln_inc x0 y Plo (proj1 Hy)) as Ly.
rewrite (Rabs_pos_eq (ln x0)) in Wl by exact L0.
set (L := ln x0) in *.
(* The three roundings up. *)
rewrite (Rabs_pos_eq (h0 - x0)) in R1 by lra.
apply Rabs_le_inv in R1.
assert (V1 : (0 <= v1)%R).
{ assert (0 <= (h0 - x0) * (1 - e))%R by (apply Rmult_le_pos; lra). lra. }
assert (Ix0 : (0 < / x0)%R) by (apply Rinv_0_lt_compat; lra).
assert (Q0 : (0 <= v1 / x0)%R) by (unfold Rdiv; apply Rmult_le_pos; lra).
rewrite (Rabs_pos_eq (v1 / x0)) in R2 by exact Q0.
apply Rabs_le_inv in R2.
set (q := (v1 / x0)%R) in *.
assert (V0 : (0 <= v)%R).
{ assert (0 <= q * (1 - e))%R by (apply Rmult_le_pos; lra). lra. }
rewrite (Rabs_pos_eq (hl + v)) in R3 by lra.
apply Rabs_le_inv in R3.
(* [1 / x0 <= (1 + 11 e) / y]. *)
assert (Y0 : (0 < y * (1 - 10 * e))%R) by (apply Rmult_lt_0_compat; lra).
assert (E2 : (e * e <= e * / 1000000)%R) by (apply Rmult_le_compat_l; lra).
assert (Ix : (/ x0 <= (1 + 11 * e) * / y)%R).
{ apply Rle_trans with (/ (y * (1 - 10 * e)))%R; [apply Rinv_le_contravar; lra|].
  rewrite Rinv_mult.
  replace ((1 + 11 * e) * / y)%R with (/ y * (1 + 11 * e))%R by ring.
  apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; lra|].
  apply (Rmult_le_reg_r (1 - 10 * e)); [lra|]. rewrite Rinv_l by lra. lra. }
(* [q = v1 / x0 <= k e (1 + e) (1 + 11 e)]. *)
assert (W1 : (v1 <= k * e * y * (1 + e))%R).
{ assert ((h0 - x0) * (1 + e) <= k * e * y * (1 + e))%R by (apply Rmult_le_compat_r; lra).
  lra. }
assert (Qb : (q <= k * e * (1 + e) * (1 + 11 * e))%R).
{ unfold q, Rdiv.
  apply Rle_trans with ((k * e * y * (1 + e)) * ((1 + 11 * e) * / y))%R.
  - apply Rmult_le_compat; [lra | lra | exact W1 | exact Ix].
  - right. field. lra. }
assert (Vb : (v * (1 + e) <= k * e * (1 + e) * (1 + 11 * e) * (1 + e) * (1 + e))%R).
{ assert (v <= q * (1 + e))%R by lra.
  apply Rle_trans with (q * (1 + e) * (1 + e))%R; [apply Rmult_le_compat_r; lra|].
  apply Rmult_le_compat_r; [lra|]. apply Rmult_le_compat_r; lra. }
assert (E3 : (e * e * e <= e * e * / 1000000)%R)
  by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
assert (E4 : (e * e * e * e <= e * e * e * / 1000000)%R)
  by (apply Rmult_le_compat_l; [repeat apply Rmult_le_pos|]; lra).
assert (P1 : ((1 + e) * (1 + 11 * e) * (1 + e) * (1 + e) <= 1 + 15 * e)%R) by lra.
assert (P2 : (k * ((1 + e) * (1 + 11 * e) * (1 + e) * (1 + e)) <= k * (1 + 15 * e))%R)
  by (apply Rmult_le_compat_l; lra).
assert (P3 : (k * e <= 10 * e)%R) by (apply Rmult_le_compat_r; lra).
assert (P4 : (e * (k * ((1 + e) * (1 + 11 * e) * (1 + e) * (1 + e))) <= e * (k + 1))%R)
  by (apply Rmult_le_compat_l; lra).
(* [hl e <= (L + 48 e L) e], [48 e^2 L <= e L] and [e L <= e ln y]. *)
assert (H1 : (hl * e <= (L + 48 * e * L) * e)%R) by (apply Rmult_le_compat_r; lra).
assert (H2 : (e * L * (48 * e) <= e * L * 1)%R)
  by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
assert (H3 : (e * L <= e * ln y)%R) by (apply Rmult_le_compat_l; lra).
lra.
Qed.

(** An enclosure with exponents in [[-E, E]], [E <= 2^61], is small. *)
Lemma lhw_small : forall E a, encl_le E a -> 0 <= E <= 2 ^ 61 -> encl_small a.
Proof. intros E a L HE. apply (encl_le_small E); [lia | exact L]. Qed.

(** The last step of the odd functions: the enclosure of [f |x|] is
    negated for [x < 0.0], and [f |x| <= |f x|]. *)
Lemma lhw_close :
  forall n x r (f : R -> R),
  level_ok n -> encl_ok n r -> encl_small r ->
  (B2R x <= 0 -> f (B2R x) = - f (- B2R x))%R ->
  (wid r <= 128 * eps n * f (Rabs (B2R x)))%R ->
  (wid (if lt x zero then Dyadic.encl_neg n r else r) <=
   Rabs (f (B2R x)) * bpow radix2 (8 - dprec n))%R.
Proof.
intros n x r f Hn Or Sr Hf W.
rewrite lhw_bpow.
assert (Wr : wid (if lt x zero then Dyadic.encl_neg n r else r) = wid r)
  by (destruct (lt x zero); [apply encl_neg_width; assumption | reflexivity]).
rewrite Wr.
assert (Ff : (f (Rabs (B2R x)) <= Rabs (f (B2R x)))%R).
{ destruct (Rle_or_lt 0 (B2R x)) as [P | N].
  - rewrite (Rabs_pos_eq (B2R x) P). apply Rle_abs.
  - rewrite (Hf ltac:(lra)), Rabs_Ropp, (Rabs_left (B2R x) N). apply Rle_abs. }
pose proof (eps_pos n).
apply Rle_trans with (128 * eps n * f (Rabs (B2R x)))%R; [exact W|].
replace (Rabs (f (B2R x)) * (128 * eps n))%R with (128 * eps n * Rabs (f (B2R x)))%R by ring.
apply Rmult_le_compat_l; lra.
Qed.

Theorem ev_asinh_width :
  forall x n a,
  level_ok n -> is_finite x = true -> DyadicLog.ev_asinh x n = Some a ->
  (wid a <= Rabs (arcsinh (B2R x)) * bpow radix2 (8 - dprec n))%R.
Proof.
intros x n a Hn Fx H. unfold DyadicLog.ev_asinh in H.
destruct (Dyadic.encl_point n (fabs x)) as [t|] eqn:Et; [|discriminate H].
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate H].
destruct (Dyadic.encl_mul n t t) as [t2|] eqn:Et2; [|discriminate H].
destruct (Dyadic.encl_add n one_e t2) as [c2|] eqn:Ec2; [|discriminate H].
destruct (Dyadic.encl_sqrt n c2) as [c|] eqn:Ec; [|discriminate H].
cbv beta iota in H.
destruct (lhw_eps n Hn) as (He0 & He).
assert (Ft : is_finite (fabs x) = true) by (unfold fabs; rewrite is_finite_Babs; exact Fx).
destruct (lhw_point n _ t Hn Ft Et) as (Ot & Lt & St & Wt & At & Ht & _ & _).
rewrite hyp_fabs in At, Ht. rewrite Rabs_Rabsolu in At.
destruct (lhw_point n _ one_e Hn lhw_one_finite E1) as (O1 & L1 & S1 & W1 & A1 & H1 & _ & _).
rewrite dexp_one_R in A1, H1. rewrite Rabs_R1 in A1.
set (T := Rabs (B2R x)) in *.
assert (T0 : (0 <= T)%R) by apply Rabs_pos.
assert (TE : (0 <= T * eps n)%R) by (apply Rmult_le_pos; lra).
(* [t2 = t t] and [c2 = 1 + t2] are at most [5 eps (1 + T^2)] wide. *)
destruct (mul_step n t t t2 _ _ Hn Ot Ot Lt Lt ltac:(lia) ltac:(lia) Et2) as (Ot2 & Lt2 & Ht2).
specialize (Ht2 _ _ Ht Ht).
pose proof (encl_mul_width n t t t2 Hn Ot Ot St St Et2) as Wt2.
pose proof (encl_mul_amax n t t t2 Hn Ot Ot St St Et2) as At2.
rewrite Wt, At in Wt2. rewrite At in At2.
assert (St2 : encl_small t2) by (apply (encl_le_small (2 ^ 13 + 2 ^ 13 + 2 ^ 13)); [lia | exact Lt2]).
destruct (add_step n one_e t2 c2 _ _ Hn O1 Ot2 L1 Lt2 ltac:(lia) ltac:(lia) Ec2)
  as (Oc2 & Lc2 & Hc2).
specialize (Hc2 _ _ H1 Ht2).
pose proof (encl_add_width_amax n one_e t2 c2 Hn O1 Ot2 S1 St2 Ec2) as Wc2.
rewrite W1, A1 in Wc2.
assert (Sc2 : encl_small c2)
  by (apply (encl_le_small (Z.max (2 ^ 13) (2 ^ 13 + 2 ^ 13 + 2 ^ 13) + 2 ^ 13)); [lia | exact Lc2]).
assert (TT : (0 <= T * T)%R) by (apply Rmult_le_pos; lra).
assert (Wc2' : (wid c2 <= 5 * eps n * (1 + T * T))%R).
{ assert (X1 : (amax t2 * eps n <= T * T * (1 + eps n) * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (X2 : (T * T * eps n * eps n <= T * T * eps n * / 1000000)%R)
    by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
  assert (X3 : (0 <= T * T * eps n)%R) by (apply Rmult_le_pos; lra).
  lra. }
assert (P2 : (0 <= 1 + T * T)%R) by lra.
assert (Hh : (0 <= hi_R c2)%R)
  by (pose proof Hc2 as Q; unfold encl_has in Q; unfold hi_R; lra).
destruct (sqrt_step n c2 c _ Hn Oc2 Lc2 ltac:(lia) Hh Ec) as (Oc & Lc & Hc).
specialize (Hc _ P2 Hc2).
destruct (lhw_sqrt n c2 c (1 + T * T) Hn Oc2 Sc2 Hc2 P2 Wc2' Ec) as (Wc & Ac).
assert (Sc : encl_small c)
  by (apply (encl_le_small (Z.max (2 ^ 13) (2 ^ 13 + 2 ^ 13 + 2 ^ 13) + 2 ^ 13 + 2 ^ 13));
      [lia | exact Lc]).
set (Q := sqrt (1 + T * T)) in *.
assert (Q1 : (1 <= Q)%R).
{ apply Rle_trans with (sqrt 1); [rewrite sqrt_1; lra | apply sqrt_le_1_alt; lra]. }
destruct (if le (fabs x) DyadicLog.series_max then _ else _) as [r|] eqn:Er in H;
  [|discriminate H].
injection H as <-.
(* [r] holds [asinh T] and is at most [128 eps asinh T] wide. *)
assert (Hr : encl_ok n r /\ encl_small r /\ (wid r <= 128 * eps n * arcsinh T)%R).
{ destruct (le (fabs x) DyadicLog.series_max) eqn:Hle.
  - pose proof (proj1 (lhw_le_spec _ _ Ft lhw_series_max_finite) Hle) as HT.
    rewrite hyp_fabs, lhw_series_max_R in HT. fold T in HT.
    destruct (Dyadic.encl_div n t c) as [u|] eqn:Eu; [|discriminate Er].
    cbv beta iota in Er.
    destruct (div_step n t c u _ _ Hn Ot Oc Lt Lc ltac:(lia) ltac:(lia) Eu) as (Ou & Lu & Hu).
    specialize (Hu _ _ Ht Hc).
    destruct (lhw_div n t c u T Q 0%R Hn Ot Oc St Sc T0 ltac:(lra) Hc ltac:(lra)
      ltac:(rewrite Wt; lra) ltac:(rewrite At; lra) Wc Eu) as (Wu & Au).
    destruct (atanh_series_correct n u r _ _ Hn Ou Lu ltac:(lia) Hu Er) as (Or & Lr & _).
    set (U := (T / Q)%R) in *.
    assert (U0 : (0 <= U)%R)
      by (unfold U, Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]).
    assert (UT : (U <= T)%R).
    { apply (Rmult_le_reg_r Q); [lra|]. unfold U, Rdiv.
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. nra. }
    assert (UE : (U * eps n <= 11 / 64 * eps n)%R) by (apply Rmult_le_compat_r; lra).
    pose proof (amax_bounds u) as (_ & Bu).
    destruct (atanh_series_width n u r _ Hn Ou Lu ltac:(lia) ltac:(lra) Er) as (Wr & _).
    split; [exact Or|]. split; [apply (encl_le_small (2 ^ 43)); [lia | exact Lr]|].
    rewrite (arcsinh_atanh T T0). change (sqrt (1 + T * T)) with Q. fold U.
    pose proof (lhw_atanh_ge U ltac:(lra)) as G.
    assert (X1 : (amax u * eps n <= U * (1 + 20 * eps n) * eps n)%R)
      by (apply Rmult_le_compat_r; lra).
    assert (X2 : (U * eps n * eps n <= U * eps n * / 1000000)%R)
      by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
    assert (X3 : (eps n * U <= eps n * Ratanh U)%R) by (apply Rmult_le_compat_l; lra).
    assert (X4 : (0 <= eps n * U)%R) by (apply Rmult_le_pos; lra).
    lra.
  - pose proof (proj2 (lhw_le_spec _ _ Ft lhw_series_max_finite) Hle) as HT.
    rewrite hyp_fabs, lhw_series_max_R in HT. fold T in HT.
    destruct (Dyadic.encl_add n t c) as [s|] eqn:Es; [|discriminate Er].
    cbv beta iota in Er.
    destruct (add_step n t c s _ _ Hn Ot Oc Lt Lc ltac:(lia) ltac:(lia) Es) as (Os & Ls & Hs).
    specialize (Hs _ _ Ht Hc).
    pose proof (lhw_add n t c s T Q Hn Ot Oc St Sc Wt At ltac:(lra) Wc Ac Es) as Ws.
    destruct (ln_encl_correct n s r _ _ Hn Os Ls ltac:(lia) Hs Er) as (_ & Or & Lr & _).
    pose proof (lhw_ln_encl n s r _ (T + Q) 8%R Hn Os Ls ltac:(lia) Hs ltac:(lra) ltac:(lra)
      Ws Er) as Wr.
    split; [exact Or|]. split; [apply (encl_le_small (2 ^ 46)); [lia | exact Lr]|].
    rewrite (arcsinh_ln T). change (sqrt (1 + T * T)) with Q.
    pose proof (lhw_ln_lb (T + Q) ltac:(lra)) as G.
    assert (X1 : (eps n * (1 / 8) <= eps n * ln (T + Q))%R) by (apply Rmult_le_compat_l; lra).
    lra. }
destruct Hr as (Or & Sr & Wr).
apply (lhw_close n x r arcsinh Hn Or Sr); [|exact Wr].
intros _. rewrite <- arcsinh_odd, Ropp_involutive. reflexivity.
Qed.

Theorem ev_acosh_width :
  forall x n a,
  level_ok n -> is_finite x = true -> acosh_dom (B2R x) -> DyadicLog.ev_acosh x n = Some a ->
  (wid a <= Rabs (Racosh (B2R x)) * bpow radix2 (8 - dprec n))%R.
Proof.
intros x n a Hn Fx Dx H. unfold acosh_dom in Dx. unfold DyadicLog.ev_acosh in H.
destruct (Dyadic.encl_point n x) as [px|] eqn:Ep; [|discriminate H].
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate H].
destruct (Dyadic.encl_sub n px one_e) as [xm|] eqn:Em; [|discriminate H].
destruct (Dyadic.encl_add n px one_e) as [xp|] eqn:Ex; [|discriminate H].
destruct (Dyadic.encl_mul n xm xp) as [p|] eqn:Epp; [|discriminate H].
destruct (Dyadic.encl_sqrt n p) as [r|] eqn:Er; [|discriminate H].
cbv beta iota in H.
destruct (lhw_eps n Hn) as (He0 & He).
destruct (lhw_point n _ px Hn Fx Ep) as (Op & Lp & Sp & Wp & Ap & Hp & Lop & _).
destruct (lhw_point n _ one_e Hn lhw_one_finite E1) as (O1 & L1 & S1 & W1 & A1 & H1 & Lo1 & _).
rewrite dexp_one_R in A1, H1, Lo1. rewrite Rabs_R1 in A1.
rewrite (Rabs_pos_eq (B2R x)) in Ap by lra.
set (X := B2R x) in *.
assert (XE : (0 <= X * eps n)%R) by (apply Rmult_le_pos; lra).
(* [x - 1] and [x + 1] are rounded once, so [p] is at most [5 eps P] wide. *)
destruct (sub_step n px one_e xm _ _ Hn Op O1 Lp L1 ltac:(lia) ltac:(lia) Em) as (Om & Lm & Hm).
specialize (Hm _ _ Hp H1).
destruct (add_step n px one_e xp _ _ Hn Op O1 Lp L1 ltac:(lia) ltac:(lia) Ex) as (Ox & Lx & Hx).
specialize (Hx _ _ Hp H1).
destruct (encl_sub_point_width n px one_e xm Hn Op O1 Sp S1 Wp W1 Em) as (Wm & Am).
destruct (encl_add_point_width n px one_e xp Hn Op O1 Sp S1 Wp W1 Ex) as (Wx & Ax).
rewrite Lop, Lo1 in Wm, Am, Wx, Ax.
rewrite (Rabs_pos_eq (X - 1)) in Wm, Am by lra.
rewrite (Rabs_pos_eq (X + 1)) in Wx, Ax by lra.
pose proof (lhw_small _ _ Lm ltac:(lia)) as Sm.
pose proof (lhw_small _ _ Lx ltac:(lia)) as Sx.
destruct (mul_step n xm xp p _ _ Hn Om Ox Lm Lx ltac:(lia) ltac:(lia) Epp)
  as (Opp & Lpp & Hpp).
specialize (Hpp _ _ Hm Hx).
pose proof (lhw_small _ _ Lpp ltac:(lia)) as Spp.
pose proof (encl_mul_width n xm xp p Hn Om Ox Sm Sx Epp) as Wp0.
pose proof (wid_nonneg n xm Om). pose proof (wid_nonneg n xp Ox).
pose proof (amax_nonneg xm). pose proof (amax_nonneg xp).
set (P := ((X - 1) * (X + 1))%R) in *.
assert (P0 : (0 <= P)%R) by (unfold P; apply Rmult_le_pos; lra).
assert (Wpp : (wid p <= 5 * eps n * P)%R).
{ set (e := eps n) in *.
  assert (M1 : (wid xm * amax xp <= P * e * (1 + e))%R).
  { apply Rle_trans with (((X - 1) * e) * ((X + 1) * (1 + e)))%R;
      [apply Rmult_le_compat; lra | right; unfold P; ring]. }
  assert (M2 : (amax xm * wid xp <= P * e * (1 + e))%R).
  { apply Rle_trans with (((X - 1) * (1 + e)) * ((X + 1) * e))%R;
      [apply Rmult_le_compat; lra | right; unfold P; ring]. }
  assert (M3 : (amax xm * amax xp * e <= P * e * (1 + e) * (1 + e))%R).
  { apply Rle_trans with (((X - 1) * (1 + e)) * ((X + 1) * (1 + e)) * e)%R;
      [apply Rmult_le_compat_r; [lra|]; apply Rmult_le_compat; lra | right; unfold P; ring]. }
  assert (F0 : (0 <= P * e)%R) by (apply Rmult_le_pos; lra).
  assert (F1 : (P * e * e <= P * e * / 1000000)%R) by (apply Rmult_le_compat_l; lra).
  assert (F2 : (P * e * e * e <= P * e * e * / 1000000)%R)
    by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
  lra. }
assert (Hh : (0 <= hi_R p)%R)
  by (pose proof Hpp as Q; unfold encl_has in Q; unfold hi_R; lra).
destruct (sqrt_step n p r _ Hn Opp Lpp ltac:(lia) Hh Er) as (Or & Lr & Hr).
specialize (Hr _ P0 Hpp).
pose proof (lhw_small _ _ Lr ltac:(lia)) as Sr.
destruct (lhw_sqrt n p r P Hn Opp Spp Hpp P0 Wpp Er) as (Wr & Ar).
pose proof (sqrt_sqrt P P0) as RR.
set (R := sqrt P) in *.
assert (R0 : (0 <= R)%R) by apply sqrt_pos.
rewrite lhw_bpow.
destruct (le x DyadicLog.acosh_series_max) eqn:Hle.
- (* [u = r / x], at most [7/40], and [acosh x = atanh u >= u]. *)
  pose proof (proj1 (lhw_le_spec _ _ Fx lhw_acosh_series_max_finite) Hle) as HX.
  rewrite lhw_acosh_series_max_R in HX. fold X in HX.
  destruct (Dyadic.encl_div n r px) as [u|] eqn:Eu; [|discriminate H].
  cbv beta iota in H.
  destruct (div_step n r px u _ _ Hn Or Op Lr Lp ltac:(lia) ltac:(lia) Eu) as (Ou & Lu & Hu).
  specialize (Hu _ _ Hr Hp).
  destruct (lhw_div n r px u R X 5%R Hn Or Op Sr Sp R0 ltac:(lra) Hp ltac:(lra) Wr Ar
    ltac:(rewrite Wp; lra) Eu) as (Wu & Au).
  set (U := (R / X)%R) in *.
  assert (U0 : (0 <= U)%R)
    by (unfold U, Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]).
  (* [U^2 = 1 - 1/X^2 <= 129/4225]. *)
  assert (UX : (U * U * (X * X) = X * X - 1)%R).
  { unfold U. replace (R / X * (R / X) * (X * X))%R with (R * R)%R by (field; lra).
    rewrite RR. unfold P. ring. }
  assert (XX : (X * X <= 4225 / 4096)%R) by nra.
  assert (UU : (U * U <= 129 / 4225)%R).
  { apply (Rmult_le_reg_r (X * X)); [nra|]. rewrite UX. lra. }
  assert (U1 : (U <= 1748 / 10000)%R) by nra.
  assert (UE : (U * eps n <= 1748 / 10000 * eps n)%R) by (apply Rmult_le_compat_r; lra).
  pose proof (amax_bounds u) as (_ & Bu).
  destruct (atanh_series_width n u a _ Hn Ou Lu ltac:(lia) ltac:(lra) H) as (Wa & _).
  replace (Racosh X) with (Ratanh U) by (rewrite (acosh_atanh X Dx); reflexivity).
  pose proof (lhw_atanh_ge U ltac:(lra)) as G.
  rewrite (Rabs_pos_eq (Ratanh U)) by lra.
  assert (X1 : (amax u * eps n <= U * (1 + 20 * eps n) * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (X2 : (U * eps n * eps n <= U * eps n * / 1000000)%R)
    by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
  assert (X3 : (eps n * U <= eps n * Ratanh U)%R) by (apply Rmult_le_compat_l; lra).
  assert (X4 : (0 <= eps n * U)%R) by (apply Rmult_le_pos; lra).
  lra.
- (* [s = x + r >= 1.18], and [acosh x = ln s >= 1/8]. *)
  pose proof (proj2 (lhw_le_spec _ _ Fx lhw_acosh_series_max_finite) Hle) as HX.
  rewrite lhw_acosh_series_max_R in HX. fold X in HX.
  destruct (Dyadic.encl_add n px r) as [s|] eqn:Es; [|discriminate H].
  cbv beta iota in H.
  destruct (add_step n px r s _ _ Hn Op Or Lp Lr ltac:(lia) ltac:(lia) Es) as (Os & Ls & Hs).
  specialize (Hs _ _ Hp Hr).
  pose proof (lhw_add n px r s X R Hn Op Or Sp Sr Wp Ap R0 Wr Ar Es) as Ws.
  assert (PP : (129 / 4096 <= P)%R) by (unfold P; nra).
  assert (R1 : (17 / 100 <= R)%R) by nra.
  pose proof (lhw_ln_encl n s a _ (X + R) 8%R Hn Os Ls ltac:(lia) Hs ltac:(lra) ltac:(lra)
    Ws H) as Wa.
  rewrite (acosh_ln X). change (sqrt ((X - 1) * (X + 1))) with R.
  pose proof (lhw_ln_lb (X + R) ltac:(lra)) as G.
  rewrite (Rabs_pos_eq (ln (X + R))) by lra.
  assert (X1 : (eps n * (1 / 8) <= eps n * ln (X + R))%R) by (apply Rmult_le_compat_l; lra).
  lra.
Qed.

Theorem ev_atanh_width :
  forall x n a,
  level_ok n -> is_finite x = true -> atanh_dom (B2R x) -> DyadicLog.ev_atanh x n = Some a ->
  (wid a <= Rabs (Ratanh (B2R x)) * bpow radix2 (8 - dprec n))%R.
Proof.
intros x n a Hn Fx Dx H. unfold atanh_dom in Dx. unfold DyadicLog.ev_atanh in H.
destruct (Dyadic.encl_point n (fabs x)) as [t|] eqn:Et; [|discriminate H].
cbv beta iota in H.
destruct (lhw_eps n Hn) as (He0 & He).
assert (Ft : is_finite (fabs x) = true) by (unfold fabs; rewrite is_finite_Babs; exact Fx).
destruct (lhw_point n _ t Hn Ft Et) as (Ot & Lt & St & Wt & At & Ht & Lot & Hit).
rewrite hyp_fabs in At, Ht, Lot, Hit. rewrite Rabs_Rabsolu in At.
set (T := Rabs (B2R x)) in *.
assert (T0 : (0 <= T)%R) by apply Rabs_pos.
assert (T1 : (T < 1)%R) by (unfold T; apply Rabs_def1; lra).
assert (TE : (0 <= T * eps n)%R) by (apply Rmult_le_pos; lra).
destruct (if le (fabs x) DyadicLog.series_max then _ else _) as [r|] eqn:Er in H;
  [|discriminate H].
injection H as <-.
(* [r] holds [atanh T] and is at most [128 eps atanh T] wide. *)
assert (Hr : encl_ok n r /\ encl_small r /\ (wid r <= 128 * eps n * Ratanh T)%R).
{ destruct (le (fabs x) DyadicLog.series_max) eqn:Hle.
  - pose proof (proj1 (lhw_le_spec _ _ Ft lhw_series_max_finite) Hle) as HT.
    rewrite hyp_fabs, lhw_series_max_R in HT. fold T in HT.
    destruct (atanh_series_correct n t r _ _ Hn Ot Lt ltac:(lia) Ht Er) as (Or & Lr & _).
    destruct (atanh_series_width n t r _ Hn Ot Lt ltac:(lia) ltac:(lra) Er) as (Wr & _).
    rewrite Wt, At in Wr.
    split; [exact Or|]. split; [exact (lhw_small _ _ Lr ltac:(lia))|].
    pose proof (lhw_atanh_ge T ltac:(lra)) as G.
    assert (X1 : (eps n * T <= eps n * Ratanh T)%R) by (apply Rmult_le_compat_l; lra).
    lra.
  - pose proof (proj2 (lhw_le_spec _ _ Ft lhw_series_max_finite) Hle) as HT.
    rewrite hyp_fabs, lhw_series_max_R in HT. fold T in HT.
    destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate Er].
    destruct (Dyadic.encl_add n one_e t) as [a'|] eqn:Ea; [|discriminate Er].
    destruct (Dyadic.encl_sub n one_e t) as [b|] eqn:Eb; [|discriminate Er].
    destruct (Dyadic.encl_div n a' b) as [q|] eqn:Eq'; [|discriminate Er].
    destruct (DyadicLog.ln_encl n q) as [l|] eqn:El; [|discriminate Er].
    cbv beta iota in Er.
    destruct (lhw_point n _ one_e Hn lhw_one_finite E1)
      as (O1 & L1 & S1 & W1 & A1 & H1 & Lo1 & _).
    rewrite dexp_one_R in A1, H1, Lo1. rewrite Rabs_R1 in A1.
    (* [1 + T] and [1 - T] are rounded once. *)
    destruct (add_step n one_e t a' _ _ Hn O1 Ot L1 Lt ltac:(lia) ltac:(lia) Ea)
      as (Oa & La & Ha).
    specialize (Ha _ _ H1 Ht).
    destruct (sub_step n one_e t b _ _ Hn O1 Ot L1 Lt ltac:(lia) ltac:(lia) Eb)
      as (Ob & Lb & Hb).
    specialize (Hb _ _ H1 Ht).
    destruct (encl_add_point_width n one_e t a' Hn O1 Ot S1 St W1 Wt Ea) as (Wa & Aa).
    destruct (encl_sub_point_width n one_e t b Hn O1 Ot S1 St W1 Wt Eb) as (Wb & Ab).
    rewrite Lo1, Lot in Wa, Aa, Wb, Ab.
    rewrite (Rabs_pos_eq (1 + T)) in Wa, Aa by lra.
    rewrite (Rabs_pos_eq (1 - T)) in Wb, Ab by lra.
    pose proof (lhw_small _ _ La ltac:(lia)) as Sa.
    pose proof (lhw_small _ _ Lb ltac:(lia)) as Sb.
    assert (TE1 : (T * eps n <= 1 * eps n)%R) by (apply Rmult_le_compat_r; lra).
    destruct (div_step n a' b q _ _ Hn Oa Ob La Lb ltac:(lia) ltac:(lia) Eq')
      as (Oq & Lq & Hq).
    specialize (Hq _ _ Ha Hb).
    destruct (lhw_div n a' b q (1 + T) (1 - T) 1%R Hn Oa Ob Sa Sb ltac:(lra) ltac:(lra) Hb
      ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) Eq') as (Wq & _).
    set (Y := ((1 + T) / (1 - T))%R) in *.
    assert (Y1 : (1 + T <= Y)%R).
    { apply (Rmult_le_reg_r (1 - T)); [lra|]. unfold Y, Rdiv.
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. nra. }
    destruct (ln_encl_correct n q l _ _ Hn Oq Lq ltac:(lia) Hq El) as (_ & Ol & Ll & _).
    pose proof (lhw_ln_encl n q l _ Y 9%R Hn Oq Lq ltac:(lia) Hq ltac:(lra) ltac:(lra)
      ltac:(lra) El) as Wl.
    (* [r = l / 2], exactly. *)
    pose proof (lhw_small _ _ Ll ltac:(lia)) as Sl.
    destruct (shl_step n l (-1) r _ Hn Ol Ll ltac:(lia) ltac:(lia) Er) as (Or & Lr & _).
    pose proof (encl_shl_width n l (-1) r Hn Ol Sl ltac:(lia) Er) as Wr.
    change (bpow radix2 (-1)) with (/ 2)%R in Wr.
    split; [exact Or|]. split; [exact (lhw_small _ _ Lr ltac:(lia))|].
    replace (Ratanh T) with (ln Y / 2)%R by reflexivity.
    pose proof (lhw_atanh_ge T ltac:(lra)) as G.
    replace (Ratanh T) with (ln Y / 2)%R in G by reflexivity.
    assert (X1 : (eps n * (11 / 32) <= eps n * ln Y)%R) by (apply Rmult_le_compat_l; lra).
    lra. }
destruct Hr as (Or & Sr & Wr).
apply (lhw_close n x r Ratanh Hn Or Sr); [|exact Wr].
intros _. rewrite (Ratanh_odd (B2R x)) by lra. ring.
Qed.
