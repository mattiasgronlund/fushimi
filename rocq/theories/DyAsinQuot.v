(** * The width of the quotient in [asin_parts] of the dyadic kernel

    [asin_parts] of [DyadicAtan] in [Model.v] takes [atan_encl] of
    [q = t/r] where [t <= 3/4] and of [q = r/t] above, with [r] an
    enclosure of [√(1 - t^2)] at most [51/10 eps n] wide relative to it
    ([asin_root] of [DyAsinRoot.v]). Then [q] is at most [8 lo q eps n]
    wide and at most [6/5], and [atan (lo q)] is at most [asin t] or
    [acos t] ([asin_quot]), as [atan_encl_width] of [DyAtanWidth.v]
    needs. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal AtanhSeries DyRound DyConv DyOps
  DyDriver DyGrow DyConst DyExpCore DyExp DyExpRules DyLogRules DyLogCore DyLogHyp AtanSeries
  AtanIdent DyConstPi DyAtanCore DyWidth DySeriesWidth.

Open Scope Z_scope.

(** ** Helpers *)

(** The bounds of [c = a / b] for [lo a >= 0] and [lo b > 0]: each corner
    [x / y] of [encl_div] lies in [[lo a / hi b, hi a / lo b]]
    ([corners_of]), and rounding it moves it by at most [eps n] relative
    to it ([dround_err]). *)
Lemma asq_div_bounds :
  forall n a b c,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  (0 <= lo_R a)%R -> (0 < lo_R b)%R -> Dyadic.encl_div n a b = Some c ->
  (lo_R a / hi_R b * (1 - eps n) <= lo_R c)%R /\
  (hi_R c <= hi_R a / lo_R b * (1 + eps n))%R.
Proof.
intros n a b c Hn Ha Hb Sa Sb Ha0 Hb0 E.
destruct (encl_div_correct n a b Hn Ha Hb Sa Sb (or_introl Hb0))
  as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
pose proof (encl_lo_le_hi n a Ha) as Hla. pose proof (encl_lo_le_hi n b Hb) as Hlb.
destruct (corners_of Rdiv _ _ _ _ Hla Hlb _ (or_introl eq_refl))
  as (x2 & y2 & Hx2 & Hy2 & Em).
destruct (corners_of Rdiv _ _ _ _ Hla Hlb _ (or_intror eq_refl))
  as (x1 & y1 & Hx1 & Hy1 & EM).
rewrite Em in Vlo. rewrite EM in Vhi.
pose proof (sw_eps n Hn) as He.
assert (P2 : (lo_R a / hi_R b <= x2 / y2)%R).
{ unfold Rdiv. apply Rmult_le_compat; [lra | left; apply Rinv_0_lt_compat; lra | lra |].
  apply Rinv_le_contravar; lra. }
assert (P1 : (x1 / y1 <= hi_R a / lo_R b)%R).
{ unfold Rdiv. apply Rmult_le_compat; [lra | left; apply Rinv_0_lt_compat; lra | lra |].
  apply Rinv_le_contravar; lra. }
assert (N2 : (0 <= lo_R a / hi_R b)%R).
{ unfold Rdiv. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]. }
assert (N1 : (0 <= x1 / y1)%R).
{ unfold Rdiv. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]. }
pose proof (Rabs_le_inv _ _ (dround_err n false (x2 / y2) Hn)) as Dl.
pose proof (Rabs_le_inv _ _ (dround_err n true (x1 / y1) Hn)) as Dh.
rewrite Rabs_pos_eq in Dl by lra. rewrite Rabs_pos_eq in Dh by lra.
split.
- rewrite Vlo.
  assert (lo_R a / hi_R b * (1 - eps n) <= x2 / y2 * (1 - eps n))%R
    by (apply Rmult_le_compat_r; lra).
  lra.
- rewrite Vhi.
  assert (x1 / y1 * (1 + eps n) <= hi_R a / lo_R b * (1 + eps n))%R
    by (apply Rmult_le_compat_r; lra).
  lra.
Qed.

(** [√(1 - t^2)] is in [[0.66, 1]] for [0 <= t <= 3/4], as
    [1 - 9/16 = 0.4375 >= 0.66^2]. *)
Lemma asq_root_below :
  forall t, (0 <= t <= 3 / 4)%R -> (66 / 100 <= sqrt (1 - t * t) <= 1)%R.
Proof.
intros t Ht. split.
- apply Rle_trans with (sqrt (66 / 100 * (66 / 100))).
  + rewrite sqrt_square by lra. lra.
  + apply sqrt_le_1_alt. nra.
- apply Rle_trans with (sqrt 1); [apply sqrt_le_1_alt; nra | rewrite sqrt_1; lra].
Qed.

(** [√(1 - t^2) <= 0.8] for [t > 3/4], as [1 - 9/16 <= 0.64]. *)
Lemma asq_root_above :
  forall t, (3 / 4 < t)%R -> (sqrt (1 - t * t) <= 8 / 10)%R.
Proof.
intros t Ht.
apply Rle_trans with (sqrt (8 / 10 * (8 / 10))).
- apply sqrt_le_1_alt. nra.
- rewrite sqrt_square by lra. lra.
Qed.

(** An enclosure [[L, H]] of [R] at most [51/10 R e] wide, for
    [0 < e <= 2^-20], is at most [52/10 L e] wide: [R <= H = L + (H - L)],
    so [(H - L) (1 - 5.1 e) <= 5.1 L e]. *)
Lemma asq_wid_lo :
  forall L H R e,
  (0 <= L)%R -> (L <= R <= H)%R -> (H - L <= 51 / 10 * R * e)%R -> (0 < e <= / 1048576)%R ->
  (H - L <= 52 / 10 * (L * e))%R.
Proof.
intros L H R e HL HR HW He.
assert (F1 : (R * e <= H * e)%R) by (apply Rmult_le_compat_r; lra).
assert (F2 : ((H - L) * e <= (H - L) * / 1048576)%R) by (apply Rmult_le_compat_l; lra).
assert (F3 : (0 <= L * e)%R) by (apply Rmult_le_pos; lra).
lra.
Qed.

(** The width bound below, [q = t / [L, H]]: multiplied by [L^2 H],
    [t a / L^2 + 2 (t / L) e <= 8 (t / H) (1 - e) e] for [a = H - L] is
    [t] times [(a + 2 e L) (L + a) <= 8 (1 - e) e L^2], which holds as
    [a <= 5.2 L e] ([asq_wid_lo]) and [(5.2 + 2) (1 + 5.2 e) <= 8 (1 - e)]. *)
Lemma asq_below_arith :
  forall t L H R e,
  (0 <= t)%R -> (0 < L)%R -> (L <= R <= H)%R -> (H - L <= 51 / 10 * R * e)%R ->
  (0 < e <= / 1048576)%R ->
  (0 / L + t * (H - L) / (L * L) + 2 * (t / L) * e <= 8 * (t / H * (1 - e)) * e)%R.
Proof.
intros t L H R e Ht HL HR HW He.
pose proof (asq_wid_lo L H R e ltac:(lra) HR HW He) as W.
assert (HH : (0 < H)%R) by lra.
apply (Rmult_le_reg_r (L * L * H)).
{ apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat |]; lra. }
replace ((0 / L + t * (H - L) / (L * L) + 2 * (t / L) * e) * (L * L * H))%R
  with (t * ((H - L) * H + 2 * e * (L * H)))%R by (field; lra).
replace (8 * (t / H * (1 - e)) * e * (L * L * H))%R
  with (t * (8 * (1 - e) * e * (L * L)))%R by (field; lra).
apply Rmult_le_compat_l; [exact Ht |].
set (a := (H - L)%R) in *.
replace H with (L + a)%R by (unfold a; ring).
assert (A0 : (0 <= a)%R) by (unfold a; lra).
assert (A1 : (a * L <= 52 / 10 * (L * e) * L)%R) by (apply Rmult_le_compat_r; lra).
assert (A2 : (a * a <= 52 / 10 * (L * e) * (52 / 10 * (L * e)))%R)
  by (apply Rmult_le_compat; lra).
assert (A3 : (e * (L * a) <= e * (L * (52 / 10 * (L * e))))%R).
{ apply Rmult_le_compat_l; [lra |]. apply Rmult_le_compat_l; lra. }
assert (A5 : (0 <= L * L * e)%R) by (apply Rmult_le_pos; [apply Rmult_le_pos |]; lra).
assert (A4 : (L * L * e * e <= L * L * e * / 1048576)%R)
  by (apply Rmult_le_compat_l; lra).
lra.
Qed.

(** The width bound above, [q = [L, H] / t], with [A <= H] for [amax [L, H]]:
    multiplied by [t], it is [(H - L) + 2 A e <= 8 (1 - e) L e], which
    holds as [H - L <= 5.2 L e] ([asq_wid_lo]) and
    [5.2 + 2 (1 + 5.2 e) <= 8 (1 - e)]. *)
Lemma asq_above_arith :
  forall t L H R A e,
  (3 / 4 < t)%R -> (0 <= L)%R -> (L <= R <= H)%R -> (H - L <= 51 / 10 * R * e)%R ->
  (A <= H)%R -> (0 < e <= / 1048576)%R ->
  ((H - L) / t + A * 0 / (t * t) + 2 * (A / t) * e <= 8 * (L / t * (1 - e)) * e)%R.
Proof.
intros t L H R A e Ht HL HR HW HA He.
pose proof (asq_wid_lo L H R e HL HR HW He) as W.
apply (Rmult_le_reg_r t); [lra |].
replace (((H - L) / t + A * 0 / (t * t) + 2 * (A / t) * e) * t)%R
  with ((H - L) + 2 * (A * e))%R by (field; lra).
replace (8 * (L / t * (1 - e)) * e * t)%R with (8 * (1 - e) * (L * e))%R by (field; lra).
assert (A0 : (0 <= L * e)%R) by (apply Rmult_le_pos; lra).
assert (A1 : (A * e <= H * e)%R) by (apply Rmult_le_compat_r; lra).
assert (A2 : ((H - L) * e <= 52 / 10 * (L * e) * e)%R) by (apply Rmult_le_compat_r; lra).
assert (A3 : (L * e * e <= L * e * / 1048576)%R) by (apply Rmult_le_compat_l; lra).
lra.
Qed.

(** [hi q <= (t / L) (1 + e) <= 6/5] below, as [L >= 0.66 (1 - 5.1 e)]. *)
Lemma asq_below_hi :
  forall t L R e,
  (0 <= t <= 3 / 4)%R -> (66 / 100 <= R <= 1)%R -> (R - 51 / 10 * R * e <= L)%R ->
  (0 < e <= / 1048576)%R ->
  (t / L * (1 + e) <= 6 / 5)%R.
Proof.
intros t L R e Ht HR HL He.
assert (F1 : (R * e <= 1 * e)%R) by (apply Rmult_le_compat_r; lra).
assert (L65 : (65 / 100 <= L)%R) by lra.
assert (F2 : (t * e <= 3 / 4 * e)%R) by (apply Rmult_le_compat_r; lra).
apply (Rmult_le_reg_r L); [lra |].
replace (t / L * (1 + e) * L)%R with (t + t * e)%R by (field; lra).
lra.
Qed.

(** [hi q <= (H / t) (1 + e) <= 6/5] above, as [H <= 0.8 (1 + 5.1 e)]. *)
Lemma asq_above_hi :
  forall t H R e,
  (3 / 4 < t)%R -> (0 <= R <= 8 / 10)%R -> (H <= R + 51 / 10 * R * e)%R ->
  (0 < e <= / 1048576)%R ->
  (H / t * (1 + e) <= 6 / 5)%R.
Proof.
intros t H R e Ht HR HH He.
assert (F1 : (R * e <= 8 / 10 * e)%R) by (apply Rmult_le_compat_r; lra).
assert (H81 : (H <= 81 / 100)%R) by lra.
assert (F2 : (H * e <= 81 / 100 * e)%R) by (apply Rmult_le_compat_r; lra).
apply (Rmult_le_reg_r t); [lra |].
replace (H / t * (1 + e) * t)%R with (H + H * e)%R by (field; lra).
lra.
Qed.

(** [atan] is nondecreasing. *)
Lemma asq_atan_le : forall u v, (u <= v)%R -> (atan u <= atan v)%R.
Proof.
intros u v H. destruct (Rle_lt_or_eq_dec _ _ H) as [L | ->].
- left. apply atan_increasing. exact L.
- right. reflexivity.
Qed.

(** ** The quotient *)

Lemma asin_quot :
  forall n t x r q (below : bool),
  level_ok n -> is_finite t = true -> (0 <= B2R t <= 1)%R ->
  (if below then (B2R t <= 3 / 4)%R else (3 / 4 < B2R t)%R) ->
  Dyadic.encl_point n t = Some x ->
  encl_ok n r -> encl_le (2 ^ 20) r -> encl_has r (sqrt (1 - B2R t * B2R t)) ->
  (0 <= lo_R r)%R -> (wid r <= 51 / 10 * sqrt (1 - B2R t * B2R t) * eps n)%R ->
  (if below then Dyadic.encl_div n x r else Dyadic.encl_div n r x) = Some q ->
  encl_ok n q /\ encl_le (2 ^ 30) q /\ (wid q <= 8 * lo_R q * eps n)%R /\
  (hi_R q <= 6 / 5)%R /\ (atan (lo_R q) <= (if below then asin (B2R t) else acos (B2R t)))%R.
Proof.
intros n t x r q below Hn Ht Ht01 Hb Ex Hr Lr Hrr Hl0 Hw Eq.
pose proof (sw_eps n Hn) as He.
destruct (point_step n t x Hn Ex) as (Hx & Lx & Vlx & Vhx & _).
assert (Sx : encl_small x) by (apply (encl_le_small (2 ^ 13)); [lia | exact Lx]).
assert (Sr : encl_small r) by (apply (encl_le_small (2 ^ 20)); [lia | exact Lr]).
assert (Hxt : encl_has x (B2R t)).
{ unfold encl_has. unfold lo_R, hi_R in Vlx, Vhx. rewrite Vlx, Vhx. lra. }
set (R0 := sqrt (1 - B2R t * B2R t)) in *.
assert (ER0 : R0 = sqrt (1 - B2R t * B2R t)) by reflexivity.
clearbody R0.
pose proof (sqrt_pos (1 - B2R t * B2R t)) as HR0. rewrite <- ER0 in HR0.
assert (HR : (lo_R r <= R0 <= hi_R r)%R) by exact Hrr.
unfold wid in Hw.
assert (E13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
assert (E20 : 0 <= 2 ^ 20 <= 2 ^ 60) by lia.
destruct below; cbv iota in Hb, Eq |- *.
- (* [t <= 3/4]: [q = t / r] *)
  destruct (div_step n x r q _ _ Hn Hx Hr Lx Lr E13 E20 Eq) as (Hq & Lq & Cq).
  destruct (asq_root_below (B2R t) ltac:(lra)) as (R66 & R1).
  rewrite <- ER0 in R66, R1.
  assert (F : (R0 * eps n <= R0 * / 1048576)%R) by (apply Rmult_le_compat_l; lra).
  assert (L0 : (0 < lo_R r)%R) by lra.
  assert (X0 : (0 <= lo_R x)%R) by lra.
  destruct (asq_div_bounds n x r q Hn Hx Hr Sx Sr X0 L0 Eq) as (Bl & Bh).
  rewrite Vlx in Bl. rewrite Vhx in Bh.
  pose proof (encl_div_width n x r q Hn Hx Hr Sx Sr L0 Eq) as Wq.
  rewrite (encl_point_width n t x Hn Ht Ex), (encl_point_amax n t x Hn Ht Ex) in Wq.
  rewrite Rabs_pos_eq in Wq by lra.
  split; [exact Hq |].
  split; [apply (encl_le_mono (2 ^ 13 + 2 ^ 20 + 2 ^ 13)); [lia | exact Lq] |].
  split; [| split].
  + pose proof (asq_below_arith (B2R t) (lo_R r) (hi_R r) R0 (eps n) ltac:(lra) L0 HR Hw He)
      as A.
    assert (M : (8 * (B2R t / hi_R r * (1 - eps n)) * eps n <= 8 * lo_R q * eps n)%R)
      by (apply Rmult_le_compat_r; [lra | apply Rmult_le_compat_l; lra]).
    unfold wid in Wq |- *. lra.
  + assert (HL : (R0 - 51 / 10 * R0 * eps n <= lo_R r)%R) by lra.
    pose proof (asq_below_hi (B2R t) (lo_R r) R0 (eps n) ltac:(lra) (conj R66 R1) HL He).
    lra.
  + destruct (Cq _ _ Hxt Hrr) as (C & _). change (lo_R q <= B2R t / R0)%R in C.
    rewrite asin_atan by lra. unfold Rsqr. rewrite <- ER0.
    apply asq_atan_le. exact C.
- (* [3/4 < t]: [q = r / t] *)
  destruct (div_step n r x q _ _ Hn Hr Hx Lr Lx E20 E13 Eq) as (Hq & Lq & Cq).
  pose proof (asq_root_above (B2R t) Hb) as R8. rewrite <- ER0 in R8.
  assert (X0 : (0 < lo_R x)%R) by lra.
  destruct (asq_div_bounds n r x q Hn Hr Hx Sr Sx Hl0 X0 Eq) as (Bl & Bh).
  rewrite Vhx in Bl. rewrite Vlx in Bh.
  pose proof (encl_div_width n r x q Hn Hr Hx Sr Sx X0 Eq) as Wq.
  rewrite (encl_point_width n t x Hn Ht Ex), Vlx in Wq.
  assert (Ar : (amax r <= hi_R r)%R) by (apply (amax_le n r); [exact Hr | lra | lra]).
  split; [exact Hq |].
  split; [apply (encl_le_mono (2 ^ 20 + 2 ^ 13 + 2 ^ 13)); [lia | exact Lq] |].
  split; [| split].
  + pose proof (asq_above_arith (B2R t) (lo_R r) (hi_R r) R0 (amax r) (eps n) ltac:(lra) Hl0
      HR Hw Ar He) as A.
    assert (M : (8 * (lo_R r / B2R t * (1 - eps n)) * eps n <= 8 * lo_R q * eps n)%R)
      by (apply Rmult_le_compat_r; [lra | apply Rmult_le_compat_l; lra]).
    unfold wid in Wq |- *. lra.
  + assert (HH : (hi_R r <= R0 + 51 / 10 * R0 * eps n)%R) by lra.
    pose proof (asq_above_hi (B2R t) (hi_R r) R0 (eps n) Hb (conj HR0 R8) HH He).
    lra.
  + destruct (Cq _ _ Hrr Hxt) as (C & _). change (lo_R q <= R0 / B2R t)%R in C.
    rewrite acos_atan by lra. unfold Rsqr. rewrite <- ER0.
    apply asq_atan_le. exact C.
Qed.
