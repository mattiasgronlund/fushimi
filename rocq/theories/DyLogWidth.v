(** * Widths of the enclosures of ln, log2 and log10 in the dyadic kernel

    [ev_ln] of [DyadicLog] in [Model.v] is [ln_dy] at the point [x],
    [ev_log2] is [e + ln m / ln 2] from [reduce], and [ev_log10] is
    [ln_dy] over ln 10 ([ev_ln_correct], [ev_log2_correct] and
    [ev_log10_correct] of [DyLog.v]). [reduce] takes [|m - 1|] as a
    difference of points, so the enclosures stay relative near [x = 1]:
    by [ln_dy_width] and [reduce_width] of [DyLogCoreWidth.v], they are
    at most [2^(7 - dprec n)] wide relative to [ln x], [log2 x] and
    [log10 x] at level [n] ([ev_ln_width], [ev_log2_width],
    [ev_log10_width]). These bound the model's enclosures; they say
    nothing of which level passes a rounding test. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal DyRound DyConv DyOps DyDriver
  DyGrow DyConst DyExpCore DyExpRules DyExp ExpReal DyLogRules DyLogCore DyLog
  DyWidth DyWidthMore DyConstWidth DyLogCoreWidth.

Open Scope Z_scope.

(** [x / y <= x / m] for [0 <= x] and [0 < m <= y]. *)
Lemma lgw_div_le : forall x y m, (0 <= x)%R -> (0 < m <= y)%R -> (x / y <= x / m)%R.
Proof.
intros x y m Hx Hm. unfold Rdiv. apply Rmult_le_compat_l; [exact Hx |].
apply Rinv_le_contravar; lra.
Qed.

(** A point [r] of [a] bounds its [amax] with its width. *)
Lemma lgw_amax_has :
  forall n a r, encl_ok n a -> encl_has a r -> (amax a <= Rabs r + wid a)%R.
Proof.
intros n a r Ha Hr. pose proof (wid_nonneg n a Ha) as W.
assert (Hr' : (lo_R a <= r <= hi_R a)%R) by exact Hr.
pose proof (Rle_abs r) as R1. pose proof (Rle_abs (- r)) as R2. rewrite Rabs_Ropp in R2.
apply (amax_le n a _ Ha); unfold wid in *; lra.
Qed.

(** The quotient by the enclosure [c] of ln 2 or ln 10 at [lo_R c >= m]:
    each term of [encl_div_width] bounded by the bounds of [b] and [c]. *)
Lemma lgw_div :
  forall n b c r m Wb Ab Wc,
  level_ok n -> encl_ok n b -> encl_ok n c -> encl_small b -> encl_small c ->
  (0 < m <= lo_R c)%R -> (wid b <= Wb)%R -> (amax b <= Ab)%R -> (wid c <= Wc)%R ->
  Dyadic.encl_div n b c = Some r ->
  (wid r <= Wb / m + Ab * Wc / (m * m) + 2 * (Ab / m) * eps n)%R /\
  (amax r <= Ab / m * (1 + eps n))%R.
Proof.
intros n b c r m Wb Ab Wc Hn Ob Oc Sb Sc Hm HWb HAb HWc E.
assert (Pc : (0 < lo_R c)%R) by lra.
pose proof (encl_div_width n b c r Hn Ob Oc Sb Sc Pc E) as W.
pose proof (encl_div_amax n b c r Hn Ob Oc Sb Sc Pc E) as A.
pose proof (wid_nonneg n b Ob) as Wb0. pose proof (wid_nonneg n c Oc) as Wc0.
pose proof (amax_nonneg b) as Ab0. pose proof (eps_pos n) as P.
assert (Mm : (0 < m * m <= lo_R c * lo_R c)%R).
{ split; [apply Rmult_lt_0_compat; lra | apply Rmult_le_compat; lra]. }
assert (I : (0 < / m)%R) by (apply Rinv_0_lt_compat; lra).
assert (I2 : (0 < / (m * m))%R) by (apply Rinv_0_lt_compat; lra).
assert (T1 : (wid b / lo_R c <= Wb / m)%R).
{ apply Rle_trans with (1 := lgw_div_le _ _ _ Wb0 (conj (proj1 Hm) (proj2 Hm))).
  unfold Rdiv. apply Rmult_le_compat_r; lra. }
assert (T2 : (amax b * wid c / (lo_R c * lo_R c) <= Ab * Wc / (m * m))%R).
{ apply Rle_trans with (1 := lgw_div_le _ _ _ (Rmult_le_pos _ _ Ab0 Wc0) Mm).
  unfold Rdiv. apply Rmult_le_compat_r; [lra |]. apply Rmult_le_compat; lra. }
assert (T3 : (amax b / lo_R c <= Ab / m)%R).
{ apply Rle_trans with (1 := lgw_div_le _ _ _ Ab0 (conj (proj1 Hm) (proj2 Hm))).
  unfold Rdiv. apply Rmult_le_compat_r; lra. }
assert (T0 : (0 <= amax b / lo_R c)%R).
{ unfold Rdiv. apply Rmult_le_pos; [exact Ab0 | apply Rlt_le, Rinv_0_lt_compat; lra]. }
split.
- assert (K : (amax b / lo_R c * eps n <= Ab / m * eps n)%R) by (apply Rmult_le_compat_r; lra).
  lra.
- apply Rle_trans with (1 := A). apply Rmult_le_compat_r; lra.
Qed.

Theorem ev_ln_width :
  forall x n a,
  level_ok n -> is_finite x = true -> DyadicLog.ev_ln x n = Some a ->
  (wid a <= Rabs (ln (B2R x)) * bpow radix2 (7 - dprec n))%R.
Proof.
intros x n a Hn Hx H. unfold DyadicLog.ev_ln in H.
destruct (Dyadic.from_f64 n x) as [d|] eqn:Ed; [|discriminate H].
destruct (from_f64_small n x d Hn Ed) as (Od & Sd & Vd).
pose proof (ln_dy_width n d a Hn Od Sd H) as W.
rewrite Vd in W. rewrite bpow_7_eps.
assert (K : (0 <= eps n * Rabs (ln (B2R x)))%R).
{ apply Rmult_le_pos; [apply Rlt_le, eps_pos | apply Rabs_pos]. }
lra.
Qed.

Theorem ev_log2_width :
  forall x n a,
  level_ok n -> is_finite x = true -> DyadicLog.ev_log2 x n = Some a ->
  (wid a <= Rabs (Rlog2 (B2R x)) * bpow radix2 (7 - dprec n))%R.
Proof.
intros x n a Hn Hx H. unfold DyadicLog.ev_log2 in H.
destruct (Dyadic.from_f64 n x) as [d|] eqn:Ed; [|discriminate H].
destruct (DyadicLog.reduce n d) as [[[e b] less]|] eqn:Er; [|discriminate H].
destruct (DyadicConsts.ln2 n) as [[h l]|] eqn:El; [|discriminate H].
destruct (Dyadic.encl_add n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} l) as [c|] eqn:Ec;
  [|discriminate H].
destruct (Dyadic.encl_div n b c) as [r|] eqn:Erd; [|discriminate H].
destruct (Dyadic.encl_point n DyadicExp.one) as [p1|] eqn:Ep; [|discriminate H].
destruct (DyadicExp.mul_int n p1 e) as [k|] eqn:Ek; [|discriminate H].
cbv beta iota in H.
destruct (from_f64_small n x d Hn Ed) as (Od & Sd & Vd).
destruct (reduce_correct n d e b less Hn Od Sd Er) as (_ & He & Ob & Lb & _).
destruct (reduce_width n d e b less Hn Od Sd Er) as (HL & Wb & Ab).
rewrite Vd in HL, Wb, Ab.
destruct (ln2_sum_width n h l c Hn El Ec) as (Oc & Lc & _ & Wc & Loc & _).
assert (Sb : encl_small b) by (apply (encl_le_small (2 ^ 29)); [lia | exact Lb]).
assert (Sc : encl_small c) by (apply (encl_le_small (2 ^ 14 + 2 ^ 13)); [lia | exact Lc]).
destruct (div_step n b c r _ _ Hn Ob Oc Lb Lc ltac:(lia) ltac:(lia) Erd) as (Or & Lr & _).
destruct (lgw_div n b c r (69 / 100) _ _ _ Hn Ob Oc Sb Sc ltac:(lra) Wb Ab Wc Erd) as (Wr & Ar).
destruct (point_has n DyadicExp.one p1 Hn Ep) as (Op & Lp & Hp).
rewrite (proj2 one_B2R) in Hp.
pose proof (encl_point_width n _ p1 Hn (proj1 one_B2R) Ep) as Wp.
assert (Sp : encl_small p1) by (apply (encl_le_small (2 ^ 13)); [lia | exact Lp]).
destruct (mul_int_point_width n p1 e k Hn Op Sp ltac:(lia) Wp Ek) as (Wk & Ak).
assert (Lop : lo_R p1 = 1%R) by (unfold wid, encl_has, lo_R, hi_R in *; lra).
rewrite Lop, Rmult_1_l in Wk, Ak.
destruct (mul_int_step n p1 e k _ Hn Op Lp ltac:(lia) He Ek) as (Ok & Lk & _).
assert (Sk : encl_small k) by (apply (encl_le_small (2 ^ 13 + 2 ^ 13)); [lia | exact Lk]).
assert (Sr : encl_small r).
{ apply (encl_le_small (2 ^ 29 + (2 ^ 14 + 2 ^ 13) + 2 ^ 13)); [lia | exact Lr]. }
assert (R' : encl_ok n (if less then Dyadic.encl_neg n r else r) /\
  encl_small (if less then Dyadic.encl_neg n r else r) /\
  wid (if less then Dyadic.encl_neg n r else r) = wid r /\
  amax (if less then Dyadic.encl_neg n r else r) = amax r).
{ destruct less.
  - destruct (encl_neg_correct n r Hn Or Sr) as (O & S & _).
    split; [exact O |]. split; [exact S |].
    split; [apply encl_neg_width | apply encl_neg_amax]; assumption.
  - split; [exact Or |]. split; [exact Sr |]. split; reflexivity. }
destruct R' as (Or' & Sr' & Wr' & Ar').
pose proof (encl_add_width_amax n k _ a Hn Ok Or' Sk Sr' H) as W.
rewrite Wr', Ar' in W.
(* The real bounds, with [ep = eps n <= 10^-6]. *)
pose proof (eps_pos n) as P. pose proof (eps_le n Hn) as P1. pose proof cw_bpow_63 as P2.
pose proof ln2_bounds as L2.
rewrite bpow_7_eps.
set (ep := eps n) in *.
set (D := (ln (B2R x) - IZR e * ln 2)%R) in *.
set (lm := Rabs D) in *.
set (ee := Rabs (IZR e)) in *.
set (q := Rabs (Rlog2 (B2R x))).
assert (L0 : (0 <= lm)%R) by apply Rabs_pos.
assert (E0 : (0 <= ee)%R) by apply Rabs_pos.
assert (Q0 : (0 <= q)%R) by apply Rabs_pos.
assert (A0 : (0 <= 9 / 8 * lm / (69 / 100))%R) by lra.
(* [amax k <= 1.01 |e|] and [amax r <= 1.65 lm]. *)
assert (Ak' : (amax k <= 101 / 100 * ee)%R).
{ apply Rle_trans with (1 := Ak).
  assert (ee * (1 + ep) <= ee * (1 + / 1000000))%R by (apply Rmult_le_compat_l; lra). lra. }
assert (Ar2 : (amax r <= 33 / 20 * lm)%R).
{ apply Rle_trans with (1 := Ar).
  assert (9 / 8 * lm / (69 / 100) * (1 + ep) <= 9 / 8 * lm / (69 / 100) * (1 + / 1000000))%R
    by (apply Rmult_le_compat_l; lra).
  lra. }
assert (K : ((amax k + amax r) * ep <= (101 / 100 * ee + 33 / 20 * lm) * ep)%R)
  by (apply Rmult_le_compat_r; lra).
(* [log2 x ln 2 = e ln 2 + D]: [3.1 |e| + 41 lm <= 64 |log2 x|]. *)
assert (Q2 : (q * ln 2 = Rabs (IZR e * ln 2 + D))%R).
{ unfold q. rewrite <- (Rabs_pos_eq (ln 2)) at 1 by lra. rewrite <- Rabs_mult. f_equal.
  unfold D, Rlog2, Rlog. field. lra. }
assert (LL : (lm * ln 2 <= lm * (6931471806 / 10000000000))%R)
  by (apply Rmult_le_compat_l; lra).
assert (F : ((31 / 10 * ee + 41 * lm) * ln 2 <= 64 * (q * ln 2))%R).
{ destruct (Z.eq_dec e 0) as [E | E].
  - assert (Ee : ee = 0%R) by (unfold ee; rewrite E; apply Rabs_R0).
    assert (Z0 : (IZR e * ln 2 + D)%R = D) by (rewrite E; ring).
    rewrite Z0 in Q2. fold lm in Q2. rewrite Ee. lra.
  - assert (E1 : (1 <= ee)%R).
    { unfold ee. rewrite <- abs_IZR. apply IZR_le. lia. }
    assert (Ea : Rabs (IZR e * ln 2) = (ee * ln 2)%R).
    { unfold ee. rewrite Rabs_mult, (Rabs_pos_eq (ln 2)) by lra. reflexivity. }
    pose proof (Rabs_triang_inv (IZR e * ln 2) (- D)) as Tr.
    rewrite Rabs_Ropp, Ea in Tr. fold lm in Tr.
    replace (IZR e * ln 2 - - D)%R with (IZR e * ln 2 + D)%R in Tr by ring.
    assert (ln 2 <= ee * ln 2)%R
      by (rewrite <- (Rmult_1_l (ln 2)) at 1; apply Rmult_le_compat_r; lra).
    lra. }
assert (F1 : (31 / 10 * ee + 41 * lm <= 64 * q)%R).
{ apply Rmult_le_reg_r with (ln 2); lra. }
assert (F' : ((31 / 10 * ee + 41 * lm) * ep <= (64 * q) * ep)%R) by (apply Rmult_le_compat_r; lra).
assert (0 <= ee * ep)%R by (apply Rmult_le_pos; lra).
assert (0 <= lm * ep)%R by (apply Rmult_le_pos; lra).
lra.
Qed.

Theorem ev_log10_width :
  forall x n a,
  level_ok n -> is_finite x = true -> DyadicLog.ev_log10 x n = Some a ->
  (wid a <= Rabs (Rlog10 (B2R x)) * bpow radix2 (7 - dprec n))%R.
Proof.
intros x n a Hn Hx H. unfold DyadicLog.ev_log10 in H.
destruct (DyadicConsts.ln10 n) as [[h l]|] eqn:El; [|discriminate H].
destruct (Dyadic.from_f64 n x) as [d|] eqn:Ed; [|discriminate H].
destruct (DyadicLog.ln_dy n d) as [y|] eqn:Ey; [|discriminate H].
destruct (Dyadic.encl_add n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} l) as [c|] eqn:Ec;
  [|discriminate H].
cbv beta iota in H.
destruct (from_f64_small n x d Hn Ed) as (Od & Sd & Vd).
destruct (ln_dy_correct n d y Hn Od Sd Ey) as (_ & Oy & Ly & Hy).
pose proof (ln_dy_width n d y Hn Od Sd Ey) as Wy.
rewrite Vd in Hy, Wy.
destruct (ln10_sum_width n h l c Hn El Ec) as (Oc & Lc & _ & Wc & Loc & _).
assert (Sy : encl_small y) by (apply (encl_le_small (2 ^ 45)); [lia | exact Ly]).
assert (Sc : encl_small c) by (apply (encl_le_small (2 ^ 14 + 2 ^ 13)); [lia | exact Lc]).
pose proof (lgw_amax_has n y _ Oy Hy) as Ay.
pose proof (eps_pos n) as P. pose proof (eps_le n Hn) as P1. pose proof cw_bpow_63 as P2.
pose proof ln10_bounds as L10.
set (ep := eps n) in *.
set (m := Rabs (ln (B2R x))) in *.
assert (M0 : (0 <= m)%R) by apply Rabs_pos.
assert (EM : (ep * m <= / 1000000 * m)%R) by (apply Rmult_le_compat_r; lra).
assert (Ay' : (amax y <= 10001 / 10000 * m)%R) by lra.
destruct (lgw_div n y c a (23 / 10) _ _ _ Hn Oy Oc Sy Sc ltac:(lra) Wy Ay' Wc H) as (W & _).
fold ep in W.
assert (K : (10001 / 10000 * m / (23 / 10) * ep <= 44 / 100 * m * ep)%R)
  by (apply Rmult_le_compat_r; lra).
(* [log10 x ln 10 = ln x]. *)
rewrite bpow_7_eps. fold ep.
set (q := Rabs (Rlog10 (B2R x))).
assert (Q0 : (0 <= q)%R) by apply Rabs_pos.
assert (Q10 : (q * ln 10 = m)%R).
{ unfold q, m. rewrite <- (Rabs_pos_eq (ln 10)) at 1 by lra. rewrite <- Rabs_mult. f_equal.
  unfold Rlog10, Rlog. field. lra. }
assert (EQ : (ep * m = ep * q * ln 10)%R) by (rewrite <- Q10; ring).
assert (KQ : (ep * q * ln 10 <= ep * q * (23026 / 10000))%R).
{ apply Rmult_le_compat_l; [apply Rmult_le_pos |]; lra. }
assert (0 <= ep * q)%R by (apply Rmult_le_pos; lra).
lra.
Qed.
