(** * Widths of the enclosures of the dyadic kernel

    [wid a] is the width [hi - lo] of an enclosure [a], and [amax a] the
    largest magnitude of its bounds. Each lemma below bounds the width or
    the [amax] of what one operation [encl_*] of [Dyadic] in [Model.v]
    returns by those of its operands and by [eps n = 2^(1 - dprec n)],
    which bounds the relative error of one rounding at level [n]
    ([dround_err]). The bounds are linear in the widths of the operands
    and take [amax] where [encl_add_width] and [encl_sub_width] of
    [DyDriver.v] take the bounds themselves, so that the evaluations of
    atan, asin, acos and atan2 compose them ([DySeriesWidth.v] to
    [DyAtanEvWidth.v]). *)

From Stdlib Require Import ZArith Reals Lra Lia.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs DyRound DyConv DyOps DyDriver.

Open Scope Z_scope.

(** The width of an enclosure. *)
Definition wid (a : Dyadic.encl) : R := (hi_R a - lo_R a)%R.

(** The largest magnitude of the bounds of an enclosure, and so of its
    points. *)
Definition amax (a : Dyadic.encl) : R := Rmax (Rabs (lo_R a)) (Rabs (hi_R a)).

(** The bound on the relative error of one rounding at level [n], as in
    [dround_width] of [DyRound.v]. *)
Definition eps (n : nat) : R := bpow radix2 (1 - dprec n).

(** ** Helpers *)

Lemma eps_pos : forall n, (0 < eps n)%R.
Proof. intros n. apply bpow_gt_0. Qed.

Lemma eps_le : forall n, level_ok n -> (eps n <= bpow radix2 (-63))%R.
Proof.
intros n Hn. pose proof (dprec_bounds n Hn). unfold eps. apply bpow_le. lia.
Qed.

Lemma bpow_7_eps : forall n, bpow radix2 (7 - dprec n) = (64 * eps n)%R.
Proof.
intros n. unfold eps.
replace (7 - dprec n) with (6 + (1 - dprec n)) by lia.
rewrite bpow_plus. reflexivity.
Qed.

(** Both roundings of [r] lie in [[RD r, RU r]], which holds [r] and is at
    most [|r| eps] wide ([dround_width]). *)
Lemma dround_err :
  forall n up r,
  level_ok n -> (Rabs (dround n up r - r) <= Rabs r * eps n)%R.
Proof.
intros n up r Hn.
pose proof (dround_bounds n r Hn) as B. pose proof (dround_width n r Hn) as W.
fold (eps n) in W.
apply Rabs_le. destruct up; lra.
Qed.

Lemma amax_bounds : forall a, (- amax a <= lo_R a)%R /\ (hi_R a <= amax a)%R.
Proof.
intros a. unfold amax.
pose proof (Rabs_le_inv _ _ (Rmax_l (Rabs (lo_R a)) (Rabs (hi_R a)))).
pose proof (Rabs_le_inv _ _ (Rmax_r (Rabs (lo_R a)) (Rabs (hi_R a)))).
lra.
Qed.

Lemma amax_le :
  forall n a M,
  encl_ok n a -> (- M <= lo_R a)%R -> (hi_R a <= M)%R -> (amax a <= M)%R.
Proof.
intros n a M (_ & _ & H) H1 H2. unfold amax. unfold lo_R, hi_R in *.
apply Rmax_lub; apply Rabs_le; lra.
Qed.

Lemma wid_nonneg : forall n a, encl_ok n a -> (0 <= wid a)%R.
Proof. intros n a (_ & _ & H). unfold wid, lo_R, hi_R. lra. Qed.

(** The bounds of an enclosure in order. *)
Lemma encl_lo_le_hi : forall n a, encl_ok n a -> (lo_R a <= hi_R a)%R.
Proof. intros n a (_ & _ & H). exact H. Qed.

(** A point of an enclosure has at most its [amax] as magnitude. *)
Lemma amax_has : forall a x, (lo_R a <= x <= hi_R a)%R -> (Rabs x <= amax a)%R.
Proof. intros a x Hx. destruct (amax_bounds a). apply Rabs_le. lra. Qed.

(** Two points of an enclosure are at most its width apart. *)
Lemma wid_has :
  forall a x y, (lo_R a <= x <= hi_R a)%R -> (lo_R a <= y <= hi_R a)%R ->
  (Rabs (x - y) <= wid a)%R.
Proof. intros a x y Hx Hy. unfold wid. apply Rabs_le. lra. Qed.

Lemma amax_nonneg : forall a, (0 <= amax a)%R.
Proof.
intros a. unfold amax.
apply Rle_trans with (2 := Rmax_l _ _). apply Rabs_pos.
Qed.

(** [|dround r| <= |r| (1 + eps)], by [dround_err]. *)
Lemma dround_abs_le :
  forall n up r K,
  level_ok n -> (Rabs r <= K)%R -> (Rabs (dround n up r) <= K * (1 + eps n))%R.
Proof.
intros n up r K Hn Hr.
pose proof (dround_err n up r Hn) as E. pose proof (eps_pos n) as P.
pose proof (Rabs_triang (dround n up r - r) r) as T.
replace (dround n up r - r + r)%R with (dround n up r) in T by ring.
assert (Rabs r * eps n <= K * eps n)%R by (apply Rmult_le_compat_r; lra).
lra.
Qed.

(** The width and the [amax] of an enclosure whose bounds are [RD el] and
    [RU eh], for [|el|, |eh| <= K]: [RU eh <= eh + |eh| eps] and [RD el >=
    el - |el| eps] by [dround_err]. *)
Lemma wid_round :
  forall n c el eh K,
  level_ok n -> lo_R c = dround n false el -> hi_R c = dround n true eh ->
  (Rabs el <= K)%R -> (Rabs eh <= K)%R ->
  (wid c <= (eh - el) + 2 * K * eps n)%R.
Proof.
intros n c el eh K Hn Vl Vh Hl Hh. unfold wid. rewrite Vl, Vh.
pose proof (Rabs_le_inv _ _ (dround_err n false el Hn)).
pose proof (Rabs_le_inv _ _ (dround_err n true eh Hn)).
pose proof (eps_pos n) as P.
assert (Rabs el * eps n <= K * eps n)%R by (apply Rmult_le_compat_r; lra).
assert (Rabs eh * eps n <= K * eps n)%R by (apply Rmult_le_compat_r; lra).
lra.
Qed.

Lemma amax_round :
  forall n c el eh K,
  level_ok n -> lo_R c = dround n false el -> hi_R c = dround n true eh ->
  (Rabs el <= K)%R -> (Rabs eh <= K)%R ->
  (amax c <= K * (1 + eps n))%R.
Proof.
intros n c el eh K Hn Vl Vh Hl Hh. unfold amax. rewrite Vl, Vh.
apply Rmax_lub; apply dround_abs_le; assumption.
Qed.

Lemma min4_case :
  forall (P : R -> Prop) p1 p2 p3 p4,
  P p1 -> P p2 -> P p3 -> P p4 -> P (Rmin (Rmin (Rmin p1 p2) p3) p4).
Proof.
intros P p1 p2 p3 p4 H1 H2 H3 H4.
apply (Rmin_case _ _ P); [apply (Rmin_case _ _ P); [apply (Rmin_case _ _ P) |] |];
  assumption.
Qed.

Lemma max4_case :
  forall (P : R -> Prop) p1 p2 p3 p4,
  P p1 -> P p2 -> P p3 -> P p4 -> P (Rmax (Rmax (Rmax p1 p2) p3) p4).
Proof.
intros P p1 p2 p3 p4 H1 H2 H3 H4.
apply (Rmax_case _ _ P); [apply (Rmax_case _ _ P); [apply (Rmax_case _ _ P) |] |];
  assumption.
Qed.

(** The least and the greatest of the four corners [f x y] of
    [Dyadic.encl_mul] and [Dyadic.encl_div] are each [f x y] at a point [x]
    of [[la, ha]] and a point [y] of [[lb, hb]]. *)
Lemma corners_of :
  forall (f : R -> R -> R) la ha lb hb,
  (la <= ha)%R -> (lb <= hb)%R ->
  forall z,
  z = Rmin (Rmin (Rmin (f la lb) (f la hb)) (f ha lb)) (f ha hb) \/
  z = Rmax (Rmax (Rmax (f la lb) (f la hb)) (f ha lb)) (f ha hb) ->
  exists x y, (la <= x <= ha)%R /\ (lb <= y <= hb)%R /\ z = f x y.
Proof.
intros f la ha lb hb Hla Hlb z Hz.
set (P := fun z => exists x y, (la <= x <= ha)%R /\ (lb <= y <= hb)%R /\ z = f x y).
change (P z).
assert (H : forall x y, (la <= x <= ha)%R -> (lb <= y <= hb)%R -> P (f x y)).
{ intros x y Hx Hy. exists x, y. split; [exact Hx | split; [exact Hy | reflexivity]]. }
destruct Hz as [-> | ->].
- apply min4_case; apply H; lra.
- apply max4_case; apply H; lra.
Qed.

(** [x1 y1 - x2 y2 = x1 (y1 - y2) + (x1 - x2) y2] *)
Lemma mul_diff :
  forall A B wa wb x1 x2 y1 y2,
  (Rabs x1 <= A)%R -> (Rabs y2 <= B)%R -> (Rabs (x1 - x2) <= wa)%R ->
  (Rabs (y1 - y2) <= wb)%R ->
  (x1 * y1 - x2 * y2 <= A * wb + wa * B)%R.
Proof.
intros A B wa wb x1 x2 y1 y2 H1 H2 H3 H4.
replace (x1 * y1 - x2 * y2)%R with (x1 * (y1 - y2) + (x1 - x2) * y2)%R by ring.
apply Rle_trans with (1 := Rle_abs _).
apply Rle_trans with (1 := Rabs_triang _ _).
rewrite !Rabs_mult.
apply Rplus_le_compat; apply Rmult_le_compat; try apply Rabs_pos; assumption.
Qed.

Lemma abs_div_le :
  forall u v U V,
  (Rabs u <= U)%R -> (0 < V)%R -> (V <= Rabs v)%R -> (Rabs (u / v) <= U / V)%R.
Proof.
intros u v U V Hu HV Hv.
unfold Rdiv. rewrite Rabs_mult, Rabs_inv.
apply Rmult_le_compat.
- apply Rabs_pos.
- apply Rlt_le, Rinv_0_lt_compat. lra.
- exact Hu.
- apply Rinv_le_contravar; assumption.
Qed.

(** [x1 / y1 - x2 / y2 = (x1 - x2) / y1 + x2 (y2 - y1) / (y1 y2)] *)
Lemma div_diff :
  forall A V wa wb x1 x2 y1 y2,
  (0 < V)%R -> (V <= y1)%R -> (V <= y2)%R ->
  (Rabs x2 <= A)%R -> (Rabs (x1 - x2) <= wa)%R -> (Rabs (y2 - y1) <= wb)%R ->
  (x1 / y1 - x2 / y2 <= wa / V + A * wb / (V * V))%R.
Proof.
intros A V wa wb x1 x2 y1 y2 HV H1 H2 Hx2 Hx Hy.
replace (x1 / y1 - x2 / y2)%R with ((x1 - x2) / y1 + x2 * (y2 - y1) / (y1 * y2))%R
  by (field; split; apply Rgt_not_eq; lra).
apply Rle_trans with (1 := Rle_abs _).
apply Rle_trans with (1 := Rabs_triang _ _).
apply Rplus_le_compat.
- apply abs_div_le; [exact Hx | exact HV |]. rewrite Rabs_pos_eq; lra.
- apply abs_div_le.
  + rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; assumption.
  + apply Rmult_lt_0_compat; exact HV.
  + rewrite Rabs_mult, !Rabs_pos_eq by lra.
    apply Rmult_le_compat; lra.
Qed.

(** ** Points and negation *)

Lemma encl_point_width :
  forall n x a,
  level_ok n -> is_finite x = true -> Dyadic.encl_point n x = Some a ->
  wid a = 0%R.
Proof.
intros n x a Hn Hx E.
destruct (encl_point_correct n x Hn Hx) as (c' & E' & _ & _ & Vlo & Vhi).
rewrite E in E'. injection E' as <-.
unfold wid. rewrite Vlo, Vhi. ring.
Qed.

Lemma encl_point_amax :
  forall n x a,
  level_ok n -> is_finite x = true -> Dyadic.encl_point n x = Some a ->
  amax a = Rabs (B2R x).
Proof.
intros n x a Hn Hx E.
destruct (encl_point_correct n x Hn Hx) as (c' & E' & _ & _ & Vlo & Vhi).
rewrite E in E'. injection E' as <-.
unfold amax. rewrite Vlo, Vhi. apply Rmax_left, Rle_refl.
Qed.

Lemma encl_neg_width :
  forall n a,
  level_ok n -> encl_ok n a -> encl_small a ->
  wid (Dyadic.encl_neg n a) = wid a.
Proof.
intros n a Hn Ha Sa.
destruct (encl_neg_correct n a Hn Ha Sa) as (_ & _ & Vlo & Vhi & _).
unfold wid. rewrite Vlo, Vhi. ring.
Qed.

Lemma encl_neg_amax :
  forall n a,
  level_ok n -> encl_ok n a -> encl_small a ->
  amax (Dyadic.encl_neg n a) = amax a.
Proof.
intros n a Hn Ha Sa.
destruct (encl_neg_correct n a Hn Ha Sa) as (_ & _ & Vlo & Vhi & _).
unfold amax. rewrite Vlo, Vhi, !Rabs_Ropp. apply Rmax_comm.
Qed.

(** ** Sums and differences *)

Lemma encl_add_width_amax :
  forall n a b c,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  Dyadic.encl_add n a b = Some c ->
  (wid c <= wid a + wid b + 2 * (amax a + amax b) * eps n)%R.
Proof.
intros n a b c Hn Ha Hb Sa Sb E.
destruct (encl_add_correct n a b Hn Ha Hb Sa Sb) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
destruct (amax_bounds a). destruct (amax_bounds b).
pose proof (encl_lo_le_hi n a Ha). pose proof (encl_lo_le_hi n b Hb).
assert (Kl : (Rabs (lo_R a + lo_R b) <= amax a + amax b)%R) by (apply Rabs_le; lra).
assert (Kh : (Rabs (hi_R a + hi_R b) <= amax a + amax b)%R) by (apply Rabs_le; lra).
pose proof (wid_round n _ _ _ _ Hn Vlo Vhi Kl Kh) as W.
unfold wid in *. lra.
Qed.

Lemma encl_add_amax :
  forall n a b c,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  Dyadic.encl_add n a b = Some c ->
  (amax c <= (amax a + amax b) * (1 + eps n))%R.
Proof.
intros n a b c Hn Ha Hb Sa Sb E.
destruct (encl_add_correct n a b Hn Ha Hb Sa Sb) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
destruct (amax_bounds a). destruct (amax_bounds b).
pose proof (encl_lo_le_hi n a Ha). pose proof (encl_lo_le_hi n b Hb).
apply (amax_round n _ _ _ _ Hn Vlo Vhi); apply Rabs_le; lra.
Qed.

Lemma encl_sub_width_amax :
  forall n a b c,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  Dyadic.encl_sub n a b = Some c ->
  (wid c <= wid a + wid b + 2 * (amax a + amax b) * eps n)%R.
Proof.
intros n a b c Hn Ha Hb Sa Sb E.
destruct (encl_sub_correct n a b Hn Ha Hb Sa Sb) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
destruct (amax_bounds a). destruct (amax_bounds b).
pose proof (encl_lo_le_hi n a Ha). pose proof (encl_lo_le_hi n b Hb).
assert (Kl : (Rabs (lo_R a - hi_R b) <= amax a + amax b)%R) by (apply Rabs_le; lra).
assert (Kh : (Rabs (hi_R a - lo_R b) <= amax a + amax b)%R) by (apply Rabs_le; lra).
pose proof (wid_round n _ _ _ _ Hn Vlo Vhi Kl Kh) as W.
unfold wid in *. lra.
Qed.

Lemma encl_sub_amax :
  forall n a b c,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  Dyadic.encl_sub n a b = Some c ->
  (amax c <= (amax a + amax b) * (1 + eps n))%R.
Proof.
intros n a b c Hn Ha Hb Sa Sb E.
destruct (encl_sub_correct n a b Hn Ha Hb Sa Sb) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
destruct (amax_bounds a). destruct (amax_bounds b).
pose proof (encl_lo_le_hi n a Ha). pose proof (encl_lo_le_hi n b Hb).
apply (amax_round n _ _ _ _ Hn Vlo Vhi); apply Rabs_le; lra.
Qed.

(** ** Products and quotients *)

(** The bounds of the product are [RD m] and [RU M] for corners [m = x2 y2]
    and [M = x1 y1] ([corners_of]), so [M - m <= amax a wid b + wid a amax
    b] ([mul_diff]), and [|m|, |M| <= amax a amax b]. *)
Lemma encl_mul_width :
  forall n a b c,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  Dyadic.encl_mul n a b = Some c ->
  (wid c <= wid a * amax b + amax a * wid b + 2 * (amax a * amax b) * eps n)%R.
Proof.
intros n a b c Hn Ha Hb Sa Sb E.
destruct (encl_mul_correct n a b Hn Ha Hb Sa Sb) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
pose proof (encl_lo_le_hi n a Ha) as Hla. pose proof (encl_lo_le_hi n b Hb) as Hlb.
destruct (corners_of Rmult _ _ _ _ Hla Hlb _ (or_introl eq_refl))
  as (x2 & y2 & Hx2 & Hy2 & Em).
destruct (corners_of Rmult _ _ _ _ Hla Hlb _ (or_intror eq_refl))
  as (x1 & y1 & Hx1 & Hy1 & EM).
rewrite Em in Vlo. rewrite EM in Vhi.
assert (K : forall x y, (lo_R a <= x <= hi_R a)%R -> (lo_R b <= y <= hi_R b)%R ->
  (Rabs (x * y) <= amax a * amax b)%R).
{ intros x y Hx Hy. rewrite Rabs_mult.
  apply Rmult_le_compat; try apply Rabs_pos; apply amax_has; assumption. }
pose proof (wid_round n _ _ _ _ Hn Vlo Vhi (K x2 y2 Hx2 Hy2) (K x1 y1 Hx1 Hy1)) as W.
pose proof (mul_diff (amax a) (amax b) (wid a) (wid b) x1 x2 y1 y2
  (amax_has a x1 Hx1) (amax_has b y2 Hy2) (wid_has a x1 x2 Hx1 Hx2) (wid_has b y1 y2 Hy1 Hy2)).
lra.
Qed.

Lemma encl_mul_amax :
  forall n a b c,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  Dyadic.encl_mul n a b = Some c ->
  (amax c <= amax a * amax b * (1 + eps n))%R.
Proof.
intros n a b c Hn Ha Hb Sa Sb E.
destruct (encl_mul_correct n a b Hn Ha Hb Sa Sb) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
pose proof (encl_lo_le_hi n a Ha) as Hla. pose proof (encl_lo_le_hi n b Hb) as Hlb.
destruct (corners_of Rmult _ _ _ _ Hla Hlb _ (or_introl eq_refl))
  as (x2 & y2 & Hx2 & Hy2 & Em).
destruct (corners_of Rmult _ _ _ _ Hla Hlb _ (or_intror eq_refl))
  as (x1 & y1 & Hx1 & Hy1 & EM).
rewrite Em in Vlo. rewrite EM in Vhi.
apply (amax_round n _ _ _ _ Hn Vlo Vhi); rewrite Rabs_mult;
  apply Rmult_le_compat; try apply Rabs_pos; apply amax_has; assumption.
Qed.

(** As [encl_mul_width], with the corners [x / y] and [|y| >= lo b > 0]
    ([div_diff]). *)
Lemma encl_div_width :
  forall n a b c,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  (0 < lo_R b)%R -> Dyadic.encl_div n a b = Some c ->
  (wid c <=
   wid a / lo_R b + amax a * wid b / (lo_R b * lo_R b) + 2 * (amax a / lo_R b) * eps n)%R.
Proof.
intros n a b c Hn Ha Hb Sa Sb Hb0 E.
destruct (encl_div_correct n a b Hn Ha Hb Sa Sb (or_introl Hb0))
  as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
pose proof (encl_lo_le_hi n a Ha) as Hla. pose proof (encl_lo_le_hi n b Hb) as Hlb.
destruct (corners_of Rdiv _ _ _ _ Hla Hlb _ (or_introl eq_refl))
  as (x2 & y2 & Hx2 & Hy2 & Em).
destruct (corners_of Rdiv _ _ _ _ Hla Hlb _ (or_intror eq_refl))
  as (x1 & y1 & Hx1 & Hy1 & EM).
rewrite Em in Vlo. rewrite EM in Vhi.
assert (K : forall x y, (lo_R a <= x <= hi_R a)%R -> (lo_R b <= y <= hi_R b)%R ->
  (Rabs (x / y) <= amax a / lo_R b)%R).
{ intros x y Hx Hy. apply abs_div_le; [apply amax_has; exact Hx | exact Hb0 |].
  rewrite Rabs_pos_eq; lra. }
pose proof (wid_round n _ _ _ _ Hn Vlo Vhi (K x2 y2 Hx2 Hy2) (K x1 y1 Hx1 Hy1)) as W.
pose proof (div_diff (amax a) (lo_R b) (wid a) (wid b) x1 x2 y1 y2 Hb0
  (proj1 Hy1) (proj1 Hy2)
  (amax_has a x2 Hx2) (wid_has a x1 x2 Hx1 Hx2) (wid_has b y2 y1 Hy2 Hy1)).
lra.
Qed.

Lemma encl_div_amax :
  forall n a b c,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  (0 < lo_R b)%R -> Dyadic.encl_div n a b = Some c ->
  (amax c <= amax a / lo_R b * (1 + eps n))%R.
Proof.
intros n a b c Hn Ha Hb Sa Sb Hb0 E.
destruct (encl_div_correct n a b Hn Ha Hb Sa Sb (or_introl Hb0))
  as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
pose proof (encl_lo_le_hi n a Ha) as Hla. pose proof (encl_lo_le_hi n b Hb) as Hlb.
destruct (corners_of Rdiv _ _ _ _ Hla Hlb _ (or_introl eq_refl))
  as (x2 & y2 & Hx2 & Hy2 & Em).
destruct (corners_of Rdiv _ _ _ _ Hla Hlb _ (or_intror eq_refl))
  as (x1 & y1 & Hx1 & Hy1 & EM).
rewrite Em in Vlo. rewrite EM in Vhi.
apply (amax_round n _ _ _ _ Hn Vlo Vhi);
  (apply abs_div_le; [apply amax_has; assumption | exact Hb0 |]);
  rewrite Rabs_pos_eq; lra.
Qed.

(** ** Square roots *)

(** [sqrt hi - sqrt lo = (hi - lo) / (sqrt lo + sqrt hi)], and the two
    roundings add at most [(sqrt lo + sqrt hi) eps <= 2 sqrt hi eps]. *)
Lemma encl_sqrt_width :
  forall n a c,
  level_ok n -> encl_ok n a -> encl_small a -> (0 <= lo_R a)%R -> (0 < hi_R a)%R ->
  Dyadic.encl_sqrt n a = Some c ->
  (wid c <= wid a / (sqrt (lo_R a) + sqrt (hi_R a)) + 2 * sqrt (hi_R a) * eps n)%R.
Proof.
intros n a c Hn Ha Sa Hl Hh E.
destruct (encl_sqrt_correct n a Hn Ha Sa (Rlt_le _ _ Hh)) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
rewrite Rmax_left in Vlo by exact Hl.
pose proof (encl_lo_le_hi n a Ha) as Hla.
pose proof (sqrt_pos (lo_R a)). pose proof (sqrt_lt_R0 _ Hh).
assert (Hs : (sqrt (lo_R a) <= sqrt (hi_R a))%R) by (apply sqrt_le_1_alt; exact Hla).
pose proof (wid_round n _ _ _ (sqrt (hi_R a)) Hn Vlo Vhi) as W.
assert (D : (sqrt (hi_R a) - sqrt (lo_R a) = wid a / (sqrt (lo_R a) + sqrt (hi_R a)))%R).
{ assert (Q : (wid a = (sqrt (hi_R a) - sqrt (lo_R a)) * (sqrt (lo_R a) + sqrt (hi_R a)))%R).
  { unfold wid. pose proof (sqrt_sqrt (lo_R a) Hl).
    pose proof (sqrt_sqrt (hi_R a) (Rlt_le _ _ Hh)). lra. }
  rewrite Q. field. apply Rgt_not_eq. lra. }
rewrite <- D. apply W; rewrite Rabs_pos_eq; lra.
Qed.

(** [encl_sqrt] returns only for [hi >= 0] ([encl_sqrt_neg]), and its
    bounds are roundings of square roots of at most [hi]. *)
Lemma encl_sqrt_amax :
  forall n a c,
  level_ok n -> encl_ok n a -> encl_small a -> Dyadic.encl_sqrt n a = Some c ->
  (amax c <= sqrt (hi_R a) * (1 + eps n))%R.
Proof.
intros n a c Hn Ha Sa E.
destruct (Rlt_le_dec (hi_R a) 0) as [Hh | Hh].
{ rewrite (encl_sqrt_neg n a Hn Ha Hh) in E. discriminate E. }
destruct (encl_sqrt_correct n a Hn Ha Sa Hh) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
pose proof (encl_lo_le_hi n a Ha) as Hla.
assert (Hs : (sqrt (Rmax (lo_R a) 0) <= sqrt (hi_R a))%R)
  by (apply sqrt_le_1_alt, Rmax_lub; assumption).
pose proof (sqrt_pos (Rmax (lo_R a) 0)). pose proof (sqrt_pos (hi_R a)).
apply (amax_round n _ _ _ _ Hn Vlo Vhi); rewrite Rabs_pos_eq; lra.
Qed.

(** ** Products and quotients by integers, and shifts *)

Lemma encl_mul_u64_width :
  forall n a k c,
  level_ok n -> encl_ok n a -> encl_small a -> 0 <= k < 2 ^ 64 ->
  Dyadic.encl_mul_u64 n a k = Some c ->
  (wid c <= IZR k * wid a + 2 * (IZR k * amax a) * eps n)%R.
Proof.
intros n a k c Hn Ha Sa Hk E.
destruct (encl_mul_u64_correct n a k Hn Ha Sa Hk) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
pose proof (encl_lo_le_hi n a Ha) as Hla.
assert (Hk0 : (0 <= IZR k)%R) by (apply IZR_le; lia).
assert (K : forall x, (lo_R a <= x <= hi_R a)%R -> (Rabs (x * IZR k) <= IZR k * amax a)%R).
{ intros x Hx. rewrite Rabs_mult, (Rabs_pos_eq (IZR k)) by exact Hk0.
  rewrite Rmult_comm. apply Rmult_le_compat_l; [exact Hk0 | apply amax_has; exact Hx]. }
pose proof (wid_round n _ _ _ _ Hn Vlo Vhi (K (lo_R a) (conj (Rle_refl _) Hla))
  (K (hi_R a) (conj Hla (Rle_refl _)))) as W.
assert (D : (hi_R a * IZR k - lo_R a * IZR k = IZR k * wid a)%R) by (unfold wid; ring).
lra.
Qed.

Lemma encl_mul_u64_amax :
  forall n a k c,
  level_ok n -> encl_ok n a -> encl_small a -> 0 <= k < 2 ^ 64 ->
  Dyadic.encl_mul_u64 n a k = Some c ->
  (amax c <= IZR k * amax a * (1 + eps n))%R.
Proof.
intros n a k c Hn Ha Sa Hk E.
destruct (encl_mul_u64_correct n a k Hn Ha Sa Hk) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
assert (Hk0 : (0 <= IZR k)%R) by (apply IZR_le; lia).
apply (amax_round n _ _ _ _ Hn Vlo Vhi);
  rewrite Rabs_mult, (Rabs_pos_eq (IZR k)) by exact Hk0;
  rewrite Rmult_comm; apply Rmult_le_compat_l; try exact Hk0.
- unfold amax. apply Rmax_l.
- unfold amax. apply Rmax_r.
Qed.

Lemma encl_div_u64_width :
  forall n a k c,
  level_ok n -> encl_ok n a -> encl_small a -> 0 < k < 2 ^ 64 ->
  Dyadic.encl_div_u64 n a k = Some c ->
  (wid c <= wid a / IZR k + 2 * (amax a / IZR k) * eps n)%R.
Proof.
intros n a k c Hn Ha Sa Hk E.
destruct (encl_div_u64_correct n a k Hn Ha Sa Hk) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
pose proof (encl_lo_le_hi n a Ha) as Hla.
assert (Hk0 : (0 < IZR k)%R) by (apply IZR_lt; lia).
assert (K : forall x, (lo_R a <= x <= hi_R a)%R -> (Rabs (x / IZR k) <= amax a / IZR k)%R).
{ intros x Hx. apply abs_div_le; [apply amax_has; exact Hx | exact Hk0 | apply Rle_abs]. }
pose proof (wid_round n _ _ _ _ Hn Vlo Vhi (K (lo_R a) (conj (Rle_refl _) Hla))
  (K (hi_R a) (conj Hla (Rle_refl _)))) as W.
assert (D : (hi_R a / IZR k - lo_R a / IZR k = wid a / IZR k)%R) by (unfold wid, Rdiv; ring).
lra.
Qed.

Lemma encl_div_u64_amax :
  forall n a k c,
  level_ok n -> encl_ok n a -> encl_small a -> 0 < k < 2 ^ 64 ->
  Dyadic.encl_div_u64 n a k = Some c ->
  (amax c <= amax a / IZR k * (1 + eps n))%R.
Proof.
intros n a k c Hn Ha Sa Hk E.
destruct (encl_div_u64_correct n a k Hn Ha Sa Hk) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
assert (Hk0 : (0 < IZR k)%R) by (apply IZR_lt; lia).
apply (amax_round n _ _ _ _ Hn Vlo Vhi);
  (apply abs_div_le; [| exact Hk0 | apply Rle_abs]).
- unfold amax. apply Rmax_l.
- unfold amax. apply Rmax_r.
Qed.

Lemma encl_shl_width :
  forall n a k c,
  level_ok n -> encl_ok n a -> encl_small a -> - 2 ^ 62 <= k <= 2 ^ 62 ->
  Dyadic.encl_shl n a k = Some c ->
  wid c = (wid a * bpow radix2 k)%R.
Proof.
intros n a k c Hn Ha Sa Hk E.
destruct (encl_shl_correct n a k Hn Ha Sa Hk) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
unfold wid. rewrite Vlo, Vhi. ring.
Qed.

Lemma encl_shl_amax :
  forall n a k c,
  level_ok n -> encl_ok n a -> encl_small a -> - 2 ^ 62 <= k <= 2 ^ 62 ->
  Dyadic.encl_shl n a k = Some c ->
  amax c = (amax a * bpow radix2 k)%R.
Proof.
intros n a k c Hn Ha Sa Hk E.
destruct (encl_shl_correct n a k Hn Ha Sa Hk) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
unfold amax. rewrite Vlo, Vhi, !Rabs_mult, (Rabs_pos_eq (bpow radix2 k)) by apply bpow_ge_0.
rewrite !(Rmult_comm _ (bpow radix2 k)). apply RmaxRmult, bpow_ge_0.
Qed.
