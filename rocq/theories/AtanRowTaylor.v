(** * The series of a row of stage 0 of atan2

    The error of the series of [atan (c + h)] in [h], cut after [h^8],
    where [AtanRowSpec.row_b] gives its coefficients ([row_truncation]),
    and of the term in [ql] of [atan (c + h + ql)] ([row_ql]). Both hold
    for every [c]. [row_poly_err] puts them together for a row of the
    table: what [atan_row] computes, without its roundings, is close to
    [atan (c + h + ql)]. *)

From Stdlib Require Import ZArith Reals Lra Lia.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model TwoSum AtanRowSpec.

Open Scope R_scope.

(** ** The coefficients *)

Lemma row_w_ge1 : forall c, 1 <= 1 + c * c.
Proof. intros c. pose proof (Rle_0_sqr c) as H. unfold Rsqr in H. lra. Qed.

(** The recursion of [row_b2], for [row_b]. *)
Lemma row_b_rec :
  forall c n, (1 + c * c) * row_b c (S (S n)) = - (2 * c * row_b c (S n) + row_b c n).
Proof.
intros c n. pose proof (row_w_ge1 c) as Hw.
assert (E : row_b c (S (S n)) = - (2 * c * row_b c (S n) + row_b c n) / (1 + c * c)).
{ unfold row_b. cbn [row_b2]. destruct (row_b2 c n). reflexivity. }
rewrite E. field. lra.
Qed.

Lemma row_b_0 : forall c, (1 + c * c) * row_b c 0 = 1.
Proof. intros c. pose proof (row_w_ge1 c). unfold row_b. cbn. field. lra. Qed.

Lemma row_b_1 : forall c, (1 + c * c) * row_b c 1 = - (2 * c * row_b c 0).
Proof. intros c. pose proof (row_w_ge1 c). unfold row_b. cbn. field. lra. Qed.

Lemma row_b_0_range : forall c, 0 < row_b c 0 <= 1.
Proof.
intros c. pose proof (row_w_ge1 c) as Hw.
change (row_b c 0) with (/ (1 + c * c)). split.
- apply Rinv_0_lt_compat. lra.
- rewrite <- Rinv_1. apply Rinv_le_contravar; lra.
Qed.

(** With [w = 1 + c^2], the quadratic form [w b_(n+1)^2 + 2 c b_(n+1) b_n
    + b_n^2] is [w^-(n+2)]: each step divides it by [w]. *)
Lemma row_b_quad :
  forall c n, (1 + c * c) * (row_b c (S n) * row_b c (S n)) + 2 * c * (row_b c (S n) * row_b c n) +
    row_b c n * row_b c n <= 1.
Proof.
intros c n. pose proof (row_w_ge1 c) as Hw.
induction n as [|n IH].
- pose proof (row_b_1 c) as E1. pose proof (row_b_0_range c) as B0.
  set (a := row_b c 0) in *. set (b := row_b c 1) in *.
  replace ((1 + c * c) * (b * b) + 2 * c * (b * a) + a * a)
    with (b * ((1 + c * c) * b + 2 * c * a) + a * a) by ring.
  rewrite E1. nra.
- pose proof (row_b_rec c n) as E.
  set (a := row_b c n) in *. set (b := row_b c (S n)) in *. set (d := row_b c (S (S n))) in *.
  assert (H : (1 + c * c) * ((1 + c * c) * (d * d) + 2 * c * (d * b) + b * b) =
    (1 + c * c) * (b * b) + 2 * c * (b * a) + a * a).
  { transitivity (((1 + c * c) * d) * ((1 + c * c) * d) + 2 * c * b * ((1 + c * c) * d) +
      (1 + c * c) * (b * b)); [ring |]. rewrite E. ring. }
  set (q := (1 + c * c) * (d * d) + 2 * c * (d * b) + b * b) in *.
  destruct (Rle_or_lt q 1) as [L|L]; [exact L | nra].
Qed.

Lemma row_b_le1 : forall c n, Rabs (row_b c n) <= 1.
Proof.
intros c [|n].
- pose proof (row_b_0_range c). apply Rabs_le. lra.
- pose proof (row_b_quad c n) as Q.
  set (a := row_b c n) in *. set (b := row_b c (S n)) in *.
  pose proof (Rle_0_sqr (c * b + a)) as S. unfold Rsqr in S.
  assert (b * b <= 1) by nra. apply Rabs_le. nra.
Qed.

Lemma row_b_1_le : forall c, Rabs (row_b c 1) <= 2 * Rabs c.
Proof.
intros c. pose proof (row_w_ge1 c) as Hw. pose proof (row_b_0_range c) as B0.
assert (E : row_b c 1 = - (2 * c * (row_b c 0 * row_b c 0))).
{ unfold row_b. cbn. field. lra. }
rewrite E, Rabs_Ropp, !Rabs_mult, (Rabs_pos_eq 2), (Rabs_pos_eq (row_b c 0)) by lra.
pose proof (Rabs_pos c). assert (row_b c 0 * row_b c 0 <= 1) by nra. nra.
Qed.

(** ** The remainder of the series *)

Section Series.

Variable c : R.

Local Notation b := (row_b c).

(** The series, cut after [h^8], its derivative, and its difference from
    [atan (c + h) - atan c]. *)
Local Definition row_ser (h : R) : R :=
  b 0%nat * h + b 1%nat / 2 * h ^ 2 + b 2%nat / 3 * h ^ 3 + b 3%nat / 4 * h ^ 4
  + b 4%nat / 5 * h ^ 5 + b 5%nat / 6 * h ^ 6 + b 6%nat / 7 * h ^ 7 + b 7%nat / 8 * h ^ 8.

Local Definition row_ser' (h : R) : R :=
  b 0%nat + b 1%nat * h + b 2%nat * h ^ 2 + b 3%nat * h ^ 3 + b 4%nat * h ^ 4
  + b 5%nat * h ^ 5 + b 6%nat * h ^ 6 + b 7%nat * h ^ 7.

Local Definition row_rem (h : R) : R := atan (c + h) - atan c - row_ser h.

(** The numerator of the derivative of [- row_rem], over [1 + (c + h)^2]. *)
Local Definition row_num (h : R) : R :=
  (2 * c * b 7%nat + b 6%nat) * h ^ 8 + b 7%nat * h ^ 9.

(** By [row_b_rec], [row_ser' h (1 + (c + h)^2)] telescopes. *)
Local Lemma row_telescopes : forall h, row_ser' h * (1 + (c + h) ^ 2) = 1 + row_num h.
Proof.
intros h. unfold row_ser', row_num.
transitivity ((1 + c * c) * b 0%nat + ((1 + c * c) * b 1%nat + 2 * c * b 0%nat) * h
  + ((1 + c * c) * b 2%nat + 2 * c * b 1%nat + b 0%nat) * h ^ 2
  + ((1 + c * c) * b 3%nat + 2 * c * b 2%nat + b 1%nat) * h ^ 3
  + ((1 + c * c) * b 4%nat + 2 * c * b 3%nat + b 2%nat) * h ^ 4
  + ((1 + c * c) * b 5%nat + 2 * c * b 4%nat + b 3%nat) * h ^ 5
  + ((1 + c * c) * b 6%nat + 2 * c * b 5%nat + b 4%nat) * h ^ 6
  + ((1 + c * c) * b 7%nat + 2 * c * b 6%nat + b 5%nat) * h ^ 7
  + ((2 * c * b 7%nat + b 6%nat) * h ^ 8 + b 7%nat * h ^ 9)); [ring |].
rewrite row_b_0, row_b_1, !row_b_rec. ring.
Qed.

Local Lemma row_rem_deriv :
  forall h, derivable_pt_lim row_rem h (- row_num h / (1 + (c + h) ^ 2)).
Proof.
intros h.
assert (Hd : 0 < 1 + (c + h) ^ 2) by (pose proof (pow2_ge_0 (c + h)); lra).
replace (- row_num h / (1 + (c + h) ^ 2))
  with ((/ (1 + (c + h) ^ 2) * (0 + 1) - 0) - row_ser' h).
2: { replace (row_ser' h) with ((1 + row_num h) / (1 + (c + h) ^ 2))
       by (rewrite <- row_telescopes; field; lra). field. lra. }
unfold row_rem.
change (derivable_pt_lim ((comp atan (fct_cte c + id) - fct_cte (atan c)) - row_ser)%F h
  ((/ (1 + (c + h) ^ 2) * (0 + 1) - 0) - row_ser' h)).
apply derivable_pt_lim_minus.
- apply derivable_pt_lim_minus; [|apply derivable_pt_lim_const].
  apply derivable_pt_lim_comp.
  + apply derivable_pt_lim_plus; [apply derivable_pt_lim_const | apply derivable_pt_lim_id].
  + unfold plus_fct, fct_cte, id. apply derivable_pt_lim_atan.
- unfold row_ser'.
  replace (b 0%nat + b 1%nat * h + b 2%nat * h ^ 2 + b 3%nat * h ^ 3 + b 4%nat * h ^ 4
      + b 5%nat * h ^ 5 + b 6%nat * h ^ 6 + b 7%nat * h ^ 7)
    with (b 0%nat * (INR 1 * h ^ 0) + b 1%nat / 2 * (INR 2 * h ^ 1)
      + b 2%nat / 3 * (INR 3 * h ^ 2) + b 3%nat / 4 * (INR 4 * h ^ 3)
      + b 4%nat / 5 * (INR 5 * h ^ 4) + b 5%nat / 6 * (INR 6 * h ^ 5)
      + b 6%nat / 7 * (INR 7 * h ^ 6) + b 7%nat / 8 * (INR 8 * h ^ 7)) by (simpl; field).
  apply (derivable_pt_lim_ext
    (mult_real_fct (b 0%nat) (fun x => x ^ 1) + mult_real_fct (b 1%nat / 2) (fun x => x ^ 2)
     + mult_real_fct (b 2%nat / 3) (fun x => x ^ 3) + mult_real_fct (b 3%nat / 4) (fun x => x ^ 4)
     + mult_real_fct (b 4%nat / 5) (fun x => x ^ 5) + mult_real_fct (b 5%nat / 6) (fun x => x ^ 6)
     + mult_real_fct (b 6%nat / 7) (fun x => x ^ 7)
     + mult_real_fct (b 7%nat / 8) (fun x => x ^ 8))%F).
  { intros x. unfold plus_fct, mult_real_fct, row_ser. ring. }
  repeat apply derivable_pt_lim_plus; apply derivable_pt_lim_scal;
    match goal with |- derivable_pt_lim (fun x => x ^ ?n) _ _ =>
      apply (derivable_pt_lim_pow h n) end.
Qed.

Local Notation K := (Rabs (2 * c * b 7%nat + b 6%nat) + Rabs (b 7%nat)).

Local Lemma row_rem_deriv_bound :
  forall h, -1 <= h <= 1 -> Rabs (- row_num h / (1 + (c + h) ^ 2)) <= K * h ^ 8.
Proof.
intros h Hh.
assert (Hd : 1 <= 1 + (c + h) ^ 2) by (pose proof (pow2_ge_0 (c + h)); lra).
assert (H8 : 0 <= h ^ 8) by (replace (h ^ 8) with ((h ^ 4) ^ 2) by ring; apply pow2_ge_0).
unfold Rdiv.
rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq (/ _)) by (left; apply Rinv_0_lt_compat; lra).
apply Rle_trans with (Rabs (row_num h) * 1).
{ apply Rmult_le_compat_l; [apply Rabs_pos |]. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
rewrite Rmult_1_r.
replace (row_num h) with (((2 * c * b 7%nat + b 6%nat) + b 7%nat * h) * h ^ 8)
  by (unfold row_num; ring).
rewrite Rabs_mult, (Rabs_pos_eq (h ^ 8)) by exact H8.
apply Rmult_le_compat_r; [exact H8 |].
apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_mult.
assert (Rabs h <= 1) by (apply Rabs_le; lra). pose proof (Rabs_pos (b 7%nat)). nra.
Qed.

(** [|row_rem'| <= K h^8] and [row_rem 0 = 0] give [|row_rem h| <= K / 9
    |h|^9], as [K / 9 h^9 + s row_rem h] increases for [s = 1] and [s =
    -1]. *)
Local Lemma row_rem_mono :
  forall s x y, s = 1 \/ s = -1 -> -1 <= x -> x <= y -> y <= 1 ->
  K / 9 * x ^ 9 + s * row_rem x <= K / 9 * y ^ 9 + s * row_rem y.
Proof.
intros s x y Hs Hx Hxy Hy. destruct (Req_dec x y) as [->|N]; [lra|].
set (g := fun y => K / 9 * y ^ 9 + s * row_rem y).
set (g' := fun x => K / 9 * (INR 9 * x ^ 8) + s * (- row_num x / (1 + (c + x) ^ 2))).
destruct (MVT_cor2 g g' x y ltac:(lra)) as (z & Hz & Hr).
{ intros z _.
  apply (derivable_pt_lim_plus (mult_real_fct (K / 9) (fun y => y ^ 9)) (mult_real_fct s row_rem)).
  - apply derivable_pt_lim_scal. apply (derivable_pt_lim_pow z 9).
  - apply derivable_pt_lim_scal. apply row_rem_deriv. }
assert (0 <= g' z).
{ unfold g'. pose proof (row_rem_deriv_bound z ltac:(lra)) as B. apply Rabs_le_inv in B.
  replace (K / 9 * (INR 9 * z ^ 8)) with (K * z ^ 8) by (simpl; field).
  destruct Hs as [-> | ->]; lra. }
change (g x <= g y). nra.
Qed.

End Series.

Theorem row_truncation :
  forall c h, -1 <= h <= 1 ->
  Rabs (atan (c + h) - atan c -
        (row_b c 0 * h + row_b c 1 / 2 * h ^ 2 + row_b c 2 / 3 * h ^ 3 + row_b c 3 / 4 * h ^ 4
         + row_b c 4 / 5 * h ^ 5 + row_b c 5 / 6 * h ^ 6 + row_b c 6 / 7 * h ^ 7
         + row_b c 7 / 8 * h ^ 8))
    <= (Rabs (2 * c * row_b c 7 + row_b c 6) + Rabs (row_b c 7)) / 9 * Rabs h ^ 9.
Proof.
intros c h Hh.
change (Rabs (row_rem c h) <= (Rabs (2 * c * row_b c 7 + row_b c 6) + Rabs (row_b c 7)) / 9 *
  Rabs h ^ 9).
assert (F0 : row_rem c 0 = 0) by (unfold row_rem, row_ser; rewrite Rplus_0_r; ring).
assert (S1 : 1 = 1 \/ 1 = -1) by (left; reflexivity).
assert (S2 : -1 = 1 \/ -1 = -1) by (right; reflexivity).
destruct (Rle_dec 0 h) as [P0|N0].
- rewrite (Rabs_pos_eq h) by exact P0.
  pose proof (row_rem_mono c _ 0 h S1 ltac:(lra) P0 ltac:(lra)) as A.
  pose proof (row_rem_mono c _ 0 h S2 ltac:(lra) P0 ltac:(lra)) as B.
  rewrite F0, (pow_i 9) in A, B by lia. apply Rabs_le. lra.
- rewrite (Rabs_left h) by lra.
  pose proof (row_rem_mono c _ h 0 S1 ltac:(lra) ltac:(lra) ltac:(lra)) as A.
  pose proof (row_rem_mono c _ h 0 S2 ltac:(lra) ltac:(lra) ltac:(lra)) as B.
  rewrite F0, (pow_i 9) in A, B by lia.
  replace ((- h) ^ 9) with (- h ^ 9) by ring. apply Rabs_le. lra.
Qed.

(** ** The term in [ql] *)

(** For [x = c + t], [(1 + x^2) (b_0 + b_1 t) = 1 + (b_0 + 2 c b_1) t^2 +
    b_1 t^3], where [|b_0 + 2 c b_1| = |1 - 3 c^2| / (1 + c^2)^2 <= 1]. *)
Local Lemma row_slope :
  forall c t, Rabs (/ (1 + (c + t) ^ 2) - (row_b c 0 + row_b c 1 * t)) <= Rabs t ^ 2 + Rabs t ^ 3.
Proof.
intros c t. pose proof (row_w_ge1 c) as Hw.
assert (Hd : 1 <= 1 + (c + t) ^ 2) by (pose proof (pow2_ge_0 (c + t)); lra).
assert (B : Rabs (row_b c 0 + 2 * c * row_b c 1) <= 1).
{ pose proof (row_b_rec c 0) as E2.
  replace (row_b c 0 + 2 * c * row_b c 1) with ((1 - 3 * (c * c)) / ((1 + c * c) * (1 + c * c)))
    by (unfold row_b; cbn; field; lra).
  assert (P : 1 <= (1 + c * c) * (1 + c * c)) by nra.
  assert (C0 : 0 <= c * c) by lra.
  apply Rabs_le. split.
  - apply Rmult_le_reg_r with ((1 + c * c) * (1 + c * c)); [lra |].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. nra.
  - apply Rmult_le_reg_r with ((1 + c * c) * (1 + c * c)); [lra |].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. nra. }
replace (/ (1 + (c + t) ^ 2) - (row_b c 0 + row_b c 1 * t))
  with (- ((row_b c 0 + 2 * c * row_b c 1) * t ^ 2 + row_b c 1 * t ^ 3) * / (1 + (c + t) ^ 2)).
2: { pose proof (row_b_0 c) as E0. pose proof (row_b_1 c) as E1.
     assert (E : (row_b c 0 + row_b c 1 * t) * (1 + (c + t) ^ 2) =
       1 + ((row_b c 0 + 2 * c * row_b c 1) * t ^ 2 + row_b c 1 * t ^ 3)).
     { transitivity ((1 + c * c) * row_b c 0 + ((1 + c * c) * row_b c 1 + 2 * c * row_b c 0) * t +
         ((row_b c 0 + 2 * c * row_b c 1) * t ^ 2 + row_b c 1 * t ^ 3)); [ring |].
       rewrite E0, E1. ring. }
     apply Rmult_eq_reg_r with (1 + (c + t) ^ 2); [| lra].
     rewrite Rmult_assoc, Rinv_l, Rmult_minus_distr_r, Rinv_l, E by lra. ring. }
rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq (/ _)) by (left; apply Rinv_0_lt_compat; lra).
rewrite <- (Rmult_1_r (Rabs t ^ 2 + Rabs t ^ 3)).
apply Rmult_le_compat; [apply Rabs_pos | left; apply Rinv_0_lt_compat; lra | |
  rewrite <- Rinv_1; apply Rinv_le_contravar; lra].
apply Rle_trans with (1 := Rabs_triang _ _). rewrite !Rabs_mult, <- !RPow_abs.
pose proof (row_b_le1 c 1) as B1.
pose proof (pow_le (Rabs t) 2 (Rabs_pos t)). pose proof (pow_le (Rabs t) 3 (Rabs_pos t)). nra.
Qed.

(** [atan (c + h + ql) - atan (c + h)] is [ql / (1 + x^2)] for some [x]
    between [c + h] and [c + h + ql]. *)
Lemma row_ql :
  forall c h ql,
  Rabs (atan (c + h + ql) - atan (c + h) - ql * (row_b c 0 + row_b c 1 * h))
    <= Rabs ql * ((Rabs h + Rabs ql) ^ 2 + (Rabs h + Rabs ql) ^ 3 + Rabs ql).
Proof.
intros c h ql.
set (s := row_b c 0 + row_b c 1 * h).
set (g := fun t => atan (c + t) - s * t).
destruct (MVT_abs g (fun t => / (1 + (c + t) ^ 2) - s) h (h + ql)) as (t & E & Ht).
{ intros t _.
  replace (/ (1 + (c + t) ^ 2) - s) with (/ (1 + (c + t) ^ 2) * (0 + 1) - s * 1) by ring.
  apply (derivable_pt_lim_minus (comp atan (fct_cte c + id)) (mult_real_fct s id)).
  - apply derivable_pt_lim_comp.
    + apply derivable_pt_lim_plus; [apply derivable_pt_lim_const | apply derivable_pt_lim_id].
    + unfold plus_fct, fct_cte, id. apply derivable_pt_lim_atan.
  - apply derivable_pt_lim_scal, derivable_pt_lim_id. }
replace (g (h + ql) - g h) with (atan (c + h + ql) - atan (c + h) - ql * s) in E
  by (unfold g; replace (c + (h + ql)) with (c + h + ql) by ring; ring).
replace (h + ql - h) with ql in E by ring.
rewrite E, Rmult_comm. apply Rmult_le_compat_l; [apply Rabs_pos |].
(* [|t - h| <= |ql|]. *)
assert (D : Rabs (t - h) <= Rabs ql).
{ revert Ht. unfold Rmin, Rmax, Rabs.
  destruct (Rle_dec h (h + ql)), (Rcase_abs (t - h)), (Rcase_abs ql); lra. }
assert (T : Rabs t <= Rabs h + Rabs ql).
{ replace t with (h + (t - h)) by ring. apply Rle_trans with (1 := Rabs_triang _ _). lra. }
replace (/ (1 + (c + t) ^ 2) - s)
  with (/ (1 + (c + t) ^ 2) - (row_b c 0 + row_b c 1 * t) + row_b c 1 * (t - h))
  by (unfold s; ring).
apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat.
- apply Rle_trans with (1 := row_slope c t).
  apply Rplus_le_compat; apply pow_incr; (split; [apply Rabs_pos | exact T]).
- rewrite Rabs_mult. pose proof (row_b_le1 c 1). pose proof (Rabs_pos (row_b c 1)).
  pose proof (Rabs_pos (t - h)). nra.
Qed.

(** ** A row without its roundings *)

(** [tail] and [low] of [atan_row_at] without their roundings, for the
    coefficients [k]. *)
Definition row_tail (k : nat -> R) (h : R) : R :=
  k 4%nat + h * k 5%nat + h * h * (k 6%nat + h * k 7%nat + h * h * (k 8%nat + h * k 9%nat +
    h * h * k 10%nat)).

Definition row_low (k : nat -> R) (e1 h ql : R) : R :=
  e1 + (h * k 3%nat + ql * k 2%nat) + h * (h * row_tail k h + k 4%nat * (ql + ql)).

Local Lemma row_term :
  forall h d m D, Rabs d <= D -> Rabs (h ^ m * d) <= Rabs h ^ m * D.
Proof.
intros h d m D H. rewrite Rabs_mult, <- RPow_abs.
apply Rmult_le_compat_l; [apply pow_le, Rabs_pos | exact H].
Qed.

(** What the row [i] computes without its roundings, against [atan (c + h
    + ql)] for [c = i / 128]. In this order, the parts of the bound come
    from [k(0) + k(1)] and [k(2) + k(3)], from the other coefficients,
    from [row_truncation], and from [ql]: [row_ql], and the [k(3)] that
    the product by [ql] leaves out. *)
Lemma row_poly_err :
  forall i h ql, row_table_ok i -> Rabs h <= / 256 -> Rabs ql <= bpow radix2 (-51) ->
  let c := IZR i / 128 in
  let k := row_k i in
  Rabs (k 0%nat + h * k 2%nat + (k 1%nat + row_low k 0 h ql) - atan (c + h + ql))
    <= bpow radix2 (-103) + bpow radix2 (-53) * (Rabs c * h ^ 2 + Rabs h ^ 3)
       + 7 / 45 * Rabs h ^ 9 + Rabs ql * (129 * bpow radix2 (-23) + Rabs (k 3%nat)).
Proof.
intros i h ql (_ & T0 & T2 & Tn & TK) Hh Hql c k. fold c in T0, T2, Tn, TK.
fold k in T0, T2, Tn.
pose proof (row_b_1_le c) as B1.
assert (D : forall n, (1 <= n <= 7)%nat -> Rabs (k (n + 3)%nat - row_b c n / INR (n + 1)) <=
  bpow radix2 (-53) * (Rabs (row_b c n) / INR (n + 1))).
{ intros n Hn. apply Rle_trans with (1 := Tn n Hn). right. f_equal.
  unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ _)); [reflexivity |].
  left. apply Rinv_0_lt_compat, lt_0_INR. lia. }
pose proof (D 1%nat ltac:(lia)) as D1. pose proof (D 2%nat ltac:(lia)) as D2.
pose proof (D 3%nat ltac:(lia)) as D3. pose proof (D 4%nat ltac:(lia)) as D4.
pose proof (D 5%nat ltac:(lia)) as D5. pose proof (D 6%nat ltac:(lia)) as D6.
pose proof (D 7%nat ltac:(lia)) as D7.
clear D Tn. cbn [Nat.add INR] in D1, D2, D3, D4, D5, D6, D7.
pose proof (row_truncation c h ltac:(apply Rabs_le_inv in Hh; lra)) as TR.
pose proof (row_ql c h ql) as QL.
pose proof (row_b_le1 c 1) as L1. pose proof (row_b_le1 c 2) as L2.
pose proof (row_b_le1 c 3) as L3. pose proof (row_b_le1 c 4) as L4.
pose proof (row_b_le1 c 5) as L5. pose proof (row_b_le1 c 6) as L6.
pose proof (row_b_le1 c 7) as L7.
set (d0 := k 0%nat + k 1%nat - atan c) in *.
set (d2 := k 2%nat + k 3%nat - row_b c 0) in *.
set (d4 := k 4%nat - row_b c 1 / (1 + 1)) in *.
set (d5 := k 5%nat - row_b c 2 / (1 + 1 + 1)) in *.
set (d6 := k 6%nat - row_b c 3 / (1 + 1 + 1 + 1)) in *.
set (d7 := k 7%nat - row_b c 4 / (1 + 1 + 1 + 1 + 1)) in *.
set (d8 := k 8%nat - row_b c 5 / (1 + 1 + 1 + 1 + 1 + 1)) in *.
set (d9 := k 9%nat - row_b c 6 / (1 + 1 + 1 + 1 + 1 + 1 + 1)) in *.
set (d10 := k 10%nat - row_b c 7 / (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) in *.
match type of TR with Rabs ?x <= _ => set (tr := x) in * end.
match type of QL with Rabs ?x <= _ => set (qr := x) in * end.
replace (k 0%nat + h * k 2%nat + (k 1%nat + row_low k 0 h ql) - atan (c + h + ql))
  with (d0 + h ^ 1 * d2 + h ^ 2 * d4 + (h ^ 3 * d5 + h ^ 4 * d6 + h ^ 5 * d7 + h ^ 6 * d8
    + h ^ 7 * d9 + h ^ 8 * d10) - tr - qr + ql ^ 1 * (d2 - k 3%nat + 2 * h * d4))
  by (unfold d0, d2, d4, d5, d6, d7, d8, d9, d10, tr, qr, row_low, row_tail; field).
clearbody d0 d2 d4 d5 d6 d7 d8 d9 d10 tr qr.
(* The powers of [|h|]. *)
set (H := Rabs h) in *. set (Q := Rabs ql) in *.
assert (H0 : 0 <= H) by apply Rabs_pos. assert (Q0 : 0 <= Q) by apply Rabs_pos.
pose proof (Rabs_pos (k 3%nat)) as K3.
assert (EH2 : h ^ 2 = H ^ 2) by (unfold H; rewrite pow2_abs; reflexivity).
assert (P3 : 0 <= H ^ 3) by (apply pow_le; exact H0).
assert (PS : forall m, 0 <= H ^ (3 + S m) <= / 256 * H ^ 3).
{ intros m. split; [apply pow_le; exact H0 |].
  rewrite pow_add, Rmult_comm. apply Rmult_le_compat_r; [exact P3 |].
  cbn [pow]. rewrite <- (Rmult_1_r (/ 256)).
  apply Rmult_le_compat; [exact H0 | apply pow_le; exact H0 | exact Hh |].
  rewrite <- (pow1 m). apply pow_incr. lra. }
pose proof (PS 0%nat) as P4. pose proof (PS 1%nat) as P5. pose proof (PS 2%nat) as P6.
pose proof (PS 3%nat) as P7. pose proof (PS 4%nat) as P8. clear PS. cbn [Nat.add] in *.
(* The constants that the bounds compare. *)
set (e := bpow radix2 (-53)) in *.
assert (C : 0 < e /\ e <= bpow radix2 (-53) /\ bpow radix2 (-104) * 2 = bpow radix2 (-103) /\
  0 < bpow radix2 (-104) <= bpow radix2 (-53) /\ bpow radix2 (-53) <= / 9007199254740992 /\
  bpow radix2 (-51) <= / 2251799813685248 /\ bpow radix2 (-23) = / 8388608).
{ unfold e. cbn [bpow radix_val radix2]. lra. }
destruct C as (C0 & C1 & C2 & C3 & C4 & C5 & C6).
(* One term at a time. *)
assert (U2 : Rabs (h ^ 1 * d2) <= / 256 * bpow radix2 (-104)).
{ apply Rle_trans with (1 := row_term h d2 1 _ T2). fold H. rewrite pow_1.
  apply Rmult_le_compat_r; lra. }
assert (U4 : Rabs (h ^ 2 * d4) <= e * (Rabs c * h ^ 2)).
{ apply Rle_trans with (1 := row_term h d4 2 _ D1). rewrite EH2. fold H.
  replace (e * (Rabs c * H ^ 2)) with (H ^ 2 * (e * Rabs c)) by ring.
  apply Rmult_le_compat_l; [apply pow_le; exact H0 |]. apply Rmult_le_compat_l; lra. }
assert (U5 : Rabs (h ^ 3 * d5) <= / 3 * (e * H ^ 3)).
{ apply Rle_trans with (1 := row_term h d5 3 _ D2). fold H.
  replace (/ 3 * (e * H ^ 3)) with (H ^ 3 * (e * / 3)) by ring.
  apply Rmult_le_compat_l; [exact P3 |]. apply Rmult_le_compat_l; lra. }
assert (US : forall m d x n, 0 <= H ^ m <= / 256 * H ^ 3 -> Rabs d <= e * (x / n) -> x <= 1 ->
  1 <= n -> Rabs (h ^ m * d) <= / 256 * (e * H ^ 3)).
{ intros m d x n P Hd Hx Hn. apply Rle_trans with (H ^ m * e).
  - apply row_term, Rle_trans with (1 := Hd). rewrite <- (Rmult_1_r e) at 2.
    apply Rmult_le_compat_l; [lra |]. apply Rmult_le_reg_r with n; [lra |].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra.
  - replace (/ 256 * (e * H ^ 3)) with (/ 256 * H ^ 3 * e) by ring.
    apply Rmult_le_compat_r; lra. }
pose proof (US 4%nat d6 _ _ P4 D3 L3 ltac:(lra)) as U6.
pose proof (US 5%nat d7 _ _ P5 D4 L4 ltac:(lra)) as U7.
pose proof (US 6%nat d8 _ _ P6 D5 L5 ltac:(lra)) as U8.
pose proof (US 7%nat d9 _ _ P7 D6 L6 ltac:(lra)) as U9.
pose proof (US 8%nat d10 _ _ P8 D7 L7 ltac:(lra)) as U10.
assert (UT : Rabs tr <= 7 / 45 * H ^ 9).
{ apply Rle_trans with (1 := TR). apply Rmult_le_compat_r; [apply pow_le; exact H0 | lra]. }
assert (UQ : Rabs qr + Rabs (ql ^ 1 * (d2 - k 3%nat + 2 * h * d4)) <=
  Q * (129 * bpow radix2 (-23) + Rabs (k 3%nat))).
{ assert (V : Rabs (d2 - k 3%nat + 2 * h * d4) <= bpow radix2 (-104) + Rabs (k 3%nat) + / 128 * e).
  { apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat.
    - apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra.
    - rewrite !Rabs_mult, (Rabs_pos_eq 2) by lra. fold H.
      apply Rmult_le_compat; [lra | apply Rabs_pos | lra |].
      apply Rle_trans with (1 := D1). rewrite <- (Rmult_1_r e) at 2.
      apply Rmult_le_compat_l; lra. }
  assert (M : 0 <= H + Q <= / 256 + / 2251799813685248) by lra.
  pose proof (pow_incr _ _ 2 M) as M2. pose proof (pow_incr _ _ 3 M) as M3.
  assert (W : (H + Q) ^ 2 + (H + Q) ^ 3 + Q +
    (bpow radix2 (-104) + Rabs (k 3%nat) + / 128 * e) <=
    129 * bpow radix2 (-23) + Rabs (k 3%nat)) by lra.
  apply Rle_trans with (Q * ((H + Q) ^ 2 + (H + Q) ^ 3 + Q) +
    Q ^ 1 * (bpow radix2 (-104) + Rabs (k 3%nat) + / 128 * e)).
  - apply Rplus_le_compat; [exact QL | apply row_term; exact V].
  - rewrite pow_1, <- Rmult_plus_distr_l. apply Rmult_le_compat_l; [exact Q0 | exact W]. }
assert (P3e : 0 <= e * H ^ 3) by (apply Rmult_le_pos; lra).
rewrite (Rmult_plus_distr_l e).
clear - T0 U2 U4 U5 U6 U7 U8 U9 U10 UT UQ P3e C2 C3.
apply Rabs_le_inv in T0, U2, U4, U5, U6, U7, U8, U9, U10, UT.
match type of UQ with Rabs ?x + Rabs ?y <= _ =>
  pose proof (Rle_abs x); pose proof (Rle_abs (- x)); pose proof (Rle_abs y);
  pose proof (Rle_abs (- y)); rewrite !Rabs_Ropp in * end.
apply Rabs_le. split; lra.
Qed.
