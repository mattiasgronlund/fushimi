(** * The rows 0, 1 and 2 of stage 0 of atan2

    [atan_row_at_low]: the error of the pair for the rows near 0, where the
    error is relative to a small value. Each of them has a bound of its
    own. The first two parts serve every row: what each step of
    [AtanRowSpec.atan_row_at] computes ([atan_row_at_steps]), and the error
    of the pair from a bound of its round-off ([atan_row_at_err]). Then
    [row_low_budget] makes that error relative to atan for the rows near
    0, and Gappa bounds the round-off of each of them ([row0_gappa],
    [row1_gappa], [row2_gappa]), as in [FastTrigGappa.v].

    With [z = i / 128 + h], the parts of the error are at most, in units
    of [2^-64 z]: the round-off 0.29, 0.51 and 0.34 for the rows 0, 1 and
    2, and for each row 0.10 from the table, 0.16 from the end of the
    series and 0.07 from [ql]. [AtanRowSpec.row_err] is 1.3125 of them. *)

From Stdlib Require Import ZArith Reals Lra Lia.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Gappa Require Import Gappa_tactic.
From Fushimi Require Import Model Encoding TwoSum TwoProduct FastExpErr FastAtanIdent FastAtanCore
  AtanRowSpec AtanRowTaylor.

(* As in [FastAsinPolyGappa.v]: coq-gappa names paths that Rocq 9 renamed,
   and the build turns that warning into an error. *)
Set Warnings "-deprecated-dirpath-Coq".

Open Scope R_scope.

(** Powers of 2 as numerals, for [lra]. *)
Local Ltac num := cbn [bpow radix_val radix2 Z.opp] in *.

(** An inequality of constants. *)
Local Ltac arith := cbn [bpow radix_val radix2]; lra.

(** ** The steps of a row *)

(** [tail] and [low] of [atan_row_at] with their roundings, for the
    coefficients [k]: the twins of [row_tail] and [row_low]. *)
Definition row_tail_rn (k : nat -> R) (h : R) : R :=
  RN (RN (k 4%nat + RN (h * k 5%nat)) +
      RN (RN (h * h) * RN (RN (k 6%nat + RN (h * k 7%nat)) +
                           RN (RN (h * h) * RN (RN (k 8%nat + RN (h * k 9%nat)) +
                                                RN (RN (h * h) * k 10%nat)))))).

Definition row_low_rn (k : nat -> R) (e1 h ql : R) : R :=
  RN (RN (e1 + RN (RN (h * k 3%nat) + RN (ql * k 2%nat))) +
      RN (h * RN (RN (h * row_tail_rn k h) + RN (k 4%nat * RN (ql + ql))))).

(** The product [p1], the sum [s] and the part [v] that the last sum adds
    to [s], and the errors of the first two, which [atan_row_at] computes
    exactly. *)
Definition row_p1 (k : nat -> R) (h : R) : R := RN (h * k 2%nat).
Definition row_e1 (k : nat -> R) (h : R) : R := h * k 2%nat - row_p1 k h.
Definition row_s (k : nat -> R) (h : R) : R := RN (k 0%nat + row_p1 k h).
Definition row_e (k : nat -> R) (h : R) : R := k 0%nat + row_p1 k h - row_s k h.
Definition row_v (k : nat -> R) (h ql : R) : R :=
  RN (row_e k h + RN (k 1%nat + row_low_rn k (row_e1 k h) h ql)).

Local Lemma rn_le :
  forall x n, (-1074 <= n)%Z -> Rabs x <= bpow radix2 n -> Rabs (RN x) <= bpow radix2 n.
Proof.
intros x n Hn H. apply abs_round_le_generic; [typeclasses eauto .. | | exact H].
apply generic_format_bpow. unfold FLT_exp. lia.
Qed.

(** A sum and a product, with a power of 2 that bounds the result. *)
Local Lemma add_b :
  forall x y A B n, is_finite x = true -> is_finite y = true ->
  Rabs (B2R x) <= A -> Rabs (B2R y) <= B -> A + B <= bpow radix2 n -> (-1074 <= n <= 4)%Z ->
  is_finite (add x y) = true /\ B2R (add x y) = RN (B2R x + B2R y) /\
  Rabs (B2R (add x y)) <= bpow radix2 n.
Proof.
intros x y A B n Fx Fy Hx Hy H Hn.
assert (Hs : Rabs (B2R x + B2R y) <= bpow radix2 n)
  by (apply Rle_trans with (1 := Rabs_triang _ _); lra).
assert (H4 : bpow radix2 n <= 16) by (change 16 with (bpow radix2 4); apply bpow_le; lia).
destruct (add_e x y Fx Fy ltac:(lra)) as (F & E & _).
split; [exact F | split; [exact E |]]. rewrite E. apply rn_le; [lia | exact Hs].
Qed.

Local Lemma mul_b :
  forall x y A B n, is_finite x = true -> is_finite y = true ->
  Rabs (B2R x) <= A -> Rabs (B2R y) <= B -> A * B <= bpow radix2 n -> (-1074 <= n <= 4)%Z ->
  is_finite (mul x y) = true /\ B2R (mul x y) = RN (B2R x * B2R y) /\
  Rabs (B2R (mul x y)) <= bpow radix2 n.
Proof.
intros x y A B n Fx Fy Hx Hy H Hn.
assert (Hs : Rabs (B2R x * B2R y) <= bpow radix2 n).
{ rewrite Rabs_mult. apply Rle_trans with (2 := H).
  apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | exact Hx | exact Hy]. }
assert (H4 : bpow radix2 n <= 16) by (change 16 with (bpow radix2 4); apply bpow_le; lia).
destruct (mul_e x y Fx Fy ltac:(lra)) as (F & E & _).
split; [exact F | split; [exact E |]]. rewrite E. apply rn_le; [lia | exact Hs].
Qed.

(** [a] is a zero of either sign, as in [FastPowMul.v]. *)
Local Definition zr (a : f64) : Prop := exists s, a = B754_zero s.

Local Lemma zr_mul_l : forall a b, zr a -> is_finite b = true -> zr (mul a b).
Proof. intros a b [s ->] Fb. destruct b as [sb|sb| |sb mb eb Hb]; try discriminate;
  eexists; reflexivity. Qed.

Local Lemma zr_add : forall a b, zr a -> zr b -> zr (add a b).
Proof. intros a b [s ->] [t ->]. destruct s, t; eexists; reflexivity. Qed.

Local Lemma zr_sub : forall a b, zr a -> zr b -> zr (sub a b).
Proof. intros a b [s ->] [t ->]. destruct s, t; eexists; reflexivity. Qed.

Local Lemma zr_mul_add :
  forall a b c, zr a -> is_finite b = true -> zr c -> zr (mul_add a b c).
Proof.
intros a b c [s ->] Fb [t ->].
destruct b as [sb|sb| |sb mb eb Hb]; try discriminate; destruct s, t;
  try (destruct sb); eexists; reflexivity.
Qed.

(** The error of a product by a zero is a zero. *)
Local Lemma zr_two_prod_err :
  forall fma x y, zr x -> is_finite y = true -> Rabs (B2R y) <= 1 ->
  zr (Generic.two_prod_err fma x y (mul x y)).
Proof.
intros fma x y Zx Fy Hy. pose proof (zr_mul_l x y Zx Fy) as Zp.
destruct fma; unfold Generic.two_prod_err.
- apply zr_mul_add; [exact Zx | exact Fy |].
  destruct Zp as [s ->]. exists (negb s). reflexivity.
- assert (H996 : Rabs (B2R y) < bpow radix2 996).
  { apply Rle_lt_trans with (1 := Hy). change 1 with (bpow radix2 0). apply bpow_lt. lia. }
  pose proof (split_correct y Fy H996) as Hs.
  destruct (Generic.split y) as [yh yl]. destruct Hs as (Fyh & Fyl & _).
  assert (Zs : zr (fst (Generic.split x)) /\ zr (snd (Generic.split x))).
  { destruct Zx as [[|] ->]; split; eexists; vm_compute; reflexivity. }
  destruct (Generic.split x) as [xh xl]. destruct Zs as [Zh Zl]. cbn [fst snd] in Zh, Zl.
  repeat apply zr_add; try apply zr_sub; try exact Zp; apply zr_mul_l; assumption.
Qed.

(** The product [h k(2)] and its error, exact also for [h = 0], where
    [two_prod_is_exact] does not hold. *)
Local Lemma row_two_prod :
  forall fma h k2, is_finite h = true -> is_finite k2 = true ->
  Rabs (B2R h) <= / 256 -> / 2 <= Rabs (B2R k2) <= 1 ->
  B2R h = 0 \/ bpow radix2 (-60) <= Rabs (B2R h) ->
  is_finite (mul h k2) = true /\ B2R (mul h k2) = RN (B2R h * B2R k2) /\
  is_finite (Generic.two_prod_err fma h k2 (mul h k2)) = true /\
  B2R (Generic.two_prod_err fma h k2 (mul h k2)) = B2R h * B2R k2 - RN (B2R h * B2R k2).
Proof.
intros fma h k2 Fh Fk Hh Hk [H0 | Hl].
- assert (Zh : zr h).
  { destruct h as [s|s| |s m e Hb]; try discriminate; [exists s; reflexivity |].
    exfalso. unfold B2R in H0. apply eq_0_F2R in H0. destruct s; discriminate. }
  destruct (zr_mul_l h k2 Zh Fk) as [s Es].
  destruct (zr_two_prod_err fma h k2 Zh Fk ltac:(lra)) as [t Et].
  rewrite Et, Es, H0, Rmult_0_l, round_0 by typeclasses eauto.
  split; [reflexivity | split; [reflexivity | split; [reflexivity |]]]. cbn. ring.
- destruct (mul_b h k2 _ _ 0 Fh Fk Hh (proj2 Hk) ltac:(cbn; lra) ltac:(lia)) as (Fp & Ep & Bp).
  assert (Lp : bpow radix2 (-61) <= Rabs (B2R (mul h k2))).
  { rewrite Ep. apply abs_round_ge_generic; [typeclasses eauto .. | |].
    - apply generic_format_bpow. unfold FLT_exp. lia.
    - rewrite Rabs_mult. replace (bpow radix2 (-61)) with (bpow radix2 (-60) * / 2)
        by (cbn [bpow radix_val radix2]; lra).
      apply Rmult_le_compat; [apply bpow_ge_0 | lra | exact Hl | apply Hk]. }
  assert (LT : forall x, Rabs x <= 1 -> Rabs x < bpow radix2 1)
    by (intros x Hx; change (bpow radix2 1) with 2; lra).
  pose proof (exponent_ge _ _ Fp Lp) as X1.
  pose proof (exponent_lt _ 1 Fp ltac:(lia) (LT _ Bp)) as X2.
  pose proof (exponent_lt h 1 Fh ltac:(lia) (LT (B2R h) ltac:(lra))) as X3.
  pose proof (exponent_lt k2 1 Fk ltac:(lia) (LT _ (proj2 Hk))) as X4.
  destruct (two_prod_err_correct fma h k2 Fh Fk
    (two_prod_is_exact_of fma h k2 ltac:(lia) ltac:(lia) ltac:(lia))) as (_ & _ & _ & Fe & Ee).
  rewrite Ep in Ee. split; [exact Fp | split; [exact Ep | split; [exact Fe | exact Ee]]].
Qed.

(** What the proofs of the steps ask of the coefficients of the row [i]. *)
Definition row_coef_ok (i : Z) : Prop :=
  (forall j, (j <= 10)%nat ->
    is_finite (DyadicAtan.atan_row_coef i j) = true /\ Rabs (row_k i j) <= 1) /\
  / 2 <= Rabs (row_k i 2).

(** Every step is [RN] of its exact result, and both [fast_two_sum]s are
    exact, if their first terms are the larger ones or 0. *)
Lemma atan_row_at_steps :
  forall fma i h ql rh rl, row_coef_ok i ->
  is_finite h = true -> is_finite ql = true ->
  Rabs (B2R h) <= / 256 -> Rabs (B2R ql) <= / 256 ->
  B2R h = 0 \/ bpow radix2 (-60) <= Rabs (B2R h) ->
  let k := row_k i in
  Rabs (row_p1 k (B2R h)) <= Rabs (k 0%nat) \/ k 0%nat = 0 ->
  Rabs (row_v k (B2R h) (B2R ql)) <= Rabs (row_s k (B2R h)) \/ row_s k (B2R h) = 0 ->
  atan_row_at fma i h ql = (rh, rl) ->
  is_finite rh = true /\ is_finite rl = true /\ B2R rh = RN (B2R rh + B2R rl) /\
  B2R rh + B2R rl = row_s k (B2R h) + row_v k (B2R h) (B2R ql).
Proof.
intros fma i h ql rh rl (KF & K2) Fh Fq Hh Hq H0 k S1 S2 E.
unfold atan_row_at in E. cbv zeta in E.
destruct (KF 0%nat ltac:(lia)) as (F0 & B0). destruct (KF 1%nat ltac:(lia)) as (F1 & B1).
destruct (KF 2%nat ltac:(lia)) as (F2 & B2). destruct (KF 3%nat ltac:(lia)) as (F3 & B3).
destruct (KF 4%nat ltac:(lia)) as (F4 & B4). destruct (KF 5%nat ltac:(lia)) as (F5 & B5).
destruct (KF 6%nat ltac:(lia)) as (F6 & B6). destruct (KF 7%nat ltac:(lia)) as (F7 & B7).
destruct (KF 8%nat ltac:(lia)) as (F8 & B8). destruct (KF 9%nat ltac:(lia)) as (F9 & B9).
destruct (KF 10%nat ltac:(lia)) as (F10 & B10). clear KF.
unfold row_k in B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, K2.
unfold row_v, row_e, row_e1, row_s, row_p1, row_low_rn, row_tail_rn in *.
unfold k, row_k in *. clear k.
set (k0 := DyadicAtan.atan_row_coef i 0) in *. set (k1 := DyadicAtan.atan_row_coef i 1) in *.
set (k2 := DyadicAtan.atan_row_coef i 2) in *. set (k3 := DyadicAtan.atan_row_coef i 3) in *.
set (k4 := DyadicAtan.atan_row_coef i 4) in *. set (k5 := DyadicAtan.atan_row_coef i 5) in *.
set (k6 := DyadicAtan.atan_row_coef i 6) in *. set (k7 := DyadicAtan.atan_row_coef i 7) in *.
set (k8 := DyadicAtan.atan_row_coef i 8) in *. set (k9 := DyadicAtan.atan_row_coef i 9) in *.
set (k10 := DyadicAtan.atan_row_coef i 10) in *.
clearbody k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10.
(* [p1] and [e1]. *)
destruct (row_two_prod fma h k2 Fh F2 Hh (conj K2 B2) H0) as (Fp & Ep & Fe1 & Ee1).
assert (Bp : Rabs (B2R (mul h k2)) <= bpow radix2 (-8)).
{ rewrite Ep. apply rn_le; [lia |]. rewrite Rabs_mult.
  replace (bpow radix2 (-8)) with (/ 256 * 1) by arith.
  apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | exact Hh | exact B2]. }
rewrite <- Ep in S1, S2, Ee1 |- *. rewrite <- Ee1 in S2 |- *.
assert (Be1 : Rabs (B2R (Generic.two_prod_err fma h k2 (mul h k2))) <= bpow radix2 (-7)).
{ rewrite Ee1. unfold Rminus. apply Rle_trans with (1 := Rabs_triang _ _).
  rewrite Rabs_Ropp, Rabs_mult.
  assert (Rabs (B2R h) * Rabs (B2R k2) <= / 256 * 1)
    by (apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | exact Hh | exact B2]).
  replace (bpow radix2 (-7)) with (/ 256 * 1 + bpow radix2 (-8)) by arith. lra. }
set (p1 := mul h k2) in *. set (e1 := Generic.two_prod_err fma h k2 p1) in *.
clearbody e1 p1.
(* [tail]. *)
destruct (mul_b h h _ _ (-16) Fh Fh Hh Hh ltac:(arith) ltac:(lia)) as (Fh2 & Eh2 & Bh2).
destruct (mul_b h k9 _ _ 0 Fh F9 Hh B9 ltac:(arith) ltac:(lia)) as (Fa1 & Ea1 & Ba1).
destruct (add_b k8 _ _ _ 1 F8 Fa1 B8 Ba1 ltac:(arith) ltac:(lia)) as (Fa2 & Ea2 & Ba2).
destruct (mul_b _ k10 _ _ 0 Fh2 F10 Bh2 B10 ltac:(arith) ltac:(lia)) as (Fa3 & Ea3 & Ba3).
destruct (add_b _ _ _ _ 2 Fa2 Fa3 Ba2 Ba3 ltac:(arith) ltac:(lia)) as (Fa4 & Ea4 & Ba4).
destruct (mul_b _ _ _ _ 0 Fh2 Fa4 Bh2 Ba4 ltac:(arith) ltac:(lia)) as (Fa5 & Ea5 & Ba5).
destruct (mul_b h k7 _ _ 0 Fh F7 Hh B7 ltac:(arith) ltac:(lia)) as (Fa6 & Ea6 & Ba6).
destruct (add_b k6 _ _ _ 1 F6 Fa6 B6 Ba6 ltac:(arith) ltac:(lia)) as (Fa7 & Ea7 & Ba7).
destruct (add_b _ _ _ _ 2 Fa7 Fa5 Ba7 Ba5 ltac:(arith) ltac:(lia)) as (Fa8 & Ea8 & Ba8).
destruct (mul_b _ _ _ _ 0 Fh2 Fa8 Bh2 Ba8 ltac:(arith) ltac:(lia)) as (Fa9 & Ea9 & Ba9).
destruct (mul_b h k5 _ _ 0 Fh F5 Hh B5 ltac:(arith) ltac:(lia)) as (Fb1 & Eb1 & Bb1).
destruct (add_b k4 _ _ _ 1 F4 Fb1 B4 Bb1 ltac:(arith) ltac:(lia)) as (Fb2 & Eb2 & Bb2).
destruct (add_b _ _ _ _ 2 Fb2 Fa9 Bb2 Ba9 ltac:(arith) ltac:(lia)) as (Ft & Et & Bt).
(* [low]. *)
destruct (mul_b h _ _ _ 0 Fh Ft Hh Bt ltac:(arith) ltac:(lia)) as (Fc1 & Ec1 & Bc1).
destruct (add_b ql ql _ _ 0 Fq Fq Hq Hq ltac:(arith) ltac:(lia)) as (Fc2 & Ec2 & Bc2).
destruct (mul_b k4 _ _ _ 0 F4 Fc2 B4 Bc2 ltac:(arith) ltac:(lia)) as (Fc3 & Ec3 & Bc3).
destruct (add_b _ _ _ _ 1 Fc1 Fc3 Bc1 Bc3 ltac:(arith) ltac:(lia)) as (Fc4 & Ec4 & Bc4).
destruct (mul_b h _ _ _ (-7) Fh Fc4 Hh Bc4 ltac:(arith) ltac:(lia)) as (Fc5 & Ec5 & Bc5).
destruct (mul_b h k3 _ _ (-8) Fh F3 Hh B3 ltac:(arith) ltac:(lia)) as (Fd1 & Ed1 & Bd1).
destruct (mul_b ql k2 _ _ (-8) Fq F2 Hq B2 ltac:(arith) ltac:(lia)) as (Fd2 & Ed2 & Bd2).
destruct (add_b _ _ _ _ (-7) Fd1 Fd2 Bd1 Bd2 ltac:(arith) ltac:(lia)) as (Fd3 & Ed3 & Bd3).
destruct (add_b e1 _ _ _ (-6) Fe1 Fd3 Be1 Bd3 ltac:(arith) ltac:(lia)) as (Fd4 & Ed4 & Bd4).
destruct (add_b _ _ _ _ (-5) Fd4 Fc5 Bd4 Bc5 ltac:(arith) ltac:(lia)) as (Fl & El & Bl).
destruct (add_b k1 _ _ _ 1 F1 Fl B1 Bl ltac:(arith) ltac:(lia)) as (Fm & Em & Bm).
(* The names of the results, in place of the terms. *)
rewrite <- Eh2, <- Ea1, <- Ea2, <- Ea3, <- Ea4, <- Ea5, <- Ea6, <- Ea7, <- Ea8, <- Ea9, <- Eb1,
  <- Eb2, <- Et, <- Ec1, <- Ec2, <- Ec3, <- Ec4, <- Ec5, <- Ed1, <- Ed2, <- Ed3, <- Ed4, <- El,
  <- Em in S2 |- *.
set (m := add k1 _) in *. clearbody m.
clear - F0 B0 Fp Bp Fm Bm S1 S2 E.
(* [s] and [e]: the first [fast_two_sum]. *)
destruct (add_b k0 p1 _ _ 1 F0 Fp B0 Bp ltac:(arith) ltac:(lia)) as (Fs & Es & Bs).
destruct (Fast.fast_two_sum k0 p1) as (s, e) eqn:E1.
assert (H16 : Rabs (B2R k0 + B2R p1) <= 16)
  by (apply Rle_trans with (1 := Rabs_triang _ _); revert Bp; arith).
destruct (lc_fts k0 p1 s e F0 Fp S1 H16 E1) as (Fs' & Fe & Es' & Ee).
rewrite <- Es' in S2 |- *. replace (B2R k0 + B2R p1 - B2R s) with (B2R e) in S2 |- * by lra.
rewrite Es, <- Es' in Bs.
assert (Be : Rabs (B2R e) <= 4).
{ replace (B2R e) with (B2R k0 + (B2R p1 - B2R s)) by lra.
  apply Rle_trans with (1 := Rabs_triang _ _).
  assert (Rabs (B2R p1 - B2R s) <= Rabs (B2R p1) + Rabs (B2R s))
    by (unfold Rminus; apply Rle_trans with (1 := Rabs_triang _ _); rewrite Rabs_Ropp; lra).
  revert Bp Bs H. num. lra. }
(* [v] and the second. *)
destruct (add_b e m _ _ 3 Fe Fm Be Bm ltac:(arith) ltac:(lia)) as (Fv & Ev & Bv).
rewrite <- Ev in S2 |- *.
assert (H16' : Rabs (B2R s + B2R (add e m)) <= 16)
  by (apply Rle_trans with (1 := Rabs_triang _ _); revert Bs Bv; num; lra).
destruct (lc_fts s (add e m) rh rl Fs' Fv S2 H16' E) as (Frh & Frl & Erh & Esum).
split; [exact Frh | split; [exact Frl | split; [| exact Esum]]]. rewrite Esum. exact Erh.
Qed.

(** ** The error of a row *)

(** [B] bounds the round-off, [row_poly_err] the rest. *)
Lemma atan_row_at_err :
  forall fma i h ql rh rl B, row_table_ok i -> row_coef_ok i ->
  is_finite h = true -> is_finite ql = true ->
  Rabs (B2R h) <= / 256 -> Rabs (B2R ql) <= bpow radix2 (-51) ->
  B2R h = 0 \/ bpow radix2 (-60) <= Rabs (B2R h) ->
  let c := IZR i / 128 in
  let k := row_k i in
  Rabs (row_p1 k (B2R h)) <= Rabs (k 0%nat) \/ k 0%nat = 0 ->
  Rabs (row_v k (B2R h) (B2R ql)) <= Rabs (row_s k (B2R h)) \/ row_s k (B2R h) = 0 ->
  Rabs (row_v k (B2R h) (B2R ql) -
        (row_e k (B2R h) + (k 1%nat + row_low k (row_e1 k (B2R h)) (B2R h) (B2R ql)))) <= B ->
  atan_row_at fma i h ql = (rh, rl) ->
  is_finite rh = true /\ is_finite rl = true /\ B2R rh = RN (B2R rh + B2R rl) /\
  Rabs (B2R rh + B2R rl - atan (c + B2R h + B2R ql))
    <= B + (bpow radix2 (-103) + bpow radix2 (-53) * (Rabs c * B2R h ^ 2 + Rabs (B2R h) ^ 3)
       + 7 / 45 * Rabs (B2R h) ^ 9
       + Rabs (B2R ql) * (129 * bpow radix2 (-23) + Rabs (k 3%nat))).
Proof.
intros fma i h ql rh rl B HT HK Fh Fq Hh Hq H0 c k S1 S2 HB E.
assert (Hq' : Rabs (B2R ql) <= / 256) by (revert Hq; num; lra).
destruct (atan_row_at_steps fma i h ql rh rl HK Fh Fq Hh Hq' H0 S1 S2 E) as (F1 & F2 & E1 & E2).
fold k in E2.
split; [exact F1 | split; [exact F2 | split; [exact E1 |]]].
pose proof (row_poly_err i (B2R h) (B2R ql) HT Hh Hq) as P. cbv zeta in P. fold c k in P.
rewrite E2.
replace (row_s k (B2R h) + row_v k (B2R h) (B2R ql) - atan (c + B2R h + B2R ql))
  with ((row_v k (B2R h) (B2R ql) -
         (row_e k (B2R h) + (k 1%nat + row_low k (row_e1 k (B2R h)) (B2R h) (B2R ql)))) +
        (k 0%nat + B2R h * k 2%nat + (k 1%nat + row_low k 0 (B2R h) (B2R ql)) -
         atan (c + B2R h + B2R ql)))
  by (unfold row_e, row_e1, row_low; ring).
apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat; assumption.
Qed.

(** The rows near 0: each part of the error is relative to [z = c + h],
    and [atan z >= z - z^3 / 3]. *)
Lemma row_low_budget :
  forall c h ql k3 B z, z = c + h -> 0 <= c <= 2 * z -> Rabs h <= / 256 -> Rabs h <= z ->
  bpow radix2 (-28) <= z <= 5 / 256 ->
  Rabs ql <= (1 + bpow radix2 (-50)) * bpow radix2 (-52) * z -> Rabs k3 <= bpow radix2 (-53) ->
  B <= 3 / 4 * bpow radix2 (-64) * z ->
  B + (bpow radix2 (-103) + bpow radix2 (-53) * (Rabs c * h ^ 2 + Rabs h ^ 3)
       + 7 / 45 * Rabs h ^ 9 + Rabs ql * (129 * bpow radix2 (-23) + Rabs k3))
    <= (row_err - bpow radix2 (-90)) * atan z.
Proof.
intros c h ql k3 B z Ez Hc Hh Hz Bz Hq H3 HB.
set (H := Rabs h) in *. assert (H0 : 0 <= H) by apply Rabs_pos.
assert (EH2 : h ^ 2 = H ^ 2) by (unfold H; rewrite pow2_abs; reflexivity).
rewrite EH2, (Rabs_pos_eq c) by apply Hc.
assert (Pz : 0 < z) by (pose proof (bpow_gt_0 radix2 (-28)); lra).
(* The powers of [|h| <= 2^-8]. *)
assert (P2 : H ^ 2 <= / 65536)
  by (replace (/ 65536) with ((/ 256) ^ 2) by field; apply pow_incr; lra).
assert (P8 : H ^ 8 <= bpow radix2 (-64)).
{ replace (bpow radix2 (-64)) with ((/ 256) ^ 8) by (num; lra).
  apply pow_incr. lra. }
assert (T1 : c * H ^ 2 <= 2 * z * / 65536)
  by (apply Rmult_le_compat; [lra | apply pow_le; exact H0 | lra | exact P2]).
assert (T2 : H ^ 3 <= z * / 65536).
{ replace (H ^ 3) with (H * H ^ 2) by ring.
  apply Rmult_le_compat; [exact H0 | apply pow_le; exact H0 | exact Hz | exact P2]. }
assert (T3 : H ^ 9 <= z * bpow radix2 (-64)).
{ replace (H ^ 9) with (H * H ^ 8) by ring.
  apply Rmult_le_compat; [exact H0 | apply pow_le; exact H0 | exact Hz | exact P8]. }
assert (T4 : Rabs ql * (129 * bpow radix2 (-23) + Rabs k3) <=
  (1 + bpow radix2 (-50)) * bpow radix2 (-52) * z * (129 * bpow radix2 (-23) + bpow radix2 (-53))).
{ apply Rmult_le_compat; [apply Rabs_pos | | exact Hq | lra].
  pose proof (Rabs_pos k3). pose proof (bpow_ge_0 radix2 (-23)). lra. }
(* [z^3 / 3 <= z / 1000]. *)
assert (A : 999 / 1000 * z <= atan z).
{ pose proof (atan_cubic z ltac:(lra)) as [_ A].
  assert (z ^ 2 <= / 1000).
  { apply Rle_trans with ((5 / 256) ^ 2); [apply pow_incr; lra | lra]. }
  replace (z ^ 3 / 3) with (z * (z ^ 2 / 3)) in A by field.
  assert (z * (z ^ 2 / 3) <= z * (/ 1000)) by (apply Rmult_le_compat_l; lra). lra. }
apply Rle_trans with ((row_err - bpow radix2 (-90)) * (999 / 1000 * z)).
2: { apply Rmult_le_compat_l; [unfold row_err; num; lra | exact A]. }
clear A P2 P8 H3 Hq Hh Hz. unfold row_err. num. lra.
Qed.

(** ** The coefficients of the rows, and their round-off *)

(** [row_lit i j L] adds [L : row_k i j = m * bpow radix2 e], or [= 0], as
    the kernel computes it from the table. *)
Local Ltac row_lit i j L :=
  let v := eval vm_compute in (B2SF (DyadicAtan.atan_row_coef i j)) in
  let r := lazymatch v with
    | SpecFloat.S754_finite true ?m ?e => constr:(IZR (Zneg m) * bpow radix2 e)
    | SpecFloat.S754_finite false ?m ?e => constr:(IZR (Zpos m) * bpow radix2 e)
    | SpecFloat.S754_zero _ => constr:(0)
    end in
  assert (L : row_k i j = r)
    by (unfold row_k; rewrite <- SF2R_B2SF;
        replace (B2SF (DyadicAtan.atan_row_coef i j)) with v by (vm_compute; reflexivity);
        reflexivity).

Local Ltac row_lits i :=
  let L0 := fresh "L" in row_lit i 0%nat L0; let L1 := fresh "L" in row_lit i 1%nat L1;
  let L2 := fresh "L" in row_lit i 2%nat L2; let L3 := fresh "L" in row_lit i 3%nat L3;
  let L4 := fresh "L" in row_lit i 4%nat L4; let L5 := fresh "L" in row_lit i 5%nat L5;
  let L6 := fresh "L" in row_lit i 6%nat L6; let L7 := fresh "L" in row_lit i 7%nat L7;
  let L8 := fresh "L" in row_lit i 8%nat L8; let L9 := fresh "L" in row_lit i 9%nat L9;
  let L10 := fresh "L" in row_lit i 10%nat L10;
  rewrite ?L0, ?L1, ?L2, ?L3, ?L4, ?L5, ?L6, ?L7, ?L8, ?L9, ?L10;
  clear L0 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10.

(** [|k(j)| <= b] by the literal. *)
Local Ltac row_lit_le :=
  match goal with |- Rabs (row_k ?i ?j) <= _ => let L := fresh in row_lit i j L; rewrite L end;
  apply Rabs_le; num; lra.

Lemma row_low_coefs :
  forall i, (0 <= i <= 2)%Z -> row_coef_ok i /\ Rabs (row_k i 3) <= bpow radix2 (-53).
Proof.
intros i Hi.
assert (C : i = 0%Z \/ i = 1%Z \/ i = 2%Z) by lia. clear Hi.
split; [split |].
- intros j Hj. destruct C as [-> | [-> | ->]];
    (do 11 (destruct j as [|j]; [split; [vm_compute; reflexivity | row_lit_le] |])); lia.
- destruct C as [-> | [-> | ->]];
    match goal with |- _ <= Rabs (row_k ?i ?j) => let L := fresh in row_lit i j L; rewrite L end;
    rewrite Rabs_pos_eq; num; lra.
- destruct C as [-> | [-> | ->]]; row_lit_le.
Qed.

(** What Gappa reads: the steps of [low] and their exact twin. *)
Local Ltac row_unfold := unfold row_low_rn, row_tail_rn, row_low, row_tail.

(** The row 1, for all [h]: 2^-72.975. *)
Local Lemma row1_gappa :
  forall h ql e e1 : R,
  Rabs h <= bpow radix2 (-8) -> Rabs ql <= 1025 * bpow radix2 (-68) ->
  Rabs e <= bpow radix2 (-60) -> Rabs e1 <= bpow radix2 (-62) ->
  Rabs (RN (e + RN (row_k 1 1 + row_low_rn (row_k 1) e1 h ql)) -
        (e + (row_k 1 1 + row_low (row_k 1) e1 h ql))) <= 521 * bpow radix2 (-82).
Proof. row_unfold. row_lits 1%Z. intros. gappa. Qed.

Local Lemma row1_size :
  forall h ql e e1 : R,
  Rabs h <= bpow radix2 (-8) -> Rabs ql <= 1025 * bpow radix2 (-68) ->
  Rabs e <= bpow radix2 (-60) -> Rabs e1 <= bpow radix2 (-62) ->
  Rabs (RN (e + RN (row_k 1 1 + row_low_rn (row_k 1) e1 h ql))) <= bpow radix2 (-20).
Proof. row_unfold. row_lits 1%Z. intros. gappa. Qed.

(** The row 2, for all [h]: 2^-71.987. *)
Local Lemma row2_gappa :
  forall h ql e e1 : R,
  Rabs h <= bpow radix2 (-8) -> Rabs ql <= 1281 * bpow radix2 (-68) ->
  Rabs e <= bpow radix2 (-59) -> Rabs e1 <= bpow radix2 (-62) ->
  Rabs (RN (e + RN (row_k 2 1 + row_low_rn (row_k 2) e1 h ql)) -
        (e + (row_k 2 1 + row_low (row_k 2) e1 h ql))) <= 1033 * bpow radix2 (-82).
Proof. row_unfold. row_lits 2%Z. intros. gappa. Qed.

Local Lemma row2_size :
  forall h ql e e1 : R,
  Rabs h <= bpow radix2 (-8) -> Rabs ql <= 1281 * bpow radix2 (-68) ->
  Rabs e <= bpow radix2 (-59) -> Rabs e1 <= bpow radix2 (-62) ->
  Rabs (RN (e + RN (row_k 2 1 + row_low_rn (row_k 2) e1 h ql))) <= bpow radix2 (-20).
Proof. row_unfold. row_lits 2%Z. intros. gappa. Qed.

(** The first product and the first sum of the rows 1 and 2. *)
Local Lemma row1_sum :
  forall h, Rabs h <= bpow radix2 (-8) ->
  Rabs (row_p1 (row_k 1) h) <= Rabs (row_k 1 0) /\ Rabs (row_e1 (row_k 1) h) <= bpow radix2 (-62) /\
  Rabs (row_e (row_k 1) h) <= bpow radix2 (-60) /\
  bpow radix2 (-20) <= Rabs (row_s (row_k 1) h).
Proof.
unfold row_e, row_s, row_e1, row_p1. row_lits 1%Z. intros h H.
split; [| split; [gappa | split; [gappa |]]].
- apply Rle_trans with (bpow radix2 (-8)); [gappa | rewrite Rabs_pos_eq; num; lra].
- apply Rle_trans with (2 := Rle_abs _). gappa.
Qed.

Local Lemma row2_sum :
  forall h, Rabs h <= bpow radix2 (-8) ->
  Rabs (row_p1 (row_k 2) h) <= Rabs (row_k 2 0) /\ Rabs (row_e1 (row_k 2) h) <= bpow radix2 (-62) /\
  Rabs (row_e (row_k 2) h) <= bpow radix2 (-59) /\
  bpow radix2 (-20) <= Rabs (row_s (row_k 2) h).
Proof.
unfold row_e, row_s, row_e1, row_p1. row_lits 2%Z. intros h H.
split; [| split; [gappa | split; [gappa |]]].
- apply Rle_trans with (bpow radix2 (-8)); [gappa | rewrite Rabs_pos_eq; num; lra].
- apply Rle_trans with (2 := Rle_abs _). gappa.
Qed.

(** The row 0, where the bound is relative to [h]: three pieces, each with
    an absolute goal. Its [k(0)], [k(1)] and [k(3)] are 0 and its [k(2)] is
    1, so that [p1 = s = h] and [e1 = e = 0]. *)
Local Lemma row0_gappa :
  forall h ql : R,
  bpow radix2 (-28) <= h <= bpow radix2 (-8) -> Rabs ql <= 1025 * bpow radix2 (-62) * h ->
  Rabs (RN (0 + RN (row_k 0 1 + row_low_rn (row_k 0) 0 h ql)) -
        (0 + (row_k 0 1 + row_low (row_k 0) 0 h ql))) <= 73 * bpow radix2 (-72) * h /\
  Rabs (RN (0 + RN (row_k 0 1 + row_low_rn (row_k 0) 0 h ql))) <= h.
Proof.
row_unfold. row_lits 0%Z. intros h ql [H0 H1] Hq.
assert (P : forall lo a b, a <= b * lo -> 0 <= b -> lo <= h ->
  forall x, Rabs x <= a -> Rabs x <= b * h).
{ intros lo a b Hab Hb Hl x Hx. apply Rle_trans with (1 := Hx), Rle_trans with (1 := Hab).
  apply Rmult_le_compat_l; assumption. }
assert (P1 : forall lo, lo <= h -> forall x, Rabs x <= lo -> Rabs x <= h)
  by (intros lo Hl x Hx; lra).
assert (P0 : 0 <= 73 * bpow radix2 (-72)) by (num; lra).
destruct (Rle_or_lt h (bpow radix2 (-14))) as [H|H];
  [|apply Rlt_le in H; destruct (Rle_or_lt h (bpow radix2 (-10))) as [H'|H'];
     [|apply Rlt_le in H']].
- assert (Q : Rabs ql <= 1025 * bpow radix2 (-76)) by (num; lra).
  split.
  + apply (P (bpow radix2 (-28)) (73 * bpow radix2 (-100))); [num; lra | exact P0 | exact H0 |].
    clear Hq P P0 P1. gappa.
  + apply (P1 _ H0). clear Hq P P0 P1. gappa.
- assert (Q : Rabs ql <= 1025 * bpow radix2 (-72)) by (num; lra).
  split.
  + apply (P (bpow radix2 (-14)) (73 * bpow radix2 (-86))); [num; lra | exact P0 | exact H |].
    clear Hq P P0 P1. gappa.
  + apply (P1 _ H). clear Hq P P0 P1. gappa.
- assert (Q : Rabs ql <= 1025 * bpow radix2 (-70)) by (num; lra).
  split.
  + apply (P (bpow radix2 (-10)) (73 * bpow radix2 (-82))); [num; lra | exact P0 | exact H' |].
    clear Hq P P0 P1. gappa.
  + apply (P1 _ H'). clear Hq P P0 P1. gappa.
Qed.

(** What [atan_row_at_err] asks of the round-off of a row. *)
Local Definition row_round_ok (i : Z) (h ql : R) : Prop :=
  let k := row_k i in
  (Rabs (row_p1 k h) <= Rabs (k 0%nat) \/ k 0%nat = 0) /\
  Rabs (row_v k h ql) <= Rabs (row_s k h) /\
  Rabs (row_v k h ql - (row_e k h + (k 1%nat + row_low k (row_e1 k h) h ql)))
    <= 3 / 4 * bpow radix2 (-64) * (IZR i / 128 + h).

Local Lemma row1_round :
  forall h ql, Rabs h <= / 256 ->
  Rabs ql <= (1 + bpow radix2 (-50)) * bpow radix2 (-52) * (1 / 128 + h) -> row_round_ok 1 h ql.
Proof.
intros h ql Hh Hq.
assert (Hh' : Rabs h <= bpow radix2 (-8)) by (num; lra).
pose proof (Rabs_le_inv _ _ Hh) as Ih.
assert (Hq' : Rabs ql <= 1025 * bpow radix2 (-68)) by (num; lra).
destruct (row1_sum h Hh') as (S1 & S2 & S3 & S4).
split; [left; exact S1 | split].
- apply Rle_trans with (2 := S4). exact (row1_size h ql _ _ Hh' Hq' S3 S2).
- apply Rle_trans with (1 := row1_gappa h ql _ _ Hh' Hq' S3 S2). num. lra.
Qed.

Local Lemma row2_round :
  forall h ql, Rabs h <= / 256 ->
  Rabs ql <= (1 + bpow radix2 (-50)) * bpow radix2 (-52) * (2 / 128 + h) -> row_round_ok 2 h ql.
Proof.
intros h ql Hh Hq.
assert (Hh' : Rabs h <= bpow radix2 (-8)) by (num; lra).
pose proof (Rabs_le_inv _ _ Hh) as Ih.
assert (Hq' : Rabs ql <= 1281 * bpow radix2 (-68)) by (num; lra).
destruct (row2_sum h Hh') as (S1 & S2 & S3 & S4).
split; [left; exact S1 | split].
- apply Rle_trans with (2 := S4). exact (row2_size h ql _ _ Hh' Hq' S3 S2).
- apply Rle_trans with (1 := row2_gappa h ql _ _ Hh' Hq' S3 S2). num. lra.
Qed.

Local Lemma row0_round :
  forall h ql, generic_format radix2 fexp64 h -> bpow radix2 (-28) <= h -> Rabs h <= / 256 ->
  Rabs ql <= (1 + bpow radix2 (-50)) * bpow radix2 (-52) * (0 / 128 + h) -> row_round_ok 0 h ql.
Proof.
intros h ql Fh Hl Hh Hq.
pose proof (Rabs_le_inv _ _ Hh) as Ih.
assert (Hh' : bpow radix2 (-28) <= h <= bpow radix2 (-8)) by (split; [exact Hl | num; lra]).
assert (Hq' : Rabs ql <= 1025 * bpow radix2 (-62) * h) by (num; lra).
assert (K0 : row_k 0 0 = 0) by reflexivity.
assert (K2 : row_k 0 2 = 1) by (row_lit 0%Z 2%nat L; rewrite L; num; lra).
assert (E1 : row_p1 (row_k 0) h = h)
  by (unfold row_p1; rewrite K2, Rmult_1_r; apply round_generic; [typeclasses eauto | exact Fh]).
assert (E2 : row_s (row_k 0) h = h)
  by (unfold row_s; rewrite K0, E1, Rplus_0_l; apply round_generic; [typeclasses eauto | exact Fh]).
assert (E3 : row_e1 (row_k 0) h = 0) by (unfold row_e1; rewrite E1, K2; ring).
assert (E4 : row_e (row_k 0) h = 0) by (unfold row_e; rewrite E2, E1, K0; ring).
unfold row_round_ok, row_v. rewrite E2, E3, E4.
destruct (row0_gappa h ql Hh' Hq') as (R1 & R2).
split; [right; exact K0 | split].
- rewrite (Rabs_pos_eq h) by (pose proof (bpow_ge_0 radix2 (-28)); lra). exact R2.
- apply Rle_trans with (1 := R1). num. lra.
Qed.

(** ** The rows 0, 1 and 2 *)

Lemma atan_row_at_low :
  forall fma i h ql rh rl, (0 <= i <= 2)%Z -> row_table_ok i ->
  row_pre i h ql -> atan_row_at fma i h ql = (rh, rl) -> row_post i h ql rh rl.
Proof.
intros fma i h ql rh rl Hi HT (Fh & Fq & Hh & P0 & P1 & Hq) E.
destruct (row_low_coefs i Hi) as (HK & H3).
pose proof (Rabs_le_inv _ _ Hh) as Ih.
assert (C : i = 0%Z \/ i = 1%Z \/ i = 2%Z) by lia.
(* [z = i / 128 + h] is at least [|h|], and at most 5/256. *)
assert (Z : 0 <= IZR i / 128 <= 2 * (IZR i / 128 + B2R h) /\ Rabs (B2R h) <= IZR i / 128 + B2R h /\
  bpow radix2 (-28) <= IZR i / 128 + B2R h <= 5 / 256 /\
  (B2R h = 0 \/ bpow radix2 (-60) <= Rabs (B2R h))).
{ assert (B28 : 0 < bpow radix2 (-28) <= / 256) by (num; lra).
  destruct C as [-> | [-> | ->]].
  - specialize (P0 eq_refl). rewrite Rabs_pos_eq in Hh |- * by lra.
    split; [lra | split; [lra | split; [lra |]]].
    right. apply Rle_trans with (2 := P0). apply bpow_le. lia.
  - split; [lra | split; [lra | split; [lra |]]]. apply P1. discriminate.
  - split; [lra | split; [lra | split; [lra |]]]. apply P1. discriminate. }
destruct Z as (Z1 & Z2 & Z3 & Z4).
assert (R : row_round_ok i (B2R h) (B2R ql)).
{ destruct C as [-> | [-> | ->]].
  - apply row0_round; [apply generic_format_B2R | exact (P0 eq_refl) | exact Hh | exact Hq].
  - apply row1_round; [exact Hh | exact Hq].
  - apply row2_round; [exact Hh | exact Hq]. }
destruct R as (R1 & R2 & R3).
assert (Hq' : Rabs (B2R ql) <= bpow radix2 (-51)).
{ apply Rle_trans with (1 := Hq).
  apply Rle_trans with ((1 + bpow radix2 (-50)) * bpow radix2 (-52) * (5 / 256));
    [apply Rmult_le_compat_l; [num; lra | apply Z3] | num; lra]. }
destruct (atan_row_at_err fma i h ql rh rl _ HT HK Fh Fq Hh Hq' Z4 R1 (or_introl R2) R3 E)
  as (F1 & F2 & E1 & HE).
split; [exact F1 | split; [exact F2 | split; [exact E1 |]]].
apply Rle_trans with (1 := HE).
apply row_low_budget;
  [reflexivity | exact Z1 | exact Hh | exact Z2 | exact Z3 | exact Hq | exact H3 | apply Rle_refl].
Qed.
