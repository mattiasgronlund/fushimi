(** * Widths of the cores of the dyadic kernel's exponentials

    [DyadicExp.exp_neg n y] of [Model.v] encloses [e^-y] by the series
    of [1 - e^-s] at [s = y 2^-j], then [j] squarings, and
    [DyadicExp.expm1_neg n y] encloses [1 - e^-y] by the same series,
    then [j] steps [u (2 - u)] ([exp_neg_correct], [expm1_neg_correct]
    of [DyExpCore.v]). For [0 <= lo y], [hi y <= 7/10] and [wid y <=
    1/1024], [exp_neg]'s enclosure is at most
    [(2 wid y + 2^(21 - dprec n)) e^(-hi y)] wide
    ([exp_neg_width]): the squarings double its relative width [j]
    times. [DyadicExp.params] counts the series' terms for [y <= ln 2],
    but [ev_sinh] and [ev_tanh] call [expm1_neg] at points up to 1 and
    2, where the series' truncation leaves a relative width of up to
    [2^(94 - dprec n)] ([expm1_neg_width_1]) and [2^(276 - dprec n)]
    ([expm1_neg_width_2]). *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary ExpReal DyRound DyConv DyOps DyDriver
  DyGrow DyExpCore DyExpRules DyWidth DyWidthMore.

Open Scope Z_scope.

(** ** Helpers *)

Lemma ecw_sqr_arith :
  forall x om e We Ae,
  (0 <= x)%R -> (0 <= om <= / 512)%R -> (0 < e <= / 1048576)%R ->
  (0 <= We <= om * x)%R -> (0 <= Ae <= (1 + om) * x)%R ->
  (We * Ae + Ae * We + 2 * (Ae * Ae) * e <= (2 * (1 + / 512) * om + 3 * e) * (x * x))%R.
Proof.
intros x om e We Ae Hx Hom He HW HA.
assert (P1 : (We * Ae <= (om * x) * ((1 + om) * x))%R) by (apply Rmult_le_compat; lra).
assert (P2 : (Ae * Ae <= ((1 + om) * x) * ((1 + om) * x))%R) by (apply Rmult_le_compat; lra).
assert (P3 : (Ae * Ae * e <= ((1 + om) * x) * ((1 + om) * x) * e)%R)
  by (apply Rmult_le_compat_r; lra).
assert (X0 : (0 <= x * x)%R) by nra.
assert (P4 : (om * om * (x * x) <= / 512 * om * (x * x))%R).
{ replace (om * om * (x * x))%R with (om * (om * (x * x)))%R by ring.
  replace (/ 512 * om * (x * x))%R with (/ 512 * (om * (x * x)))%R by ring.
  apply Rmult_le_compat_r; [nra | lra]. }
assert (P5 : (om * (x * x * e) <= / 512 * (x * x * e))%R)
  by (apply Rmult_le_compat_r; [nra | lra]).
assert (P6 : (om * om * (x * x * e) <= / 512 * (x * x * e))%R).
{ apply Rle_trans with (om * (x * x * e))%R; [| exact P5].
  replace (om * om * (x * x * e))%R with (om * (om * (x * x * e)))%R by ring.
  rewrite <- (Rmult_1_l (om * (x * x * e))) at 2.
  apply Rmult_le_compat_r; [nra | lra]. }
nra.
Qed.

Lemma ecw_dbl_arith :
  forall a W v e Ad Au Wd,
  (0 <= a)%R -> (a <= v <= a + W)%R -> (v <= 1)%R -> (0 <= W <= / 1073741824)%R ->
  (0 < e <= / 1099511627776)%R ->
  (0 <= Ad <= (2 - a) * (1 + e))%R -> (0 <= Au <= a + W)%R -> (0 <= Wd <= W + 2 * (2 - a) * e)%R ->
  (W * Ad + Au * Wd + 2 * (Au * Ad) * e <=
   2 * (1 + / 1073741824) * W + 5 * e * (v * (2 - v)))%R.
Proof.
intros a W v e Ad Au Wd Ha Hv Hv1 HW He HAd HAu HWd.
set (K := ((a + W) * (2 - a))%R).
assert (HK0 : (0 <= K)%R) by (unfold K; apply Rmult_le_pos; lra).
assert (HK : (K <= v * (2 - v) + 2 * W)%R).
{ unfold K. assert (0 <= (v - a) * (2 - v - a))%R by (apply Rmult_le_pos; lra). nra. }
set (V := (v * (2 - v))%R) in *.
assert (P1 : (W * Ad <= W * ((2 - a) * (1 + e)))%R) by (apply Rmult_le_compat_l; lra).
assert (P2 : (Au * Wd <= (a + W) * W + 2 * e * K)%R).
{ apply Rle_trans with ((a + W) * (W + 2 * (2 - a) * e))%R; [apply Rmult_le_compat; lra |].
  unfold K. right. ring. }
assert (P3 : (Au * Ad * e <= K * (1 + e) * e)%R).
{ apply Rmult_le_compat_r; [lra |]. unfold K.
  replace ((a + W) * (2 - a) * (1 + e))%R with ((a + W) * ((2 - a) * (1 + e)))%R by ring.
  apply Rmult_le_compat; lra. }
assert (P4 : (W * W <= / 1073741824 * W)%R) by (apply Rmult_le_compat_r; lra).
assert (P5 : (W * e <= / 1099511627776 * W)%R).
{ rewrite (Rmult_comm (/ 1099511627776)). apply Rmult_le_compat_l; lra. }
assert (P6 : (0 <= a * W * e)%R) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra).
assert (P7 : (e * K <= e * (V + 2 * W))%R) by (apply Rmult_le_compat_l; lra).
assert (P8 : (K * e * e <= / 1099511627776 * (e * (V + 2 * W)))%R).
{ replace (K * e * e)%R with ((e * K) * e)%R by ring.
  rewrite (Rmult_comm (/ 1099511627776)).
  apply Rmult_le_compat; [nra | lra | exact P7 | lra]. }
assert (P9 : (0 <= e * V)%R) by (unfold V; apply Rmult_le_pos; [lra | nra]).
assert (P10 : (e * W <= / 1099511627776 * W)%R) by nra.
lra.
Qed.

Lemma ecw_expm1_lower : forall y, (0 <= y <= 2)%R -> (y <= 5 / 2 * (1 - exp (- y)))%R.
Proof.
intros y Hy.
set (x := (y / 2)%R).
assert (Hx : (0 <= x <= 1)%R) by (unfold x; lra).
assert (Ey : exp (- y) = (exp (- x) * exp (- x))%R)
  by (rewrite <- exp_plus; f_equal; unfold x; field).
assert (Hp : exp_psum x 4 = (1 - x + x ^ 2 / 2 - x ^ 3 / 6)%R)
  by (cbn [exp_psum]; unfold exp_cterm; simpl; field).
assert (Hc : exp_cterm x 4 = (x ^ 4 / 24)%R) by (unfold exp_cterm; simpl; field).
assert (H4 : (0 <= x ^ 4)%R) by (apply pow_le; lra).
pose proof (exp_rem_between x 4 Hx ltac:(lia)) as B. rewrite Hp, Hc in B.
set (E := exp (- x)) in *.
assert (HL : (1 - x + x ^ 2 / 2 - x ^ 3 / 6 <= E <= 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24)%R)
  by (destruct B; lra).
set (f1 := (1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24)%R).
set (f2 := (2 - x + x ^ 2 / 2 - x ^ 3 / 6)%R).
assert (F1 : (5 / 8 <= f1)%R).
{ unfold f1. assert (0 <= (1 - x) * (3 / 8 - x / 8 + x ^ 2 / 24))%R
    by (apply Rmult_le_pos; [lra | nra]).
  simpl in *. nra. }
assert (F2 : (4 / 3 <= f2)%R).
{ unfold f2. assert (0 <= (1 - x) * (2 / 3 - x / 3 + x ^ 2 / 6))%R
    by (apply Rmult_le_pos; [lra | nra]).
  simpl in *. nra. }
assert (U : (x * f1 <= 1 - E)%R) by (unfold f1; simpl in *; lra).
assert (L : (f2 <= 1 + E)%R) by (unfold f2; simpl in *; lra).
assert (M : (x * f1 * f2 <= (1 - E) * (1 + E))%R)
  by (apply Rmult_le_compat; [apply Rmult_le_pos; lra | lra | exact U | exact L]).
assert (M2 : (x * (5 / 8) * (4 / 3) <= x * f1 * f2)%R)
  by (apply Rmult_le_compat; [lra | lra | apply Rmult_le_compat_l; lra | lra]).
assert (Hxy : y = (2 * x)%R) by (unfold x; field).
rewrite Ey. fold E. lra.
Qed.

Lemma ecw_bpow_pow : forall k i, (bpow radix2 k ^ i)%R = bpow radix2 (k * Z.of_nat i).
Proof.
intros k i. induction i as [|i IH].
- rewrite Z.mul_0_r. reflexivity.
- cbn [pow]. rewrite IH, <- bpow_plus. f_equal. lia.
Qed.

Fixpoint ecw_zfact (m : nat) : Z :=
  match m with O => 1 | S k => Z.of_nat m * ecw_zfact k end.

Lemma ecw_fact_R : forall m, INR (fact m) = IZR (ecw_zfact m).
Proof.
intros m. induction m as [|m IH]; [reflexivity |].
rewrite fact_simpl, mult_INR, IH. cbn [ecw_zfact]. rewrite mult_IZR, <- INR_IZR_INZ. reflexivity.
Qed.

Definition ecw_chk (a F x y : Z) : bool :=
  if x <=? y then a <=? F * 2 ^ (y - x) else a * 2 ^ (x - y) <=? F.

Lemma ecw_chk_ok :
  forall a F x y, 0 < F -> ecw_chk a F x y = true ->
  (IZR a * bpow radix2 x / IZR F <= bpow radix2 y)%R.
Proof.
intros a F x y HF H. unfold ecw_chk in H.
assert (HF' : (0 < IZR F)%R) by (apply IZR_lt; exact HF).
apply (Rmult_le_reg_r (IZR F)); [exact HF' |].
unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by (apply Rgt_not_eq; lra).
pose proof (bpow_gt_0 radix2 x) as Bx. pose proof (bpow_gt_0 radix2 y) as By.
destruct (Z.leb_spec x y) as [Hxy | Hxy]; apply Z.leb_le, IZR_le in H.
- replace y with ((y - x) + x) by ring. rewrite bpow_plus, <- (IZR_pow2 (y - x)) by lia.
  rewrite mult_IZR in H.
  replace (IZR (2 ^ (y - x)) * bpow radix2 x * IZR F)%R
    with (IZR F * IZR (2 ^ (y - x)) * bpow radix2 x)%R by ring.
  apply Rmult_le_compat_r; lra.
- replace x with ((x - y) + y) by ring. rewrite bpow_plus, <- (IZR_pow2 (x - y)) by lia.
  rewrite mult_IZR in H.
  replace (IZR a * (IZR (2 ^ (x - y)) * bpow radix2 y))%R
    with (IZR a * IZR (2 ^ (x - y)) * bpow radix2 y)%R by ring.
  rewrite (Rmult_comm (bpow radix2 y)).
  apply Rmult_le_compat_r; lra.
Qed.

(** The truncation of the series at each level, as numbers. *)
Definition ecw_level_okb (n : nat) : bool :=
  let j := fst (DyadicExp.params n) in
  let k := snd (DyadicExp.params n) in
  let F := ecw_zfact (Z.to_nat k) in
  (0 <? F) && ecw_chk (3 ^ k) F (j - (j + 2) * k) (17 - 64 * Z.of_nat n) &&
  ecw_chk 1 F (- j * (k - 1)) (92 - 64 * Z.of_nat n) &&
  ecw_chk 1 F ((1 - j) * (k - 1)) (273 - 64 * Z.of_nat n) &&
  ecw_chk 1 F ((1 - j) * (k - 1)) (-50).

Lemma ecw_levels_ok : forallb ecw_level_okb (seq 1 64) = true.
Proof. vm_compute. reflexivity. Qed.

Definition ecw_T (n : nat) (s : R) : R :=
  (s ^ Nat.pred (Z.to_nat (snd (DyadicExp.params n))) /
   INR (fact (Z.to_nat (snd (DyadicExp.params n)))))%R.

Lemma ecw_trunc :
  forall n, level_ok n ->
  (bpow radix2 (fst (DyadicExp.params n)) *
   (3 / 4 * bpow radix2 (- fst (DyadicExp.params n))) ^ Z.to_nat (snd (DyadicExp.params n)) /
   INR (fact (Z.to_nat (snd (DyadicExp.params n)))) <= bpow radix2 16 * eps n)%R /\
  (ecw_T n (bpow radix2 (- fst (DyadicExp.params n))) <= bpow radix2 91 * eps n)%R /\
  (ecw_T n (bpow radix2 (1 - fst (DyadicExp.params n))) <= bpow radix2 272 * eps n)%R /\
  (ecw_T n (bpow radix2 (1 - fst (DyadicExp.params n))) <= bpow radix2 (-50))%R.
Proof.
intros n Hn.
assert (Hin : In n (seq 1 64)) by (apply in_seq; unfold level_ok in Hn; lia).
pose proof (proj1 (forallb_forall ecw_level_okb (seq 1 64)) ecw_levels_ok n Hin) as H.
unfold ecw_level_okb, ecw_T in *.
pose proof (params_bounds n) as Hp.
destruct (DyadicExp.params n) as [j k]. cbn [fst snd] in *.
apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3].
apply andb_prop in H as [H H2]. apply andb_prop in H as [H0 H1].
apply Z.ltb_lt in H0.
rewrite ecw_fact_R.
set (F := ecw_zfact (Z.to_nat k)) in *.
assert (Hk : Z.of_nat (Nat.pred (Z.to_nat k)) = k - 1) by lia.
assert (He : (forall c, bpow radix2 c * eps n = bpow radix2 (c + 1 - 64 * Z.of_nat n))%R).
{ intros c. unfold eps, dprec. rewrite <- bpow_plus. f_equal. ring. }
rewrite !He, !ecw_bpow_pow, Hk.
split; [| split; [| split]].
- replace (3 / 4 * bpow radix2 (- j))%R with (IZR 3 * bpow radix2 (- (j + 2)))%R.
  2:{ replace (- (j + 2)) with (- j + -2) by ring. rewrite bpow_plus.
      change (bpow radix2 (-2)) with (/ 4)%R. field. }
  rewrite Rpow_mult_distr, pow_IZR, ecw_bpow_pow, Z2Nat.id by lia.
  replace (bpow radix2 j * (IZR (3 ^ k) * bpow radix2 (- (j + 2) * k)) / IZR F)%R
    with (IZR (3 ^ k) * bpow radix2 (j - (j + 2) * k) / IZR F)%R.
  2:{ replace (j - (j + 2) * k) with (j + - (j + 2) * k) by ring. rewrite bpow_plus. field.
      apply eq_IZR_contrapositive. lia. }
  replace (16 + 1 - 64 * Z.of_nat n) with (17 - 64 * Z.of_nat n) by ring.
  apply ecw_chk_ok; assumption.
- rewrite <- (Rmult_1_l (bpow radix2 _)).
  replace (91 + 1 - 64 * Z.of_nat n) with (92 - 64 * Z.of_nat n) by ring.
  replace (- j * (k - 1)) with (- j * (k - 1)) by ring.
  apply ecw_chk_ok; assumption.
- rewrite <- (Rmult_1_l (bpow radix2 _)).
  replace (272 + 1 - 64 * Z.of_nat n) with (273 - 64 * Z.of_nat n) by ring.
  apply ecw_chk_ok; assumption.
- rewrite <- (Rmult_1_l (bpow radix2 _)).
  apply ecw_chk_ok; assumption.
Qed.

Lemma ecw_eps : forall n, level_ok n -> (0 < eps n <= / 9223372036854775808)%R.
Proof.
intros n Hn. split; [apply eps_pos |].
pose proof (eps_le n Hn) as H. cbn [bpow radix2 radix_val] in H. lra.
Qed.

Lemma ecw_point :
  forall n x c,
  level_ok n -> Dyadic.encl_point n x = Some c ->
  encl_ok n c /\ encl_le (2 ^ 13) c /\ lo_R c = B2R x /\ hi_R c = B2R x /\
  wid c = 0%R /\ amax c = Rabs (B2R x).
Proof.
intros n x c Hn H. destruct (point_step n x c Hn H) as (Hc & HcE & Hl & Hh & _).
split; [exact Hc |]. split; [exact HcE |]. split; [exact Hl |]. split; [exact Hh |].
split; [unfold wid; rewrite Hl, Hh; ring |].
unfold amax. rewrite Hl, Hh. apply Rmax_left, Rle_refl.
Qed.

Lemma ecw_loop :
  forall n one_e s Es,
  level_ok n -> encl_ok n one_e -> encl_le (2 ^ 13) one_e -> wid one_e = 0%R ->
  amax one_e = 1%R ->
  encl_ok n s -> encl_le Es s -> 0 <= Es <= 2 ^ 30 -> (amax s <= / 8)%R ->
  forall i t Et t' Y,
  (i <= 256)%nat -> encl_ok n t -> encl_le Et t -> 0 <= Et ->
  Et + Z.of_nat i * (Es + 2 ^ 15) <= 2 ^ 59 -> (amax t <= 11 / 10)%R ->
  (wid t <= 16 / 15 * (11 / 20 * wid s + 5 / 2 * eps n) + Y)%R ->
  DyadicExp.series_loop n one_e s i t = Some t' ->
  encl_ok n t' /\ encl_le (Et + Z.of_nat i * (Es + 2 ^ 15)) t' /\ (amax t' <= 11 / 10)%R /\
  (wid t' <= 16 / 15 * (11 / 20 * wid s + 5 / 2 * eps n) +
             Y * amax s ^ Nat.pred i / INR (fact i))%R.
Proof.
intros n one_e s Es Hn Ho HoE Hwo Hao Hs HsE HEs Has i.
pose proof (ecw_eps n Hn) as He.
pose proof (wid_nonneg n s Hs) as Hws.
pose proof (amax_nonneg s) as Has0.
set (G := (16 / 15 * (11 / 20 * wid s + 5 / 2 * eps n))%R).
assert (HG0 : (0 <= G)%R) by (unfold G; lra).
assert (HG : (G = 16 / 15 * (11 / 20 * wid s + 5 / 2 * eps n))%R) by reflexivity.
clearbody G.
induction i as [|i IH]; intros t Et t' Y Hi Ht HtE HEt0 HEt Hat Hwt H.
- cbn [DyadicExp.series_loop] in H. injection H as <-.
  split; [exact Ht |]. split; [rewrite Z.mul_0_l, Z.add_0_r; exact HtE |].
  split; [exact Hat |]. cbn [Nat.pred pow fact INR]. lra.
- destruct i as [|i].
  + cbn [DyadicExp.series_loop] in H. injection H as <-.
    split; [exact Ht |]. split; [apply (encl_le_mono Et); [lia | exact HtE] |].
    split; [exact Hat |]. cbn [Nat.pred pow fact INR Nat.mul Nat.add]. lra.
  + cbn [DyadicExp.series_loop] in H.
    destruct (Dyadic.encl_mul n s t) as [q|] eqn:Eq; [|discriminate H].
    destruct (Dyadic.encl_div_u64 n q (Z.of_nat (S (S i)))) as [q'|] eqn:Eq'; [|discriminate H].
    destruct (Dyadic.encl_sub n one_e q') as [t1|] eqn:Et1; [|discriminate H].
    assert (HEt' : Et <= 2 ^ 59) by nia.
    assert (HE1 : 0 <= Es <= 2 ^ 60) by lia.
    assert (HE2 : 0 <= Et <= 2 ^ 60) by lia.
    destruct (mul_step n s t q Es Et Hn Hs Ht HsE HtE HE1 HE2 Eq) as (Hq & HqE & _).
    assert (Hk : 0 < Z.of_nat (S (S i)) < 2 ^ 64) by lia.
    assert (HE3 : 0 <= Es + Et + 2 ^ 13 <= 2 ^ 60) by lia.
    destruct (div_u64_step n q _ q' _ Hn Hq HqE HE3 Hk Eq') as (Hq' & Hq'E & _).
    assert (HE4 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
    assert (HE5 : 0 <= Es + Et + 2 ^ 13 + 2 ^ 13 <= 2 ^ 60) by lia.
    destruct (sub_step n one_e q' t1 _ _ Hn Ho Hq' HoE Hq'E HE4 HE5 Et1) as (Ht1 & Ht1E & _).
    assert (So : encl_small one_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact HoE]).
    assert (Ss : encl_small s) by (apply (encl_le_small Es); [lia | exact HsE]).
    assert (St : encl_small t) by (apply (encl_le_small Et); [lia | exact HtE]).
    assert (Sq : encl_small q) by (apply (encl_le_small (Es + Et + 2 ^ 13)); [lia | exact HqE]).
    assert (Sq' : encl_small q')
      by (apply (encl_le_small (Es + Et + 2 ^ 13 + 2 ^ 13)); [lia | exact Hq'E]).
    pose proof (encl_mul_width n s t q Hn Hs Ht Ss St Eq) as Wq.
    pose proof (encl_mul_amax n s t q Hn Hs Ht Ss St Eq) as Aq.
    pose proof (encl_div_u64_width n q _ q' Hn Hq Sq Hk Eq') as Wq'.
    pose proof (encl_div_u64_amax n q _ q' Hn Hq Sq Hk Eq') as Aq'.
    pose proof (encl_sub_width_amax n one_e q' t1 Hn Ho Hq' So Sq' Et1) as Wt1.
    pose proof (encl_sub_amax n one_e q' t1 Hn Ho Hq' So Sq' Et1) as At1.
    rewrite Hwo in Wt1. rewrite Hao in Wt1, At1.
    unfold Rdiv in Wq', Aq'.
    set (m := IZR (Z.of_nat (S (S i)))) in Wq', Aq'.
    assert (Hm : (2 <= m)%R) by (unfold m; apply IZR_le; lia).
    set (r := (/ m)%R) in Wq', Aq'.
    assert (Hr : (0 < r <= / 2)%R).
    { unfold r. split; [apply Rinv_0_lt_compat; lra | apply Rinv_le_contravar; lra]. }
    pose proof (wid_nonneg n t Ht) as Hwt0. pose proof (amax_nonneg t) as Hat0.
    pose proof (amax_nonneg q) as Haq0. pose proof (wid_nonneg n q Hq) as Hwq0.
    set (sg := amax s) in *. set (e := eps n) in *.
    (* The product [s t] and the quotient by [i]. *)
    assert (F1 : (sg * amax t <= 11 / 80)%R).
    { replace (11 / 80)%R with (/ 8 * (11 / 10))%R by field. apply Rmult_le_compat; lra. }
    assert (F2 : (sg * amax t * e <= 11 / 80 * e)%R) by (apply Rmult_le_compat_r; lra).
    assert (Aqb : (amax q <= 7 / 50)%R) by lra.
    assert (F3 : (amax q * r <= 7 / 100)%R) by nra.
    assert (F4 : (amax q * r * e <= 7 / 100 * e)%R) by (apply Rmult_le_compat_r; lra).
    assert (Aq'b : (amax q' <= 71 / 1000)%R) by lra.
    assert (F5 : (amax q' * e <= 71 / 1000 * e)%R) by (apply Rmult_le_compat_r; lra).
    assert (Hat1 : (amax t1 <= 11 / 10)%R) by lra.
    (* The width. *)
    assert (F6 : (wid q * r <= (wid s * amax t + sg * wid t + 2 * (sg * amax t) * e) * r)%R)
      by (apply Rmult_le_compat_r; lra).
    assert (F7 : (amax t * r <= 11 / 20)%R) by nra.
    assert (F8 : (wid s * (amax t * r) <= wid s * (11 / 20))%R) by (apply Rmult_le_compat_l; lra).
    assert (Hsr : (0 <= sg * r <= / 16)%R) by nra.
    assert (F9 : (sg * r * wid t <= sg * r * (G + Y))%R) by (apply Rmult_le_compat_l; lra).
    assert (F10 : (sg * r * G <= / 16 * G)%R) by (apply Rmult_le_compat_r; lra).
    assert (F11 : (sg * amax t * r <= 11 / 160)%R) by nra.
    assert (F12 : (sg * amax t * r * e <= 11 / 160 * e)%R) by (apply Rmult_le_compat_r; lra).
    assert (Hwt1 : (wid t1 <= G + sg * r * Y)%R) by lra.
    assert (Ht1E' : encl_le (Et + (Es + 2 ^ 15)) t1).
    { apply (encl_le_mono (Z.max (2 ^ 13) (Es + Et + 2 ^ 13 + 2 ^ 13) + 2 ^ 13));
        [lia | exact Ht1E]. }
    assert (Hi' : (S i <= 256)%nat) by lia.
    assert (HEt1 : 0 <= Et + (Es + 2 ^ 15)) by lia.
    assert (HEt2 : Et + (Es + 2 ^ 15) + Z.of_nat (S i) * (Es + 2 ^ 15) <= 2 ^ 59).
    { rewrite Nat2Z.inj_succ in *. nia. }
    destruct (IH t1 (Et + (Es + 2 ^ 15)) t' (sg * r * Y)%R Hi' Ht1 Ht1E' HEt1 HEt2 Hat1 Hwt1 H)
      as (A & B & C & D).
    split; [exact A |]. split.
    { apply (encl_le_mono (Et + (Es + 2 ^ 15) + Z.of_nat (S i) * (Es + 2 ^ 15))); [| exact B].
      rewrite (Nat2Z.inj_succ (S i)). nia. }
    split; [exact C |].
    replace (Y * sg ^ Nat.pred (S (S i)) / INR (fact (S (S i))))%R
      with (sg * r * Y * sg ^ Nat.pred (S i) / INR (fact (S i)))%R; [exact D |].
    assert (Hf : INR (fact (S i)) <> 0%R) by apply INR_fact_neq_0.
    rewrite (fact_simpl (S i)), mult_INR, (INR_IZR_INZ (S (S i))). fold m. unfold r.
    cbn [Nat.pred pow]. assert (Hm0 : m <> 0%R) by lra. clearbody m sg.
    field. split; assumption.
Qed.

Lemma ecw_params_j : forall n, 4 <= fst (DyadicExp.params n).
Proof.
intros n. unfold DyadicExp.params.
repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn [fst snd]; lia.
Qed.

Lemma ecw_pow_pred : forall x m, (1 <= m)%nat -> (x * x ^ Nat.pred m = x ^ m)%R.
Proof. intros x m Hm. destruct m as [|m]; [lia |]. reflexivity. Qed.

Lemma ecw_exp_le : forall x y, (x <= y)%R -> (exp x <= exp y)%R.
Proof.
intros x y H. destruct (Rle_lt_or_eq_dec _ _ H) as [H' | H'].
- apply Rlt_le, exp_increasing. exact H'.
- subst. lra.
Qed.

(** The series from [[0, 1]]: [u = s t] has the width of [s], a rounding
    per step relative to [amax s], and the truncation [amax s^(K-1)/K!]. *)
Lemma ecw_series :
  forall n s k u Es,
  level_ok n -> encl_ok n s -> encl_le Es s -> 0 <= Es <= 2 ^ 30 -> 1 <= k <= 256 ->
  (amax s <= / 8)%R -> DyadicExp.series n s k = Some u ->
  (wid u <= 6 / 5 * wid s +
     amax s * (5 * eps n + amax s ^ Nat.pred (Z.to_nat k) / INR (fact (Z.to_nat k))))%R /\
  (amax u <= 11 / 10 * (1 + eps n) * amax s)%R.
Proof.
intros n s k u Es Hn Hs HsE HEs Hk Has H.
unfold DyadicExp.series in H.
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate H].
destruct (Dyadic.from_f64 n DyadicExp.one) as [hi|] eqn:E2; [|discriminate H].
set (t0 := {| Dyadic.en_lo := Dyadic.dy_zero n; Dyadic.en_hi := hi |}) in H.
destruct (DyadicExp.series_loop n one_e s (Z.to_nat k) t0) as [t1|] eqn:E3; [|discriminate H].
destruct (ecw_point n _ _ Hn E1) as (Ho & HoE & _ & _ & Hwo & Hao).
rewrite dexp_one_R, Rabs_R1 in Hao.
destruct (from_f64_step n _ _ Hn E2) as (Hh & HhE & HhR & _). rewrite dexp_one_R in HhR.
destruct (dy_zero_ok n) as (Hz & HzR & _).
assert (Ht0 : encl_ok n t0).
{ unfold encl_ok, t0; cbn [Dyadic.en_lo Dyadic.en_hi].
  split; [exact Hz|]. split; [exact Hh|]. rewrite HzR, HhR. lra. }
assert (Ht0E : encl_le (2 ^ 13) t0).
{ unfold encl_le, t0; cbn [Dyadic.en_lo Dyadic.en_hi Dyadic.dy_zero Dyadic.dy_exp]. lia. }
assert (Hwt0 : wid t0 = 1%R).
{ unfold wid, lo_R, hi_R, t0; cbn [Dyadic.en_lo Dyadic.en_hi]. rewrite HzR, HhR. ring. }
assert (Hat0 : amax t0 = 1%R).
{ unfold amax, lo_R, hi_R, t0; cbn [Dyadic.en_lo Dyadic.en_hi].
  rewrite HzR, HhR, Rabs_R0, Rabs_R1. apply Rmax_right. lra. }
pose proof (ecw_eps n Hn) as He.
pose proof (wid_nonneg n s Hs) as Hws.
pose proof (amax_nonneg s) as Has0.
assert (HK : (Z.to_nat k <= 256)%nat) by lia.
assert (HE0 : 0 <= (2 ^ 13 : Z)) by lia.
assert (HEb : 2 ^ 13 + Z.of_nat (Z.to_nat k) * (Es + 2 ^ 15) <= 2 ^ 59)
  by (rewrite Z2Nat.id by lia; nia).
assert (Hat0' : (amax t0 <= 11 / 10)%R) by lra.
assert (Hwt0' : (wid t0 <= 16 / 15 * (11 / 20 * wid s + 5 / 2 * eps n) + 1)%R) by lra.
destruct (ecw_loop n one_e s Es Hn Ho HoE Hwo Hao Hs HsE HEs Has (Z.to_nat k) t0 (2 ^ 13) t1 1%R
  HK Ht0 Ht0E HE0 HEb Hat0' Hwt0' E3) as (Ht1 & Ht1E & Hat1 & Hwt1).
rewrite Rmult_1_l in Hwt1.
assert (Ss : encl_small s) by (apply (encl_le_small Es); [lia | exact HsE]).
assert (St1 : encl_small t1)
  by (apply (encl_le_small (2 ^ 13 + Z.of_nat (Z.to_nat k) * (Es + 2 ^ 15))); [lia | exact Ht1E]).
pose proof (encl_mul_width n s t1 u Hn Hs Ht1 Ss St1 H) as Wu.
pose proof (encl_mul_amax n s t1 u Hn Hs Ht1 Ss St1 H) as Au.
set (Tk := (amax s ^ Nat.pred (Z.to_nat k) / INR (fact (Z.to_nat k)))%R) in *.
assert (HTk : (0 <= Tk)%R).
{ unfold Tk, Rdiv. apply Rmult_le_pos; [apply pow_le; exact Has0 |].
  apply Rlt_le, Rinv_0_lt_compat, INR_fact_lt_0. }
pose proof (wid_nonneg n t1 Ht1) as Hwt10. pose proof (amax_nonneg t1) as Hat10.
set (sg := amax s) in *. set (ws := wid s) in *. set (ep := eps n) in *.
assert (P1 : (ws * amax t1 <= ws * (11 / 10))%R) by (apply Rmult_le_compat_l; lra).
assert (P2 : (sg * wid t1 <= sg * (16 / 15 * (11 / 20 * ws + 5 / 2 * ep) + Tk))%R)
  by (apply Rmult_le_compat_l; lra).
assert (P3 : (sg * ws <= / 8 * ws)%R) by (apply Rmult_le_compat_r; lra).
assert (P4 : (sg * amax t1 * ep <= sg * (11 / 10) * ep)%R).
{ apply Rmult_le_compat_r; [lra |]. apply Rmult_le_compat_l; lra. }
assert (P5 : (0 <= sg * ep)%R) by (apply Rmult_le_pos; lra).
split; [lra |].
assert (P6 : (sg * amax t1 * (1 + ep) <= sg * (11 / 10) * (1 + ep))%R).
{ apply Rmult_le_compat_r; [lra |]. apply Rmult_le_compat_l; lra. }
lra.
Qed.

(** [j] squarings: the width relative to [exp (- w)] grows from [om] by
    [om' = 2 (1 + 2^-9) om + 3 eps] per squaring, as long as it stays
    below [2^-9]. *)
Lemma ecw_square_loop :
  forall n j e Ee w om e',
  level_ok n -> encl_ok n e -> encl_le Ee e -> 0 <= Ee ->
  2 ^ Z.of_nat j * (Ee + 2 ^ 13) <= 2 ^ 60 ->
  encl_has e (exp (- w)) -> (0 <= om)%R -> (wid e <= om * exp (- w))%R ->
  ((2 * (1 + / 512)) ^ j * (om + 3 * eps n) <= / 512)%R ->
  DyadicExp.square_loop n j e = Some e' ->
  (wid e' <= (2 * (1 + / 512)) ^ j * (om + 3 * eps n) *
             exp (- (w * bpow radix2 (Z.of_nat j))))%R.
Proof.
intros n j. induction j as [|j IH]; intros e Ee w om e' Hn He HeE HE0 HEb Hw Hom Hwe Hb H.
- cbn [DyadicExp.square_loop] in H. injection H as <-.
  cbn [Z.of_nat bpow pow]. rewrite Rmult_1_r.
  pose proof (exp_pos (- w)) as Hx. pose proof (eps_pos n) as He0.
  assert (0 <= eps n * exp (- w))%R by (apply Rmult_le_pos; lra).
  lra.
- cbn [DyadicExp.square_loop] in H.
  destruct (Dyadic.encl_mul n e e) as [e1|] eqn:E1; [|discriminate H].
  assert (Hp : 0 < 2 ^ Z.of_nat j) by (apply Z.pow_pos_nonneg; lia).
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in HEb by lia.
  assert (HE1 : 0 <= Ee <= 2 ^ 60) by nia.
  destruct (mul_step n e e e1 Ee Ee Hn He He HeE HeE HE1 HE1 E1) as (H1 & H1E & H1v).
  assert (Hw1 : encl_has e1 (exp (- (w + w)))).
  { replace (exp (- (w + w))) with (exp (- w) * exp (- w))%R
      by (rewrite <- exp_plus; f_equal; ring).
    apply H1v; exact Hw. }
  assert (Se : encl_small e) by (apply (encl_le_small Ee); [lia | exact HeE]).
  pose proof (encl_mul_width n e e e1 Hn He He Se Se E1) as W1.
  pose proof (ecw_eps n Hn) as Heps.
  assert (Heps' : (0 < eps n <= / 1048576)%R) by lra.
  pose proof (exp_pos (- w)) as Hx.
  pose proof (wid_nonneg n e He) as Hwe0. pose proof (amax_nonneg e) as Hae0.
  assert (Hlam : (1 <= 2 * (1 + / 512))%R) by lra.
  assert (HLj : (1 <= (2 * (1 + / 512)) ^ j)%R) by (apply pow_R1_Rle; lra).
  cbn [pow] in Hb.
  assert (Hom1 : (om <= / 512)%R).
  { assert (HL : (1 <= 2 * (1 + / 512) * (2 * (1 + / 512)) ^ j)%R) by nra.
    assert (om + 3 * eps n <= 2 * (1 + / 512) * (2 * (1 + / 512)) ^ j * (om + 3 * eps n))%R
      by (rewrite <- (Rmult_1_l (om + 3 * eps n)) at 1; apply Rmult_le_compat_r; lra).
    lra. }
  assert (Hae : (amax e <= (1 + om) * exp (- w))%R).
  { change (lo_R e <= exp (- w) <= hi_R e)%R in Hw. unfold wid in Hwe.
    assert (0 <= om * exp (- w))%R by (apply Rmult_le_pos; lra).
    apply (amax_le n e); [exact He | lra | lra]. }
  pose proof (ecw_sqr_arith (exp (- w)) om (eps n) (wid e) (amax e) (Rlt_le _ _ Hx)
    (conj Hom Hom1) Heps' (conj Hwe0 Hwe) (conj Hae0 Hae)) as Sq.
  replace (exp (- w) * exp (- w))%R with (exp (- (w + w))) in Sq
    by (rewrite <- exp_plus; f_equal; ring).
  set (om' := (2 * (1 + / 512) * om + 3 * eps n)%R) in Sq.
  assert (Hom' : (0 <= om')%R) by (unfold om'; lra).
  assert (Hb' : ((2 * (1 + / 512)) ^ j * (om' + 3 * eps n) <= / 512)%R).
  { apply Rle_trans with ((2 * (1 + / 512)) ^ j * (2 * (1 + / 512) * (om + 3 * eps n)))%R.
    - apply Rmult_le_compat_l; [lra | unfold om'; lra].
    - lra. }
  assert (HE2 : 0 <= Ee + Ee + 2 ^ 13) by lia.
  assert (HE3 : 2 ^ Z.of_nat j * (Ee + Ee + 2 ^ 13 + 2 ^ 13) <= 2 ^ 60) by nia.
  assert (Hwe1 : (wid e1 <= om' * exp (- (w + w)))%R) by lra.
  pose proof (IH e1 (Ee + Ee + 2 ^ 13) (w + w)%R om' e' Hn H1 H1E HE2 HE3 Hw1 Hom' Hwe1 Hb' H)
    as C.
  replace (w * bpow radix2 (Z.of_nat (S j)))%R with ((w + w) * bpow radix2 (Z.of_nat j))%R.
  2:{ rewrite Nat2Z.inj_succ, <- Z.add_1_r, bpow_plus. change (bpow radix2 1) with 2%R. ring. }
  pose proof (exp_pos (- ((w + w) * bpow radix2 (Z.of_nat j)))) as Hx2.
  set (X := exp (- ((w + w) * bpow radix2 (Z.of_nat j)))) in *.
  apply Rle_trans with (1 := C).
  apply Rmult_le_compat_r; [lra |].
  apply Rle_trans with ((2 * (1 + / 512)) ^ j * (2 * (1 + / 512) * (om + 3 * eps n)))%R.
  + apply Rmult_le_compat_l; [lra | unfold om'; lra].
  + right. cbn [pow]. ring.
Qed.

Lemma exp_neg_width :
  forall n y e E,
  level_ok n -> encl_ok n y -> encl_le E y -> 0 <= E <= 2 ^ 29 + 2 ^ 20 ->
  (0 <= lo_R y)%R -> (hi_R y <= 7 / 10)%R -> (wid y <= / 1024)%R ->
  DyadicExp.exp_neg n y = Some e ->
  (wid e <= (2 * wid y + bpow radix2 (21 - dprec n)) * exp (- hi_R y))%R.
Proof.
intros n y e E Hn Hy HyE HE Hly Hhy Hwy H.
unfold DyadicExp.exp_neg in H.
pose proof (params_bounds n) as Hp.
pose proof (ecw_params_j n) as Hj4.
pose proof (proj1 (ecw_trunc n Hn)) as Tr.
destruct (DyadicExp.params n) as [j k]. cbn [fst snd] in Hp, Hj4, Tr.
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate H].
destruct (Dyadic.encl_shl n y (- j)) as [s|] eqn:E2; [|discriminate H].
destruct (DyadicExp.series n s k) as [u|] eqn:E3; [|discriminate H].
destruct (Dyadic.encl_sub n one_e u) as [e0|] eqn:E4; [|discriminate H].
destruct (ecw_point n _ _ Hn E1) as (Ho & HoE & _ & _ & Hwo & Hao).
rewrite dexp_one_R, Rabs_R1 in Hao.
destruct (point_has n _ _ Hn E1) as (_ & _ & Ho1). rewrite dexp_one_R in Ho1.
assert (HE1 : 0 <= E <= 2 ^ 60) by lia.
assert (Hj : - 2 ^ 20 <= - j <= 2 ^ 20) by lia.
destruct (shl_step n y (- j) s E Hn Hy HyE HE1 Hj E2) as (Hs & HsE & Hsv).
assert (Sy : encl_small y) by (apply (encl_le_small E); [lia | exact HyE]).
assert (Hj' : - 2 ^ 62 <= - j <= 2 ^ 62) by lia.
pose proof (encl_shl_width n y (- j) s Hn Hy Sy Hj' E2) as Wsh.
pose proof (encl_shl_amax n y (- j) s Hn Hy Sy Hj' E2) as Ash.
pose proof (encl_lo_le_hi n y Hy) as Hlhy.
assert (Hay : (amax y <= 7 / 10)%R) by (apply (amax_le n y); [exact Hy | lra | lra]).
pose proof (amax_nonneg y) as Hay0.
pose proof (wid_nonneg n y Hy) as Hwy0.
pose proof (bpow_gt_0 radix2 (- j)) as Hbj0.
assert (Hbj : (bpow radix2 (- j) <= / 16)%R).
{ apply Rle_trans with (bpow radix2 (-4)); [apply bpow_le; lia |].
  change (bpow radix2 (-4)) with (/ 16)%R. lra. }
assert (HBb : (bpow radix2 j * bpow radix2 (- j) = 1)%R).
{ rewrite <- bpow_plus, Z.add_opp_diag_r. reflexivity. }
pose proof (bpow_gt_0 radix2 j) as HBj0.
assert (HBj16 : (bpow radix2 j <= 65536)%R).
{ apply Rle_trans with (bpow radix2 16); [apply bpow_le; lia |].
  change (bpow radix2 16) with 65536%R. lra. }
set (bj := bpow radix2 (- j)) in *.
set (Bj := bpow radix2 j) in *.
set (w0 := (hi_R y * bj)%R).
assert (Hyh : encl_has y (hi_R y)) by (change (lo_R y <= hi_R y <= hi_R y)%R; lra).
assert (Hw0b : (w0 <= 7 / 160)%R).
{ unfold w0. apply Rle_trans with (7 / 10 * bj)%R; [apply Rmult_le_compat_r; lra | lra]. }
assert (Hw0 : (0 <= w0 <= 1)%R) by (split; [unfold w0; apply Rmult_le_pos; lra | lra]).
assert (HE2 : 0 <= E + Z.abs (- j) <= 2 ^ 30) by lia.
assert (Hk : 1 <= k <= 256) by lia.
destruct (series_correct n s k u (E + Z.abs (- j)) w0 Hn Hs HsE HE2 Hk (Hsv _ Hyh) Hw0 E3)
  as (Hu & HuE & Huv).
assert (Hsg : (amax s <= 7 / 160)%R).
{ rewrite Ash. apply Rle_trans with (7 / 10 * bj)%R; [apply Rmult_le_compat_r; lra | lra]. }
assert (Has : (amax s <= / 8)%R) by lra.
destruct (ecw_series n s k u (E + Z.abs (- j)) Hn Hs HsE HE2 Hk Has E3) as (Wu & Au).
assert (HE3 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
assert (HE4 : 0 <= 2 ^ 9 * (E + Z.abs (- j) + 2 ^ 15) <= 2 ^ 60) by lia.
destruct (sub_step n one_e u e0 _ _ Hn Ho Hu HoE HuE HE3 HE4 E4) as (He0 & He0E & He0v).
assert (Hev : encl_has e0 (exp (- w0))).
{ replace (exp (- w0)) with (1 - (1 - exp (- w0)))%R by ring. apply He0v; assumption. }
assert (So : encl_small one_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact HoE]).
assert (Su : encl_small u)
  by (apply (encl_le_small (2 ^ 9 * (E + Z.abs (- j) + 2 ^ 15))); [lia | exact HuE]).
pose proof (encl_sub_width_amax n one_e u e0 Hn Ho Hu So Su E4) as We0.
rewrite Hwo, Hao in We0.
(* The truncation. *)
assert (HK1 : (1 <= Z.to_nat k)%nat) by lia.
pose proof (ecw_eps n Hn) as Hep.
pose proof (amax_nonneg s) as Has0.
pose proof (amax_nonneg u) as Hau0.
pose proof (wid_nonneg n s Hs) as Hws0.
set (ep := eps n) in *.
set (K := Z.to_nat k) in *.
set (sg := amax s) in *. set (ws := wid s) in *.
assert (HF : (0 < INR (fact K))%R) by apply INR_fact_lt_0.
set (Tk := (sg ^ Nat.pred K / INR (fact K))%R) in *.
assert (HTk : (0 <= Tk)%R).
{ unfold Tk, Rdiv. apply Rmult_le_pos; [apply pow_le; exact Has0 |].
  apply Rlt_le, Rinv_0_lt_compat, HF. }
assert (F3 : (Bj * (sg * Tk) <= 65536 * ep)%R).
{ change 65536%R with (bpow radix2 16). apply Rle_trans with (2 := Tr).
  apply Rle_trans with (Bj * (3 / 4 * bj) ^ K * / INR (fact K))%R.
  - replace (Bj * (sg * Tk))%R with (Bj * sg ^ K * / INR (fact K))%R.
    2:{ unfold Tk. rewrite <- (ecw_pow_pred sg K HK1). unfold Rdiv. ring. }
    apply Rmult_le_compat_r; [apply Rlt_le, Rinv_0_lt_compat, HF |].
    apply Rmult_le_compat_l; [lra |].
    apply pow_incr. split; [exact Has0 |].
    rewrite Ash. apply Rmult_le_compat_r; lra.
  - right. unfold Rdiv. reflexivity. }
(* The width of [1 - u], relative to [e^-w0 >= 15/16]. *)
assert (P1 : (amax u <= / 20)%R).
{ assert (sg * ep <= 7 / 160 * ep)%R by (apply Rmult_le_compat_r; lra). lra. }
assert (P2 : (amax u * ep <= / 20 * ep)%R) by (apply Rmult_le_compat_r; lra).
assert (P3 : (0 <= sg * ep)%R) by (apply Rmult_le_pos; lra).
assert (P4 : (0 <= sg * Tk)%R) by (apply Rmult_le_pos; lra).
set (om0 := (16 / 15 * (6 / 5 * ws + 5 * (sg * ep) + sg * Tk + 21 / 10 * ep))%R).
assert (Hom0 : (0 <= om0)%R) by (unfold om0; lra).
pose proof (exp_ineq1_le (- w0)) as HE0.
assert (P5 : (om0 * (15 / 16) <= om0 * exp (- w0))%R) by (apply Rmult_le_compat_l; lra).
assert (Hwe0 : (wid e0 <= om0 * exp (- w0))%R) by (unfold om0 in *; lra).
(* The squarings. *)
assert (Hpj : 1 <= 2 ^ j <= 2 ^ 16).
{ split; [cut (0 < 2 ^ j); [lia | apply Z.pow_pos_nonneg; lia] | apply Z.pow_le_mono_r; lia]. }
set (Ee := Z.max (2 ^ 13) (2 ^ 9 * (E + Z.abs (- j) + 2 ^ 15)) + 2 ^ 13) in He0E.
assert (HEe : 0 <= Ee /\ Ee + 2 ^ 13 <= 2 ^ 39) by (unfold Ee; lia).
assert (HEb : 2 ^ Z.of_nat (Z.to_nat j) * (Ee + 2 ^ 13) <= 2 ^ 60).
{ rewrite Z2Nat.id by lia. nia. }
assert (HBj : (bpow radix2 1 ^ Z.to_nat j)%R = Bj).
{ unfold Bj. rewrite ecw_bpow_pow. f_equal. lia. }
change (bpow radix2 1) with 2%R in HBj.
assert (Hmu1 : (1 <= (1 + / 512) ^ Z.to_nat j)%R) by (apply pow_R1_Rle; lra).
assert (Hmu : ((1 + / 512) ^ Z.to_nat j <= 104 / 100)%R).
{ apply Rle_trans with ((1 + / 512) ^ 16)%R.
  - apply Rle_pow; [lra | lia].
  - cbn [pow]. lra. }
assert (Hlam : ((2 * (1 + / 512)) ^ Z.to_nat j = (1 + / 512) ^ Z.to_nat j * Bj)%R)
  by (rewrite Rpow_mult_distr, HBj; ring).
assert (Q1 : (Bj * ws = wid y)%R) by (rewrite Wsh;
  transitivity (wid y * (Bj * bj))%R; [ring | rewrite HBb; ring]).
assert (Q2 : (Bj * sg * ep <= 7 / 10 * ep)%R).
{ apply Rmult_le_compat_r; [lra |]. rewrite Ash.
  replace (Bj * (amax y * bj))%R with (amax y * (Bj * bj))%R by ring. rewrite HBb. lra. }
assert (Q3 : (Bj * ep <= 65536 * ep)%R) by (apply Rmult_le_compat_r; lra).
set (Q := (16 / 15 * (6 / 5 * wid y + 7 / 2 * ep + 65536 * ep + 21 / 10 * 65536 * ep) +
           3 * 65536 * ep)%R).
assert (Q4 : (Bj * (om0 + 3 * ep) <= Q)%R) by (unfold om0, Q; lra).
assert (Q5 : (0 <= Bj * (om0 + 3 * ep))%R) by (apply Rmult_le_pos; lra).
assert (Q6 : ((2 * (1 + / 512)) ^ Z.to_nat j * (om0 + 3 * ep) <= 104 / 100 * Q)%R).
{ rewrite Hlam, Rmult_assoc. apply Rmult_le_compat; lra. }
assert (Hb : ((2 * (1 + / 512)) ^ Z.to_nat j * (om0 + 3 * ep) <= / 512)%R)
  by (unfold Q in Q6; lra).
pose proof (ecw_square_loop n (Z.to_nat j) e0 Ee w0 om0 e Hn He0 He0E (proj1 HEe) HEb Hev
  Hom0 Hwe0 Hb H) as C.
rewrite Z2Nat.id in C by lia.
replace (w0 * bpow radix2 j)%R with (hi_R y) in C.
2:{ unfold w0. fold Bj. transitivity (hi_R y * (Bj * bj))%R; [rewrite HBb; ring | ring]. }
apply Rle_trans with (1 := C).
pose proof (exp_pos (- hi_R y)).
apply Rmult_le_compat_r; [lra |].
rewrite bpow_eps. change (bpow radix2 (21 - 1)) with 1048576%R. fold ep.
unfold Q in Q6. lra.
Qed.

(** One doubling [u (2 - u)] at [0 <= lo u]: [lo] stays at or above 0. *)
Lemma ecw_dbl_step :
  forall n two_e u d u1 v,
  level_ok n -> encl_ok n two_e -> encl_small two_e -> lo_R two_e = 2%R -> hi_R two_e = 2%R ->
  encl_ok n u -> encl_small u -> (0 <= lo_R u)%R -> encl_has u v -> (v <= 1)%R ->
  (wid u <= / 1073741824)%R ->
  Dyadic.encl_sub n two_e u = Some d -> encl_small d -> Dyadic.encl_mul n u d = Some u1 ->
  (wid u1 <= 2 * (1 + / 1073741824) * wid u + 5 * eps n * (v * (2 - v)))%R /\
  (0 <= lo_R u1)%R.
Proof.
intros n two_e u d u1 v Hn Ht St Hlt Hht Hu Su Hlu Hv Hv1 HW Ed Sd E1.
destruct (encl_sub_correct n two_e u Hn Ht Hu St Su) as (d' & Ed' & Hd & Vlo & Vhi & _).
rewrite Ed in Ed'. injection Ed' as <-.
rewrite Hlt in Vlo. rewrite Hht in Vhi.
pose proof (ecw_eps n Hn) as He.
change (lo_R u <= v <= hi_R u)%R in Hv.
pose proof (wid_nonneg n u Hu) as HW0.
assert (Hhu : (hi_R u = lo_R u + wid u)%R) by (unfold wid; ring).
assert (He' : (0 < eps n <= / 1099511627776)%R) by lra.
assert (K1 : (Rabs (2 - hi_R u) <= 2 - lo_R u)%R) by (apply Rabs_le; lra).
assert (K2 : (Rabs (2 - lo_R u) <= 2 - lo_R u)%R) by (apply Rabs_le; lra).
pose proof (amax_round n d _ _ _ Hn Vlo Vhi K1 K2) as Ad.
pose proof (wid_round n d _ _ _ Hn Vlo Vhi K1 K2) as Wd.
(* [lo d >= 0]. *)
pose proof (dround_err n false (2 - hi_R u) Hn) as Rd. rewrite <- Vlo in Rd.
rewrite (Rabs_pos_eq (2 - hi_R u)) in Rd by lra.
pose proof (Rle_abs (- (lo_R d - (2 - hi_R u)))) as Rd'. rewrite Rabs_Ropp in Rd'.
assert (Hp1 : (0 <= (2 - hi_R u) * (1 - eps n))%R) by (apply Rmult_le_pos; lra).
assert (Hld : (0 <= lo_R d)%R) by lra.
pose proof (encl_lo_le_hi n d Hd) as Hlhd.
pose proof (encl_lo_le_hi n u Hu) as Hlhu.
assert (Au : (amax u <= lo_R u + wid u)%R) by (apply (amax_le n u); [exact Hu | lra | lra]).
pose proof (amax_nonneg u) as Au0. pose proof (amax_nonneg d) as Ad0.
pose proof (wid_nonneg n d Hd) as Wd0.
pose proof (encl_mul_width n u d u1 Hn Hu Hd Su Sd E1) as Wu1.
pose proof (ecw_dbl_arith (lo_R u) (wid u) v (eps n) (amax d) (amax u) (wid d) Hlu
  ltac:(lra) Hv1 ltac:(lra) He' ltac:(lra) ltac:(lra) ltac:(lra)) as X.
split; [lra |].
(* [lo u1 >= 0]: the least corner is a product of numbers at or above 0. *)
destruct (encl_mul_correct n u d Hn Hu Hd Su Sd) as (c' & E' & _ & Ulo & _ & _).
rewrite E1 in E'. injection E' as <-.
set (m := Rmin (Rmin (Rmin (lo_R u * lo_R d) (lo_R u * hi_R d)) (hi_R u * lo_R d))
  (hi_R u * hi_R d)) in Ulo.
assert (Hm : (0 <= m)%R)
  by (apply (min4_case (fun z => 0 <= z)%R); apply Rmult_le_pos; lra).
pose proof (dround_err n false m Hn) as Rm. rewrite <- Ulo in Rm.
rewrite (Rabs_pos_eq m) in Rm by exact Hm.
pose proof (Rle_abs (- (lo_R u1 - m))) as Rm'. rewrite Rabs_Ropp in Rm'.
assert (Hp2 : (0 <= m * (1 - eps n))%R) by (apply Rmult_le_pos; lra).
lra.
Qed.

(** [j] doublings from a width at most [B]: each one doubles the width
    (times [1 + 2^-30]) and adds [5 eps (1 - e^-2w)]. *)
Lemma ecw_double_loop :
  forall n two_e j u Eu w B u',
  level_ok n -> encl_ok n two_e -> encl_le (2 ^ 13) two_e -> lo_R two_e = 2%R ->
  hi_R two_e = 2%R ->
  encl_ok n u -> encl_le Eu u -> 2 ^ 13 <= Eu ->
  2 ^ Z.of_nat j * (Eu + 2 ^ 14) <= 2 ^ 60 ->
  (0 <= w)%R -> encl_has u (1 - exp (- w)) -> (0 <= lo_R u)%R -> (wid u <= B)%R ->
  ((2 * (1 + / 1073741824)) ^ j * (B + 5 * eps n) <= / 1073741824)%R ->
  DyadicExp.double_loop n two_e j u = Some u' ->
  (wid u' <= (2 * (1 + / 1073741824)) ^ j *
             (B + 5 * eps n * (1 - exp (- (w * bpow radix2 (Z.of_nat j))))))%R.
Proof.
intros n two_e j. induction j as [|j IH];
  intros u Eu w B u' Hn Ht HtE Hlt Hht Hu HuE HE0 HEb Hw0 Hw Hlu HB Hb H.
- cbn [DyadicExp.double_loop] in H. injection H as <-.
  cbn [Z.of_nat bpow pow]. rewrite Rmult_1_r.
  assert (Hx : (exp (- w) <= 1)%R) by (rewrite <- exp_0; apply ecw_exp_le; lra).
  pose proof (eps_pos n) as He0.
  assert (0 <= eps n * (1 - exp (- w)))%R by (apply Rmult_le_pos; lra).
  lra.
- cbn [DyadicExp.double_loop] in H.
  destruct (Dyadic.encl_sub n two_e u) as [d|] eqn:E1; [|discriminate H].
  destruct (Dyadic.encl_mul n u d) as [u1|] eqn:E2; [|discriminate H].
  assert (Hp : 0 < 2 ^ Z.of_nat j) by (apply Z.pow_pos_nonneg; lia).
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in HEb by lia.
  assert (HE1 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
  assert (HE2 : 0 <= Eu <= 2 ^ 60) by nia.
  destruct (sub_step n two_e u d _ _ Hn Ht Hu HtE HuE HE1 HE2 E1) as (Hd & HdE & Hdv).
  assert (HE3 : 0 <= Z.max (2 ^ 13) Eu + 2 ^ 13 <= 2 ^ 60) by nia.
  destruct (mul_step n u d u1 _ _ Hn Hu Hd HuE HdE HE2 HE3 E2) as (H1 & H1E & H1v).
  assert (Ht2 : encl_has two_e 2) by (change (lo_R two_e <= 2 <= hi_R two_e)%R; lra).
  assert (Hw1 : encl_has u1 (1 - exp (- (w + w)))).
  { replace (1 - exp (- (w + w)))%R with ((1 - exp (- w)) * (2 - (1 - exp (- w))))%R.
    - apply H1v; [exact Hw | apply Hdv; assumption].
    - replace (- (w + w))%R with (- w + - w)%R by ring. rewrite exp_plus. ring. }
  assert (H1E' : encl_le (Eu + Eu + 2 ^ 14) u1).
  { apply (encl_le_mono (Eu + (Z.max (2 ^ 13) Eu + 2 ^ 13) + 2 ^ 13)); [lia | exact H1E]. }
  assert (HE4 : 2 ^ 13 <= Eu + Eu + 2 ^ 14) by lia.
  assert (HE5 : 2 ^ Z.of_nat j * (Eu + Eu + 2 ^ 14 + 2 ^ 14) <= 2 ^ 60) by nia.
  assert (St : encl_small two_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact HtE]).
  assert (Su : encl_small u) by (apply (encl_le_small Eu); [lia | exact HuE]).
  assert (Sd : encl_small d)
    by (apply (encl_le_small (Z.max (2 ^ 13) Eu + 2 ^ 13)); [lia | exact HdE]).
  pose proof (ecw_eps n Hn) as Hep.
  pose proof (wid_nonneg n u Hu) as Hwu0.
  assert (HLj : (1 <= (2 * (1 + / 1073741824)) ^ j)%R) by (apply pow_R1_Rle; lra).
  cbn [pow] in Hb.
  assert (HBb : (B <= / 1073741824)%R).
  { assert (B + 5 * eps n <= 2 * (1 + / 1073741824) * (2 * (1 + / 1073741824)) ^ j *
                               (B + 5 * eps n))%R.
    { rewrite <- (Rmult_1_l (B + 5 * eps n)) at 1. apply Rmult_le_compat_r; [lra |]. nra. }
    lra. }
  pose proof (exp_pos (- w)) as Hx.
  assert (Hv1 : (1 - exp (- w) <= 1)%R) by lra.
  assert (HWu : (wid u <= / 1073741824)%R) by lra.
  destruct (ecw_dbl_step n two_e u d u1 (1 - exp (- w)) Hn Ht St Hlt Hht Hu Su Hlu Hw Hv1 HWu
    E1 Sd E2) as (Wu1 & Hlu1).
  replace ((1 - exp (- w)) * (2 - (1 - exp (- w))))%R with (1 - exp (- (w + w)))%R in Wu1
    by (replace (- (w + w))%R with (- w + - w)%R by ring; rewrite exp_plus; ring).
  pose proof (exp_pos (- (w + w))) as Hx1.
  set (v1 := (1 - exp (- (w + w)))%R) in *.
  set (B' := (2 * (1 + / 1073741824) * B + 5 * eps n * v1)%R).
  assert (HB' : (wid u1 <= B')%R) by (unfold B'; lra).
  assert (P1 : (eps n * v1 <= eps n * 1)%R) by (apply Rmult_le_compat_l; [lra | unfold v1; lra]).
  assert (Hb' : ((2 * (1 + / 1073741824)) ^ j * (B' + 5 * eps n) <= / 1073741824)%R).
  { apply Rle_trans
      with ((2 * (1 + / 1073741824)) ^ j * (2 * (1 + / 1073741824) * (B + 5 * eps n)))%R.
    - apply Rmult_le_compat_l; [lra | unfold B'; lra].
    - lra. }
  assert (Hww : (0 <= w + w)%R) by lra.
  pose proof (IH u1 (Eu + Eu + 2 ^ 14) (w + w)%R B' u' Hn Ht HtE Hlt Hht H1 H1E' HE4 HE5 Hww Hw1
    Hlu1 HB' Hb' H) as C.
  replace (w * bpow radix2 (Z.of_nat (S j)))%R with ((w + w) * bpow radix2 (Z.of_nat j))%R.
  2:{ rewrite Nat2Z.inj_succ, <- Z.add_1_r, bpow_plus. change (bpow radix2 1) with 2%R. ring. }
  assert (Hbj : (1 <= bpow radix2 (Z.of_nat j))%R).
  { change 1%R with (bpow radix2 0). apply bpow_le. lia. }
  assert (Hvf : (v1 <= 1 - exp (- ((w + w) * bpow radix2 (Z.of_nat j))))%R).
  { unfold v1. assert (exp (- ((w + w) * bpow radix2 (Z.of_nat j))) <= exp (- (w + w)))%R.
    { apply ecw_exp_le. assert (w + w <= (w + w) * bpow radix2 (Z.of_nat j))%R by nra. lra. }
    lra. }
  assert (Hv10 : (0 <= v1)%R).
  { unfold v1. assert (exp (- (w + w)) <= 1)%R by (rewrite <- exp_0; apply ecw_exp_le; lra). lra. }
  set (vf := (1 - exp (- ((w + w) * bpow radix2 (Z.of_nat j))))%R) in *.
  assert (P2 : (eps n * v1 <= eps n * vf)%R) by (apply Rmult_le_compat_l; lra).
  assert (P3 : (0 <= eps n * vf)%R) by (apply Rmult_le_pos; lra).
  apply Rle_trans with (1 := C).
  apply Rle_trans
    with ((2 * (1 + / 1073741824)) ^ j * (2 * (1 + / 1073741824) * (B + 5 * eps n * vf)))%R.
  + apply Rmult_le_compat_l; [lra | unfold B'; lra].
  + right. cbn [pow]. ring.
Qed.

Lemma ecw_T_mono : forall n s s', (0 <= s <= s')%R -> (ecw_T n s <= ecw_T n s')%R.
Proof.
intros n s s' Hs. unfold ecw_T, Rdiv. apply Rmult_le_compat_r.
- apply Rlt_le, Rinv_0_lt_compat, INR_fact_lt_0.
- apply pow_incr. exact Hs.
Qed.

(** [expm1_neg] at a point [y <= 2]: the series' width relative to
    [y 2^-j], then [j] doublings, with [y <= 5/2 (1 - e^-y)]. *)
Lemma ecw_expm1 :
  forall n p u E,
  level_ok n -> encl_ok n p -> encl_le E p -> 0 <= E <= 2 ^ 21 ->
  wid p = 0%R -> (0 <= lo_R p <= 2)%R -> DyadicExp.expm1_neg n p = Some u ->
  (wid u <= 1001 / 1000 * (5 / 2 * (5 * eps n +
     ecw_T n (lo_R p * bpow radix2 (- fst (DyadicExp.params n)))) + 327680 * eps n) *
     (1 - exp (- lo_R p)))%R.
Proof.
intros n p u E Hn Hp HpE HE Hwp Hlp H.
unfold DyadicExp.expm1_neg in H.
pose proof (params_bounds n) as Hpb.
pose proof (ecw_params_j n) as Hj4.
pose proof (ecw_trunc n Hn) as (_ & _ & _ & Tr).
unfold ecw_T in Tr |- *.
destruct (DyadicExp.params n) as [j k]. cbn [fst snd] in Hpb, Hj4, Tr |- *.
destruct (Dyadic.encl_point n DyadicExp.two) as [two_e|] eqn:E1; [|discriminate H].
destruct (Dyadic.encl_shl n p (- j)) as [s|] eqn:E2; [|discriminate H].
destruct (DyadicExp.series n s k) as [u0|] eqn:E3; [|discriminate H].
destruct (ecw_point n _ _ Hn E1) as (Ht & HtE & Hlt & Hht & _ & _).
rewrite dexp_two_R in Hlt, Hht.
assert (HE1 : 0 <= E <= 2 ^ 60) by lia.
assert (Hj : - 2 ^ 20 <= - j <= 2 ^ 20) by lia.
destruct (shl_step n p (- j) s E Hn Hp HpE HE1 Hj E2) as (Hs & HsE & Hsv).
assert (Sp : encl_small p) by (apply (encl_le_small E); [lia | exact HpE]).
assert (Hj' : - 2 ^ 62 <= - j <= 2 ^ 62) by lia.
destruct (encl_shl_correct n p (- j) Hn Hp Sp Hj') as (s' & Es' & _ & Hls & Hhs & _).
rewrite E2 in Es'. injection Es' as <-.
pose proof (bpow_gt_0 radix2 (- j)) as Hbj0.
assert (Hbj : (bpow radix2 (- j) <= / 16)%R).
{ apply Rle_trans with (bpow radix2 (-4)); [apply bpow_le; lia |].
  change (bpow radix2 (-4)) with (/ 16)%R. lra. }
assert (Hb1j : bpow radix2 (1 - j) = (2 * bpow radix2 (- j))%R).
{ replace (1 - j) with (1 + - j) by ring. rewrite bpow_plus. reflexivity. }
assert (HBb : (bpow radix2 j * bpow radix2 (- j) = 1)%R).
{ rewrite <- bpow_plus, Z.add_opp_diag_r. reflexivity. }
pose proof (bpow_gt_0 radix2 j) as HBj0.
assert (HBj16 : (bpow radix2 j <= 65536)%R).
{ apply Rle_trans with (bpow radix2 16); [apply bpow_le; lia |].
  change (bpow radix2 16) with 65536%R. lra. }
rewrite Hb1j in Tr.
set (bj := bpow radix2 (- j)) in *.
set (Bj := bpow radix2 j) in *.
assert (Hhp : hi_R p = lo_R p) by (unfold wid in Hwp; lra).
set (y := lo_R p) in *.
rewrite Hhp in Hhs.
set (sv := (y * bj)%R) in *.
assert (Hsv0 : (0 <= sv)%R) by (unfold sv; apply Rmult_le_pos; lra).
assert (Hsv2 : (sv <= 2 * bj)%R) by (unfold sv; apply Rmult_le_compat_r; lra).
assert (Hsv8 : (sv <= / 8)%R) by lra.
assert (Hws : wid s = 0%R) by (unfold wid; rewrite Hls, Hhs; ring).
assert (Has : amax s = sv).
{ unfold amax. rewrite Hls, Hhs, Rmax_left by lra. apply Rabs_pos_eq. exact Hsv0. }
assert (Hpy : encl_has p y) by (change (y <= y <= hi_R p)%R; lra).
assert (Hsv01 : (0 <= sv <= 1)%R) by lra.
assert (HE2 : 0 <= E + Z.abs (- j) <= 2 ^ 30) by lia.
assert (Hk : 1 <= k <= 256) by lia.
destruct (series_correct n s k u0 (E + Z.abs (- j)) sv Hn Hs HsE HE2 Hk (Hsv _ Hpy) Hsv01 E3)
  as (Hu & HuE & Huv).
assert (Has8 : (amax s <= / 8)%R) by lra.
destruct (ecw_series n s k u0 (E + Z.abs (- j)) Hn Hs HsE HE2 Hk Has8 E3) as (Wu & _).
rewrite Hws, Has in Wu.
pose proof (ecw_eps n Hn) as Hep.
set (ep := eps n) in *.
set (K := Z.to_nat k) in *.
assert (HF : (0 < INR (fact K))%R) by apply INR_fact_lt_0.
set (T := (sv ^ Nat.pred K / INR (fact K))%R) in *.
assert (HT0 : (0 <= T)%R).
{ unfold T, Rdiv. apply Rmult_le_pos; [apply pow_le; exact Hsv0 |].
  apply Rlt_le, Rinv_0_lt_compat, HF. }
assert (HT : (T <= bpow radix2 (-50))%R).
{ apply Rle_trans with (2 := Tr). unfold T, Rdiv. apply Rmult_le_compat_r.
  - apply Rlt_le, Rinv_0_lt_compat, HF.
  - apply pow_incr. lra. }
change (bpow radix2 (-50)) with (/ 1125899906842624)%R in HT.
(* [lo u0 >= 0]: [1 - e^-sv >= sv - sv^2/2 >= 15/16 sv], and the width is below [sv / 2]. *)
pose proof (exp_rem_between sv 2 Hsv01 ltac:(lia)) as Bt.
assert (Hp2 : exp_psum sv 2 = (1 - sv)%R) by (cbn [exp_psum]; unfold exp_cterm; simpl; field).
assert (Hc2 : exp_cterm sv 2 = (sv ^ 2 / 2)%R) by (unfold exp_cterm; simpl; field).
rewrite Hp2, Hc2 in Bt.
assert (Hs2 : (0 <= sv ^ 2 / 2 <= sv / 16)%R) by (cbn [pow]; split; nra).
assert (Hev : (exp (- sv) <= 1 - sv + sv ^ 2 / 2)%R) by (destruct Bt; lra).
change (lo_R u0 <= 1 - exp (- sv) <= hi_R u0)%R in Huv.
assert (P1 : (sv * (5 * ep + T) <= sv * / 2)%R) by (apply Rmult_le_compat_l; lra).
assert (Hlu0 : (0 <= lo_R u0)%R) by (unfold wid in Wu; lra).
(* The doublings. *)
assert (Hpj : 1 <= 2 ^ j <= 2 ^ 16).
{ split; [cut (0 < 2 ^ j); [lia | apply Z.pow_pos_nonneg; lia] | apply Z.pow_le_mono_r; lia]. }
set (Eu := 2 ^ 9 * (E + Z.abs (- j) + 2 ^ 15)) in HuE.
assert (HEu : 2 ^ 13 <= Eu /\ Eu + 2 ^ 14 <= 2 ^ 31) by (unfold Eu; lia).
assert (HEb : 2 ^ Z.of_nat (Z.to_nat j) * (Eu + 2 ^ 14) <= 2 ^ 60).
{ rewrite Z2Nat.id by lia. nia. }
assert (HBj : (bpow radix2 1 ^ Z.to_nat j)%R = Bj).
{ unfold Bj. rewrite ecw_bpow_pow. f_equal. lia. }
change (bpow radix2 1) with 2%R in HBj.
assert (Hmu1 : (1 <= (1 + / 1073741824) ^ Z.to_nat j)%R) by (apply pow_R1_Rle; lra).
assert (Hmu : ((1 + / 1073741824) ^ Z.to_nat j <= 1001 / 1000)%R).
{ apply Rle_trans with ((1 + / 1073741824) ^ 16)%R.
  - apply Rle_pow; [lra | lia].
  - cbn [pow]. lra. }
assert (Hlam : ((2 * (1 + / 1073741824)) ^ Z.to_nat j =
                (1 + / 1073741824) ^ Z.to_nat j * Bj)%R)
  by (rewrite Rpow_mult_distr, HBj; ring).
set (B := (sv * (5 * ep + T))%R).
assert (HB0 : (0 <= B)%R) by (unfold B; apply Rmult_le_pos; lra).
assert (HwB : (wid u0 <= B)%R) by (unfold B; lra).
assert (HB8 : (B <= / 8 * (5 * ep + / 1125899906842624))%R).
{ unfold B. apply Rle_trans with (/ 8 * (5 * ep + T))%R; [apply Rmult_le_compat_r; lra | lra]. }
assert (Hb : ((2 * (1 + / 1073741824)) ^ Z.to_nat j * (B + 5 * ep) <= / 1073741824)%R).
{ rewrite Hlam, Rmult_assoc.
  apply Rle_trans
    with (1001 / 1000 * (65536 * (/ 8 * (5 * ep + / 1125899906842624) + 5 * ep)))%R; [| lra].
  apply Rmult_le_compat; [lra | apply Rmult_le_pos; lra | lra |].
  apply Rmult_le_compat; lra. }
pose proof (ecw_double_loop n two_e (Z.to_nat j) u0 Eu sv B u Hn Ht HtE Hlt Hht Hu HuE
  (proj1 HEu) HEb Hsv0 Huv Hlu0 HwB Hb H) as C.
fold ep in C. rewrite Z2Nat.id in C by lia.
replace (sv * bpow radix2 j)%R with y in C.
2:{ unfold sv. fold Bj. transitivity (y * (Bj * bj))%R; [rewrite HBb; ring | ring]. }
rewrite Hlam in C.
pose proof (ecw_expm1_lower y Hlp) as Hy.
set (vf := (1 - exp (- y))%R) in *.
assert (Hvf : (0 <= vf)%R) by lra.
assert (Q1 : (Bj * B = y * (5 * ep + T))%R).
{ unfold B, sv. transitivity (y * (5 * ep + T) * (Bj * bj))%R; [ring | rewrite HBb; ring]. }
assert (Q2 : (y * (5 * ep + T) <= 5 / 2 * vf * (5 * ep + T))%R)
  by (apply Rmult_le_compat_r; lra).
assert (Q3 : (Bj * (ep * vf) <= 65536 * (ep * vf))%R)
  by (apply Rmult_le_compat_r; [apply Rmult_le_pos |]; lra).
set (R := (vf * (5 / 2 * (5 * ep + T) + 327680 * ep))%R).
assert (Q4 : (Bj * (B + 5 * ep * vf) <= R)%R) by (unfold R; lra).
assert (Q5 : (0 <= Bj * (B + 5 * ep * vf))%R)
  by (apply Rmult_le_pos; [lra | apply Rplus_le_le_0_compat; [lra | apply Rmult_le_pos; lra]]).
apply Rle_trans with (1 := C). rewrite Rmult_assoc.
apply Rle_trans with (1001 / 1000 * R)%R.
- apply Rmult_le_compat; lra.
- right. unfold R. ring.
Qed.

(** At a point [y <= 1], as [ev_sinh] calls it. The second bound keeps
    the width small at the levels where [2^(94 - dprec n)] exceeds 1. *)
Lemma expm1_neg_width_1 :
  forall n p u E,
  level_ok n -> encl_ok n p -> encl_le E p -> 0 <= E <= 2 ^ 21 ->
  wid p = 0%R -> (0 <= lo_R p <= 1)%R -> DyadicExp.expm1_neg n p = Some u ->
  (wid u <= bpow radix2 (94 - dprec n) * (1 - exp (- lo_R p)))%R /\
  (wid u <= bpow radix2 (- 40) * (1 - exp (- lo_R p)))%R.
Proof.
intros n p u E Hn Hp HpE HE Hwp Hlp H.
pose proof (ecw_expm1 n p u E Hn Hp HpE HE Hwp ltac:(lra) H) as C.
pose proof (ecw_trunc n Hn) as (_ & T1 & _ & T3).
pose proof (bpow_gt_0 radix2 (- fst (DyadicExp.params n))) as Hb0.
set (bj := bpow radix2 (- fst (DyadicExp.params n))) in *.
assert (HT : (ecw_T n (lo_R p * bj) <= ecw_T n bj)%R).
{ apply ecw_T_mono. split; [apply Rmult_le_pos; lra |].
  rewrite <- (Rmult_1_l bj) at 2. apply Rmult_le_compat_r; lra. }
assert (HT' : (ecw_T n bj <= ecw_T n (bpow radix2 (1 - fst (DyadicExp.params n))))%R).
{ apply ecw_T_mono. split; [lra |]. apply bpow_le. lia. }
assert (HT0 : (0 <= ecw_T n (lo_R p * bj))%R).
{ unfold ecw_T, Rdiv. apply Rmult_le_pos.
  - apply pow_le, Rmult_le_pos; lra.
  - apply Rlt_le, Rinv_0_lt_compat, INR_fact_lt_0. }
pose proof (ecw_eps n Hn) as Hep.
assert (Hv : (0 <= 1 - exp (- lo_R p))%R).
{ assert (exp (- lo_R p) <= 1)%R by (rewrite <- exp_0; apply ecw_exp_le; lra). lra. }
set (v := (1 - exp (- lo_R p))%R) in *.
rewrite bpow_eps. change (bpow radix2 (-40)) with (/ 1099511627776)%R.
change (bpow radix2 (-50)) with (/ 1125899906842624)%R in T3.
replace (94 - 1) with 93 by reflexivity.
change (bpow radix2 91) with 2475880078570760549798248448%R in T1.
change (bpow radix2 93) with 9903520314283042199192993792%R.
set (t := ecw_T n (lo_R p * bj)) in *.
split; (apply Rle_trans with (1 := C); apply Rmult_le_compat_r; [exact Hv |]); lra.
Qed.

(** At a point [y <= 2], as [ev_tanh] calls it. *)
Lemma expm1_neg_width_2 :
  forall n p u E,
  level_ok n -> encl_ok n p -> encl_le E p -> 0 <= E <= 2 ^ 21 ->
  wid p = 0%R -> (0 <= lo_R p <= 2)%R -> DyadicExp.expm1_neg n p = Some u ->
  (wid u <= bpow radix2 (276 - dprec n) * (1 - exp (- lo_R p)))%R /\
  (wid u <= bpow radix2 (- 40) * (1 - exp (- lo_R p)))%R.
Proof.
intros n p u E Hn Hp HpE HE Hwp Hlp H.
pose proof (ecw_expm1 n p u E Hn Hp HpE HE Hwp Hlp H) as C.
pose proof (ecw_trunc n Hn) as (_ & _ & T2 & T3).
pose proof (bpow_gt_0 radix2 (- fst (DyadicExp.params n))) as Hb0.
assert (Hb1j : bpow radix2 (1 - fst (DyadicExp.params n)) =
               (2 * bpow radix2 (- fst (DyadicExp.params n)))%R).
{ replace (1 - fst (DyadicExp.params n)) with (1 + - fst (DyadicExp.params n)) by ring.
  rewrite bpow_plus. reflexivity. }
rewrite Hb1j in T2, T3.
set (bj := bpow radix2 (- fst (DyadicExp.params n))) in *.
assert (HT : (ecw_T n (lo_R p * bj) <= ecw_T n (2 * bj))%R).
{ apply ecw_T_mono. split; [apply Rmult_le_pos; lra |]. apply Rmult_le_compat_r; lra. }
assert (HT0 : (0 <= ecw_T n (lo_R p * bj))%R).
{ unfold ecw_T, Rdiv. apply Rmult_le_pos.
  - apply pow_le, Rmult_le_pos; lra.
  - apply Rlt_le, Rinv_0_lt_compat, INR_fact_lt_0. }
pose proof (ecw_eps n Hn) as Hep.
assert (Hv : (0 <= 1 - exp (- lo_R p))%R).
{ assert (exp (- lo_R p) <= 1)%R by (rewrite <- exp_0; apply ecw_exp_le; lra). lra. }
set (v := (1 - exp (- lo_R p))%R) in *.
rewrite bpow_eps. change (bpow radix2 (-40)) with (/ 1099511627776)%R.
change (bpow radix2 (-50)) with (/ 1125899906842624)%R in T3.
replace (276 - 1) with 275 by reflexivity.
set (t := ecw_T n (lo_R p * bj)) in *.
assert (H272 : (bpow radix2 272 * 8 = bpow radix2 275)%R).
{ change 8%R with (bpow radix2 3). rewrite <- bpow_plus. reflexivity. }
pose proof (bpow_gt_0 radix2 272) as H272p.
assert (Hm : (bpow radix2 272 * eps n <= bpow radix2 275 * eps n / 8)%R).
{ rewrite <- H272. lra. }
assert (H20 : (1048576 * eps n <= bpow radix2 275 * eps n)%R).
{ apply Rmult_le_compat_r; [lra |]. change 1048576%R with (bpow radix2 20). apply bpow_le. lia. }
assert (0 <= bpow radix2 272 * eps n)%R by (apply Rmult_le_pos; lra).
split; (apply Rle_trans with (1 := C); apply Rmult_le_compat_r; [exact Hv |]); lra.
Qed.
