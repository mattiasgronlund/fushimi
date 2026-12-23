(** * Widths of the series of sin and cos in the dyadic kernel

    [series n r odd] of [DyadicTrig] in [Model.v] evaluates by Horner's
    scheme in [z = r^2], from the enclosure [[0, 1]] of the remainder
    after [terms n z] terms, the series of [sin] (if [odd], then
    multiplied by [r]) or [cos] at [r] ([series_correct] of
    [DyTrigCore.v]). For [r] in [[0, 4/5]], [z] is at most 2/3, each step
    shrinks the width it is given by [hi z / ((2k+1+o) (2k+2+o))], at
    most 1/3, and [terms n z] leaves the remainder at most [2^-dprec n]
    wide. So the series of [sin] is at most [3/2 wid r + 16 hi r eps n]
    wide ([trs_series_sin_width]), and that of [cos] at most
    [2 hi r wid r + 16 eps n] ([trs_series_cos_width]). *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal DyRound DyConv DyOps DyDriver DyGrow
  DyConst DyExpCore DyExpRules DyExp ExpReal DyHypRules DyLogRules DyLogCore DyLog DyLogHyp
  TrigSeries DyTrigTiny DyCosSmall DySinSmall DyTanSmall DyTrigReduce DyTrigCore MpfrRound DyTrig
  DyTrigSeriesPos DyWidth.

Open Scope Z_scope.

(** ** Helpers *)

(** [0 < eps n <= 2^-10], the only bound on [eps n] that the steps below need. *)
Lemma trs_eps : forall n, level_ok n -> (0 < eps n <= / 1024)%R.
Proof.
intros n Hn. split; [apply eps_pos |].
apply (Rle_trans _ _ _ (eps_le n Hn)).
change (/ 1024)%R with (bpow radix2 (-10)). apply bpow_le. lia.
Qed.

(** [2^(-dprec n) = eps n / 2] *)
Lemma trs_bpow_eps : forall n, bpow radix2 (- dprec n) = (/ 2 * eps n)%R.
Proof.
intros n. unfold eps. replace (1 - dprec n) with (1 + (- dprec n)) by ring.
rewrite bpow_plus. change (bpow radix2 1) with 2%R. field.
Qed.

Lemma trs_bpow_pow : forall k i, (bpow radix2 k ^ i)%R = bpow radix2 (k * Z.of_nat i).
Proof.
intros k i. induction i as [|i IH].
- rewrite Z.mul_0_r. reflexivity.
- cbn [pow]. rewrite IH, <- bpow_plus. f_equal. lia.
Qed.

(** An enclosure above 0 has its upper bound as [amax]. *)
Lemma trs_amax_pos :
  forall a, (0 <= lo_R a)%R -> (lo_R a <= hi_R a)%R -> amax a = hi_R a.
Proof.
intros a H0 H1. unfold amax. rewrite !Rabs_pos_eq by lra. apply Rmax_right. exact H1.
Qed.

(** [prod_{k < i} (2k + 1) (2k + 2)], which is [(2i)!], and at most the
    product of the divisors [(2k + 1 + o) (2k + 2 + o)] of the first [i]
    steps of [series_loop]. *)
Fixpoint trs_prod (i : nat) : Z :=
  match i with
  | O => 1
  | S k => (2 * Z.of_nat k + 1) * (2 * Z.of_nat k + 2) * trs_prod k
  end.

Lemma trs_prod_pos : forall i, 0 < trs_prod i.
Proof. induction i as [|k IH]; cbn [trs_prod]; nia. Qed.

(** ** The number of terms

    [2^(70 n + 5) <= 3^(6 n + 5) (12 n + 10)!] at each level, so that
    [(2/3)^(6 n + 5) / (12 n + 10)! <= 2^(-64 n)]; the margin is least,
    9.7 bits, at [n = 2]. *)
Definition trs_checkb (n : nat) : bool :=
  2 ^ Z.of_nat (70 * n + 5) <=? 3 ^ Z.of_nat (6 * n + 5) * trs_prod (6 * n + 5).

Lemma trs_check_all : forallb trs_checkb (seq 1 64) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(** The cap [6 n + 5] of [terms] is enough for [0 <= h <= 2/3]. *)
Lemma trs_terms_cap :
  forall n h,
  level_ok n -> (0 <= h <= 2 / 3)%R ->
  (h ^ (6 * n + 5) / IZR (trs_prod (6 * n + 5)) <= bpow radix2 (- dprec n))%R.
Proof.
intros n h Hn Hh.
assert (Hin : In n (seq 1 64)) by (apply in_seq; unfold level_ok in Hn; lia).
pose proof (proj1 (forallb_forall _ (seq 1 64)) trs_check_all n Hin) as C.
unfold trs_checkb in C. apply Z.leb_le, IZR_le in C.
rewrite mult_IZR, <- !pow_IZR in C.
set (K := (6 * n + 5)%nat) in *.
set (P := IZR (trs_prod K)) in *.
assert (HP : (0 < P)%R) by (apply IZR_lt, trs_prod_pos).
assert (H3 : (h ^ K * 3 ^ K <= 2 ^ K)%R).
{ rewrite <- Rpow_mult_distr. apply pow_incr. lra. }
set (T := bpow radix2 (dprec n)).
assert (HT : (0 < T)%R) by apply bpow_gt_0.
assert (E2 : (2 ^ (70 * n + 5) = 2 ^ K * T)%R).
{ replace (70 * n + 5)%nat with (K + 64 * n)%nat by (unfold K; lia).
  rewrite pow_add. f_equal. unfold T, dprec.
  change 2%R with (bpow radix2 1). rewrite trs_bpow_pow. f_equal. lia. }
rewrite E2 in C.
assert (HB : (0 < 3 ^ K)%R) by (apply pow_lt; lra).
assert (A1 : (h ^ K * 3 ^ K * T <= 2 ^ K * T)%R) by (apply Rmult_le_compat_r; lra).
assert (A2 : (h ^ K * T * 3 ^ K <= P * 3 ^ K)%R) by lra.
apply Rmult_le_reg_r in A2; [| exact HB].
rewrite bpow_opp. fold T. unfold Rdiv.
apply Rmult_le_reg_r with (P * T)%R; [apply Rmult_lt_0_compat; assumption |].
replace (h ^ K * / P * (P * T))%R with (h ^ K * T)%R by (field; lra).
replace (/ T * (P * T))%R with P by (field; lra).
exact A2.
Qed.

(** For [0 <= hi z <= 2/3], [hi z ^ K / (2K)! <= 2^(-dprec n)] for [K =
    terms n z]. If [exp (hi z) >= -64 n], [K] is the cap [6 n + 5]
    ([trs_terms_cap]). Otherwise [hi z < 2^-e] with [e = -64 n - exp (hi
    z) > 0], and [K] is the cap or [(64 n + 3 + e) / e], whose product
    with [e] is at least [64 n]. *)
Lemma trs_terms :
  forall n z,
  level_ok n -> encl_ok n z -> (0 <= hi_R z <= 2 / 3)%R ->
  (hi_R z ^ Z.to_nat (DyadicTrig.terms n z) / IZR (trs_prod (Z.to_nat (DyadicTrig.terms n z)))
   <= bpow radix2 (- dprec n))%R.
Proof.
intros n z Hn (_ & Hhi & _) Hh. unfold hi_R in *.
pose proof (trs_terms_cap n _ Hn Hh) as Hcap.
replace (6 * n + 5)%nat with (Z.to_nat (6 * Z.of_nat n + 5)) in Hcap by lia.
unfold DyadicTrig.terms. cbv zeta.
destruct (Z.leb_spec (- (64 * Z.of_nat n)) (Dyadic.dy_exp (Dyadic.en_hi z))) as [Hle | Hlt].
{ exact Hcap. }
cbv iota.
set (e := - (64 * Z.of_nat n) - Dyadic.dy_exp (Dyadic.en_hi z)).
assert (He : 0 < e) by (unfold e; lia).
destruct (dy_cases n _ Hn Hhi) as [(_ & _ & _ & Z0 & _) | (_ & _ & Hmag)].
{ exfalso. unfold level_ok in Hn. lia. }
rewrite Rabs_pos_eq in Hmag by lra.
set (x := Dyadic.dy_R (Dyadic.en_hi z)) in *.
assert (Hlt2 : (x < bpow radix2 (- e))%R).
{ replace (- e) with (Dyadic.dy_exp (Dyadic.en_hi z) + dprec n) by (unfold e, dprec; ring).
  lra. }
destruct (Z.min_spec (6 * Z.of_nat n + 5) ((64 * Z.of_nat n + 3 + e) / e))
  as [(_ & ->) | (_ & ->)]; [exact Hcap |].
set (q := (64 * Z.of_nat n + 3 + e) / e).
assert (Hq0 : 0 <= q) by (apply Z.div_pos; lia).
assert (Hqe : 64 * Z.of_nat n <= e * q).
{ pose proof (Z.div_mod (64 * Z.of_nat n + 3 + e) e ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound (64 * Z.of_nat n + 3 + e) e He) as Mo. fold q in D. lia. }
assert (Hx0 : (0 <= x ^ Z.to_nat q)%R) by (apply pow_le; lra).
assert (HP : (1 <= IZR (trs_prod (Z.to_nat q)))%R).
{ apply IZR_le. pose proof (trs_prod_pos (Z.to_nat q)). lia. }
assert (HiP : (0 < / IZR (trs_prod (Z.to_nat q)) <= 1)%R).
{ split; [apply Rinv_0_lt_compat; lra |].
  rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
apply Rle_trans with (x ^ Z.to_nat q)%R.
{ unfold Rdiv. apply Rle_trans with (x ^ Z.to_nat q * 1)%R; [| lra].
  apply Rmult_le_compat_l; lra. }
apply Rle_trans with (bpow radix2 (- e) ^ Z.to_nat q)%R; [apply pow_incr; lra |].
rewrite trs_bpow_pow, Z2Nat.id by exact Hq0. apply bpow_le. unfold dprec. nia.
Qed.

(** ** The loop of [series]

    For [z] in [[0, 2/3]] and [t] in [[0, 1]], a step [t' = 1 - z t / d]
    with [d = (2k + 1 + o) (2k + 2 + o) >= d0 = (1 + o) (2 + o)] keeps [t']
    in [[0, 1]] ([sp_loop]) and has [wid t' <= c wid t + wid z / d + 2 eps
    + 6.1 c eps] with [c = hi z / d <= 2/3 / d0]: [p = z t] has width
    [wid z + hi z wid t + 2 hi z eps] and [amax] [hi z (1 + eps)] at most
    ([encl_mul_width]), [q = p / d] adds [2 c (1 + eps) eps]
    ([encl_div_u64_width]), and [1 - q] adds [2 (1 + c (1 + eps)^2) eps]
    ([encl_sub_width_amax]). So for [G] with [2/3 / d0 G + wid z / d0 + (2
    + 6.1 (2/3 / d0)) eps <= G], a width at most [G + Y] becomes at most [G
    + c Y <= G + hi z Y / ((2k + 1) (2k + 2))], and [i] steps leave [G +
    hi z^i / (2i)! Y]. The exponents grow as in [sp_loop]. *)
Lemma trs_loop :
  forall n one_e z o Ez G,
  level_ok n -> encl_ok n one_e -> encl_le (2 ^ 13) one_e ->
  lo_R one_e = 1%R -> hi_R one_e = 1%R ->
  encl_ok n z -> encl_le Ez z -> 0 <= Ez <= 2 ^ 40 -> (0 <= lo_R z)%R -> (hi_R z <= 2 / 3)%R ->
  0 <= o <= 1 -> (0 <= G)%R ->
  (2 / 3 * / IZR ((1 + o) * (2 + o)) * G + wid z * / IZR ((1 + o) * (2 + o)) +
   (2 + 61 / 10 * (2 / 3 * / IZR ((1 + o) * (2 + o)))) * eps n <= G)%R ->
  forall i t Et t' Y,
  Z.of_nat i <= 389 ->
  encl_ok n t -> encl_le Et t -> 0 <= Et -> Et + Z.of_nat i * (Ez + 2 ^ 15) <= 2 ^ 59 ->
  (0 <= lo_R t)%R -> (hi_R t <= 1)%R -> (0 <= Y)%R -> (wid t <= G + Y)%R ->
  DyadicTrig.series_loop n one_e z o i t = Some t' ->
  encl_ok n t' /\ encl_le (Et + Z.of_nat i * (Ez + 2 ^ 15)) t' /\
  (0 <= lo_R t')%R /\ (hi_R t' <= 1)%R /\
  (wid t' <= G + hi_R z ^ i / IZR (trs_prod i) * Y)%R.
Proof.
intros n one_e z o Ez G Hn Ho HoE Hol Hoh Hz HzE HEz Hz0 Hz1 Ho01 HG0 HG i.
pose proof (trs_eps n Hn) as He.
set (iD0 := (/ IZR ((1 + o) * (2 + o)))%R) in HG.
assert (HD0 : (0 < IZR ((1 + o) * (2 + o)))%R) by (apply IZR_lt; nia).
assert (HiD0 : (0 < iD0)%R) by (apply Rinv_0_lt_compat; exact HD0).
pose proof (wid_nonneg n z Hz) as Hwz.
assert (Rz : (lo_R z <= hi_R z)%R) by exact (encl_lo_le_hi n z Hz).
assert (Haz : amax z = hi_R z) by (apply trs_amax_pos; lra).
assert (Hwo : wid one_e = 0%R) by (unfold wid; rewrite Hol, Hoh; ring).
assert (Hao : amax one_e = 1%R) by (rewrite trs_amax_pos; lra).
induction i as [|k IH]; intros t Et t' Y Hi Ht HtE HEt0 HEt Htl0 Hth1 HY Hwt H.
- cbn [DyadicTrig.series_loop] in H. injection H as <-.
  split; [exact Ht|]. split; [rewrite Z.mul_0_l, Z.add_0_r; exact HtE|].
  split; [exact Htl0|]. split; [exact Hth1|].
  cbn [trs_prod pow]. unfold Rdiv. rewrite Rinv_1. lra.
- cbn [DyadicTrig.series_loop] in H.
  set (d := (2 * Z.of_nat k + 1 + o) * (2 * Z.of_nat k + 2 + o)) in H.
  destruct (Dyadic.encl_mul n z t) as [p|] eqn:Ep; [|discriminate H].
  destruct (Dyadic.encl_div_u64 n p d) as [q|] eqn:Eq; [|discriminate H].
  destruct (Dyadic.encl_sub n one_e q) as [t1|] eqn:Et1; [|discriminate H].
  rewrite Nat2Z.inj_succ in Hi, HEt.
  assert (HEt' : Et <= 2 ^ 59) by nia.
  (* The divisor is at least [d0] and [(2k + 1) (2k + 2)], and at most
     [(2 * 388 + 2) (2 * 388 + 3)]. *)
  assert (Hd2 : 2 <= d).
  { unfold d. apply (Z.le_trans _ (1 * 2)); [lia | apply Z.mul_le_mono_nonneg; lia]. }
  assert (Hd : 0 < d < 2 ^ 64).
  { split; [lia|]. unfold d.
    apply (Z.le_lt_trans _ (780 * 780)); [apply Z.mul_le_mono_nonneg; lia | lia]. }
  set (Qk := (2 * Z.of_nat k + 1) * (2 * Z.of_nat k + 2)).
  assert (HQ0 : (0 < IZR Qk)%R) by (apply IZR_lt; unfold Qk; nia).
  assert (HQd : (IZR Qk <= IZR d)%R) by (apply IZR_le; unfold Qk, d; nia).
  assert (HDd : (IZR ((1 + o) * (2 + o)) <= IZR d)%R) by (apply IZR_le; unfold d; nia).
  assert (HE1 : 0 <= Ez <= 2 ^ 60) by lia.
  assert (HE2 : 0 <= Et <= 2 ^ 60) by lia.
  destruct (mul_step n z t p Ez Et Hn Hz Ht HzE HtE HE1 HE2 Ep) as (Hp & HpE & _).
  assert (HE3 : 0 <= Ez + Et + 2 ^ 13 <= 2 ^ 60) by lia.
  destruct (div_u64_step n p d q _ Hn Hp HpE HE3 Hd Eq) as (Hq & HqE & _).
  assert (HE4 : 0 <= (2 ^ 13 : Z) <= 2 ^ 60) by lia.
  assert (HE5 : 0 <= Ez + Et + 2 ^ 13 + 2 ^ 13 <= 2 ^ 60) by lia.
  destruct (sub_step n one_e q t1 _ _ Hn Ho Hq HoE HqE HE4 HE5 Et1) as (Ht1 & Ht1E & _).
  assert (Sz : encl_small z) by (apply (encl_le_small Ez); [lia | exact HzE]).
  assert (St : encl_small t) by (apply (encl_le_small Et); [lia | exact HtE]).
  assert (Sp : encl_small p) by (apply (encl_le_small (Ez + Et + 2 ^ 13)); [lia | exact HpE]).
  assert (Sq : encl_small q)
    by (apply (encl_le_small (Ez + Et + 2 ^ 13 + 2 ^ 13)); [lia | exact HqE]).
  assert (So : encl_small one_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact HoE]).
  (* [t1] lies in [(0, 1]], as in [sp_loop]. *)
  destruct (sp_mul_pos n z t p Hn Hz Ht Sz St Hz0 Htl0 Ep) as (_ & Vpl & Vph).
  destruct (encl_div_u64_correct n p d Hn Hp Sp Hd) as (q' & Eq' & _ & Vql & Vqh & _).
  rewrite Eq in Eq'. injection Eq' as <-.
  destruct (encl_sub_correct n one_e q Hn Ho Hq So Sq) as (t1' & Et1' & _ & Vtl & Vth & _).
  rewrite Et1 in Et1'. injection Et1' as <-.
  assert (Rt : (lo_R t <= hi_R t)%R) by exact (encl_lo_le_hi n t Ht).
  assert (Hp0 : (0 <= lo_R p)%R)
    by (rewrite Vpl; apply sp_rd_nonneg; [exact Hn | apply Rmult_le_pos; lra]).
  assert (Hp1 : (hi_R p <= 1)%R) by (rewrite Vph; apply sp_ru_le1; [exact Hn | nra]).
  assert (Hiv : (0 < / IZR d <= / 2)%R).
  { assert (D : (2 <= IZR d)%R) by (apply IZR_le; exact Hd2).
    split; [apply Rinv_0_lt_compat; lra | apply Rinv_le_contravar; lra]. }
  unfold Rdiv in Vql, Vqh.
  assert (Hq0 : (0 <= lo_R q)%R) by (rewrite Vql; apply sp_rd_nonneg; [exact Hn | nra]).
  assert (Hq1 : (hi_R q < 1)%R) by (rewrite Vqh; apply sp_ru_lt1; [exact Hn | nra]).
  assert (Ht1p : (0 < lo_R t1)%R)
    by (rewrite Vtl, Hol; apply sp_rd_pos; [exact Hn | lra]).
  assert (Ht11 : (hi_R t1 <= 1)%R)
    by (rewrite Vth, Hoh; apply sp_ru_le1; [exact Hn | lra]).
  (* The widths of [p], [q] and [t1]. *)
  pose proof (encl_mul_width n z t p Hn Hz Ht Sz St Ep) as Wp.
  pose proof (encl_mul_amax n z t p Hn Hz Ht Sz St Ep) as Ap.
  pose proof (encl_div_u64_width n p d q Hn Hp Sp Hd Eq) as Wq.
  pose proof (encl_div_u64_amax n p d q Hn Hp Sp Hd Eq) as Aq.
  pose proof (encl_sub_width_amax n one_e q t1 Hn Ho Hq So Sq Et1) as Wt1.
  assert (Hat : amax t = hi_R t) by (apply trs_amax_pos; lra).
  rewrite Haz, Hat in Wp, Ap. rewrite Hwo, Hao in Wt1. unfold Rdiv in Wq, Aq.
  set (id := (/ IZR d)%R) in Wq, Aq, Hiv.
  assert (Hid1 : (id <= iD0)%R) by (unfold id, iD0; apply Rinv_le_contravar; lra).
  assert (Hid2 : (id <= / IZR Qk)%R) by (unfold id; apply Rinv_le_contravar; lra).
  pose proof (wid_nonneg n t Ht) as Hwt0.
  pose proof (amax_nonneg p) as Hap0.
  pose proof (amax_nonneg q) as Haq0.
  assert (Hh0 : (0 <= hi_R z)%R) by lra.
  (* [p] *)
  assert (B1 : (wid z * hi_R t <= wid z * 1)%R) by (apply Rmult_le_compat_l; lra).
  assert (B2 : (hi_R z * hi_R t <= hi_R z * 1)%R) by (apply Rmult_le_compat_l; lra).
  assert (B3 : (hi_R z * hi_R t * eps n <= hi_R z * 1 * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (Wp' : (wid p <= wid z + hi_R z * wid t + 2 * hi_R z * eps n)%R) by lra.
  assert (Ap' : (amax p <= hi_R z * (1 + eps n))%R) by lra.
  (* [q] *)
  assert (B5 : (wid p * id <= (wid z + hi_R z * wid t + 2 * hi_R z * eps n) * id)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (B6 : (amax p * id <= hi_R z * (1 + eps n) * id)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (B7 : (amax p * id * eps n <= hi_R z * (1 + eps n) * id * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (B8 : (amax q * eps n <= hi_R z * (1 + eps n) * id * (1 + eps n) * eps n)%R).
  { apply Rmult_le_compat_r; [lra |].
    apply Rle_trans with (amax p * id * (1 + eps n))%R; [exact Aq |].
    apply Rmult_le_compat_r; lra. }
  (* [t1]: the terms in [c eps^2] and [c eps^3] are below [c eps / 1024]. *)
  assert (Hc0 : (0 <= hi_R z * id)%R) by (apply Rmult_le_pos; lra).
  assert (Hce0 : (0 <= hi_R z * id * eps n)%R) by (apply Rmult_le_pos; lra).
  assert (Hcee0 : (0 <= hi_R z * id * eps n * eps n)%R) by (apply Rmult_le_pos; lra).
  assert (B9 : (hi_R z * id * eps n * eps n <= hi_R z * id * eps n * / 1024)%R)
    by (apply Rmult_le_compat_l; lra).
  assert (B10 : (hi_R z * id * eps n * eps n * eps n <= hi_R z * id * eps n * eps n * / 1024)%R)
    by (apply Rmult_le_compat_l; lra).
  assert (B11 : (hi_R z * id <= 2 / 3 * iD0)%R) by (apply Rmult_le_compat; lra).
  assert (B12 : (hi_R z * id * eps n <= 2 / 3 * iD0 * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (B13 : (hi_R z * id * wid t <= hi_R z * id * (G + Y))%R)
    by (apply Rmult_le_compat_l; lra).
  assert (B14 : (hi_R z * id * G <= 2 / 3 * iD0 * G)%R) by (apply Rmult_le_compat_r; lra).
  assert (B15 : (wid z * id <= wid z * iD0)%R) by (apply Rmult_le_compat_l; lra).
  assert (B16 : (hi_R z * id * Y <= hi_R z * / IZR Qk * Y)%R).
  { apply Rmult_le_compat_r; [exact HY |]. apply Rmult_le_compat_l; lra. }
  assert (Hwt1 : (wid t1 <= G + hi_R z * / IZR Qk * Y)%R) by lra.
  (* The rest of the loop. *)
  assert (Ht1E' : encl_le (Et + (Ez + 2 ^ 15)) t1).
  { apply (encl_le_mono (Z.max (2 ^ 13) (Ez + Et + 2 ^ 13 + 2 ^ 13) + 2 ^ 13));
      [lia | exact Ht1E]. }
  assert (Hk : Z.of_nat k <= 389) by lia.
  assert (HEt1 : 0 <= Et + (Ez + 2 ^ 15)) by lia.
  assert (HEt2 : Et + (Ez + 2 ^ 15) + Z.of_nat k * (Ez + 2 ^ 15) <= 2 ^ 59) by nia.
  assert (HY' : (0 <= hi_R z * / IZR Qk * Y)%R).
  { apply Rmult_le_pos; [apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra] | lra]. }
  destruct (IH t1 (Et + (Ez + 2 ^ 15)) t' (hi_R z * / IZR Qk * Y)%R Hk Ht1 Ht1E' HEt1 HEt2
    (Rlt_le _ _ Ht1p) Ht11 HY' Hwt1 H) as (A & B & C & D & F).
  split; [exact A|]. split.
  + apply (encl_le_mono (Et + (Ez + 2 ^ 15) + Z.of_nat k * (Ez + 2 ^ 15))); [| exact B].
    rewrite Nat2Z.inj_succ. nia.
  + split; [exact C|]. split; [exact D|].
    assert (NQ : IZR Qk <> 0%R) by lra.
    assert (NP : IZR (trs_prod k) <> 0%R) by (apply not_0_IZR; pose proof (trs_prod_pos k); lia).
    replace (hi_R z ^ S k / IZR (trs_prod (S k)) * Y)%R
      with (hi_R z ^ k / IZR (trs_prod k) * (hi_R z * / IZR Qk * Y))%R; [exact F |].
    change (trs_prod (S k)) with (Qk * trs_prod k). rewrite mult_IZR. cbn [pow].
    field. split; assumption.
Qed.

(** ** [series]

    [z = r r] has [amax z = hi z <= (4/5)^2 (1 + eps) <= 2/3] and [wid z
    <= 2 hi r wid r + 2 hi r^2 eps] ([encl_mul_width]). The loop starts
    from [[0, 1]], of width 1, so after [K = terms n z] steps ([trs_loop],
    [trs_terms]) [wid t <= G + eps / 2], with [G = 3/4 wid z + 6.15 eps]
    for [cos] ([d0 = 2]) and [G = 3/16 wid z + 3.1 eps] for [sin] ([d0 =
    6]). Then [cos] is [t], and [sin] is [r t], of width at most [wid r +
    hi r wid t + 2 hi r eps]. The exponents are bounded as in
    [sp_series]. *)
Lemma trs_series :
  forall n r odd c E,
  level_ok n -> encl_ok n r -> encl_le E r -> 0 <= E <= 2 ^ 34 ->
  (0 <= lo_R r)%R -> (hi_R r <= 4 / 5)%R ->
  DyadicTrig.series n r odd = Some c ->
  (odd = true -> (wid c <= 3 / 2 * wid r + 16 * hi_R r * eps n)%R) /\
  (odd = false -> (wid c <= 2 * hi_R r * wid r + 16 * eps n)%R).
Proof.
intros n r odd c E Hn Hr HrE HE Hr0 Hr1 H. unfold DyadicTrig.series in H.
pose proof (trs_eps n Hn) as He.
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate H].
destruct (Dyadic.encl_mul n r r) as [z|] eqn:Ez; [|discriminate H].
destruct (point_step n _ _ Hn E1) as (Ho & HoE & Hol & Hoh & _).
rewrite dexp_one_R in Hol, Hoh.
assert (HE1 : 0 <= E <= 2 ^ 60) by lia.
destruct (mul_step n r r z _ _ Hn Hr Hr HrE HrE HE1 HE1 Ez) as (Hz & HzE & _).
assert (Sr : encl_small r) by (apply (encl_le_small E); [lia | exact HrE]).
destruct (sp_mul_pos n r r z Hn Hr Hr Sr Sr Hr0 Hr0 Ez) as (_ & Vzl & _).
assert (Rr : (lo_R r <= hi_R r)%R) by exact (encl_lo_le_hi n r Hr).
assert (Rz : (lo_R z <= hi_R z)%R) by exact (encl_lo_le_hi n z Hz).
assert (Hz0 : (0 <= lo_R z)%R)
  by (rewrite Vzl; apply sp_rd_nonneg; [exact Hn | apply Rmult_le_pos; assumption]).
(* [z = r r] *)
assert (Har : amax r = hi_R r) by (apply trs_amax_pos; lra).
assert (Haz : amax z = hi_R z) by (apply trs_amax_pos; lra).
pose proof (encl_mul_width n r r z Hn Hr Hr Sr Sr Ez) as Wz.
pose proof (encl_mul_amax n r r z Hn Hr Hr Sr Sr Ez) as Az.
rewrite Har in Wz, Az. rewrite Haz in Az.
assert (Hxx : (hi_R r * hi_R r <= 16 / 25)%R) by nra.
assert (F0 : (hi_R r * hi_R r * (1 + eps n) <= 16 / 25 * (1 + eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (Hz1 : (hi_R z <= 2 / 3)%R) by lra.
pose proof (wid_nonneg n z Hz) as Hwz.
pose proof (wid_nonneg n r Hr) as Hwr.
pose proof (trs_terms n z Hn Hz (conj (Rle_trans _ _ _ Hz0 Rz) Hz1)) as HK.
rewrite trs_bpow_eps in HK.
set (K := DyadicTrig.terms n z) in H, HK.
assert (Hk : 1 <= K <= 389).
{ split; [exact (sp_terms n z Hn) | exact (proj2 (tc_terms n z Hn))]. }
clearbody K.
set (t0 := {| Dyadic.en_lo := Dyadic.dy_zero n; Dyadic.en_hi := Dyadic.en_hi one_e |}) in H.
destruct (DyadicTrig.series_loop n one_e z (Z.b2z odd) (Z.to_nat K) t0) as [t|] eqn:Et;
  [|discriminate H].
(* The start [t0] is [[0, 1]]: its upper bound is that of the point 1. *)
destruct (dy_zero_ok n) as (Oz & Vz & _).
assert (Ht0 : encl_ok n t0).
{ destruct Ho as (_ & Ohi & _). unfold hi_R in Hoh.
  unfold encl_ok, t0; cbn [Dyadic.en_lo Dyadic.en_hi].
  split; [exact Oz|]. split; [exact Ohi|]. rewrite Vz, Hoh. lra. }
assert (Ht0E : encl_le (2 ^ 13) t0).
{ destruct HoE as (_ & Lhi).
  unfold encl_le, t0; cbn [Dyadic.en_lo Dyadic.en_hi Dyadic.dy_zero Dyadic.dy_exp].
  split; [lia | exact Lhi]. }
assert (Ht00 : (0 <= lo_R t0)%R).
{ unfold lo_R, t0; cbn [Dyadic.en_lo]. rewrite Vz. lra. }
assert (Ht01 : (hi_R t0 <= 1)%R).
{ unfold hi_R in Hoh |- *. unfold t0; cbn [Dyadic.en_hi]. rewrite Hoh. lra. }
assert (Hwt0 : wid t0 = 1%R).
{ unfold hi_R in Hoh. unfold wid, lo_R, hi_R, t0; cbn [Dyadic.en_lo Dyadic.en_hi].
  rewrite Vz, Hoh. ring. }
(* The fixed point [G] of the steps. *)
set (G := ((if odd then 3 / 16 else 3 / 4) * wid z +
           (if odd then 31 / 10 else 123 / 20) * eps n)%R).
assert (HG0 : (0 <= G)%R) by (unfold G; destruct odd; cbv iota; lra).
assert (HG : (2 / 3 * / IZR ((1 + Z.b2z odd) * (2 + Z.b2z odd)) * G +
              wid z * / IZR ((1 + Z.b2z odd) * (2 + Z.b2z odd)) +
              (2 + 61 / 10 * (2 / 3 * / IZR ((1 + Z.b2z odd) * (2 + Z.b2z odd)))) * eps n <= G)%R).
{ unfold G. destruct odd; cbv iota.
  - replace (IZR ((1 + Z.b2z true) * (2 + Z.b2z true))) with 6%R by reflexivity. lra.
  - replace (IZR ((1 + Z.b2z false) * (2 + Z.b2z false))) with 2%R by reflexivity. lra. }
(* The loop. *)
assert (HEz : 0 <= E + E + 2 ^ 13 <= 2 ^ 40) by lia.
assert (HE0 : 0 <= (2 ^ 13 : Z)) by lia.
assert (HKi : Z.of_nat (Z.to_nat K) <= 389) by lia.
assert (HEb : 2 ^ 13 + Z.of_nat (Z.to_nat K) * (E + E + 2 ^ 13 + 2 ^ 15) <= 2 ^ 59).
{ rewrite Z2Nat.id by lia. nia. }
assert (Ho01 : 0 <= Z.b2z odd <= 1) by (destruct odd; cbn; lia).
assert (HY : (0 <= 1)%R) by lra.
assert (Hwt0' : (wid t0 <= G + 1)%R) by lra.
destruct (trs_loop n one_e z (Z.b2z odd) _ G Hn Ho HoE Hol Hoh Hz HzE HEz Hz0 Hz1 Ho01 HG0 HG
  _ t0 _ t 1%R HKi Ht0 Ht0E HE0 HEb Ht00 Ht01 HY Hwt0' Et) as (Ht & HtE & Htl & Hth & Hwt).
assert (Hwt' : (wid t <= G + / 2 * eps n)%R) by lra.
rewrite Z2Nat.id in HtE by lia.
unfold G in Hwt'. clear HG HG0 Hwt0'. clearbody G.
destruct odd; cbv iota in H, Hwt'.
- (* [sin] is [r t]. *)
  assert (St : encl_small t).
  { apply (encl_le_small (2 ^ 13 + K * (E + E + 2 ^ 13 + 2 ^ 15))); [nia | exact HtE]. }
  pose proof (encl_mul_width n r t c Hn Hr Ht Sr St H) as Wc.
  assert (Rt : (lo_R t <= hi_R t)%R) by exact (encl_lo_le_hi n t Ht).
  assert (Hat : amax t = hi_R t) by (apply trs_amax_pos; lra).
  rewrite Har, Hat in Wc.
  split; [intros _ | intros X; discriminate X].
  assert (Hx0 : (0 <= hi_R r)%R) by lra.
  assert (P1 : (wid r * hi_R t <= wid r * 1)%R) by (apply Rmult_le_compat_l; lra).
  assert (P2 : (hi_R r * wid t <= hi_R r * (3 / 16 * wid z + 31 / 10 * eps n + / 2 * eps n))%R)
    by (apply Rmult_le_compat_l; lra).
  assert (P3 : (hi_R r * wid z <=
                hi_R r * (wid r * hi_R r + hi_R r * wid r + 2 * (hi_R r * hi_R r) * eps n))%R)
    by (apply Rmult_le_compat_l; lra).
  assert (P4 : (hi_R r * hi_R r * wid r <= 16 / 25 * wid r)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (Hxe : (0 <= hi_R r * eps n)%R) by (apply Rmult_le_pos; lra).
  assert (P5 : (hi_R r * hi_R r * (hi_R r * eps n) <= 16 / 25 * (hi_R r * eps n))%R)
    by (apply Rmult_le_compat_r; lra).
  assert (P6 : (hi_R r * hi_R t <= hi_R r * 1)%R) by (apply Rmult_le_compat_l; lra).
  assert (P7 : (hi_R r * hi_R t * eps n <= hi_R r * 1 * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  lra.
- (* [cos] is [t]. *)
  injection H as <-.
  split; [intros X; discriminate X | intros _].
  assert (Hxw : (0 <= hi_R r * wid r)%R) by (apply Rmult_le_pos; lra).
  assert (P1 : (hi_R r * hi_R r * eps n <= 16 / 25 * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  lra.
Qed.

(** ** The theorems *)

(** The series of [sin] at [r] in [[0, 4/5]]. *)
Lemma trs_series_sin_width :
  forall n r s E,
  level_ok n -> encl_ok n r -> encl_le E r -> 0 <= E <= 2 ^ 34 ->
  (0 <= lo_R r)%R -> (hi_R r <= 4 / 5)%R ->
  DyadicTrig.series n r true = Some s ->
  (wid s <= 3 / 2 * wid r + 16 * hi_R r * eps n)%R.
Proof.
intros n r s E Hn Hr HrE HE Hr0 Hr1 H.
apply (proj1 (trs_series n r true s E Hn Hr HrE HE Hr0 Hr1 H)). reflexivity.
Qed.

(** The series of [cos] at [r] in [[0, 4/5]]. *)
Lemma trs_series_cos_width :
  forall n r c E,
  level_ok n -> encl_ok n r -> encl_le E r -> 0 <= E <= 2 ^ 34 ->
  (0 <= lo_R r)%R -> (hi_R r <= 4 / 5)%R ->
  DyadicTrig.series n r false = Some c ->
  (wid c <= 2 * hi_R r * wid r + 16 * eps n)%R.
Proof.
intros n r c E Hn Hr HrE HE Hr0 Hr1 H.
apply (proj2 (trs_series n r false c E Hn Hr HrE HE Hr0 Hr1 H)). reflexivity.
Qed.
