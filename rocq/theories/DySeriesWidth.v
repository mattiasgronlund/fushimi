(** * Widths of the series of atan in the dyadic kernel

    [series] of [DyadicAtan] in [Model.v] evaluates [atan v] by Horner's
    scheme in [z = v^2], from the enclosure [[0, 1/(2K + 1)]] of the
    remainder after [K = terms n z] terms ([series_correct] of
    [DyAtanCore.v]). For [|v| <= 51/250], so that [z <= 1/24], each step
    of the loop multiplies the width that the earlier steps left by at
    most [hi z], and [K] terms make the width of the starting remainder
    negligible, so the result is at most about as wide as [v] plus a few
    roundings relative to [v] ([series_width]). [atan_series] takes the
    series at [v = u / (1 + √(1 + u^2))], the tangent of half the angle,
    and doubles it, if [hi u > 2^-3]; for [0 <= hi u <= 21/50] and [u] at
    most [1/1024] wide, [v] is at most [51/250] ([atan_series_width]). *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal AtanhSeries DyRound DyConv DyOps
  DyDriver DyGrow DyConst DyExpCore DyExp DyExpRules DyLogRules DyLogCore DyLogHyp AtanSeries
  AtanIdent DyConstPi DyAtanCore DyWidth.

Open Scope Z_scope.

(** ** Helpers *)

(** [NO_HALVE] is [2^-3]. *)
Lemma sw_no_halve_R : B2R DyadicAtan.no_halve = (/ 8)%R.
Proof.
rewrite <- SF2R_B2SF.
replace (B2SF DyadicAtan.no_halve) with (SpecFloat.S754_finite false 4503599627370496 (-55))
  by (vm_compute; reflexivity).
cbn [SF2R cond_Zopp]. unfold F2R; cbn [Fnum Fexp].
change (IZR 4503599627370496) with (bpow radix2 52). rewrite <- bpow_plus. reflexivity.
Qed.

(** [dy_gt n x y = false] means [x <= y]. *)
Lemma sw_not_gt :
  forall n x y,
  level_ok n -> dy_ok n x -> dy_ok n y -> DyadicExp.dy_gt n x y = false ->
  (Dyadic.dy_R x <= Dyadic.dy_R y)%R.
Proof.
intros n x y Hn Hx Hy H. unfold DyadicExp.dy_gt in H. rewrite (cmp_correct n _ _ Hn Hx Hy) in H.
destruct (Rcompare_spec (Dyadic.dy_R x) (Dyadic.dy_R y)); [lra | lra | discriminate H].
Qed.

Lemma sw_bpow_pow : forall k i, (bpow radix2 k ^ i)%R = bpow radix2 (k * Z.of_nat i).
Proof.
intros k i. induction i as [|i IH].
- rewrite Z.mul_0_r. reflexivity.
- cbn [pow]. rewrite IH, <- bpow_plus. f_equal. lia.
Qed.

(** [eps n <= 2^-20], which is all the steps below need of it. *)
Lemma sw_eps : forall n, level_ok n -> (0 < eps n <= / 1048576)%R.
Proof.
intros n Hn. split; [apply eps_pos |].
apply (Rle_trans _ _ _ (eps_le n Hn)).
change (/ 1048576)%R with (bpow radix2 (-20)). apply bpow_le. lia.
Qed.

(** [2^(-dprec n) = eps n / 2] *)
Lemma sw_bpow_eps : forall n, bpow radix2 (- dprec n) = (/ 2 * eps n)%R.
Proof.
intros n. unfold eps. replace (1 - dprec n) with (1 + (- dprec n)) by ring.
rewrite bpow_plus. change (bpow radix2 1) with 2%R. field.
Qed.

Lemma sw_amax_nonneg : forall a, (0 <= amax a)%R.
Proof.
intros a. unfold amax.
apply Rle_trans with (Rabs (lo_R a)); [apply Rabs_pos | apply Rmax_l].
Qed.

Lemma sw_div_le : forall a b c, (0 < b)%R -> (a <= c * b)%R -> (a / b <= c)%R.
Proof.
intros a b c Hb H. apply Rmult_le_reg_r with b; [exact Hb |].
unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra.
Qed.

(** The point 1 has width 0 and [amax] 1. *)
Lemma sw_point_one :
  forall n one_e,
  level_ok n -> Dyadic.encl_point n DyadicExp.one = Some one_e ->
  encl_ok n one_e /\ encl_le (2 ^ 13) one_e /\ encl_has one_e 1 /\
  wid one_e = 0%R /\ amax one_e = 1%R.
Proof.
intros n one_e Hn H. destruct (point_step n _ _ Hn H) as (Ho & HoE & Hl & Hh & _).
rewrite dexp_one_R in Hl, Hh.
split; [exact Ho |]. split; [exact HoE |].
split; [unfold encl_has; unfold lo_R, hi_R in Hl, Hh; lra |].
split; [unfold wid; rewrite Hl, Hh; ring |].
unfold amax. rewrite Hl, Hh, Rabs_R1. unfold Rmax. destruct (Rle_dec 1 1); reflexivity.
Qed.

(** The square [z = v v] of [encl_mul] has [|lo z| <= hi z], so that
    [amax z = hi z]: the corner [lo v hi v] is at least minus the greater
    of [lo v^2] and [hi v^2], and rounding down [- M] is minus rounding
    up [M]. *)
Lemma sw_sqr_amax :
  forall n v z,
  level_ok n -> encl_ok n v -> encl_small v -> Dyadic.encl_mul n v v = Some z ->
  (0 <= hi_R z)%R /\ amax z = hi_R z.
Proof.
intros n v z Hn Hv Sv H.
destruct (encl_mul_correct n v v Hn Hv Hv Sv Sv) as (z' & E' & Hz & Hl & Hh & _).
rewrite H in E'. injection E' as <-.
set (M := Rmax (Rmax (Rmax (lo_R v * lo_R v) (lo_R v * hi_R v)) (hi_R v * lo_R v))
  (hi_R v * hi_R v)) in Hh.
set (m := Rmin (Rmin (Rmin (lo_R v * lo_R v) (lo_R v * hi_R v)) (hi_R v * lo_R v))
  (hi_R v * hi_R v)) in Hl.
pose proof (max4_ge (lo_R v * lo_R v) (lo_R v * hi_R v) (hi_R v * lo_R v) (hi_R v * hi_R v))
  as (M1 & M2 & M3 & M4).
cbv zeta in M1, M2, M3, M4. fold M in M1, M2, M3, M4.
pose proof (Rle_0_sqr (lo_R v)) as Q1. pose proof (Rle_0_sqr (hi_R v)) as Q2.
pose proof (Rle_0_sqr (lo_R v + hi_R v)) as Q3. unfold Rsqr in Q1, Q2, Q3.
assert (Hm : (- M <= m)%R) by (unfold m; repeat apply Rmin_glb; lra).
pose proof (dround_bounds n M Hn) as (_ & HM).
assert (H0 : (0 <= hi_R z)%R) by (rewrite Hh; lra).
assert (Hlo : (- hi_R z <= lo_R z)%R).
{ rewrite Hl, Hh.
  replace (- dround n true M)%R with (dround n false (- M))
    by (rewrite dround_opp by exact Hn; reflexivity).
  apply dround_le; assumption. }
split; [exact H0 |].
apply Rle_antisym; [apply (amax_le n); [exact Hz | exact Hlo | apply Rle_refl] |].
apply (amax_bounds z).
Qed.

(** ** The number of terms

    For [0 <= hi z <= 1/24], [hi z ^ terms n z <= 2^(-dprec n)]. If [hi
    z] is 0, it is 1 term. [hi z] has an exponent below [-64 n], as
    otherwise [hi z >= 1/2]. With [e = -64 n - exp (hi z)], [hi z <
    2^-e]: the cap, [14 n] terms, or 16 at [n = 1], gives at most
    [24^-(14 n)], and [24^14 > 2^64]; and [(64 n - 1 + e) / e] terms, or
    [(64 n + 3 + e) / e] at [n = 1], give at most [2^-(64 n)], as the
    quotient times [e] is at least [64 n]. *)
Lemma sw_terms :
  forall n z,
  level_ok n -> encl_ok n z -> (0 <= hi_R z <= / 24)%R ->
  (hi_R z ^ Z.to_nat (DyadicAtan.terms n z) <= bpow radix2 (- dprec n))%R.
Proof.
intros n z Hn (_ & Hhi & _) Hh. unfold hi_R in *. unfold DyadicAtan.terms. cbv zeta.
pose proof (bpow_gt_0 radix2 (- dprec n)) as Hb.
destruct (Dyadic.is_zero n (Dyadic.en_hi z)) eqn:Z0.
{ rewrite (is_zero_R n _ Hn Hhi Z0). change (Z.to_nat 1) with 1%nat. rewrite pow_1. lra. }
destruct (dy_cases n _ Hn Hhi) as [(Z1 & _) | (_ & _ & Hmag)]; [congruence |].
rewrite Rabs_pos_eq in Hmag by lra.
set (x := Dyadic.dy_R (Dyadic.en_hi z)) in *.
(* The cap: [x^14 <= 2^-64], so [x^(14 n) <= 2^-(64 n)], and at [n = 1]
   [x^16 <= x^14] as [x^2 <= 1]. *)
assert (H14 : (x ^ 14 <= bpow radix2 (-64))%R).
{ apply Rle_trans with ((/ 24) ^ 14)%R; [apply pow_incr; lra |].
  rewrite pow_inv. change (bpow radix2 (-64)) with (/ IZR (Z.pow_pos 2 64))%R.
  apply Rinv_le_contravar; [apply IZR_lt; reflexivity |].
  rewrite pow_IZR. apply IZR_le. apply Z.leb_le. vm_compute. reflexivity. }
set (cap := if Nat.eqb n 1 then 16 else 14 * Z.of_nat n).
assert (Hcap : (x ^ Z.to_nat cap <= bpow radix2 (- dprec n))%R).
{ unfold cap. destruct (Nat.eqb_spec n 1) as [-> | N1].
  - change (Z.to_nat 16) with (14 + 2)%nat. rewrite pow_add.
    change (- dprec 1) with (-64).
    assert (H2 : (x ^ 2 <= 1)%R) by (cbn [pow]; nra).
    assert (H0 : (0 <= x ^ 14)%R) by (apply pow_le; lra).
    apply Rle_trans with (x ^ 14 * 1)%R; [apply Rmult_le_compat_l; assumption | lra].
  - replace (Z.to_nat (14 * Z.of_nat n)) with (14 * n)%nat by lia.
    rewrite pow_mult.
    replace (- dprec n) with (-64 * Z.of_nat n) by (unfold dprec; ring).
    rewrite <- sw_bpow_pow.
    apply pow_incr. split; [apply pow_le; lra | exact H14]. }
clearbody cap.
destruct (Z.leb_spec (- (64 * Z.of_nat n)) (Dyadic.dy_exp (Dyadic.en_hi z))) as [Hle | Hlt].
{ exfalso.
  assert (Hb2 : (bpow radix2 (-1) <= bpow radix2 (Dyadic.dy_exp (Dyadic.en_hi z) + dprec n - 1))%R)
    by (apply bpow_le; unfold dprec; lia).
  change (bpow radix2 (-1)) with (/ 2)%R in Hb2. lra. }
set (e := - (64 * Z.of_nat n) - Dyadic.dy_exp (Dyadic.en_hi z)).
assert (He : 0 < e) by (unfold e; lia).
assert (Hlt2 : (x < bpow radix2 (- e))%R).
{ replace (- e) with (Dyadic.dy_exp (Dyadic.en_hi z) + dprec n) by (unfold e, dprec; ring).
  lra. }
(* A quotient [q] with [e q >= 64 n]. *)
assert (Hq : forall c, 64 * Z.of_nat n - 1 <= c ->
  (x ^ Z.to_nat (Z.min cap ((c + e) / e)) <= bpow radix2 (- dprec n))%R).
{ intros c Hc. destruct (Z.min_spec cap ((c + e) / e)) as [(_ & ->) | (_ & ->)]; [exact Hcap |].
  set (q := (c + e) / e).
  assert (Hq0 : 0 <= q) by (apply Z.div_pos; lia).
  assert (Hqe : 64 * Z.of_nat n <= e * q).
  { pose proof (Z.div_mod (c + e) e ltac:(lia)) as D.
    pose proof (Z.mod_pos_bound (c + e) e He) as Mo. fold q in D. lia. }
  apply Rle_trans with (bpow radix2 (- e) ^ Z.to_nat q)%R; [apply pow_incr; lra |].
  rewrite sw_bpow_pow, Z2Nat.id by exact Hq0. apply bpow_le. unfold dprec. nia. }
destruct (Nat.eqb n 1); apply Hq; lia.
Qed.

(** ** The loop of [series]

    With [amax z <= 1/24] and [amax t <= 21/20], a step [t' = 1/(2k + 1)
    - z t] has [amax t' <= (1 + eps)^2 (1 + 21/480) <= 21/20] and [wid t'
    <= amax z wid t + G], with [G = 21/20 wid z + 21/5 eps]: the quotient
    has width [2 eps] and [amax] [1 + eps] at most ([encl_div_u64_width]),
    the product [z t] width [21/20 wid z + amax z wid t + 21/240 eps]
    ([encl_mul_width]), and the difference adds [2 (1 + eps) (501/480)
    eps]. Since [G' = 24/23 G] is at least [G' / 24 + G], a width at most
    [G' + Y] becomes at most [G' + amax z Y], and [i] steps leave [G' +
    amax z ^ i Y]. The exponents grow as in [ac_series_loop_correct]. *)
Lemma sw_loop :
  forall n one_e z Ez,
  level_ok n -> encl_ok n one_e -> encl_le (2 ^ 13) one_e -> wid one_e = 0%R ->
  amax one_e = 1%R ->
  encl_ok n z -> encl_le Ez z -> 0 <= Ez <= 2 ^ 40 -> (0 <= amax z <= / 24)%R ->
  forall i t Et t' Y,
  encl_ok n t -> encl_le Et t -> 0 <= Et -> Et + Z.of_nat i * (Ez + 2 ^ 15) <= 2 ^ 59 ->
  (amax t <= 21 / 20)%R ->
  (wid t <= 24 / 23 * (21 / 20 * wid z + 21 / 5 * eps n) + Y)%R ->
  DyadicAtan.series_loop n one_e z i t = Some t' ->
  encl_ok n t' /\ encl_le (Et + Z.of_nat i * (Ez + 2 ^ 15)) t' /\
  (amax t' <= 21 / 20)%R /\
  (wid t' <= 24 / 23 * (21 / 20 * wid z + 21 / 5 * eps n) + amax z ^ i * Y)%R.
Proof.
intros n one_e z Ez Hn Ho HoE Hwo Hao Hz HzE HEz Haz i.
pose proof (sw_eps n Hn) as He.
pose proof (wid_nonneg n z Hz) as Hwz.
induction i as [|k IH]; intros t Et t' Y Ht HtE HEt0 HEt Hat Hwt H.
- cbn [DyadicAtan.series_loop] in H. injection H as <-.
  split; [exact Ht |]. split; [rewrite Z.mul_0_l, Z.add_0_r; exact HtE |].
  split; [exact Hat |]. rewrite pow_O. lra.
- cbn [DyadicAtan.series_loop] in H.
  destruct (Dyadic.encl_div_u64 n one_e (2 * Z.of_nat k + 1)) as [q|] eqn:Eq; [|discriminate H].
  destruct (Dyadic.encl_mul n z t) as [p|] eqn:Ep; [|discriminate H].
  destruct (Dyadic.encl_sub n q p) as [t1|] eqn:Et1; [|discriminate H].
  rewrite Nat2Z.inj_succ in HEt.
  assert (HEt' : Et <= 2 ^ 59) by nia.
  assert (Hk : 0 < 2 * Z.of_nat k + 1 < 2 ^ 64) by nia.
  assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
  destruct (div_u64_step n one_e (2 * Z.of_nat k + 1) q (2 ^ 13) Hn Ho HoE HE13 Hk Eq)
    as (Hq & HqE & _).
  assert (HE1 : 0 <= Ez <= 2 ^ 60) by lia.
  assert (HE2 : 0 <= Et <= 2 ^ 60) by lia.
  destruct (mul_step n z t p Ez Et Hn Hz Ht HzE HtE HE1 HE2 Ep) as (Hp & HpE & _).
  assert (HE3 : 0 <= 2 ^ 13 + 2 ^ 13 <= 2 ^ 60) by lia.
  assert (HE4 : 0 <= Ez + Et + 2 ^ 13 <= 2 ^ 60) by lia.
  destruct (sub_step n q p t1 _ _ Hn Hq Hp HqE HpE HE3 HE4 Et1) as (Ht1 & Ht1E & _).
  assert (So : encl_small one_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact HoE]).
  assert (Sz : encl_small z) by (apply (encl_le_small Ez); [lia | exact HzE]).
  assert (St : encl_small t) by (apply (encl_le_small Et); [lia | exact HtE]).
  assert (Sq : encl_small q) by (apply (encl_le_small (2 ^ 13 + 2 ^ 13)); [lia | exact HqE]).
  assert (Sp : encl_small p) by (apply (encl_le_small (Ez + Et + 2 ^ 13)); [lia | exact HpE]).
  pose proof (encl_div_u64_width n one_e _ q Hn Ho So Hk Eq) as Wq.
  pose proof (encl_div_u64_amax n one_e _ q Hn Ho So Hk Eq) as Aq.
  pose proof (encl_mul_width n z t p Hn Hz Ht Sz St Ep) as Wp.
  pose proof (encl_mul_amax n z t p Hn Hz Ht Sz St Ep) as Ap.
  pose proof (encl_sub_width_amax n q p t1 Hn Hq Hp Sq Sp Et1) as Wt1.
  pose proof (encl_sub_amax n q p t1 Hn Hq Hp Sq Sp Et1) as At1.
  rewrite Hwo in Wq. rewrite Hao in Wq, Aq. unfold Rdiv in Wq, Aq.
  (* The quotient [1 / (2k + 1)]: width [2 eps], [amax] [1 + eps]. *)
  assert (Hk1 : (1 <= IZR (2 * Z.of_nat k + 1))%R) by (apply IZR_le; lia).
  set (r := (/ IZR (2 * Z.of_nat k + 1))%R) in Wq, Aq.
  assert (Hr0 : (0 < r)%R) by (apply Rinv_0_lt_compat; lra).
  assert (Hr1 : (r <= 1)%R) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra).
  assert (F1 : (r * eps n <= 1 * eps n)%R) by (apply Rmult_le_compat_r; lra).
  assert (F2 : (r * (1 + eps n) <= 1 * (1 + eps n))%R) by (apply Rmult_le_compat_r; lra).
  assert (Wq' : (wid q <= 2 * eps n)%R) by lra.
  assert (Aq' : (amax q <= 1 + eps n)%R) by lra.
  (* The product [z t]. *)
  pose proof (sw_amax_nonneg t) as Hs0.
  assert (F3 : (amax z * amax t <= / 24 * (21 / 20))%R)
    by (apply Rmult_le_compat; lra).
  assert (F4 : (amax z * amax t * (1 + eps n) <= / 24 * (21 / 20) * (1 + eps n))%R)
    by (apply Rmult_le_compat_r; lra).
  assert (F5 : (wid z * amax t <= wid z * (21 / 20))%R) by (apply Rmult_le_compat_l; lra).
  assert (F6 : (amax z * amax t * eps n <= / 24 * (21 / 20) * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (Ap' : (amax p <= / 24 * (21 / 20) * (1 + eps n))%R) by lra.
  (* The difference. *)
  assert (F7 : ((amax q + amax p) * eps n <=
                ((1 + eps n) + / 24 * (21 / 20) * (1 + eps n)) * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (F8 : (eps n * eps n <= / 1048576 * eps n)%R) by (apply Rmult_le_compat_r; lra).
  assert (F9 : ((amax q + amax p) * (1 + eps n) <=
                ((1 + eps n) + / 24 * (21 / 20) * (1 + eps n)) * (1 + eps n))%R)
    by (apply Rmult_le_compat_r; lra).
  assert (Hat1 : (amax t1 <= 21 / 20)%R) by lra.
  assert (W1 : (wid t1 <= amax z * wid t + (21 / 20 * wid z + 21 / 5 * eps n))%R) by lra.
  (* [amax z G' <= G' / 24] and [G' / 24 + G = G']. *)
  assert (F10 : (amax z * wid t <=
                 amax z * (24 / 23 * (21 / 20 * wid z + 21 / 5 * eps n) + Y))%R)
    by (apply Rmult_le_compat_l; lra).
  assert (F11 : (amax z * (24 / 23 * (21 / 20 * wid z + 21 / 5 * eps n)) <=
                 / 24 * (24 / 23 * (21 / 20 * wid z + 21 / 5 * eps n)))%R)
    by (apply Rmult_le_compat_r; lra).
  assert (Hwt1 : (wid t1 <= 24 / 23 * (21 / 20 * wid z + 21 / 5 * eps n) + amax z * Y)%R)
    by lra.
  assert (Ht1E' : encl_le (Et + (Ez + 2 ^ 15)) t1).
  { apply (encl_le_mono (Z.max (2 ^ 13 + 2 ^ 13) (Ez + Et + 2 ^ 13) + 2 ^ 13));
      [lia | exact Ht1E]. }
  assert (HEt1 : 0 <= Et + (Ez + 2 ^ 15)) by lia.
  assert (HEt2 : Et + (Ez + 2 ^ 15) + Z.of_nat k * (Ez + 2 ^ 15) <= 2 ^ 59) by nia.
  destruct (IH t1 (Et + (Ez + 2 ^ 15)) t' (amax z * Y)%R Ht1 Ht1E' HEt1 HEt2 Hat1 Hwt1 H)
    as (A & B & C & D).
  split; [exact A |]. split.
  { apply (encl_le_mono (Et + (Ez + 2 ^ 15) + Z.of_nat k * (Ez + 2 ^ 15))); [| exact B].
    rewrite Nat2Z.inj_succ. nia. }
  split; [exact C |].
  replace (amax z ^ S k * Y)%R with (amax z ^ k * (amax z * Y))%R by (cbn [pow]; ring).
  exact D.
Qed.

(** ** [series]

    [z = v v] has [amax z = hi z <= (51/250)^2 (1 + eps) < 1/24]
    ([sw_sqr_amax]) and [wid z <= 2 amax v wid v + 2 amax v^2 eps]. The
    start [[0, RU(1/(2K + 1))]] has width and [amax] at most [1 + eps],
    so after the [K] steps of the loop ([sw_loop], [sw_terms]) [amax t <=
    21/20] and [wid t <= 24/23 (21/20 wid z + 21/5 eps) + eps]. Then [c =
    v t] has [wid c <= 1.142 wid v + 7.58 amax v eps] and [amax c <=
    21/20 (1 + eps) amax v]. The exponents are bounded as in
    [series_correct]. *)
Lemma series_width :
  forall n v c E,
  level_ok n -> encl_ok n v -> encl_le E v -> 0 <= E <= 2 ^ 34 ->
  (amax v <= 51 / 250)%R -> DyadicAtan.series n v = Some c ->
  (wid c <= 5 / 4 * wid v + 8 * amax v * eps n)%R /\ (amax c <= 11 / 10 * amax v)%R.
Proof.
intros n v c E Hn Hv HvE HE Hm H.
pose proof (sw_eps n Hn) as He.
pose proof (sw_amax_nonneg v) as Hm0.
pose proof (wid_nonneg n v Hv) as HW0.
unfold DyadicAtan.series in H.
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate H].
destruct (Dyadic.encl_mul n v v) as [z|] eqn:Ez; [|discriminate H].
destruct (Dyadic.from_f64 n DyadicExp.one) as [one_d|] eqn:Eo; [|discriminate H].
destruct (sw_point_one n one_e Hn E1) as (Ho & HoE & Ho1 & Hwo & Hao).
assert (HE1 : 0 <= E <= 2 ^ 60) by lia.
destruct (mul_step n v v z _ _ Hn Hv Hv HvE HvE HE1 HE1 Ez) as (Hz & HzE & _).
assert (Sv : encl_small v) by (apply (encl_le_small E); [lia | exact HvE]).
pose proof (encl_mul_width n v v z Hn Hv Hv Sv Sv Ez) as Wz.
pose proof (encl_mul_amax n v v z Hn Hv Hv Sv Sv Ez) as Az.
destruct (sw_sqr_amax n v z Hn Hv Sv Ez) as (Hz0 & Haz).
assert (Hmm : (amax v * amax v <= 2601 / 62500)%R) by nra.
assert (Hz1 : (hi_R z <= / 24)%R).
{ rewrite <- Haz. apply Rle_trans with (amax v * amax v * (1 + eps n))%R; [exact Az |].
  apply Rle_trans with (2601 / 62500 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra]. }
pose proof (sw_terms n z Hn Hz (conj Hz0 Hz1)) as HK.
rewrite sw_bpow_eps in HK.
set (K := DyadicAtan.terms n z) in H, HK.
assert (Hk : 0 <= K <= 898) by exact (ac_terms n z Hn).
clearbody K.
destruct (Dyadic.div_u64 n one_d (2 * K + 1) true) as [hi|] eqn:Ehi; [|discriminate H].
set (t0 := {| Dyadic.en_lo := Dyadic.dy_zero n; Dyadic.en_hi := hi |}) in H.
destruct (DyadicAtan.series_loop n one_e z (Z.to_nat K) t0) as [t|] eqn:Et; [|discriminate H].
(* The upper bound [hi] of the start is that of [encl_div_u64] of the
   point 1, as in [series_correct]. *)
destruct (from_f64_step n _ _ Hn Eo) as (Od & Ld & Vd & _).
assert (Sd : exp_small one_d) by (unfold exp_small; lia).
assert (Hk64 : 0 < 2 * K + 1 < 2 ^ 64) by lia.
destruct (div_u64_correct n one_d _ false Hn Od Sd Hk64) as (lo & Elo & _ & _).
assert (Eoe : one_e = {| Dyadic.en_lo := one_d; Dyadic.en_hi := one_d |}).
{ unfold Dyadic.encl_point in E1. rewrite Eo in E1. injection E1 as <-. reflexivity. }
assert (Eq0 : Dyadic.encl_div_u64 n one_e (2 * K + 1) =
              Some {| Dyadic.en_lo := lo; Dyadic.en_hi := hi |}).
{ rewrite Eoe. unfold Dyadic.encl_div_u64. cbn [Dyadic.en_lo Dyadic.en_hi].
  rewrite Elo, Ehi. reflexivity. }
assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
destruct (div_u64_step n one_e _ _ (2 ^ 13) Hn Ho HoE HE13 Hk64 Eq0) as (Oq & Lq & Vq).
pose proof (Vq _ Ho1) as Vq1. unfold encl_has in Vq1; cbn [Dyadic.en_lo Dyadic.en_hi] in Vq1.
assert (So : encl_small one_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact HoE]).
pose proof (encl_div_u64_amax n one_e _ _ Hn Ho So Hk64 Eq0) as Aq0.
rewrite Hao in Aq0. unfold Rdiv in Aq0.
pose proof (amax_bounds {| Dyadic.en_lo := lo; Dyadic.en_hi := hi |}) as (_ & Hq0h).
unfold hi_R in Hq0h; cbn [Dyadic.en_lo Dyadic.en_hi] in Hq0h.
destruct Oq as (_ & Ohi & _). cbn [Dyadic.en_lo Dyadic.en_hi] in Ohi.
destruct Lq as (_ & Lhi). cbn [Dyadic.en_lo Dyadic.en_hi] in Lhi.
destruct (dy_zero_ok n) as (Oz & Vz & _).
assert (Hkp : (1 <= IZR (2 * K + 1))%R) by (apply IZR_le; lia).
assert (Hkq : (0 < 1 / IZR (2 * K + 1))%R) by (apply Rdiv_lt_0_compat; lra).
set (r := (/ IZR (2 * K + 1))%R) in Aq0.
assert (Hr1 : (r <= 1)%R) by (unfold r; rewrite <- Rinv_1; apply Rinv_le_contravar; lra).
assert (F0 : (r * (1 + eps n) <= 1 * (1 + eps n))%R) by (apply Rmult_le_compat_r; lra).
assert (Hhi : (Dyadic.dy_R hi <= 1 + eps n)%R) by lra.
assert (Hhi0 : (0 <= Dyadic.dy_R hi)%R) by lra.
assert (Ht0 : encl_ok n t0).
{ unfold encl_ok, t0; cbn [Dyadic.en_lo Dyadic.en_hi].
  split; [exact Oz |]. split; [exact Ohi |]. rewrite Vz. lra. }
assert (Ht0E : encl_le (2 ^ 14) t0).
{ unfold encl_le, t0; cbn [Dyadic.en_lo Dyadic.en_hi Dyadic.dy_zero Dyadic.dy_exp]. lia. }
assert (Hat0 : (amax t0 <= 21 / 20)%R).
{ apply (amax_le n t0 _ Ht0); unfold lo_R, hi_R, t0; cbn [Dyadic.en_lo Dyadic.en_hi];
    [rewrite Vz |]; lra. }
pose proof (wid_nonneg n z Hz) as Hwz.
assert (Hwt0 : (wid t0 <= 24 / 23 * (21 / 20 * wid z + 21 / 5 * eps n) + Dyadic.dy_R hi)%R).
{ change (wid t0) with (Dyadic.dy_R hi - Dyadic.dy_R (Dyadic.dy_zero n))%R.
  rewrite Vz. lra. }
(* The loop. *)
assert (HEz : 0 <= E + E + 2 ^ 13 <= 2 ^ 40) by lia.
assert (HE0 : 0 <= (2 ^ 14 : Z)) by lia.
assert (HEb : 2 ^ 14 + Z.of_nat (Z.to_nat K) * (E + E + 2 ^ 13 + 2 ^ 15) <= 2 ^ 59).
{ rewrite Z2Nat.id by lia. nia. }
assert (Ha : (0 <= amax z <= / 24)%R) by (rewrite Haz; lra).
destruct (sw_loop n one_e z _ Hn Ho HoE Hwo Hao Hz HzE HEz Ha _ t0 _ t (Dyadic.dy_R hi)
  Ht0 Ht0E HE0 HEb Hat0 Hwt0 Et) as (Ht & HtE & Hat & Hwt).
rewrite Haz in Hwt.
(* What is left of the start is at most [eps]. *)
assert (HP : (hi_R z ^ Z.to_nat K * Dyadic.dy_R hi <= / 2 * eps n * 2)%R).
{ apply Rmult_le_compat; [apply pow_le; lra | lra | exact HK | lra]. }
assert (Hwt' : (wid t <= 24 / 23 * (21 / 20 * wid z + 21 / 5 * eps n) + eps n)%R)
  by lra.
(* [c = v t] *)
rewrite Z2Nat.id in HtE by lia.
assert (HE7 : 2 ^ 14 + K * (E + E + 2 ^ 13 + 2 ^ 15) <= 2 ^ 61) by nia.
assert (St : encl_small t) by exact (encl_le_small _ _ HE7 HtE).
pose proof (encl_mul_width n v t c Hn Hv Ht Sv St H) as Wc.
pose proof (encl_mul_amax n v t c Hn Hv Ht Sv St H) as Ac.
pose proof (sw_amax_nonneg t) as Hs0.
assert (P1 : (wid v * amax t <= wid v * (21 / 20))%R) by (apply Rmult_le_compat_l; lra).
assert (P2 : (amax v * wid t <=
              amax v * (24 / 23 * (21 / 20 * wid z + 21 / 5 * eps n) + eps n))%R)
  by (apply Rmult_le_compat_l; lra).
assert (P3 : (amax v * wid z <=
              amax v * (wid v * amax v + amax v * wid v + 2 * (amax v * amax v) * eps n))%R)
  by (apply Rmult_le_compat_l; lra).
assert (P4 : (amax v * amax v * wid v <= 2601 / 62500 * wid v)%R)
  by (apply Rmult_le_compat_r; lra).
assert (Hme : (0 <= amax v * eps n)%R) by (apply Rmult_le_pos; lra).
assert (P5 : (amax v * amax v * (amax v * eps n) <= 2601 / 62500 * (amax v * eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (P6 : (amax v * amax t <= amax v * (21 / 20))%R) by (apply Rmult_le_compat_l; lra).
assert (P7 : (amax v * amax t * eps n <= amax v * (21 / 20) * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (P8 : (amax v * amax t * (1 + eps n) <= amax v * (21 / 20) * (1 + eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (P9 : (amax v * eps n <= amax v * / 1048576)%R) by (apply Rmult_le_compat_l; lra).
split; lra.
Qed.

(** ** [atan_series]

    At most [2^-3], [lo u >= -1/1024], so [amax u <= 1/8] and
    [series_width] applies. Above, [lo u > 0] and [amax u = hi u =: x]:
    with [W = wid u] and [eps = eps n], [wid (u^2) <= 2 x W + 0.36 eps],
    [wid (1 + u^2) <= 2 x W + 3 eps] and [lo (1 + u^2) >= 1 - 3 eps], so
    its square root has width at most [x W + 3.8 eps] and [amax] at most
    [1.11], and [d = 1 + √(1 + u^2)] width at most [x W + 9 eps]. As [d]
    holds [1 + √(1 + x^2) >= 2 + 2/5 x^2], [lo d >= 2 + 2/5 x^2 - x W - 9
    eps], so [x / lo d <= 0.2038] for [x <= 21/50] (the tangent of [x^2]
    at [21/50]) and [1 / lo d <= 0.5003]. Then [v = u / d] has [amax v <=
    51/250], [amax v <= 0.5004 x] and [wid v <= 0.545 W + 3.3 x eps], and
    [series] and the doubling give [wid c <= 1.37 W + 16.3 x eps] and
    [amax c <= 1.101 x]. *)
Lemma atan_series_width :
  forall n u c E,
  level_ok n -> encl_ok n u -> encl_le E u -> 0 <= E <= 2 ^ 32 ->
  (0 <= hi_R u <= 21 / 50)%R -> (wid u <= / 1024)%R -> DyadicAtan.atan_series n u = Some c ->
  (wid c <= 8 / 5 * wid u + 18 * amax u * eps n)%R /\ (amax c <= 6 / 5 * amax u)%R.
Proof.
intros n u c E Hn Hu HuE HE (Hh0 & Hh1) Hwu H.
pose proof (sw_eps n Hn) as He.
pose proof (wid_nonneg n u Hu) as Hw0.
pose proof (sw_amax_nonneg u) as Hm0.
assert (Hlu : lo_R u = (hi_R u - wid u)%R) by (unfold wid; ring).
unfold DyadicAtan.atan_series in H.
destruct (Dyadic.from_f64 n DyadicAtan.no_halve) as [h|] eqn:Eh; [|discriminate H].
destruct (from_f64_step n _ _ Hn Eh) as (Oh & _ & Vh & _). rewrite sw_no_halve_R in Vh.
pose proof (proj1 (proj2 Hu)) as Ohu.
destruct (DyadicExp.dy_gt n (Dyadic.en_hi u) h) eqn:B; cbn [negb] in H.
2:{ (* [hi u <= 2^-3]: the series at [u] *)
  pose proof (sw_not_gt n _ _ Hn Ohu Oh B) as Hle.
  change (Dyadic.dy_R (Dyadic.en_hi u)) with (hi_R u) in Hle. rewrite Vh in Hle.
  assert (Hm : (amax u <= 51 / 250)%R) by (apply (amax_le n u _ Hu); lra).
  assert (HE' : 0 <= E <= 2 ^ 34) by lia.
  destruct (series_width n u c E Hn Hu HuE HE' Hm H) as (Wc & Ac).
  assert (Hme : (0 <= amax u * eps n)%R) by (apply Rmult_le_pos; lra).
  split; lra. }
(* [hi u > 2^-3]: twice the series at [u / (1 + √(1 + u^2))] *)
pose proof (ac_gt n _ _ Hn Ohu Oh B) as Hgt.
change (Dyadic.dy_R (Dyadic.en_hi u)) with (hi_R u) in Hgt. rewrite Vh in Hgt.
assert (Hau : amax u = hi_R u).
{ apply Rle_antisym; [apply (amax_le n u _ Hu); lra | apply (amax_bounds u)]. }
rewrite Hau.
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate H].
destruct (Dyadic.encl_mul n u u) as [u2|] eqn:Eu2; [|discriminate H].
destruct (Dyadic.encl_add n one_e u2) as [c2|] eqn:Ec2; [|discriminate H].
destruct (Dyadic.encl_sqrt n c2) as [sq|] eqn:Esq; [|discriminate H].
destruct (Dyadic.encl_add n one_e sq) as [d|] eqn:Ed; [|discriminate H].
destruct (Dyadic.encl_div n u d) as [v|] eqn:Ev; [|discriminate H].
destruct (DyadicAtan.series n v) as [s|] eqn:Es; [|discriminate H].
destruct (sw_point_one n one_e Hn E1) as (Ho & HoE & Ho1 & Hwo & Hao).
(* The exponents, as in [atan_series_correct]. *)
assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
assert (HE1 : 0 <= E <= 2 ^ 60) by lia.
destruct (mul_step n u u u2 E E Hn Hu Hu HuE HuE HE1 HE1 Eu2) as (Hu2 & Hu2E & Hu2v).
assert (HE2 : 0 <= E + E + 2 ^ 13 <= 2 ^ 60) by lia.
destruct (add_step n one_e u2 c2 _ _ Hn Ho Hu2 HoE Hu2E HE13 HE2 Ec2) as (Hc2 & Hc2E & Hc2v).
assert (Hc2E' : encl_le (2 * E + 2 ^ 14) c2).
{ apply (encl_le_mono (Z.max (2 ^ 13) (E + E + 2 ^ 13) + 2 ^ 13)); [lia | exact Hc2E]. }
assert (HE3 : 0 <= 2 * E + 2 ^ 14 <= 2 ^ 60) by lia.
assert (Huh : encl_has u (hi_R u)).
{ unfold encl_has. split; [exact (proj2 (proj2 Hu)) | apply Rle_refl]. }
pose proof (Hc2v _ _ Ho1 (Hu2v _ _ Huh Huh)) as Hc2h.
unfold encl_has in Hc2h. change (Dyadic.dy_R (Dyadic.en_hi c2)) with (hi_R c2) in Hc2h.
assert (Hxx0 : (0 <= hi_R u * hi_R u)%R) by nra.
assert (Hc2p : (0 <= hi_R c2)%R) by lra.
destruct (sqrt_step n c2 sq _ Hn Hc2 Hc2E' HE3 Hc2p Esq) as (Hsq & HsqE & Hsqv).
assert (Hsqh : encl_has sq (sqrt (1 + hi_R u * hi_R u))).
{ apply Hsqv; [lra | unfold encl_has; exact Hc2h]. }
assert (HE4 : 0 <= 2 * E + 2 ^ 14 + 2 ^ 13 <= 2 ^ 60) by lia.
destruct (add_step n one_e sq d _ _ Hn Ho Hsq HoE HsqE HE13 HE4 Ed) as (Hd & HdE & Hdv).
pose proof (Hdv _ _ Ho1 Hsqh) as Hdh.
unfold encl_has in Hdh. change (Dyadic.dy_R (Dyadic.en_hi d)) with (hi_R d) in Hdh.
assert (HdE' : encl_le (2 * E + 2 ^ 15) d).
{ apply (encl_le_mono (Z.max (2 ^ 13) (2 * E + 2 ^ 14 + 2 ^ 13) + 2 ^ 13));
    [lia | exact HdE]. }
assert (HE5 : 0 <= 2 * E + 2 ^ 15 <= 2 ^ 60) by lia.
destruct (div_step n u d v _ _ Hn Hu Hd HuE HdE' HE1 HE5 Ev) as (Hv & HvE & _).
assert (HvE' : encl_le (3 * E + 2 ^ 16) v).
{ apply (encl_le_mono (E + (2 * E + 2 ^ 15) + 2 ^ 13)); [lia | exact HvE]. }
assert (HE6 : 0 <= 3 * E + 2 ^ 16 <= 2 ^ 34) by lia.
assert (Su : encl_small u) by (apply (encl_le_small E); [lia | exact HuE]).
assert (So : encl_small one_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact HoE]).
assert (Su2 : encl_small u2) by (apply (encl_le_small (E + E + 2 ^ 13)); [lia | exact Hu2E]).
assert (Sc2 : encl_small c2) by (apply (encl_le_small (2 * E + 2 ^ 14)); [lia | exact Hc2E']).
assert (Ssq : encl_small sq)
  by (apply (encl_le_small (2 * E + 2 ^ 14 + 2 ^ 13)); [lia | exact HsqE]).
assert (Sd : encl_small d) by (apply (encl_le_small (2 * E + 2 ^ 15)); [lia | exact HdE']).
assert (Sv : encl_small v) by (apply (encl_le_small (3 * E + 2 ^ 16)); [lia | exact HvE']).
(* [u^2] *)
pose proof (encl_mul_width n u u u2 Hn Hu Hu Su Su Eu2) as Wu2.
pose proof (encl_mul_amax n u u u2 Hn Hu Hu Su Su Eu2) as Au2.
rewrite Hau in Wu2, Au2.
assert (Hxx : (hi_R u * hi_R u <= 441 / 2500)%R) by nra.
assert (Q1 : (hi_R u * wid u <= hi_R u * / 1024)%R) by (apply Rmult_le_compat_l; lra).
assert (Q2 : (hi_R u * / 8 <= hi_R u * hi_R u)%R) by (apply Rmult_le_compat_l; lra).
assert (Q3 : (hi_R u * hi_R u * eps n <= 441 / 2500 * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (Q4 : (hi_R u * hi_R u * (1 + eps n) <= 441 / 2500 * (1 + eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (Wu2' : (wid u2 <= 2 * (hi_R u * wid u) + 441 / 1250 * eps n)%R) by lra.
assert (Au2' : (amax u2 <= 18 / 100)%R) by lra.
(* [1 + u^2] *)
pose proof (encl_add_width_amax n one_e u2 c2 Hn Ho Hu2 So Su2 Ec2) as Wc2.
pose proof (encl_add_amax n one_e u2 c2 Hn Ho Hu2 So Su2 Ec2) as Ac2.
rewrite Hwo, Hao in Wc2. rewrite Hao in Ac2.
assert (Q5 : ((1 + amax u2) * eps n <= (1 + 18 / 100) * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (Q6 : ((1 + amax u2) * (1 + eps n) <= (1 + 18 / 100) * (1 + eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (Wc2' : (wid c2 <= 2 * (hi_R u * wid u) + 3 * eps n)%R) by lra.
assert (Hc2a : (hi_R c2 <= 121 / 100)%R).
{ apply Rle_trans with (amax c2); [apply (amax_bounds c2) | lra]. }
assert (Hlc2 : (1 - 3 * eps n <= lo_R c2)%R).
{ assert (lo_R c2 = hi_R c2 - wid c2)%R by (unfold wid; ring). lra. }
(* [√(1 + u^2)] *)
assert (Hsl : (1 - 3 * eps n <= sqrt (lo_R c2))%R).
{ apply Rle_trans with (sqrt ((1 - 3 * eps n) * (1 - 3 * eps n))).
  - rewrite sqrt_square; lra.
  - apply sqrt_le_1_alt. nra. }
assert (Hsh1 : (1 <= sqrt (hi_R c2))%R).
{ rewrite <- sqrt_1. apply sqrt_le_1_alt. lra. }
assert (Hsh2 : (sqrt (hi_R c2) <= 11 / 10)%R).
{ apply Rle_trans with (sqrt (11 / 10 * (11 / 10))).
  - apply sqrt_le_1_alt. lra.
  - rewrite sqrt_square; lra. }
pose proof (encl_sqrt_width n c2 sq Hn Hc2 Sc2 ltac:(lra) ltac:(lra) Esq) as Wsq.
pose proof (encl_sqrt_amax n c2 sq Hn Hc2 Sc2 Esq) as Asq.
assert (Q7 : (wid c2 / (sqrt (lo_R c2) + sqrt (hi_R c2)) <=
              hi_R u * wid u + 8 / 5 * eps n)%R).
{ apply sw_div_le; [lra |].
  assert (R1 : ((hi_R u * wid u + 8 / 5 * eps n) * (2 - 3 * eps n) <=
                (hi_R u * wid u + 8 / 5 * eps n) * (sqrt (lo_R c2) + sqrt (hi_R c2)))%R).
  { apply Rmult_le_compat_l; [| lra].
    assert (0 <= hi_R u * wid u)%R by (apply Rmult_le_pos; lra). lra. }
  assert (R2 : (hi_R u * wid u * eps n <= 21 / 51200 * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (R3 : (eps n * eps n <= / 1048576 * eps n)%R) by (apply Rmult_le_compat_r; lra).
  lra. }
assert (Q8 : (sqrt (hi_R c2) * eps n <= 11 / 10 * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (Q9 : (sqrt (hi_R c2) * (1 + eps n) <= 11 / 10 * (1 + eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (Wsq' : (wid sq <= hi_R u * wid u + 19 / 5 * eps n)%R) by lra.
assert (Asq' : (amax sq <= 111 / 100)%R) by lra.
(* [d = 1 + √(1 + u^2)] *)
pose proof (encl_add_width_amax n one_e sq d Hn Ho Hsq So Ssq Ed) as Wd.
rewrite Hwo, Hao in Wd.
assert (Q10 : ((1 + amax sq) * eps n <= (1 + 111 / 100) * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (Wd' : (wid d <= hi_R u * wid u + 9 * eps n)%R) by lra.
assert (Hsq1 : (1 + 2 / 5 * (hi_R u * hi_R u) <= sqrt (1 + hi_R u * hi_R u))%R).
{ apply Rle_trans with
    (sqrt ((1 + 2 / 5 * (hi_R u * hi_R u)) * (1 + 2 / 5 * (hi_R u * hi_R u)))).
  - rewrite sqrt_square; lra.
  - apply sqrt_le_1_alt. set (y := (hi_R u * hi_R u)%R) in *. nra. }
assert (Hld : (2 + 2 / 5 * (hi_R u * hi_R u) - hi_R u * wid u - 9 * eps n <= lo_R d)%R).
{ assert (lo_R d = hi_R d - wid d)%R by (unfold wid; ring). lra. }
assert (Hld0 : (1999 / 1000 <= lo_R d)%R) by lra.
(* [v = u / d] *)
pose proof (encl_div_width n u d v Hn Hu Hd Su Sd ltac:(lra) Ev) as Wv.
pose proof (encl_div_amax n u d v Hn Hu Hd Su Sd ltac:(lra) Ev) as Av.
rewrite Hau in Wv, Av.
assert (Hk : (hi_R u / lo_R d <= 1019 / 5000)%R).
{ apply sw_div_le; [lra |].
  assert (T : (21 / 25 * hi_R u - 441 / 2500 <= hi_R u * hi_R u)%R) by nra.
  lra. }
assert (Hr1 : (/ lo_R d <= 5003 / 10000)%R).
{ replace (/ lo_R d)%R with (1 / lo_R d)%R by (unfold Rdiv; ring).
  apply sw_div_le; lra. }
assert (Hr0 : (0 < / lo_R d)%R) by (apply Rinv_0_lt_compat; lra).
unfold Rdiv in Wv, Av, Hk. rewrite Rinv_mult in Wv.
set (r := (/ lo_R d)%R) in Wv, Av, Hk, Hr0, Hr1.
assert (V1 : (wid u * r <= wid u * (5003 / 10000))%R) by (apply Rmult_le_compat_l; lra).
assert (V2 : (r * r <= 5003 / 10000 * (5003 / 10000))%R) by (apply Rmult_le_compat; lra).
assert (Hxd : (0 <= hi_R u * wid d)%R).
{ apply Rmult_le_pos; [lra | apply (wid_nonneg n d Hd)]. }
assert (V3 : (hi_R u * wid d * (r * r) <= hi_R u * wid d * (5003 / 10000 * (5003 / 10000)))%R)
  by (apply Rmult_le_compat_l; lra).
assert (V4 : (hi_R u * wid d <= hi_R u * (hi_R u * wid u + 9 * eps n))%R)
  by (apply Rmult_le_compat_l; lra).
assert (V5 : (hi_R u * hi_R u * wid u <= 441 / 2500 * wid u)%R)
  by (apply Rmult_le_compat_r; lra).
assert (Hxe : (0 <= hi_R u * eps n)%R) by (apply Rmult_le_pos; lra).
assert (V6 : (hi_R u * r * eps n <= hi_R u * (5003 / 10000) * eps n)%R).
{ apply Rmult_le_compat_r; [lra |]. apply Rmult_le_compat_l; lra. }
assert (Wv' : (wid v <= 545 / 1000 * wid u + 33 / 10 * (hi_R u * eps n))%R) by lra.
assert (V7 : (hi_R u * r * (1 + eps n) <= 1019 / 5000 * (1 + eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (Hamv : (amax v <= 51 / 250)%R) by lra.
assert (V8 : (hi_R u * r * (1 + eps n) <= hi_R u * (5003 / 10000) * (1 + eps n))%R).
{ apply Rmult_le_compat_r; [lra |]. apply Rmult_le_compat_l; lra. }
assert (V9 : (hi_R u * eps n <= hi_R u * / 1048576)%R) by (apply Rmult_le_compat_l; lra).
assert (Amv' : (amax v <= 5004 / 10000 * hi_R u)%R) by lra.
(* [s], the series at [v], and [c = 2 s] *)
destruct (series_width n v s _ Hn Hv HvE' HE6 Hamv Es) as (Ws & As).
assert (Hvl : encl_has v (lo_R v)).
{ unfold encl_has. split; [apply Rle_refl | exact (proj2 (proj2 Hv))]. }
destruct (series_correct n v s _ (lo_R v) Hn Hv HvE' HE6 Hvl Es) as (Hs & HsE & _).
assert (Ss : encl_small s) by (apply (encl_le_small (2 ^ 49)); [lia | exact HsE]).
assert (Hk1 : - 2 ^ 62 <= 1 <= 2 ^ 62) by lia.
pose proof (encl_shl_width n s 1 c Hn Hs Ss Hk1 H) as Wc.
pose proof (encl_shl_amax n s 1 c Hn Hs Ss Hk1 H) as Ac.
change (bpow radix2 1) with 2%R in Wc, Ac.
assert (S1 : (amax v * eps n <= 5004 / 10000 * hi_R u * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
split; lra.
Qed.
