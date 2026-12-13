(** * Widths of the cores of the dyadic kernel's logarithms

    [DyadicLog.atanh_series n u] of [Model.v] sums the series of
    [atanh u] by Horner's rule in [u^2] from the start [[0, 2]], and
    [DyadicLog.reduce n d] writes [d = m 2^e] with [m] in about
    [[1/sqrt 2, sqrt 2)] and encloses [ln m = 2 atanh s] for
    [s = |m - 1| / (m + 1)]; [DyadicLog.ln_dy n d] adds [e ln 2]
    ([atanh_series_correct], [reduce_correct] and [ln_dy_correct] of
    [DyLogCore.v]). For [0 <= u <= 7/40], the series' enclosure is at
    most [6/5 wid u + 8 amax u eps n] wide ([atanh_series_width]);
    [reduce]'s is at most [20 eps n |ln m|] wide ([reduce_width]), as
    [|m - 1|] is a difference of points; and [ln_dy]'s is at most
    [48 eps n |ln d|] wide ([ln_dy_width]). *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal AtanhSeries DyRound DyConv DyOps
  DyDriver DyGrow DyConst DyExpCore DyExpRules DyExp ExpReal DyLogRules DyLogCore
  DyWidth DyWidthMore DyConstWidth DySeriesWidth.

Open Scope Z_scope.

(** ** The loop of [atanh_series]

    As [sw_loop] of [DySeriesWidth.v], with the sum [t' = 1/(2k + 1) + z
    t] in place of the difference: for [amax z <= 1/24] and [amax t <=
    21/20], a step has [amax t' <= 21/20] and [wid t' <= amax z wid t +
    21/20 wid z + 21/5 eps], as [encl_add_width_amax] and [encl_add_amax]
    bound a sum as [encl_sub_width_amax] and [encl_sub_amax] bound a
    difference. *)
Lemma lcw_loop :
  forall n one_e z Ez,
  level_ok n -> encl_ok n one_e -> encl_le (2 ^ 13) one_e -> wid one_e = 0%R ->
  amax one_e = 1%R ->
  encl_ok n z -> encl_le Ez z -> 0 <= Ez <= 2 ^ 40 -> (0 <= amax z <= / 24)%R ->
  forall i t Et t' Y,
  encl_ok n t -> encl_le Et t -> 0 <= Et -> Et + Z.of_nat i * (Ez + 2 ^ 15) <= 2 ^ 59 ->
  (amax t <= 21 / 20)%R ->
  (wid t <= 24 / 23 * (21 / 20 * wid z + 21 / 5 * eps n) + Y)%R ->
  DyadicLog.series_loop n one_e z i t = Some t' ->
  encl_ok n t' /\ encl_le (Et + Z.of_nat i * (Ez + 2 ^ 15)) t' /\
  (amax t' <= 21 / 20)%R /\
  (wid t' <= 24 / 23 * (21 / 20 * wid z + 21 / 5 * eps n) + amax z ^ i * Y)%R.
Proof.
intros n one_e z Ez Hn Ho HoE Hwo Hao Hz HzE HEz Haz i.
pose proof (sw_eps n Hn) as He.
pose proof (wid_nonneg n z Hz) as Hwz.
induction i as [|k IH]; intros t Et t' Y Ht HtE HEt0 HEt Hat Hwt H.
- cbn [DyadicLog.series_loop] in H. injection H as <-.
  split; [exact Ht |]. split; [rewrite Z.mul_0_l, Z.add_0_r; exact HtE |].
  split; [exact Hat |]. rewrite pow_O. lra.
- cbn [DyadicLog.series_loop] in H.
  destruct (Dyadic.encl_div_u64 n one_e (2 * Z.of_nat k + 1)) as [q|] eqn:Eq; [|discriminate H].
  destruct (Dyadic.encl_mul n z t) as [p|] eqn:Ep; [|discriminate H].
  destruct (Dyadic.encl_add n q p) as [t1|] eqn:Et1; [|discriminate H].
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
  destruct (add_step n q p t1 _ _ Hn Hq Hp HqE HpE HE3 HE4 Et1) as (Ht1 & Ht1E & _).
  assert (So : encl_small one_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact HoE]).
  assert (Sz : encl_small z) by (apply (encl_le_small Ez); [lia | exact HzE]).
  assert (St : encl_small t) by (apply (encl_le_small Et); [lia | exact HtE]).
  assert (Sq : encl_small q) by (apply (encl_le_small (2 ^ 13 + 2 ^ 13)); [lia | exact HqE]).
  assert (Sp : encl_small p) by (apply (encl_le_small (Ez + Et + 2 ^ 13)); [lia | exact HpE]).
  pose proof (encl_div_u64_width n one_e _ q Hn Ho So Hk Eq) as Wq.
  pose proof (encl_div_u64_amax n one_e _ q Hn Ho So Hk Eq) as Aq.
  pose proof (encl_mul_width n z t p Hn Hz Ht Sz St Ep) as Wp.
  pose proof (encl_mul_amax n z t p Hn Hz Ht Sz St Ep) as Ap.
  pose proof (encl_add_width_amax n q p t1 Hn Hq Hp Sq Sp Et1) as Wt1.
  pose proof (encl_add_amax n q p t1 Hn Hq Hp Sq Sp Et1) as At1.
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
  (* The sum. *)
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

(** ** [atanh_series]

    The guard gives [0 <= lo u], so [amax u <= 7/40], and [z = u u] has
    [amax z = hi z <= (7/40)^2 (1 + eps) <= 1/32] ([sw_sqr_amax]). The
    first of the [K = terms n >= 14] steps starts from [[0, 2]] and adds
    [1/(2K - 1) <= 1/27], so it leaves [amax t1 <= 21/20] and [wid t1 <=
    2 amax z + 2 wid z + 3 eps]; the [K - 1] other steps ([lcw_loop])
    multiply the [2 amax z + 2 wid z] by [amax z^(K - 1)], so that it
    becomes at most [2 amax z^K + wid z / 16], and [amax z^K <=
    2^(-5 K) <= 2^(-dprec n - 6)] as [5 K >= 64 n + 6]. Then [c = u t]
    has [wid c <= 1.13 wid u + 6.6 amax u eps] and [amax c <= 21/20 (1 +
    eps) amax u]. *)
Lemma atanh_series_width :
  forall n u c E,
  level_ok n -> encl_ok n u -> encl_le E u -> 0 <= E <= 2 ^ 30 ->
  (hi_R u <= 7 / 40)%R -> DyadicLog.atanh_series n u = Some c ->
  (wid c <= 6 / 5 * wid u + 8 * amax u * eps n)%R /\ (amax c <= 11 / 10 * amax u)%R.
Proof.
intros n u c E Hn Hu HuE HE Hhu H.
pose proof (sw_eps n Hn) as He.
pose proof (sw_amax_nonneg u) as Hm0.
pose proof (wid_nonneg n u Hu) as HW0.
unfold DyadicLog.atanh_series in H.
destruct (Dyadic.from_f64 n DyadicLog.half) as [half_d|] eqn:Eh; [|discriminate H].
destruct (DyadicExp.dy_lt n (Dyadic.en_lo u) (Dyadic.dy_zero n)) eqn:L1;
  cbn [orb] in H; [discriminate H|].
destruct (DyadicExp.dy_gt n (Dyadic.en_hi u) half_d) eqn:L2; cbn [orb] in H; [discriminate H|].
destruct (Dyadic.encl_mul n u u) as [z|] eqn:Ez; [|discriminate H].
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate H].
destruct (Dyadic.from_f64 n DyadicExp.two) as [two_d|] eqn:E2; [|discriminate H].
set (t0 := {| Dyadic.en_lo := Dyadic.dy_zero n; Dyadic.en_hi := two_d |}) in H.
destruct (DyadicLog.series_loop n one_e z (Z.to_nat (DyadicLog.terms n)) t0) as [t|] eqn:E3;
  [|discriminate H].
destruct (dy_zero_ok n) as (Oz & Vz & _).
pose proof Hu as (Olo & _ & _).
pose proof (lc_not_lt n _ _ Hn Olo Oz L1) as Hlo. rewrite Vz in Hlo.
(* [0 <= lo u], so [amax u <= 7/40]. *)
assert (Hau : (amax u <= 7 / 40)%R) by (apply (amax_le n u _ Hu); unfold lo_R; lra).
(* [z = u u] *)
assert (HE1 : 0 <= E <= 2 ^ 60) by lia.
destruct (mul_step n u u z E E Hn Hu Hu HuE HuE HE1 HE1 Ez) as (Hz & HzE & _).
assert (Su : encl_small u) by (apply (encl_le_small E); [lia | exact HuE]).
pose proof (encl_mul_width n u u z Hn Hu Hu Su Su Ez) as Wz.
pose proof (encl_mul_amax n u u z Hn Hu Hu Su Su Ez) as Az.
destruct (sw_sqr_amax n u z Hn Hu Su Ez) as (Hz0 & Haz).
pose proof (sw_amax_nonneg z) as Hz0'.
pose proof (wid_nonneg n z Hz) as Hwz.
assert (Hmm : (amax u * amax u <= 49 / 1600)%R) by (apply Rle_trans with (7 / 40 * (7 / 40))%R;
  [apply Rmult_le_compat; lra | lra]).
assert (Hz1 : (amax z <= / 32)%R).
{ apply Rle_trans with (amax u * amax u * (1 + eps n))%R; [exact Az |].
  apply Rle_trans with (49 / 1600 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra]. }
(* The point 1 and the start [[0, 2]]. *)
destruct (sw_point_one n one_e Hn E1) as (Ho & HoE & _ & Hwo & Hao).
destruct (from_f64_step n _ _ Hn E2) as (Ht & Ht2E & HtR & _). rewrite dexp_two_R in HtR.
assert (Ht0 : encl_ok n t0).
{ unfold encl_ok, t0; cbn [Dyadic.en_lo Dyadic.en_hi].
  split; [exact Oz|]. split; [exact Ht|]. rewrite Vz, HtR. lra. }
assert (Ht0E : encl_le (2 ^ 13) t0).
{ unfold encl_le, t0; cbn [Dyadic.en_lo Dyadic.en_hi Dyadic.dy_zero Dyadic.dy_exp]. lia. }
assert (Hat0 : (amax t0 <= 2)%R).
{ apply (amax_le n t0 _ Ht0); unfold lo_R, hi_R, t0; cbn [Dyadic.en_lo Dyadic.en_hi];
    [rewrite Vz | rewrite HtR]; lra. }
assert (Hwt0 : wid t0 = 2%R).
{ unfold wid, lo_R, hi_R, t0; cbn [Dyadic.en_lo Dyadic.en_hi]. rewrite Vz, HtR. ring. }
pose proof (sw_amax_nonneg t0) as Hat00.
(* [K = terms n] has [5 K >= 64 n + 6], so [K >= 14]. *)
pose proof (lc_terms n Hn) as Hk.
assert (HK5 : 64 * Z.of_nat n + 6 <= 5 * DyadicLog.terms n).
{ unfold DyadicLog.terms.
  pose proof (Z.mod_pos_bound (64 * Z.of_nat n + 10) 5 ltac:(lia)).
  pose proof (Z.div_mod (64 * Z.of_nat n + 10) 5 ltac:(lia)). lia. }
pose proof Hn as Hn'. unfold level_ok in Hn'.
assert (HK14 : 14 <= DyadicLog.terms n) by lia.
assert (HKs : Z.to_nat (DyadicLog.terms n) = S (Z.to_nat (DyadicLog.terms n - 1))).
{ rewrite <- Z2Nat.inj_succ by lia. f_equal. lia. }
remember (Z.to_nat (DyadicLog.terms n - 1)) as k0 eqn:Hk0d.
assert (Hk0 : Z.of_nat k0 = DyadicLog.terms n - 1) by (rewrite Hk0d, Z2Nat.id; lia).
rewrite HKs in E3. cbn [DyadicLog.series_loop] in E3.
destruct (Dyadic.encl_div_u64 n one_e (2 * Z.of_nat k0 + 1)) as [q0|] eqn:Eq0; [|discriminate E3].
destruct (Dyadic.encl_mul n z t0) as [p0|] eqn:Ep0; [|discriminate E3].
destruct (Dyadic.encl_add n q0 p0) as [t1|] eqn:Et1; [|discriminate E3].
(* The first step. *)
assert (Hkq : 0 < 2 * Z.of_nat k0 + 1 < 2 ^ 64) by lia.
assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
destruct (div_u64_step n one_e _ q0 (2 ^ 13) Hn Ho HoE HE13 Hkq Eq0) as (Hq & HqE & _).
assert (HEz : 0 <= E + E + 2 ^ 13 <= 2 ^ 60) by lia.
destruct (mul_step n z t0 p0 _ _ Hn Hz Ht0 HzE Ht0E HEz HE13 Ep0) as (Hp & HpE & _).
assert (HE3 : 0 <= 2 ^ 13 + 2 ^ 13 <= 2 ^ 60) by lia.
assert (HE4 : 0 <= E + E + 2 ^ 13 + 2 ^ 13 + 2 ^ 13 <= 2 ^ 60) by lia.
destruct (add_step n q0 p0 t1 _ _ Hn Hq Hp HqE HpE HE3 HE4 Et1) as (Ht1 & Ht1E & _).
assert (So : encl_small one_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact HoE]).
assert (Sz : encl_small z) by (apply (encl_le_small (E + E + 2 ^ 13)); [lia | exact HzE]).
assert (St0 : encl_small t0) by (apply (encl_le_small (2 ^ 13)); [lia | exact Ht0E]).
assert (Sq : encl_small q0) by (apply (encl_le_small (2 ^ 13 + 2 ^ 13)); [lia | exact HqE]).
assert (Sp : encl_small p0)
  by (apply (encl_le_small (E + E + 2 ^ 13 + 2 ^ 13 + 2 ^ 13)); [lia | exact HpE]).
pose proof (encl_div_u64_width n one_e _ q0 Hn Ho So Hkq Eq0) as Wq.
pose proof (encl_div_u64_amax n one_e _ q0 Hn Ho So Hkq Eq0) as Aq.
pose proof (encl_mul_width n z t0 p0 Hn Hz Ht0 Sz St0 Ep0) as Wp.
pose proof (encl_mul_amax n z t0 p0 Hn Hz Ht0 Sz St0 Ep0) as Ap.
pose proof (encl_add_width_amax n q0 p0 t1 Hn Hq Hp Sq Sp Et1) as Wt1.
pose proof (encl_add_amax n q0 p0 t1 Hn Hq Hp Sq Sp Et1) as At1.
rewrite Hwo in Wq. rewrite Hao in Wq, Aq. unfold Rdiv in Wq, Aq. rewrite Hwt0 in Wp.
assert (Hk1 : (27 <= IZR (2 * Z.of_nat k0 + 1))%R) by (apply IZR_le; lia).
set (r := (/ IZR (2 * Z.of_nat k0 + 1))%R) in Wq, Aq.
assert (Hr0 : (0 < r)%R) by (apply Rinv_0_lt_compat; lra).
assert (Hr1 : (r <= / 27)%R) by (apply Rinv_le_contravar; lra).
assert (F1 : (r * eps n <= / 27 * eps n)%R) by (apply Rmult_le_compat_r; lra).
assert (F2 : (r * (1 + eps n) <= / 27 * (1 + eps n))%R) by (apply Rmult_le_compat_r; lra).
assert (F3 : (wid z * amax t0 <= wid z * 2)%R) by (apply Rmult_le_compat_l; lra).
assert (F4 : (amax z * amax t0 <= / 32 * 2)%R) by (apply Rmult_le_compat; lra).
assert (F5 : (amax z * amax t0 * eps n <= / 32 * 2 * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (F6 : (amax z * amax t0 * (1 + eps n) <= / 32 * 2 * (1 + eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (Aq0 : (amax q0 <= / 27 * (1 + eps n))%R) by lra.
assert (Ap0 : (amax p0 <= / 32 * 2 * (1 + eps n))%R) by lra.
assert (F7 : ((amax q0 + amax p0) * eps n <=
              (/ 27 * (1 + eps n) + / 32 * 2 * (1 + eps n)) * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (F8 : (eps n * eps n <= / 1048576 * eps n)%R) by (apply Rmult_le_compat_r; lra).
assert (F9 : ((amax q0 + amax p0) * (1 + eps n) <=
              (/ 27 * (1 + eps n) + / 32 * 2 * (1 + eps n)) * (1 + eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (Hat1 : (amax t1 <= 21 / 20)%R) by lra.
assert (Hwt1 : (wid t1 <= 24 / 23 * (21 / 20 * wid z + 21 / 5 * eps n) +
                          (2 * amax z + 2 * wid z))%R) by lra.
(* The other [K - 1] steps. *)
assert (Ht1E' : encl_le (2 ^ 13 + (E + E + 2 ^ 13 + 2 ^ 15)) t1).
{ apply (encl_le_mono (Z.max (2 ^ 13 + 2 ^ 13) (E + E + 2 ^ 13 + 2 ^ 13 + 2 ^ 13) + 2 ^ 13));
    [lia | exact Ht1E]. }
assert (HEz' : 0 <= E + E + 2 ^ 13 <= 2 ^ 40) by lia.
assert (HEt0 : 0 <= 2 ^ 13 + (E + E + 2 ^ 13 + 2 ^ 15)) by lia.
assert (HEb : 2 ^ 13 + (E + E + 2 ^ 13 + 2 ^ 15) + Z.of_nat k0 * (E + E + 2 ^ 13 + 2 ^ 15)
              <= 2 ^ 59) by nia.
assert (Ha : (0 <= amax z <= / 24)%R) by lra.
destruct (lcw_loop n one_e z _ Hn Ho HoE Hwo Hao Hz HzE HEz' Ha k0 t1 _ t _
  Ht1 Ht1E' HEt0 HEb Hat1 Hwt1 E3) as (Ht' & HtE & Hat & Hwt).
(* What is left of the start: [2 amax z^K <= eps / 64] and [2 amax z^(K - 1) wid z <=
   wid z / 16]. *)
replace (amax z ^ k0 * (2 * amax z + 2 * wid z))%R
  with (2 * amax z ^ S k0 + 2 * (amax z ^ k0 * wid z))%R in Hwt by (cbn [pow]; ring).
assert (Hzk : (amax z ^ S k0 <= / 128 * eps n)%R).
{ apply Rle_trans with ((/ 32) ^ S k0)%R; [apply pow_incr; lra |].
  change (/ 32)%R with (bpow radix2 (-5)). rewrite sw_bpow_pow.
  change (/ 128)%R with (bpow radix2 (-7)). unfold eps. rewrite <- bpow_plus.
  apply bpow_le. rewrite Nat2Z.inj_succ, Hk0. unfold dprec. lia. }
assert (Hzk1 : (amax z ^ k0 <= / 32)%R).
{ replace k0 with (S (k0 - 1)) by lia. cbn [pow].
  assert (amax z ^ (k0 - 1) <= 1)%R by (rewrite <- (pow1 (k0 - 1)); apply pow_incr; lra).
  apply Rle_trans with (amax z * 1)%R; [apply Rmult_le_compat_l; lra | lra]. }
assert (F10 : (amax z ^ k0 * wid z <= / 32 * wid z)%R) by (apply Rmult_le_compat_r; lra).
assert (Hwt' : (wid t <= 24 / 23 * (21 / 20 * wid z + 21 / 5 * eps n) + / 16 * wid z +
                         / 64 * eps n)%R) by lra.
(* [c = u t] *)
assert (HE7 : 2 ^ 13 + (E + E + 2 ^ 13 + 2 ^ 15) + Z.of_nat k0 * (E + E + 2 ^ 13 + 2 ^ 15)
              <= 2 ^ 61) by nia.
assert (St : encl_small t) by exact (encl_le_small _ _ HE7 HtE).
pose proof (encl_mul_width n u t c Hn Hu Ht' Su St H) as Wc.
pose proof (encl_mul_amax n u t c Hn Hu Ht' Su St H) as Ac.
pose proof (sw_amax_nonneg t) as Hs0.
assert (P1 : (wid u * amax t <= wid u * (21 / 20))%R) by (apply Rmult_le_compat_l; lra).
assert (P2 : (amax u * wid t <=
              amax u * (24 / 23 * (21 / 20 * wid z + 21 / 5 * eps n) + / 16 * wid z +
                        / 64 * eps n))%R)
  by (apply Rmult_le_compat_l; lra).
assert (P3 : (amax u * wid z <=
              amax u * (wid u * amax u + amax u * wid u + 2 * (amax u * amax u) * eps n))%R)
  by (apply Rmult_le_compat_l; lra).
assert (P4 : (amax u * amax u * wid u <= 49 / 1600 * wid u)%R)
  by (apply Rmult_le_compat_r; lra).
assert (Hme : (0 <= amax u * eps n)%R) by (apply Rmult_le_pos; lra).
assert (P5 : (amax u * amax u * (amax u * eps n) <= 49 / 1600 * (amax u * eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (P6 : (amax u * amax t <= amax u * (21 / 20))%R) by (apply Rmult_le_compat_l; lra).
assert (P7 : (amax u * amax t * eps n <= amax u * (21 / 20) * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (P8 : (amax u * amax t * (1 + eps n) <= amax u * (21 / 20) * (1 + eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (P9 : (amax u * eps n <= amax u * / 1048576)%R) by (apply Rmult_le_compat_l; lra).
split; lra.
Qed.

(** ** [reduce]

    [m = d 2^-e] lies in [[sh 2^-64, 2 sh 2^-64)] for [sh = SQRT_HALF],
    so in [[0.7071, 1.41422]]: with [V] the significand of [d] and [P =
    2^(64 (n - 1))], the top limb of [d] is [V / P]. If [sh <= V / P],
    [m = V 2^(-64 n)] with [sh P <= V < 2^64 P]; otherwise [m = 2 V
    2^(-64 n)] with [2^64 P <= 2 V < 2 sh P]. *)
Lemma lcw_m_range :
  forall n d e,
  level_ok n -> dy_ok n d -> Dyadic.dy_neg d = false -> Dyadic.is_zero n d = false ->
  e = (if DyadicLog.sqrt_half <=? Limbs.limb (Dyadic.dy_m d) (n - 1)
       then Dyadic.dy_exp d + 64 * Z.of_nat n else Dyadic.dy_exp d + 64 * Z.of_nat n - 1) ->
  (7071 / 10000 <= Dyadic.dy_R d * bpow radix2 (- e) <= 141422 / 100000)%R.
Proof.
intros n d e Hn Hd Ng Zd He.
pose proof Hd as (Hm & _ & _ & _).
destruct (dy_cases n d Hn Hd) as [(Z0 & _) | (_ & Hv & _)]; [rewrite Zd in Z0; discriminate Z0 |].
destruct (dprec_split n Hn) as [H1 H2].
pose proof (dprec_bounds n Hn) as Hp.
pose proof Hn as Hn'. unfold level_ok in Hn'.
set (V := Limbs.val (Dyadic.dy_m d)) in *.
set (P := 2 ^ (64 * Z.of_nat (n - 1))) in *.
assert (HP : 0 < P) by (apply Z.pow_pos_nonneg; lia).
assert (HT : Limbs.limb (Dyadic.dy_m d) (n - 1) = V / P).
{ rewrite limb_val by exact Hm. fold V P. apply Z.mod_small. split; [apply Z.div_pos; lia |].
  apply Z.div_lt_upper_bound; lia. }
assert (Hsh : DyadicLog.sqrt_half = 13043817825332782212) by reflexivity.
(* [m = V' 2^(-64 n)] with [sh P <= V' <= 2 sh P]. *)
assert (Hz : exists V', (Dyadic.dy_R d * bpow radix2 (- e) = IZR V' * bpow radix2 (- dprec n))%R /\
                        DyadicLog.sqrt_half * P <= V' <= 2 * DyadicLog.sqrt_half * P).
{ rewrite dy_R_eq, Ng. cbn [cond_Ropp]. fold V. rewrite Rmult_assoc, <- bpow_plus.
  rewrite HT in He. revert He.
  destruct (DyadicLog.sqrt_half <=? V / P) eqn:C; intros He; subst e.
  - apply Z.leb_le in C. exists V. split.
    + replace (Dyadic.dy_exp d + - (Dyadic.dy_exp d + 64 * Z.of_nat n)) with (- dprec n)
        by (unfold dprec; lia).
      reflexivity.
    + assert (C1 : DyadicLog.sqrt_half * P <= V / P * P) by (apply Z.mul_le_mono_nonneg_r; lia).
      pose proof (Z.mul_div_le V P HP) as C2.
      rewrite Hsh in *. lia.
  - apply Z.leb_gt in C. exists (2 * V). split.
    + rewrite mult_IZR.
      replace (Dyadic.dy_exp d + - (Dyadic.dy_exp d + 64 * Z.of_nat n - 1)) with (1 + - dprec n)
        by (unfold dprec; lia).
      rewrite bpow_plus. change (bpow radix2 1) with 2%R. ring.
    + pose proof (Z.div_mod V P ltac:(lia)) as C1. pose proof (Z.mod_pos_bound V P HP) as C2.
      assert (C3 : P * (V / P) <= P * (DyadicLog.sqrt_half - 1))
        by (apply Z.mul_le_mono_nonneg_l; lia).
      rewrite Hsh in *. lia. }
destruct Hz as (V' & EV & B1 & B2). rewrite EV.
assert (Hb : (IZR P * bpow radix2 (- dprec n) = bpow radix2 (-64))%R).
{ unfold P. rewrite IZR_pow2 by lia. rewrite <- bpow_plus. f_equal. unfold dprec. lia. }
assert (Hsh64 : (7071 / 10000 <= IZR DyadicLog.sqrt_half * bpow radix2 (-64) /\
                 2 * IZR DyadicLog.sqrt_half * bpow radix2 (-64) <= 141422 / 100000)%R).
{ rewrite Hsh. change (bpow radix2 (-64)) with (/ 18446744073709551616)%R. split; lra. }
pose proof (bpow_gt_0 radix2 (- dprec n)) as Hb0.
apply IZR_le in B1. apply IZR_le in B2. rewrite mult_IZR in B1. rewrite !mult_IZR in B2.
assert (L1 : (IZR DyadicLog.sqrt_half * IZR P * bpow radix2 (- dprec n) <=
              IZR V' * bpow radix2 (- dprec n))%R) by (apply Rmult_le_compat_r; lra).
assert (L2 : (IZR V' * bpow radix2 (- dprec n) <=
              2 * IZR DyadicLog.sqrt_half * IZR P * bpow radix2 (- dprec n))%R)
  by (apply Rmult_le_compat_r; lra).
rewrite Rmult_assoc, Hb in L1, L2.
lra.
Qed.

(** [s <= atanh s <= 7/40] for [0 <= s <= 0.1716], by the partial sums
    [s] and [s + s^3/3] and the bound [s^5 / (1 - s^2)] of the rest
    ([atanh_sum_bounds]). *)
Lemma lcw_atanh_le : forall s, (0 <= s <= 1716 / 10000)%R -> (s <= Ratanh s <= 7 / 40)%R.
Proof.
intros s Hs.
assert (Hs1 : (0 <= s < 1)%R) by lra.
pose proof (atanh_sum_bounds 1 s Hs1) as B1.
pose proof (atanh_sum_bounds 2 s Hs1) as B2.
assert (A1 : atanh_sum 1 s = s) by (cbn [atanh_sum]; simpl; field).
assert (A2 : atanh_sum 2 s = (s + s ^ 3 / 3)%R) by (cbn [atanh_sum]; simpl; field).
rewrite A1 in B1. rewrite A2 in B2.
replace (2 * 2 + 1)%nat with 5%nat in B2 by reflexivity.
assert (S2 : (s ^ 2 <= 2945 / 100000)%R) by nra.
assert (S3 : (s ^ 3 <= 506 / 100000)%R) by nra.
assert (S5 : (s ^ 5 <= 15 / 100000)%R) by nra.
assert (D : (s ^ 5 / (1 - s ^ 2) <= 16 / 100000)%R) by (apply sw_div_le; lra).
lra.
Qed.

(** From the point differences [num] and [den] of [reduce], at most [x
    eps] and [y eps] wide, the quotient [s = num / den] is at most about
    [4 (x / y) eps] wide and [x / y] in magnitude ([encl_div_width],
    [encl_div_amax], with [y / lo den <= 1 + 2^-19]), so the series
    [a1] of [s] is at most [12.81 (x / y) eps] wide ([atanh_series_width])
    and [a2 = 2 a1] twice that, while [2 atanh (x / y) >= 2 x / y]. *)
Lemma lcw_tail :
  forall n num den s a1 a2 x y,
  level_ok n -> encl_ok n num -> encl_ok n den -> encl_le (2 ^ 14) num -> encl_le (2 ^ 14) den ->
  (0 <= x)%R -> (0 < y)%R -> (x / y <= 1716 / 10000)%R ->
  (wid num <= x * eps n)%R -> (amax num <= x * (1 + eps n))%R ->
  (wid den <= y * eps n)%R -> (y * (1 - eps n) <= lo_R den)%R ->
  Dyadic.encl_div n num den = Some s -> DyadicLog.atanh_series n s = Some a1 ->
  Dyadic.encl_shl n a1 1 = Some a2 ->
  (wid a2 <= 20 * eps n * (2 * Ratanh (x / y)))%R /\
  (amax a2 <= 9 / 8 * (2 * Ratanh (x / y)))%R.
Proof.
intros n num den s a1 a2 x y Hn On Od Ln Ld Hx Hy Hs Wn An Wd Lod Es Ea Ea2.
pose proof (sw_eps n Hn) as He.
assert (Hsg0 : (0 <= x / y)%R)
  by (apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]).
destruct (lcw_atanh_le (x / y) (conj Hsg0 Hs)) as (At1 & At2).
pose proof (wid_nonneg n num On) as Hwn. pose proof (wid_nonneg n den Od) as Hwd.
pose proof (sw_amax_nonneg num) as Han.
assert (Hy1 : (0 < y * (1 - eps n))%R) by (apply Rmult_lt_0_compat; lra).
assert (HL : (0 < lo_R den)%R) by lra.
assert (Sn : encl_small num) by (apply (encl_le_small (2 ^ 14)); [lia | exact Ln]).
assert (Sd : encl_small den) by (apply (encl_le_small (2 ^ 14)); [lia | exact Ld]).
pose proof (encl_div_width n num den s Hn On Od Sn Sd HL Es) as Ws.
pose proof (encl_div_amax n num den s Hn On Od Sn Sd HL Es) as As.
assert (HE14 : 0 <= 2 ^ 14 <= 2 ^ 60) by lia.
destruct (div_step n num den s _ _ Hn On Od Ln Ld HE14 HE14 Es) as (Os & Ls & _).
set (sg := (x / y)%R) in *.
set (L := lo_R den) in *.
assert (HL0 : L <> 0%R) by (apply Rgt_not_eq; lra).
assert (Hy0 : y <> 0%R) by (apply Rgt_not_eq; lra).
(* [r = y / lo den <= 1 + 2^-19]. *)
set (r := (y / L)%R).
assert (Hr0 : (0 < r)%R) by (unfold r; apply Rdiv_lt_0_compat; lra).
assert (Hr1 : (r <= 1 + 2 / 1048576)%R).
{ unfold r. apply sw_div_le; [lra |].
  assert (G1 : ((1 + 2 / 1048576) * (y * (1 - eps n)) <= (1 + 2 / 1048576) * L)%R)
    by (apply Rmult_le_compat_l; lra).
  assert (G2 : (y * eps n <= y * / 1048576)%R) by (apply Rmult_le_compat_l; lra).
  lra. }
(* The three terms of [encl_div_width] and the bound of [encl_div_amax]. *)
assert (T1 : (wid num / L <= r * (sg * eps n))%R).
{ unfold Rdiv. apply Rle_trans with (x * eps n * / L)%R.
  - apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | exact Wn].
  - right. unfold r, sg. field. split; assumption. }
assert (T2 : (amax num * wid den / (L * L) <= r * r * (1 + eps n) * (sg * eps n))%R).
{ unfold Rdiv. apply Rle_trans with (x * (1 + eps n) * (y * eps n) * / (L * L))%R.
  - apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; nra |].
    apply Rmult_le_compat; lra.
  - right. unfold r, sg. field. split; assumption. }
assert (T3 : (amax num / L <= r * (1 + eps n) * sg)%R).
{ unfold Rdiv. apply Rle_trans with (x * (1 + eps n) * / L)%R.
  - apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | exact An].
  - right. unfold r, sg. field. split; assumption. }
assert (Hk : (0 <= sg * eps n)%R) by (apply Rmult_le_pos; lra).
assert (C1 : (r * (sg * eps n) <= (1 + 2 / 1048576) * (sg * eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (C2 : (r * r * (1 + eps n) <= (1 + 2 / 1048576) * (1 + 2 / 1048576) * (1 + / 1048576))%R)
  by (apply Rmult_le_compat; [nra | lra | apply Rmult_le_compat; lra | lra]).
assert (C2' : (r * r * (1 + eps n) * (sg * eps n) <=
               (1 + 2 / 1048576) * (1 + 2 / 1048576) * (1 + / 1048576) * (sg * eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (C3 : (r * (1 + eps n) <= (1 + 2 / 1048576) * (1 + / 1048576))%R)
  by (apply Rmult_le_compat; lra).
assert (C3' : (r * (1 + eps n) * sg * eps n <=
               (1 + 2 / 1048576) * (1 + / 1048576) * (sg * eps n))%R).
{ rewrite (Rmult_assoc (r * (1 + eps n))). apply Rmult_le_compat_r; lra. }
assert (T3' : (amax num / L * eps n <= r * (1 + eps n) * sg * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (Ws' : (wid s <= 4001 / 1000 * (sg * eps n))%R) by lra.
assert (C4 : (r * (1 + eps n) * sg * (1 + eps n) <=
              (1 + 2 / 1048576) * (1 + / 1048576) * (1 + / 1048576) * sg)%R).
{ replace (r * (1 + eps n) * sg * (1 + eps n))%R with (r * (1 + eps n) * (1 + eps n) * sg)%R
    by ring.
  apply Rmult_le_compat_r; [lra |].
  apply Rmult_le_compat; [nra | lra | exact C3 | lra]. }
assert (T4 : (amax num / L * (1 + eps n) <= r * (1 + eps n) * sg * (1 + eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (As' : (amax s <= 1001 / 1000 * sg)%R) by lra.
(* The series of [s] and its double. *)
assert (Hhs : (hi_R s <= 7 / 40)%R) by (pose proof (amax_bounds s); lra).
assert (HEs : 0 <= 2 ^ 14 + 2 ^ 14 + 2 ^ 13 <= 2 ^ 30) by lia.
destruct (atanh_series_width n s a1 _ Hn Os Ls HEs Hhs Ea) as (Wa1 & Aa1).
assert (Hss : encl_has s (lo_R s)).
{ unfold encl_has. pose proof (encl_lo_le_hi n s Os). unfold lo_R, hi_R in *. lra. }
destruct (atanh_series_correct n s a1 _ _ Hn Os Ls HEs Hss Ea) as (Oa1 & La1 & _).
assert (Sa1 : encl_small a1) by (apply (encl_le_small (2 ^ 43)); [lia | exact La1]).
pose proof (encl_shl_width n a1 1 a2 Hn Oa1 Sa1 ltac:(lia) Ea2) as Wa2.
pose proof (encl_shl_amax n a1 1 a2 Hn Oa1 Sa1 ltac:(lia) Ea2) as Aa2.
change (bpow radix2 1) with 2%R in Wa2, Aa2.
assert (C5 : (amax s * eps n <= 1001 / 1000 * sg * eps n)%R) by (apply Rmult_le_compat_r; lra).
assert (C6 : (sg * eps n <= Ratanh sg * eps n)%R) by (apply Rmult_le_compat_r; lra).
split; lra.
Qed.

(** [m = d 2^-e] lies in [[0.7071, 1.41422]] ([lcw_m_range]) and [ln m =
    ln d - e ln 2]; [m < 1] or not ([less]) picks [num = 1 - m] or [m -
    1], and [|ln m| = 2 atanh (|m - 1| / (m + 1)) <= 7/20], so
    [lcw_tail] bounds [a]. *)
Lemma reduce_width :
  forall n d e a less,
  level_ok n -> dy_ok n d -> exp_small d -> DyadicLog.reduce n d = Some (e, a, less) ->
  (Rabs (ln (Dyadic.dy_R d) - IZR e * ln 2) <= 7 / 20)%R /\
  (wid a <= 20 * eps n * Rabs (ln (Dyadic.dy_R d) - IZR e * ln 2))%R /\
  (amax a <= 9 / 8 * Rabs (ln (Dyadic.dy_R d) - IZR e * ln 2))%R.
Proof.
intros n d e a less Hn Hd Hds H.
pose proof (reduce_correct n d e a less Hn Hd Hds H) as (Pd & _).
pose proof (sw_eps n Hn) as Heps.
unfold DyadicLog.reduce in H.
destruct (Dyadic.dy_neg d) eqn:Ng; [discriminate H |].
destruct (Dyadic.is_zero n d) eqn:Zd; cbn [orb] in H; [discriminate H |].
cbv zeta in H.
remember (if DyadicLog.sqrt_half <=? Limbs.limb (Dyadic.dy_m d) (n - 1)
          then Dyadic.dy_exp d + 64 * Z.of_nat n else Dyadic.dy_exp d + 64 * Z.of_nat n - 1)
  as e0 eqn:He0d.
pose proof (lcw_m_range n d e0 Hn Hd Ng Zd He0d) as Rm.
assert (He0 : e0 = Dyadic.dy_exp d + 64 * Z.of_nat n \/
              e0 = Dyadic.dy_exp d + 64 * Z.of_nat n - 1).
{ rewrite He0d. destruct (_ <=? _); [left | right]; reflexivity. }
clear He0d.
destruct (2048 <? Z.abs e0) eqn:B; [discriminate H |]. apply Z.ltb_ge in B.
pose proof Hn as Hn'. unfold level_ok in Hn'. unfold exp_small in Hds.
(* [m = d 2^-e] exactly, in [[0.7071, 1.41422]], and [ln m = ln d - e ln 2]. *)
destruct (shl_correct n d (- e0) Hn Hd ltac:(lia)) as (m & Em & Om & Vm).
assert (Xm : Dyadic.dy_exp m = Dyadic.dy_exp d - e0).
{ unfold Dyadic.shl in Em. rewrite Zd in Em. rewrite checked_i64 in Em by lia.
  injection Em as <-. cbn [Dyadic.dy_exp]. lia. }
rewrite Em in H. rewrite <- Vm in Rm.
assert (Pm : (0 < Dyadic.dy_R m)%R) by lra.
assert (Lm : ln (Dyadic.dy_R m) = (ln (Dyadic.dy_R d) - IZR e0 * ln 2)%R).
{ rewrite Vm, ln_mult by (try exact Pd; apply bpow_gt_0).
  rewrite bpow_exp, ln_exp, opp_IZR. change (IZR (radix_val radix2)) with 2%R. ring. }
(* The points [m] and [1]. *)
destruct (hh_correct n m (2 ^ 13) Om ltac:(lia)) as (Ome & Lme & Hme).
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [| discriminate H].
destruct (point_step n _ _ Hn E1) as (Oo & Lo & Vlo & Vhi & _). rewrite dexp_one_R in Vlo, Vhi.
destruct (point_has n _ _ Hn E1) as (_ & _ & Ho1). rewrite dexp_one_R in Ho1.
pose proof Oo as (Oolo & _ & _).
assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
assert (Sme : encl_small {| Dyadic.en_lo := m; Dyadic.en_hi := m |})
  by (apply (encl_le_small (2 ^ 13)); [lia | exact Lme]).
assert (So : encl_small one_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact Lo]).
assert (Wme : wid {| Dyadic.en_lo := m; Dyadic.en_hi := m |} = 0%R)
  by (unfold wid; apply Rminus_diag_eq; reflexivity).
assert (Wo : wid one_e = 0%R) by (unfold wid; rewrite Vlo, Vhi; ring).
(* [den = m + 1]: at most [(m + 1) eps] wide. *)
destruct (Dyadic.encl_add n {| Dyadic.en_lo := m; Dyadic.en_hi := m |} one_e) as [den|] eqn:Ed.
2:{ destruct (DyadicExp.dy_lt n m (Dyadic.en_lo one_e));
    destruct (Dyadic.encl_sub _ _ _); discriminate H. }
destruct (add_step n _ _ den _ _ Hn Ome Oo Lme Lo HE13 HE13 Ed) as (Od & Ld & Hdv).
specialize (Hdv _ _ Hme Ho1).
destruct (encl_add_point_width n _ _ den Hn Ome Oo Sme So Wme Wo Ed) as (Wd & _).
change (lo_R {| Dyadic.en_lo := m; Dyadic.en_hi := m |}) with (Dyadic.dy_R m) in Wd.
rewrite Vlo, Rabs_pos_eq in Wd by lra.
assert (Ld' : encl_le (2 ^ 14) den) by (eapply encl_le_mono; [| exact Ld]; lia).
assert (Lod : ((Dyadic.dy_R m + 1) * (1 - eps n) <= lo_R den)%R).
{ unfold encl_has in Hdv. unfold wid in Wd. unfold lo_R, hi_R in Wd |- *. lra. }
destruct (DyadicExp.dy_lt n m (Dyadic.en_lo one_e)) eqn:Ls.
- (* [m < 1]: [num = 1 - m], and [- ln m = 2 atanh((1 - m) / (m + 1))]. *)
  pose proof (lc_lt n _ _ Hn Om Oolo Ls) as Lt1.
  change (Dyadic.dy_R (Dyadic.en_lo one_e)) with (lo_R one_e) in Lt1. rewrite Vlo in Lt1.
  destruct (Dyadic.encl_sub n one_e {| Dyadic.en_lo := m; Dyadic.en_hi := m |}) as [num|] eqn:En;
    [| discriminate H].
  destruct (Dyadic.encl_div n num den) as [s|] eqn:Es; [| discriminate H].
  destruct (DyadicLog.atanh_series n s) as [a1|] eqn:Ea; [| discriminate H].
  destruct (Dyadic.encl_shl n a1 1) as [a2|] eqn:Ea2; [| discriminate H].
  injection H as <- <- <-.
  destruct (sub_step n _ _ num _ _ Hn Oo Ome Lo Lme HE13 HE13 En) as (On & Ln & _).
  assert (Ln' : encl_le (2 ^ 14) num) by (eapply encl_le_mono; [| exact Ln]; lia).
  destruct (encl_sub_point_width n _ _ num Hn Oo Ome So Sme Wo Wme En) as (Wn & An).
  change (lo_R {| Dyadic.en_lo := m; Dyadic.en_hi := m |}) with (Dyadic.dy_R m) in Wn, An.
  rewrite Vlo, Rabs_pos_eq in Wn, An by lra.
  assert (Q : ((1 - Dyadic.dy_R m) / (Dyadic.dy_R m + 1) <= 1716 / 10000)%R)
    by (apply sw_div_le; lra).
  destruct (lcw_tail n num den s a1 a2 (1 - Dyadic.dy_R m) (Dyadic.dy_R m + 1) Hn On Od Ln' Ld'
              ltac:(lra) ltac:(lra) Q Wn An Wd Lod Es Ea Ea2) as (W2 & A2).
  assert (Q0 : (0 <= (1 - Dyadic.dy_R m) / (Dyadic.dy_R m + 1))%R)
    by (apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]).
  destruct (lcw_atanh_le _ (conj Q0 Q)) as (At1 & At2).
  assert (Ab : Rabs (ln (Dyadic.dy_R d) - IZR e0 * ln 2) =
               (2 * Ratanh ((1 - Dyadic.dy_R m) / (Dyadic.dy_R m + 1)))%R).
  { rewrite <- Lm, <- Rabs_Ropp, (ln_atanh_inv _ Pm). apply Rabs_pos_eq. lra. }
  rewrite Ab. split; [lra | split; assumption].
- (* [m >= 1]: [num = m - 1], and [ln m = 2 atanh((m - 1) / (m + 1))]. *)
  pose proof (lc_not_lt n _ _ Hn Om Oolo Ls) as Le1.
  change (Dyadic.dy_R (Dyadic.en_lo one_e)) with (lo_R one_e) in Le1. rewrite Vlo in Le1.
  destruct (Dyadic.encl_sub n {| Dyadic.en_lo := m; Dyadic.en_hi := m |} one_e) as [num|] eqn:En;
    [| discriminate H].
  destruct (Dyadic.encl_div n num den) as [s|] eqn:Es; [| discriminate H].
  destruct (DyadicLog.atanh_series n s) as [a1|] eqn:Ea; [| discriminate H].
  destruct (Dyadic.encl_shl n a1 1) as [a2|] eqn:Ea2; [| discriminate H].
  injection H as <- <- <-.
  destruct (sub_step n _ _ num _ _ Hn Ome Oo Lme Lo HE13 HE13 En) as (On & Ln & _).
  assert (Ln' : encl_le (2 ^ 14) num) by (eapply encl_le_mono; [| exact Ln]; lia).
  destruct (encl_sub_point_width n _ _ num Hn Ome Oo Sme So Wme Wo En) as (Wn & An).
  change (lo_R {| Dyadic.en_lo := m; Dyadic.en_hi := m |}) with (Dyadic.dy_R m) in Wn, An.
  rewrite Vlo, Rabs_pos_eq in Wn, An by lra.
  assert (Q : ((Dyadic.dy_R m - 1) / (Dyadic.dy_R m + 1) <= 1716 / 10000)%R)
    by (apply sw_div_le; lra).
  destruct (lcw_tail n num den s a1 a2 (Dyadic.dy_R m - 1) (Dyadic.dy_R m + 1) Hn On Od Ln' Ld'
              ltac:(lra) ltac:(lra) Q Wn An Wd Lod Es Ea Ea2) as (W2 & A2).
  assert (Q0 : (0 <= (Dyadic.dy_R m - 1) / (Dyadic.dy_R m + 1))%R)
    by (apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]).
  destruct (lcw_atanh_le _ (conj Q0 Q)) as (At1 & At2).
  assert (Ab : Rabs (ln (Dyadic.dy_R d) - IZR e0 * ln 2) =
               (2 * Ratanh ((Dyadic.dy_R m - 1) / (Dyadic.dy_R m + 1)))%R).
  { rewrite <- Lm, (ln_atanh _ Pm). apply Rabs_pos_eq. lra. }
  rewrite Ab. split; [lra | split; assumption].
Qed.

(** [c = k +- a] for [k = h e + l e] and [ln 2 = h + l]: [k] is at most
    [2.1 |e| eps] wide and [0.6973 |e|] in magnitude, so [c] at most
    [3.5 |e| eps + 22.25 |L| eps] wide for [L = ln d - e ln 2]. For [e =
    0], [L = ln d]; for [|e| >= 1], [|ln d| >= |e| ln 2 - |L|] and [|L|
    <= 7/20] ([reduce_width]). *)
Lemma ln_dy_width :
  forall n d c,
  level_ok n -> dy_ok n d -> exp_small d -> DyadicLog.ln_dy n d = Some c ->
  (wid c <= 48 * eps n * Rabs (ln (Dyadic.dy_R d)))%R.
Proof.
intros n d c Hn Hd Hds H.
pose proof (sw_eps n Hn) as Heps.
unfold DyadicLog.ln_dy in H.
destruct (DyadicLog.reduce n d) as [[[e a] less]|] eqn:Er; [| discriminate H].
destruct (DyadicConsts.ln2 n) as [[h l]|] eqn:El; [| discriminate H].
destruct (DyadicExp.mul_int n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} e) as [k1|] eqn:Ek1;
  [| discriminate H].
destruct (DyadicExp.mul_int n l e) as [k2|] eqn:Ek2; [| discriminate H].
destruct (Dyadic.encl_add n k1 k2) as [k|] eqn:Ek; [| discriminate H].
destruct (reduce_correct n d e a less Hn Hd Hds Er) as (Pd & He & Oa & La & _).
destruct (reduce_width n d e a less Hn Hd Hds Er) as (RL & Wa & Aa).
destruct (ln2_correct n h l Hn El) as (Hh & Heh & Hl & HEl & Hhl).
destruct (ln2_width n h l Hn El) as (Wl & Al).
destruct (hh_correct n h (2 ^ 13) Hh Heh) as (Ohh & Lhh & _).
assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
assert (HE14 : 0 <= 2 ^ 14 <= 2 ^ 60) by lia.
assert (He14 : - 2 ^ 14 <= e <= 2 ^ 14) by lia.
destruct (mul_int_step n _ e k1 (2 ^ 13) Hn Ohh Lhh HE13 He Ek1) as (Ok1 & Lk1 & _).
destruct (mul_int_step n l e k2 (2 ^ 14) Hn Hl HEl HE14 He Ek2) as (Ok2 & Lk2 & _).
assert (HEk1 : 0 <= 2 ^ 13 + 2 ^ 13 <= 2 ^ 60) by lia.
assert (HEk2 : 0 <= 2 ^ 14 + 2 ^ 13 <= 2 ^ 60) by lia.
destruct (add_step n k1 k2 k _ _ Hn Ok1 Ok2 Lk1 Lk2 HEk1 HEk2 Ek) as (Ok & Lk & _).
assert (Shh : encl_small {| Dyadic.en_lo := h; Dyadic.en_hi := h |})
  by (apply (encl_le_small (2 ^ 13)); [lia | exact Lhh]).
assert (Sl : encl_small l) by (apply (encl_le_small (2 ^ 14)); [lia | exact HEl]).
assert (Sk1 : encl_small k1) by (apply (encl_le_small (2 ^ 13 + 2 ^ 13)); [lia | exact Lk1]).
assert (Sk2 : encl_small k2) by (apply (encl_le_small (2 ^ 14 + 2 ^ 13)); [lia | exact Lk2]).
assert (Sk : encl_small k)
  by (apply (encl_le_small (Z.max (2 ^ 13 + 2 ^ 13) (2 ^ 14 + 2 ^ 13) + 2 ^ 13)); [lia | exact Lk]).
assert (Sa : encl_small a) by (apply (encl_le_small (2 ^ 29)); [lia | exact La]).
assert (Whh : wid {| Dyadic.en_lo := h; Dyadic.en_hi := h |} = 0%R)
  by (unfold wid; apply Rminus_diag_eq; reflexivity).
pose proof (Rabs_pos (IZR e)) as HE0.
pose proof ln2_bounds as L2.
(* [l]: at most [eps / 1024] wide and [2048 eps <= 1/512] in magnitude, so [|h| <= 0.6952]. *)
rewrite bpow_eps in Wl, Al.
change (bpow radix2 (-40 - 1)) with (/ 2199023255552)%R in Wl.
change (bpow radix2 (12 - 1)) with 2048%R in Al.
assert (Al' : (amax l <= / 512)%R) by lra.
assert (Hh1 : (Rabs (Dyadic.dy_R h) <= 6952 / 10000)%R).
{ pose proof (amax_has l _ Hhl) as Hl1.
  pose proof (Rle_abs (ln 2 - Dyadic.dy_R h)) as Hl2.
  pose proof (Rle_abs (- (ln 2 - Dyadic.dy_R h))) as Hl3. rewrite Rabs_Ropp in Hl3.
  rewrite Rabs_pos_eq by lra. lra. }
(* [k1 = h e] and [k2 = l e]. *)
destruct (mul_int_point_width n _ e k1 Hn Ohh Shh He14 Whh Ek1) as (Wk1 & Ak1).
change (lo_R {| Dyadic.en_lo := h; Dyadic.en_hi := h |}) with (Dyadic.dy_R h) in Wk1, Ak1.
rewrite Rabs_mult in Wk1, Ak1.
destruct (mul_int_width n l e k2 (2 ^ 14) Hn Hl HEl HE14 He14 Ek2) as (Wk2 & Ak2).
assert (N1 : (Rabs (Dyadic.dy_R h) * Rabs (IZR e) <= 6952 / 10000 * Rabs (IZR e))%R)
  by (apply Rmult_le_compat_r; lra).
assert (N2 : (Rabs (Dyadic.dy_R h) * Rabs (IZR e) * eps n <=
              6952 / 10000 * Rabs (IZR e) * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (M1 : (Rabs (IZR e) * wid l <= Rabs (IZR e) * (/ 2199023255552 * eps n))%R)
  by (apply Rmult_le_compat_l; lra).
assert (M2 : (Rabs (IZR e) * amax l <= Rabs (IZR e) * / 512)%R)
  by (apply Rmult_le_compat_l; lra).
assert (M3 : (Rabs (IZR e) * amax l * eps n <= Rabs (IZR e) * / 512 * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (M4 : (Rabs (IZR e) * amax l * (1 + eps n) <= Rabs (IZR e) * / 512 * (1 + eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (M5 : (Rabs (IZR e) * eps n <= Rabs (IZR e) * / 1048576)%R)
  by (apply Rmult_le_compat_l; lra).
assert (X0 : (0 <= Rabs (IZR e) * eps n)%R) by (apply Rmult_le_pos; lra).
assert (Ak1' : (amax k1 <= 6953 / 10000 * Rabs (IZR e))%R) by lra.
assert (Ak2' : (amax k2 <= 196 / 100000 * Rabs (IZR e))%R) by lra.
(* [k = k1 + k2]: at most [2.1 |e| eps] wide and [0.6973 |e|] in magnitude. *)
pose proof (encl_add_width_amax n k1 k2 k Hn Ok1 Ok2 Sk1 Sk2 Ek) as Wk.
pose proof (encl_add_amax n k1 k2 k Hn Ok1 Ok2 Sk1 Sk2 Ek) as Ak.
assert (K1 : ((amax k1 + amax k2) * eps n <= 69726 / 100000 * Rabs (IZR e) * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (K2 : ((amax k1 + amax k2) * (1 + eps n) <=
              69726 / 100000 * Rabs (IZR e) * (1 + eps n))%R)
  by (apply Rmult_le_compat_r; lra).
assert (Wk1' : (wid k1 <= 6952 / 10000 * (Rabs (IZR e) * eps n))%R) by lra.
assert (Wk2' : (wid k2 <= 4 / 1000 * (Rabs (IZR e) * eps n))%R) by lra.
assert (Wk' : (wid k <= 21 / 10 * (Rabs (IZR e) * eps n))%R) by lra.
assert (Ak' : (amax k <= 6973 / 10000 * Rabs (IZR e))%R) by lra.
(* [c = k + a] or [k - a]. *)
set (R := Rabs (ln (Dyadic.dy_R d) - IZR e * ln 2)) in *.
assert (Wc : (wid c <= 35 / 10 * (Rabs (IZR e) * eps n) + 2225 / 100 * (R * eps n))%R).
{ assert (Wa' : (wid (if less then Dyadic.encl_neg n a else a) <= 20 * eps n * R)%R)
    by (destruct less; [rewrite (encl_neg_width n a Hn Oa Sa) |]; exact Wa).
  assert (Aa' : (amax (if less then Dyadic.encl_neg n a else a) <= 9 / 8 * R)%R)
    by (destruct less; [rewrite (encl_neg_amax n a Hn Oa Sa) |]; exact Aa).
  assert (Oa' : encl_ok n (if less then Dyadic.encl_neg n a else a)).
  { destruct less; [| exact Oa]. destruct (neg_step n a (2 ^ 29) Hn Oa La) as (On & _). exact On. }
  assert (Sa' : encl_small (if less then Dyadic.encl_neg n a else a)).
  { destruct less; [| exact Sa].
    destruct (neg_step n a (2 ^ 29) Hn Oa La) as (_ & Ln & _).
    apply (encl_le_small (2 ^ 29)); [lia | exact Ln]. }
  pose proof (encl_add_width_amax n k _ c Hn Ok Oa' Sk Sa' H) as Wc.
  assert (K3 : ((amax k + amax (if less then Dyadic.encl_neg n a else a)) * eps n <=
                (6973 / 10000 * Rabs (IZR e) + 9 / 8 * R) * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  lra. }
pose proof (Rabs_pos (ln (Dyadic.dy_R d) - IZR e * ln 2)) as R0. fold R in R0.
destruct (Z.eq_dec e 0) as [E0 | E0].
- (* [e = 0]: [R = |ln d|]. *)
  subst e. rewrite Rabs_R0, Rmult_0_l, Rmult_0_r in Wc.
  assert (RE : R = Rabs (ln (Dyadic.dy_R d))) by (unfold R; f_equal; ring).
  rewrite RE in Wc. pose proof (Rabs_pos (ln (Dyadic.dy_R d))) as Hl0.
  assert (F : (0 <= Rabs (ln (Dyadic.dy_R d)) * eps n)%R) by (apply Rmult_le_pos; lra).
  lra.
- (* [|e| >= 1]: [|ln d| >= |e| ln 2 - R]. *)
  assert (E1 : (1 <= Rabs (IZR e))%R) by (rewrite <- abs_IZR; apply IZR_le; lia).
  assert (T : (Rabs (IZR e * ln 2) <= Rabs (ln (Dyadic.dy_R d)) + R)%R).
  { replace (IZR e * ln 2)%R
      with (ln (Dyadic.dy_R d) + - (ln (Dyadic.dy_R d) - IZR e * ln 2))%R by ring.
    eapply Rle_trans; [apply Rabs_triang |]. rewrite Rabs_Ropp. fold R. lra. }
  rewrite Rabs_mult, (Rabs_pos_eq (ln 2)) in T by lra.
  assert (P1 : (Rabs (IZR e) * ln 2 * eps n <= (Rabs (ln (Dyadic.dy_R d)) + R) * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (P2 : (Rabs (IZR e) * (6931 / 10000) <= Rabs (IZR e) * ln 2)%R)
    by (apply Rmult_le_compat_l; lra).
  assert (P3 : (Rabs (IZR e) * (6931 / 10000) * eps n <= Rabs (IZR e) * ln 2 * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (P4 : (1 * eps n <= Rabs (IZR e) * eps n)%R) by (apply Rmult_le_compat_r; lra).
  assert (P5 : (R * eps n <= 7 / 20 * eps n)%R) by (apply Rmult_le_compat_r; lra).
  lra.
Qed.
