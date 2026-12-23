(** * The width of the enclosure of [x^y] in the dyadic kernel

    [ev_pow x y] of [DyadicPow] in [Model.v] returns [2^k e^-w] for [w =
    (k - y e) ln 2 ∓ y a] ([ev_pow_correct] of [DyPowCore.v]), where [a]
    of [reduce] holds [±(ln x - e ln 2)] at most [20 eps n] wide relative
    to it ([reduce_width] of [DyLogCoreWidth.v]). [w] is a sum of
    enclosures, so its width is absolute; but [to_k] checks [|k| <=
    2^14], and [w] holds [k ln 2 - y ln x] in [[-2^-10, ln 2 + 2^-10]]
    ([pow_k_range] of [DyPowRange.v]), so [|y ln x| < 11400], which
    bounds [|y e|] and [|y (ln x - e ln 2)|], and [w] is at most [2^(21 -
    dprec n)] wide. [scaled] turns this into a width relative to [2^k
    e^-w = x^y] ([pow_scaled_width] of [DyPowScaledWidth.v]), so the
    enclosure at level [n] is at most [2^(23 - dprec n)] wide relative to
    [x^y], at every finite [x > 0] and finite [y] where [ev_pow] returns
    ([ev_pow_width]). This bounds the model's enclosures; it says
    nothing of which level passes a rounding test. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal ExpReal DyRound DyConv DyOps
  DyDriver DyGrow DyConst DyExpCore DyExpRules DyExp DyLogRules DyLogCore DyLog DyPowCore DyWidth
  DyWidthMore DyConstWidth DyExpCoreWidth DyLogCoreWidth DyExpWidth DyPowRange DyPowScaledWidth.

Open Scope Z_scope.

(** [|y ln x| <= 16385 ln 2 + 2^-10 < 11358] for [|k| <= 2^14]. With
    [LA = |ln x - e ln 2| <= 7/20]: at [e = 0], [LA = |ln x|]; else [|ln
    x| >= ln 2 - 7/20 > 0.3431], so [|y| < 33105], [|y| LA <= 11700],
    and [|e| ln 2 <= |ln x| + LA] gives [|y e| <= 33300]. *)
Lemma pew_y_bounds :
  forall X Y e k,
  - 2 ^ 14 <= k <= 2 ^ 14 -> (Rabs (ln X - IZR e * ln 2) <= 7 / 20)%R ->
  (- / 1024 <= IZR k * ln 2 - Y * ln X <= ln 2 + / 1024)%R ->
  (Rabs Y * Rabs (ln X - IZR e * ln 2) <= 11700)%R /\ (Rabs (Y * IZR e) <= 33300)%R.
Proof.
intros X Y e k Hk HL Hr.
pose proof ln2_bounds as L2.
assert (Kk : (Rabs (IZR k * ln 2) <= 16384 * ln 2)%R).
{ rewrite Rabs_mult, (Rabs_pos_eq (ln 2)) by lra.
  apply Rmult_le_compat_r; [lra|]. rewrite <- abs_IZR. apply IZR_le. lia. }
apply Rabs_le_inv in Kk.
assert (T : (Rabs Y * Rabs (ln X) <= 11358)%R).
{ rewrite <- Rabs_mult. apply Rabs_le. lra. }
pose proof (Rabs_pos Y) as PY.
destruct (Z.eq_dec e 0) as [-> | Ne].
- (* [e = 0]: [LA = |ln x|]. *)
  replace (ln X - IZR 0 * ln 2)%R with (ln X) by ring.
  rewrite Rmult_0_r, Rabs_R0. split; lra.
- assert (E1 : (1 <= Rabs (IZR e))%R) by (rewrite <- abs_IZR; apply IZR_le; lia).
  pose proof (Rabs_triang_inv (IZR e * ln 2) (ln X)) as Tri.
  rewrite Rabs_minus_sym, Rabs_mult, (Rabs_pos_eq (ln 2)) in Tri by lra.
  assert (E2 : (ln 2 <= Rabs (IZR e) * ln 2)%R).
  { rewrite <- (Rmult_1_l (ln 2)) at 1. apply Rmult_le_compat_r; lra. }
  (* [|ln x| > 0.3431] *)
  assert (A1 : (Rabs Y * (3431 / 10000) <= Rabs Y * Rabs (ln X))%R).
  { apply Rmult_le_compat_l; lra. }
  assert (A2 : (Rabs Y * Rabs (ln X - IZR e * ln 2) <= Rabs Y * (7 / 20))%R).
  { apply Rmult_le_compat_l; lra. }
  assert (B1 : (Rabs Y * Rabs (ln X - IZR e * ln 2) <= 11700)%R) by lra.
  split; [exact B1|].
  rewrite Rabs_mult.
  pose proof (Rmult_le_pos _ _ PY (Rabs_pos (IZR e))) as PYe.
  assert (A3 : (Rabs Y * Rabs (IZR e) * (6931471805 / 10000000000)
                <= Rabs Y * Rabs (IZR e) * ln 2)%R).
  { apply Rmult_le_compat_l; lra. }
  assert (A4 : (Rabs Y * Rabs (IZR e) * ln 2
                <= Rabs Y * Rabs (ln X) + Rabs Y * Rabs (ln X - IZR e * ln 2))%R).
  { rewrite Rmult_assoc, <- Rmult_plus_distr_l. apply Rmult_le_compat_l; lra. }
  lra.
Qed.

(** The chain of [ev_pow_correct] of [DyPowCore.v], with the width and
    [amax] of each step in units of [eps n]: [ye] at most [33300] wide,
    [z = k - y e] [132700], [zl = z ln 2] [261870], [ya = y a] [260325]
    ([reduce_width]), so [w] at most [618195 <= 2^20], and [scaled] at
    most [2^(23 - dprec n)] relative to [2^k e^-w = x^y]
    ([pow_scaled_width], [pow_w_value]). *)
Theorem ev_pow_width :
  forall x y n a,
  level_ok n -> is_finite x = true -> (0 < B2R x)%R -> is_finite y = true ->
  DyadicPow.ev_pow x y n = Some a ->
  (wid a <= Rabs (Rpower (B2R x) (B2R y)) * bpow radix2 (23 - dprec n))%R.
Proof.
intros x y n c Hn Fx Hx Fy H. unfold DyadicPow.ev_pow in H.
destruct (Dyadic.from_f64 n x) as [d|] eqn:Ed; [|discriminate H].
destruct (DyadicLog.reduce n d) as [[[e a] less]|] eqn:Er; [|discriminate H].
destruct (Dyadic.to_f64 n (Dyadic.en_hi a) true) as [ah|] eqn:Eah; [|discriminate H].
cbv zeta in H.
destruct (DyadicPow.to_k _) as [k|] eqn:Ek; [|discriminate H].
pose proof (pow_k_range n x y d e a less ah k Hn Fx Hx Fy Ed Er Eah Ek) as Hkr.
destruct (DyadicConsts.ln2 n) as [[h l]|] eqn:El; [|discriminate H].
destruct (Dyadic.encl_point n (DyadicPow.of_i64 k)) as [pk|] eqn:Epk; [|discriminate H].
destruct (Dyadic.encl_point n y) as [py|] eqn:Epy; [|discriminate H].
destruct (DyadicExp.mul_int n py e) as [ye|] eqn:Eye; [|discriminate H].
destruct (Dyadic.encl_sub n pk ye) as [z|] eqn:Ez; [|discriminate H].
destruct (Dyadic.encl_add n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} l) as [hl|] eqn:Ehl;
  [|discriminate H].
destruct (Dyadic.encl_mul n z hl) as [zl|] eqn:Ezl; [|discriminate H].
destruct (DyadicExp.mul_f64 n a y) as [ya|] eqn:Eya; [|discriminate H].
destruct (if less then Dyadic.encl_add n zl ya else Dyadic.encl_sub n zl ya) as [w|] eqn:Ew;
  [|discriminate H].
cbv beta iota in H.
destruct (from_f64_small n x d Hn Ed) as (Od & Sd & Vd).
destruct (reduce_correct n d e a less Hn Od Sd Er) as (_ & He & Oa & La & Ha).
destruct (reduce_width n d e a less Hn Od Sd Er) as (LA & Wa & Aa).
rewrite Vd in Ha, LA, Wa, Aa.
apply pow_to_k_bound in Ek.
destruct (pew_y_bounds (B2R x) (B2R y) e k Ek LA Hkr) as (BYA & BYe).
destruct (of_i64_exact k ltac:(lia)) as (Fk & Vk).
destruct (point_has n _ pk Hn Epk) as (Opk & Lpk & Hpk). rewrite Vk in Hpk.
destruct (point_step n y py Hn Epy) as (Opy & Lpy & Lopy & Hipy & _).
assert (Hpy : encl_has py (B2R y)).
{ unfold encl_has. unfold lo_R, hi_R in Lopy, Hipy. rewrite Lopy, Hipy. lra. }
destruct (mul_int_step n py e ye _ Hn Opy Lpy ltac:(lia) He Eye) as (Oye & Lye & Hye).
destruct (sub_step n pk ye z _ _ Hn Opk Oye Lpk Lye ltac:(lia) ltac:(lia) Ez) as (Oz & Lz & Hz).
destruct (ln2_sum_width n h l hl Hn El Ehl) as (Ohl & Lhl & Hhl & Whl & Lohl & Hihl).
destruct (mul_step n z hl zl _ _ Hn Oz Ohl Lz Lhl ltac:(lia) ltac:(lia) Ezl) as (Ozl & Lzl & Hzl).
destruct (mul_f64_step n a y ya _ Hn Oa La ltac:(lia) Eya) as (Oya & Lya & Hya).
(* [zl] holds [(k - y e) ln 2] and [ya] holds [y A]. *)
specialize (Hzl _ _ (Hz _ _ Hpk (Hye _ Hpy)) Hhl). specialize (Hya _ Ha).
pose proof (pow_w_value less (B2R x) (B2R y) e k) as V. cbv zeta in V.
destruct V as (V1 & V2).
assert (Spk : encl_small pk) by (eapply encl_le_small; [| exact Lpk]; lia).
assert (Spy : encl_small py) by (eapply encl_le_small; [| exact Lpy]; lia).
assert (Sye : encl_small ye) by (eapply encl_le_small; [| exact Lye]; lia).
assert (Sz : encl_small z) by (eapply encl_le_small; [| exact Lz]; lia).
assert (Shl : encl_small hl) by (eapply encl_le_small; [| exact Lhl]; lia).
assert (Szl : encl_small zl) by (eapply encl_le_small; [| exact Lzl]; lia).
assert (Sya : encl_small ya) by (eapply encl_le_small; [| exact Lya]; lia).
pose proof (eps_pos n) as P0. pose proof (eps_le n Hn) as P1. pose proof cw_bpow_63 as P2.
(* [pk] is the point [k], [|k| <= 2^14]. *)
pose proof (encl_point_width n _ pk Hn Fk Epk) as Wpk.
assert (Apk : (amax pk <= 16384)%R).
{ rewrite (encl_point_amax n _ pk Hn Fk Epk), Vk, <- abs_IZR. apply IZR_le. lia. }
(* [ye] is [y e] rounded once: [|y e| <= 33300]. *)
pose proof (encl_point_width n y py Hn Fy Epy) as Wpy.
destruct (mul_int_point_width n py e ye Hn Opy Spy ltac:(lia) Wpy Eye) as (Wye & Aye).
rewrite Lopy in Wye, Aye.
assert (Wye' : (wid ye <= 33300 * eps n)%R).
{ eapply Rle_trans; [exact Wye|]. apply Rmult_le_compat_r; lra. }
assert (Aye' : (amax ye <= 33301)%R).
{ eapply Rle_trans; [exact Aye|].
  apply Rle_trans with (33300 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra]. }
(* [z = pk - ye] *)
pose proof (encl_sub_width_amax n pk ye z Hn Opk Oye Spk Sye Ez) as Wz.
pose proof (encl_sub_amax n pk ye z Hn Opk Oye Spk Sye Ez) as Az.
assert (K : ((amax pk + amax ye) * eps n <= 49685 * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (Wz' : (wid z <= 132700 * eps n)%R) by lra.
assert (Az' : (amax z <= 49700)%R).
{ eapply Rle_trans; [exact Az|].
  apply Rle_trans with (49685 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra]. }
clear K Wz Az Wye Aye.
(* [hl] holds ln 2, [zl = z hl] *)
assert (Ahl : (amax hl <= 7 / 10)%R) by (apply (amax_le n hl _ Ohl); lra).
pose proof (encl_mul_width n z hl zl Hn Oz Ohl Sz Shl Ezl) as Wzl.
pose proof (encl_mul_amax n z hl zl Hn Oz Ohl Sz Shl Ezl) as Azl.
pose proof (wid_nonneg n z Oz) as Nz. pose proof (wid_nonneg n hl Ohl) as Nhl.
pose proof (amax_nonneg z) as Mz. pose proof (amax_nonneg hl) as Mhl.
assert (K1 : (wid z * amax hl <= 132700 * eps n * (7 / 10))%R)
  by (apply Rmult_le_compat; lra).
assert (K2 : (amax z * wid hl <= 49700 * (2 * eps n))%R) by (apply Rmult_le_compat; lra).
assert (K3 : (amax z * amax hl <= 34790)%R).
{ apply Rle_trans with (49700 * (7 / 10))%R; [apply Rmult_le_compat; lra | lra]. }
assert (K4 : (amax z * amax hl * eps n <= 34790 * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (Wzl' : (wid zl <= 261870 * eps n)%R) by lra.
assert (Azl' : (amax zl <= 34800)%R).
{ eapply Rle_trans; [exact Azl|].
  apply Rle_trans with (34790 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra]. }
clear K1 K2 K3 K4 Wzl Azl.
(* [ya = a y], [|y| |ln x - e ln 2| <= 11700] *)
destruct (ew_mul_f64_width n a y ya (2 ^ 29) Hn Oa La ltac:(lia) Eya) as (Wya & Aya).
pose proof (Rabs_pos (B2R y)) as PY.
assert (K5 : (Rabs (B2R y) * wid a <=
              20 * eps n * (Rabs (B2R y) * Rabs (ln (B2R x) - IZR e * ln 2)))%R).
{ apply Rle_trans with (Rabs (B2R y) * (20 * eps n * Rabs (ln (B2R x) - IZR e * ln 2)))%R;
    [apply Rmult_le_compat_l; lra | right; ring]. }
assert (K6 : (20 * eps n * (Rabs (B2R y) * Rabs (ln (B2R x) - IZR e * ln 2))
              <= 20 * eps n * 11700)%R).
{ apply Rmult_le_compat_l; lra. }
assert (K7 : (Rabs (B2R y) * amax a <= 9 / 8 * 11700)%R).
{ apply Rle_trans with (Rabs (B2R y) * (9 / 8 * Rabs (ln (B2R x) - IZR e * ln 2)))%R;
    [apply Rmult_le_compat_l; lra | lra]. }
assert (K8 : (Rabs (B2R y) * amax a * eps n <= 9 / 8 * 11700 * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
assert (Wya' : (wid ya <= 260325 * eps n)%R) by lra.
assert (Aya' : (amax ya <= 13200)%R).
{ eapply Rle_trans; [exact Aya|].
  apply Rle_trans with (9 / 8 * 11700 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra]. }
clear K5 K6 K7 K8 Wya Aya.
(* [w] holds [zl + ya] or [zl - ya], by [less], with exponents within
   [2^29 + 2^14 + 2^13]. *)
assert (Hw : encl_ok n w /\ encl_le (2 ^ 29 + 2 ^ 19) w /\
  encl_has w (if less then
    ((IZR k - B2R y * IZR e) * ln 2 +
     B2R y * (if less then IZR e * ln 2 - ln (B2R x) else ln (B2R x) - IZR e * ln 2))%R
  else
    ((IZR k - B2R y * IZR e) * ln 2 -
     B2R y * (if less then IZR e * ln 2 - ln (B2R x) else ln (B2R x) - IZR e * ln 2))%R) /\
  (wid w <= wid zl + wid ya + 2 * (amax zl + amax ya) * eps n)%R).
{ destruct less.
  - destruct (add_step n zl ya w _ _ Hn Ozl Oya Lzl Lya ltac:(lia) ltac:(lia) Ew)
      as (Ow & Lw & Hw).
    split; [exact Ow|]. split; [eapply encl_le_mono; [| exact Lw]; lia|].
    split; [exact (Hw _ _ Hzl Hya)|].
    exact (encl_add_width_amax n zl ya w Hn Ozl Oya Szl Sya Ew).
  - destruct (sub_step n zl ya w _ _ Hn Ozl Oya Lzl Lya ltac:(lia) ltac:(lia) Ew)
      as (Ow & Lw & Hw).
    split; [exact Ow|]. split; [eapply encl_le_mono; [| exact Lw]; lia|].
    split; [exact (Hw _ _ Hzl Hya)|].
    exact (encl_sub_width_amax n zl ya w Hn Ozl Oya Szl Sya Ew). }
destruct Hw as (Ow & Lw & Hw & Ww).
(* [wid w <= 618195 eps <= 2^20 eps] *)
assert (Ww' : (wid w <= bpow radix2 (21 - dprec n))%R).
{ assert (K : ((amax zl + amax ya) * eps n <= 48000 * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  rewrite bpow_eps. change (21 - 1) with 20.
  assert (B : bpow radix2 20 = 1048576%R) by (cbn [bpow radix_val radix2]; lra).
  rewrite B. lra. }
assert (Hr : (- / 1024 <=
  (if less then
    ((IZR k - B2R y * IZR e) * ln 2 +
     B2R y * (if less then IZR e * ln 2 - ln (B2R x) else ln (B2R x) - IZR e * ln 2))%R
  else
    ((IZR k - B2R y * IZR e) * ln 2 -
     B2R y * (if less then IZR e * ln 2 - ln (B2R x) else ln (B2R x) - IZR e * ln 2))%R)
  <= ln 2 + / 1024)%R) by (rewrite V1; exact Hkr).
pose proof (pow_scaled_width n w k h l c _ _ Hn Ow Lw ltac:(lia) El Ek Hw Hr Ww' H) as Wc.
rewrite V2 in Wc.
assert (Pr : (0 < Rpower (B2R x) (B2R y))%R) by (unfold Rpower; apply exp_pos).
rewrite Rabs_pos_eq by (left; exact Pr). rewrite Rmult_comm. exact Wc.
Qed.
