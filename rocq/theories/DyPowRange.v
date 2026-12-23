(** * The reduced argument of [x^y] in the dyadic kernel

    [ev_pow x y] of [DyadicPow] in [Model.v] takes [k] as the ceiling of
    an [f64] estimate [c] of [y log2 x]: [ah], the [f64] above the bound
    [hi a] of the enclosure [a] of [reduce] ([reduce_correct] of
    [DyLogCore.v]), times [log2_e], added to or taken from [e], times
    [y]. [ev_pow_correct] of [DyPowCore.v] needs only [|k| <= 2^14], which
    [to_k] checks. Each of these roundings is relative to [|y log2 x|],
    which [|c| <= 2^14 + 1] bounds, up to an absolute
    [7 2^-1075 |y| + 2^-1075] in all ([pkr_core]), so [c] is within
    [2^-11] of [y log2 x], and [w = k ln 2 - y ln x] lies
    in [[-2^-10, ln 2 + 2^-10]] ([pow_k_range]). [scaled] then sees [w]
    or [w + ln 2] in [[0, 7/10]], where [exp_neg_width] of
    [DyExpCoreWidth.v] holds. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal MpfrRound OfPointCore DyRound
  DyConv DyOps DyDriver DyGrow DyConst DyExpCore DyExpRules DyExp ExpReal DyLogRules DyLogCore
  DyLog DyPowCore DyWidth DyWidthMore DyConstWidth DyExpCoreWidth DyLogCoreWidth TwoSum
  TwoProduct FastExpErr DyExpWidth.

Open Scope Z_scope.

(** ** The [f64] steps *)

(** An [ulp] of binary64 is at most [2^-52 |z| + 2^-1074]. *)
Lemma pkr_ulp :
  forall z, (ulp radix2 (FLT_exp (-1074) 53) z <= bpow radix2 (-52) * Rabs z + bpow radix2 (-1074))%R.
Proof.
intros z.
assert (P53 : Prec_gt_0 53) by (unfold Prec_gt_0; lia).
pose proof (bpow_gt_0 radix2 (-1074)) as B0.
pose proof (Rabs_pos z) as Z0.
destruct (Rle_or_lt (bpow radix2 (-1022)) (Rabs z)) as [Hz|Hz].
- pose proof (ulp_FLT_le radix2 (-1074) 53 z Hz) as H.
  change (1 - 53)%Z with (-52)%Z in H. rewrite Rmult_comm in H. lra.
- rewrite (ulp_FLT_small radix2 (-1074) 53 z)
    by (eapply Rlt_le_trans; [exact Hz | apply bpow_le; lia]).
  assert (0 <= bpow radix2 (-52) * Rabs z)%R by (apply Rmult_le_pos; [apply bpow_ge_0 | lra]).
  lra.
Qed.

(** [ah], [z] rounded up to [f64] for [|z| < 1], is finite, and above
    [z] by at most an [ulp]. *)
Lemma pkr_up :
  forall z (ah : f64),
  (Rabs z < 1)%R -> mpfr_round f64_format RNDU z (with_val ah) ->
  is_finite ah = true /\
  (z <= B2R ah <= z + (bpow radix2 (-52) * Rabs z + bpow radix2 (-1074)))%R /\
  (- 3 <= B2R ah <= 3)%R.
Proof.
intros z ah Hz H.
assert (P53 : Prec_gt_0 53) by (unfold Prec_gt_0; lia).
destruct ew_log2_e as (FL & VL).
(* An infinity is below no [f64] above [z], such as [log2_e]. *)
assert (Fa : is_finite ah = true).
{ destruct ah as [s|s| |s m ex He]; try reflexivity.
  - destruct s; cbn [with_val mpfr_round] in H; [destruct H|].
    specialize (H _ (f64_format_B2R _ FL)). rewrite VL in H.
    apply Rabs_def2 in Hz. lra.
  - cbn [with_val mpfr_round] in H. destruct H. }
pose proof (round_finite_pt _ _ _ _ Fa H) as P. cbn [rnd_pt] in P. unfold Rnd_UP_pt in P.
destruct P as (_ & Hle & Hmin).
(* [ah] is at most [g], [z] rounded up in the binary64 format. *)
pose proof (round_UP_pt radix2 (FLT_exp (-1074) 53) z) as (Gg & Hzg & _).
pose proof (error_le_ulp radix2 (FLT_exp (-1074) 53) Zceil z) as Eg.
pose proof (pkr_ulp z) as U.
revert Gg Hzg Eg. generalize (round radix2 (FLT_exp (-1074) 53) Zceil z) as g.
intros g Gg Hzg Eg.
apply Rabs_le_inv in Eg.
assert (B52 : (bpow radix2 (-52) <= 1)%R)
  by (change 1%R with (bpow radix2 0); apply bpow_le; lia).
assert (B74 : (0 < bpow radix2 (-1074) <= 1)%R)
  by (split; [apply bpow_gt_0 | change 1%R with (bpow radix2 0); apply bpow_le; lia]).
pose proof (Rabs_pos z) as Z0.
assert (M : (bpow radix2 (-52) * Rabs z <= 1 * 1)%R)
  by (apply Rmult_le_compat; [apply bpow_ge_0 | exact Z0 | exact B52 | lra]).
assert (M0 : (0 <= bpow radix2 (-52) * Rabs z)%R)
  by (apply Rmult_le_pos; [apply bpow_ge_0 | exact Z0]).
apply Rabs_def2 in Hz.
assert (Fg : f64_format g).
{ apply f64_format_G_lt; [exact Gg|].
  assert (B4 : (4 <= bpow radix2 1024)%R)
    by (change 4%R with (bpow radix2 2); apply bpow_le; lia).
  apply Rabs_def1; lra. }
pose proof (Hmin g Fg Hzg) as Hag.
split; [exact Fa|]. split; lra.
Qed.

(** Rounding to nearest at most doubles a bound, up to [1]. *)
Lemma pkr_rn_bound :
  forall w b, (0 <= b)%R -> (Rabs w <= b)%R -> (Rabs (RN w) <= 2 * b + 1)%R.
Proof.
intros w b B0 Hw.
pose proof (rn_err w) as E.
assert (B53 : (bpow radix2 (-53) <= 1)%R)
  by (change 1%R with (bpow radix2 0); apply bpow_le; lia).
assert (B75 : (bpow radix2 (-1075) <= 1)%R)
  by (change 1%R with (bpow radix2 0); apply bpow_le; lia).
assert (M : (bpow radix2 (-53) * Rabs w <= 1 * b)%R)
  by (apply Rmult_le_compat; [apply bpow_ge_0 | apply Rabs_pos | exact B53 | exact Hw]).
apply Rabs_le_inv in Hw. apply Rabs_le_inv in E. apply Rabs_le. lra.
Qed.

Lemma pkr_rn_lt :
  forall w, (Rabs w <= 1048576)%R -> (Rabs (RN w) < bpow radix2 1024)%R.
Proof.
intros w Hw.
pose proof (pkr_rn_bound w 1048576 ltac:(lra) Hw) as H.
assert (B : (4194304 <= bpow radix2 1024)%R)
  by (change 4194304%R with (bpow radix2 22); apply bpow_le; lia).
lra.
Qed.

(** A sum or product of finite [f64]s whose exact value is at most
    [2^20] in magnitude is finite, and is that value rounded to nearest. *)
Lemma pkr_add :
  forall u v, is_finite u = true -> is_finite v = true ->
  (Rabs (B2R u + B2R v) <= 1048576)%R ->
  is_finite (add u v) = true /\ B2R (add u v) = RN (B2R u + B2R v).
Proof.
intros u v Fu Fv Hs.
pose proof (@Bplus_correct 53 1024 _ _ mode_NE u v Fu Fv) as H.
rewrite Rlt_bool_true in H by exact (pkr_rn_lt _ Hs).
destruct H as (HR & HF & _). split; [exact HF | exact HR].
Qed.

Lemma pkr_mul :
  forall u v, is_finite u = true -> is_finite v = true ->
  (Rabs (B2R u * B2R v) <= 1048576)%R ->
  is_finite (mul u v) = true /\ B2R (mul u v) = RN (B2R u * B2R v).
Proof.
intros u v Fu Fv Hs.
pose proof (@Bmult_correct 53 1024 _ _ mode_NE u v) as H.
rewrite Rlt_bool_true in H by exact (pkr_rn_lt _ Hs).
destruct H as (HR & HF & _). rewrite Fu, Fv in HF. split; [exact HF | exact HR].
Qed.

(** The sign of [r] by [less]. *)
Lemma pkr_opp :
  forall (less : bool) (r : f64), is_finite r = true ->
  is_finite (if less then opp r else r) = true /\
  B2R (if less then opp r else r) = (if less then (- B2R r)%R else B2R r) /\
  Rabs (B2R (if less then opp r else r)) = Rabs (B2R r).
Proof.
intros less r Fr. destruct less; cbv iota; [|split; [exact Fr | split; reflexivity]].
unfold opp. rewrite is_finite_Bopp, B2R_Bopp, Rabs_Ropp.
split; [exact Fr | split; reflexivity].
Qed.

(** With [A = ±(u - v)] by [less], [±w - (u - v) / ln 2] is
    [±(w - A / ln 2)]. *)
Lemma pkr_sign :
  forall (less : bool) u v w,
  Rabs (if less then (v - u)%R else (u - v)%R) = Rabs (u - v) /\
  Rabs ((if less then (- w)%R else w) - (u - v) / ln 2) =
  Rabs (w - (if less then (v - u)%R else (u - v)%R) / ln 2).
Proof.
intros less u v w. destruct less; [|split; reflexivity].
cbv iota. unfold Rdiv. split; rewrite <- Rabs_Ropp; f_equal; ring.
Qed.

(** [to_k] of an integer [f64] is that integer if it is [Some]. *)
Lemma pkr_to_k_int :
  forall c k z,
  is_finite c = true -> B2R c = IZR z -> DyadicPow.to_k c = Some k -> B2R c = IZR k.
Proof.
intros c k z Fc Hz H.
pose proof (pow_to_k_bound c k H) as Hk.
unfold DyadicPow.to_k in H.
destruct (Z.abs (DyadicExp.to_i64 c) <=? 2 ^ 14); [|discriminate H].
injection H as Ek.
assert (T : Btrunc c = z).
{ apply eq_IZR. rewrite Btrunc_correct, Hz by reflexivity.
  unfold round, F2R, scaled_mantissa, cexp, FIX_exp.
  cbn [Fnum Fexp bpow Z.opp]. rewrite !Rmult_1_r. now rewrite Ztrunc_IZR. }
assert (M : DyadicExp.to_i64 c = Z.max (- 2 ^ 63) (Z.min (2 ^ 63 - 1) (Btrunc c)))
  by (destruct c; try discriminate Fc; reflexivity).
rewrite M, T in Ek. rewrite Hz. f_equal. lia.
Qed.

(** [k = ceil (RN (u v))]: the product is finite, as [to_k] of an
    infinity is [None], and its ceiling is [k] (as [ew_to_k] of
    [DyExpWidth.v], with [2^14]). *)
Lemma pkr_to_k :
  forall u v k,
  is_finite u = true -> is_finite v = true ->
  DyadicPow.to_k (fceil (mul u v)) = Some k ->
  (IZR k - 1 < RN (B2R u * B2R v) <= IZR k)%R /\ - 2 ^ 14 <= k <= 2 ^ 14.
Proof.
intros u v k Fu Fv Hk.
pose proof (pow_to_k_bound _ _ Hk) as Hkb.
assert (Fm : is_finite (mul u v) = true).
{ generalize (@Bmult_correct 53 1024 _ _ mode_NE u v).
  destruct (Rlt_bool _ _).
  - intros (_ & HF & _). unfold mul. rewrite HF, Fu, Fv. reflexivity.
  - intros HO. exfalso. revert Hk HO. unfold mul.
    destruct (Bmult mode_NE u v) as [s|s| |s mx ex Hm]; intros Hk HO;
      cbn [B2SF binary_overflow overflow_to_inf] in HO; try discriminate HO.
    unfold fceil in Hk. cbn [Bnearbyint] in Hk.
    destruct s; vm_compute in Hk; discriminate Hk. }
assert (Fc : is_finite (fceil (mul u v)) = true).
{ unfold fceil. rewrite (proj1 (proj2 (Bnearbyint_correct 53 1024 _ mode_UP _))). exact Fm. }
pose proof (pkr_to_k_int _ k _ Fc (fceil_IZR _) Hk) as Hc.
rewrite fceil_IZR in Hc. apply eq_IZR in Hc.
rewrite (mul_B2R u v Fu Fv Fm) in Hc.
pose proof (Zceil_ub (RN (B2R u * B2R v))) as U.
pose proof (Zceil_lb (RN (B2R u * B2R v))) as V.
rewrite Hc in U, V.
split; [lra | exact Hkb].
Qed.

(** ** The error analysis *)

(** Over the reals: [A = ±(ln X - e ln 2)], [H] above [A] by at most
    [2^-58 |A|], [ah] above [H] by at most an [ulp], [r = RN (ah L2)]
    for [L2 = log2_e], [rp = ±r] with the sign of [A], [s = RN (e + rp)]
    and [k = ceil (RN (Y s))]. With [P = log2 X = e + Q] and
    [Q = (ln X - e ln 2) / ln 2], [|rp - Q| <= 3 10^-9 |ln X - e ln 2|
    + 5 2^-1075], from [|L2 - 1/ln 2| <= 2 10^-9] ([ln2_bounds]), and
    [|ln X - e ln 2| <= |P|] (if [e <> 0], [|P| >= 1 - 0.35/ln 2]). So
    [|s - P| <= 4 10^-9 |P| + 7 2^-1075], [|Y P| <= 16387] from
    [|RN (Y s)| <= 2^14 + 1] and [|Y| 2^-1075 <= 2^-51], and
    [|RN (Y s) - Y P| <= 2^-11]. *)
Lemma pkr_core :
  forall X Y A H ah r rp s (e k : Z),
  (Rabs Y < bpow radix2 1024)%R ->
  (Rabs (ln X - IZR e * ln 2) <= 7 / 20)%R ->
  Rabs A = Rabs (ln X - IZR e * ln 2) ->
  (A <= H <= A + / 288230376151711744 * Rabs A)%R ->
  (H <= ah <= H + (bpow radix2 (-52) * Rabs H + bpow radix2 (-1074)))%R ->
  r = RN (ah * (6497320848556798 / 4503599627370496)) ->
  Rabs (rp - (ln X - IZR e * ln 2) / ln 2) = Rabs (r - A / ln 2) ->
  s = RN (IZR e + rp) ->
  (IZR k - 1 < RN (Y * s) <= IZR k)%R -> - 2 ^ 14 <= k <= 2 ^ 14 ->
  (- / 1024 <= IZR k * ln 2 - Y * ln X <= ln 2 + / 1024)%R.
Proof.
intros X Y A H ah r rp s e k HY HLA HA HH Hah Hr Hrp Hs Hc Hkb.
pose proof ln2_bounds as L2b.
(* The roundings' errors, with [t = 2^-1075]. *)
pose proof (rn_err (ah * (6497320848556798 / 4503599627370496))) as Er. rewrite <- Hr in Er.
pose proof (rn_err (IZR e + rp)) as Es. rewrite <- Hs in Es.
pose proof (rn_err (Y * s)) as Ec.
revert Hc Ec. generalize (RN (Y * s)) as c. intros c Hc Ec.
change (bpow radix2 (-53)) with (/ 9007199254740992)%R in Er, Es, Ec.
change (bpow radix2 (-52)) with (/ 4503599627370496)%R in Hah.
assert (T2 : bpow radix2 (-1074) = (2 * bpow radix2 (-1075))%R).
{ change (-1074)%Z with (1 + -1075)%Z. rewrite bpow_plus. reflexivity. }
rewrite T2 in Hah.
assert (HYt : (Rabs Y * bpow radix2 (-1075) <= / 2251799813685248)%R).
{ apply Rle_trans with (bpow radix2 1024 * bpow radix2 (-1075))%R.
  - apply Rmult_le_compat_r; [apply bpow_ge_0 | lra].
  - rewrite <- bpow_plus. change (bpow radix2 (1024 + -1075)) with (/ 2251799813685248)%R.
    lra. }
assert (T1 : (0 < bpow radix2 (-1075) <= / 9007199254740992)%R).
{ split; [apply bpow_gt_0|].
  change (/ 9007199254740992)%R with (bpow radix2 (-53)). apply bpow_le. lia. }
revert Er Es Ec Hah HYt T1. generalize (bpow radix2 (-1075)) as t.
intros t Er Es Ec Hah HYt T1.
set (LA := Rabs (ln X - IZR e * ln 2)) in *.
assert (LA0 : (0 <= LA)%R) by (unfold LA; apply Rabs_pos).
(* [i = 1 / ln 2] and [L2 = log2_e] are within [2 10^-9]. *)
unfold Rdiv in Hrp.
set (i := (/ ln 2)%R) in *.
assert (Hi1 : (ln 2 * i = 1)%R) by (unfold i; apply Rinv_r; apply Rgt_not_eq; lra).
assert (Hi : (14426950400 / 10000000000 <= i <= 14426950420 / 10000000000)%R)
  by (split; apply (Rmult_le_reg_l (ln 2)); lra).
(* [ah - A] is in [[0, 2^-51 LA + 2 t]]. *)
rewrite HA in HH.
assert (HAb : (- LA <= A <= LA)%R) by (apply Rabs_le_inv; lra).
assert (HHa : (Rabs H <= LA + / 288230376151711744 * LA)%R) by (apply Rabs_le; lra).
assert (Ha1 : (A <= ah <= A + / 2251799813685248 * LA + 2 * t)%R) by lra.
assert (HaL : (Rabs (ah * (6497320848556798 / 4503599627370496)) <= 3 / 2 * LA + 3 * t)%R)
  by (apply Rabs_le; lra).
assert (HAL : (Rabs (A * (6497320848556798 / 4503599627370496 - i)) <= LA * (2 / 1000000000))%R).
{ rewrite Rabs_mult, HA. apply Rmult_le_compat_l; [exact LA0|]. apply Rabs_le. lra. }
apply Rabs_le_inv in Er. apply Rabs_le_inv in HAL.
(* [r - A i = (r - ah L2) + L2 (ah - A) + A (L2 - i)]. *)
assert (Hrd : (Rabs (rp - (ln X - IZR e * ln 2) * i) <= 3 / 1000000000 * LA + 5 * t)%R).
{ rewrite Hrp. apply Rabs_le. lra. }
set (Q := ((ln X - IZR e * ln 2) * i)%R) in *.
assert (HP : (ln X * i = IZR e + Q)%R) by (unfold Q, i; field; apply Rgt_not_eq; lra).
(* [LA <= |log2 X|]. *)
assert (HQ : Rabs Q = (LA * i)%R).
{ unfold Q, LA. rewrite Rabs_mult, (Rabs_pos_eq i) by lra. reflexivity. }
assert (HLAi : (LA * 1 <= LA * i)%R) by (apply Rmult_le_compat_l; lra).
assert (HLAi2 : (LA * i <= 7 / 20 * (145 / 100))%R) by (apply Rmult_le_compat; lra).
assert (HLP : (LA <= Rabs (ln X * i))%R).
{ rewrite HP. destruct (Z.eq_dec e 0) as [E0|E0].
  - rewrite E0. replace (IZR 0 + Q)%R with Q by ring. lra.
  - assert (He1 : (1 <= IZR e \/ IZR e <= -1)%R)
      by (destruct (Z_lt_le_dec 0 e); [left | right]; apply IZR_le; lia).
    assert (Q1 : (Rabs Q <= 7 / 20 * (145 / 100))%R) by lra.
    clear - He1 Q1 HLA. split_Rabs; lra. }
set (P := (ln X * i)%R) in *.
(* [|s - P| <= 4 10^-9 |P| + 7 t]. *)
assert (HrQ : (Rabs (rp - Q) <= 3 / 1000000000 * Rabs P + 5 * t)%R) by lra.
assert (Hep : (Rabs (IZR e + rp) <= Rabs P + Rabs (rp - Q))%R).
{ replace (IZR e + rp)%R with (P + (rp - Q))%R by (rewrite HP; ring). apply Rabs_triang. }
assert (Hsp : (Rabs (s - P) <= 4 / 1000000000 * Rabs P + 7 * t)%R).
{ pose proof (Rabs_le_inv _ _ HrQ) as HrQ'. apply Rabs_le_inv in Es.
  pose proof (Rabs_pos P) as P0.
  apply Rabs_le. lra. }
assert (HYs : (Rabs (Y * s - Y * P) <= 4 / 1000000000 * Rabs (Y * P) + 7 * (Rabs Y * t))%R).
{ replace (Y * s - Y * P)%R with (Y * (s - P))%R by ring.
  rewrite !Rabs_mult.
  apply Rle_trans with (Rabs Y * (4 / 1000000000 * Rabs P + 7 * t))%R.
  - apply Rmult_le_compat_l; [apply Rabs_pos | exact Hsp].
  - lra. }
(* [|Y s| <= 16386], so [|Y P| <= 16387] and [|c - Y P| <= 2^-11]. *)
assert (Hk1 : (-16384 <= IZR k <= 16384)%R) by (split; apply IZR_le; lia).
assert (Ys1 : (Rabs (Y * s) <= 16386)%R).
{ clear - Ec Hc Hk1 T1. split_Rabs; lra. }
assert (TP : (Rabs (Y * P) <= 16387)%R).
{ clear - HYs Ys1 HYt T1. split_Rabs; lra. }
assert (CP : (Rabs (c - Y * P) <= / 2048)%R).
{ assert (E1 : (Rabs (c - Y * s) <= / 1000000)%R) by lra.
  assert (E2 : (Rabs (Y * s - Y * P) <= / 10000)%R) by lra.
  apply Rabs_le_inv in E1. apply Rabs_le_inv in E2. apply Rabs_le. lra. }
(* [k ln 2 - Y ln X = ln 2 (k - Y P)], and [k - Y P] is in
   [[-2^-11, 1 + 2^-11]]. *)
assert (YL : (Y * ln X = ln 2 * (Y * P))%R) by (unfold P, i; field; apply Rgt_not_eq; lra).
apply Rabs_le_inv in CP.
assert (M1 : (ln 2 * (- / 2048) <= ln 2 * (IZR k - Y * P))%R)
  by (apply Rmult_le_compat_l; lra).
assert (M2 : (ln 2 * (IZR k - Y * P) <= ln 2 * (1 + / 2048))%R)
  by (apply Rmult_le_compat_l; lra).
rewrite YL. lra.
Qed.

(** ** The range of [k ln 2 - y ln x] *)

Lemma pow_k_range :
  forall n x y d e a less ah k,
  level_ok n -> is_finite x = true -> (0 < B2R x)%R -> is_finite y = true ->
  Dyadic.from_f64 n x = Some d -> DyadicLog.reduce n d = Some (e, a, less) ->
  Dyadic.to_f64 n (Dyadic.en_hi a) true = Some ah ->
  DyadicPow.to_k (fceil (mul y (add (DyadicPow.of_i64 e)
    (if less then opp (mul ah DyadicExp.log2_e) else mul ah DyadicExp.log2_e)))) = Some k ->
  (- / 1024 <= IZR k * ln 2 - B2R y * ln (B2R x) <= ln 2 + / 1024)%R.
Proof.
intros n x y d e a less ah k Hn Fx Hx Fy Ed Er Eah Ek.
destruct (from_f64_small n x d Hn Ed) as (Od & Sd & Vd).
destruct (reduce_correct n d e a less Hn Od Sd Er) as (_ & He & Oa & _ & Ha).
destruct (reduce_width n d e a less Hn Od Sd Er) as (HLA & Hwa & _).
rewrite Vd in Ha, HLA, Hwa.
destruct (to_f64_correct n (Dyadic.en_hi a) true Hn (proj1 (proj2 Oa))) as (v & Ev & Rv).
rewrite Eah in Ev. injection Ev as <-.
destruct ew_log2_e as (FL & VL).
destruct (pkr_sign less (ln (B2R x)) (IZR e * ln 2) (B2R (mul ah DyadicExp.log2_e)))
  as (HA & HS).
(* [a] holds [A = ±(ln x - e ln 2)], and [hi a] is above [A] by at most
   the width of [a], [20 eps |A|] ([reduce_width]). *)
set (A := if less then (IZR e * ln 2 - ln (B2R x))%R else (ln (B2R x) - IZR e * ln 2)%R)
  in *.
assert (HH : (A <= Dyadic.dy_R (Dyadic.en_hi a) <= A + / 288230376151711744 * Rabs A)%R).
{ unfold encl_has in Ha. rewrite HA.
  pose proof (eps_le n Hn) as E63.
  change (bpow radix2 (-63)) with (/ 9223372036854775808)%R in E63.
  pose proof (Rabs_pos (ln (B2R x) - IZR e * ln 2)) as LA0.
  assert (M : (eps n * Rabs (ln (B2R x) - IZR e * ln 2) <=
    / 9223372036854775808 * Rabs (ln (B2R x) - IZR e * ln 2))%R)
    by (apply Rmult_le_compat_r; lra).
  unfold wid, hi_R, lo_R in Hwa. lra. }
assert (Hh1 : (Rabs (Dyadic.dy_R (Dyadic.en_hi a)) < 1)%R).
{ pose proof (Rabs_le_inv _ _ (Req_le _ _ HA)) as HAb. apply Rabs_def1; lra. }
(* [ah], [r = RN (ah log2_e)], [±r] and [s = RN (e ± r)] are finite. *)
destruct (pkr_up _ ah Hh1 Rv) as (Fah & Hah & Hah3).
assert (Hm : (Rabs (B2R ah * B2R DyadicExp.log2_e) <= 8)%R).
{ rewrite VL. apply Rabs_le. lra. }
destruct (pkr_mul ah DyadicExp.log2_e Fah FL ltac:(lra)) as (Fr & Vr).
pose proof (pkr_rn_bound _ 8 ltac:(lra) Hm) as Hrb. rewrite <- Vr in Hrb.
rewrite VL in Vr.
destruct (pkr_opp less _ Fr) as (Fr0 & Vr0 & Ar0).
set (r' := if less then opp (mul ah DyadicExp.log2_e) else mul ah DyadicExp.log2_e) in *.
(* [pkr_opp]'s [if] is typed [binary_float 53 1024], not [f64]: restate. *)
assert (Fr' : is_finite r' = true) by exact Fr0.
assert (Vr' : B2R r' = (if less then (- B2R (mul ah DyadicExp.log2_e))%R
  else B2R (mul ah DyadicExp.log2_e))) by exact Vr0.
assert (Ar' : Rabs (B2R r') = Rabs (B2R (mul ah DyadicExp.log2_e))) by exact Ar0.
destruct (of_i64_exact e ltac:(lia)) as (Fe & Ve).
assert (He' : (-2048 <= IZR e <= 2048)%R) by (split; apply IZR_le; lia).
assert (Hr'b : (Rabs (B2R r') <= 17)%R) by (rewrite Ar'; lra).
apply Rabs_le_inv in Hr'b.
destruct (pkr_add (DyadicPow.of_i64 e) r' Fe Fr' ltac:(rewrite Ve; apply Rabs_le; lra))
  as (Fs & Vs).
rewrite Ve in Vs.
set (s := add (DyadicPow.of_i64 e) r') in *.
(* [c = RN (y s)] and [k = ceil c]. *)
destruct (pkr_to_k y s k Fy Fs Ek) as (Hc & Hkb).
assert (HY : (Rabs (B2R y) < bpow radix2 1024)%R) by apply abs_B2R_lt_emax.
assert (Hrp : Rabs (B2R r' - (ln (B2R x) - IZR e * ln 2) / ln 2) =
  Rabs (B2R (mul ah DyadicExp.log2_e) - A / ln 2)) by (rewrite Vr'; exact HS).
exact (pkr_core (B2R x) (B2R y) A _ (B2R ah) _ (B2R r') (B2R s) e k
  HY HLA HA HH Hah Vr Hrp Vs Hc Hkb).
Qed.
