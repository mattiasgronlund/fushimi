(** * The width of [atan_encl] in the dyadic kernel

    [atan_encl] of [DyadicAtan] in [Model.v] encloses [atan] of a
    nonnegative enclosure [w] with [atan_series] at [w],
    [(1 - w)/(1 + w)], [(w - 1)/(w + 1)] or [1/w], and π
    ([atan_encl_correct] of [DyAtanCore.v]). In each case the argument of
    [atan_series] is at most [21/50], and the subtractions from π/4 and
    π/2 are of results bounded away from them, so that, where [w] is
    narrow relative to its lower bound, the result is narrow relative to
    [atan (lo w)] ([atan_encl_width]). The differences are composed in
    absolute widths: [(1 - w)/(1 + w)] can be small with a large relative
    width. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal AtanhSeries DyRound DyConv DyOps
  DyDriver DyGrow DyConst DyExpCore DyExp DyExpRules DyLogRules DyLogCore DyLogHyp AtanSeries
  AtanIdent DyConstPi DyAtanCore DyWidth DyPiWidth DySeriesWidth DyAtanWidthArith DyAtanEnclArg.

Open Scope Z_scope.

(** ** Helpers *)

(** [T1] is [53/128]. *)
Lemma awe_t1_R : B2R DyadicAtan.t1 = (53 / 128)%R.
Proof.
rewrite <- SF2R_B2SF.
replace (B2SF DyadicAtan.t1) with (SpecFloat.S754_finite false 7459086882832384 (-54))
  by (vm_compute; reflexivity).
cbn [SF2R cond_Zopp]. unfold F2R; cbn [Fnum Fexp].
change (IZR 7459086882832384) with (IZR (53 * Z.pow_pos 2 47)).
rewrite mult_IZR. change (IZR (Z.pow_pos 2 47)) with (bpow radix2 47).
rewrite Rmult_assoc, <- bpow_plus.
change (47 + -54) with (-7). change (bpow radix2 (-7)) with (/ 128)%R. field.
Qed.

(** [dy_lt n x y = true] means [x < y], and [false] means [y <= x]. *)
Lemma awe_lt :
  forall n x y,
  level_ok n -> dy_ok n x -> dy_ok n y -> DyadicExp.dy_lt n x y = true ->
  (Dyadic.dy_R x < Dyadic.dy_R y)%R.
Proof.
intros n x y Hn Hx Hy H. unfold DyadicExp.dy_lt in H. rewrite (cmp_correct n _ _ Hn Hx Hy) in H.
destruct (Rcompare_spec (Dyadic.dy_R x) (Dyadic.dy_R y)); [lra | discriminate H | discriminate H].
Qed.

Lemma awe_not_lt :
  forall n x y,
  level_ok n -> dy_ok n x -> dy_ok n y -> DyadicExp.dy_lt n x y = false ->
  (Dyadic.dy_R y <= Dyadic.dy_R x)%R.
Proof.
intros n x y Hn Hx Hy H. unfold DyadicExp.dy_lt in H. rewrite (cmp_correct n _ _ Hn Hx Hy) in H.
destruct (Rcompare_spec (Dyadic.dy_R x) (Dyadic.dy_R y)); [discriminate H | lra | lra].
Qed.

(** π shifted by [k = -2] or [-1] is at most [2 eps 2^k] wide
    ([pi_width]) and at most [(4 + 2 eps) 2^k] in magnitude, as π
    ([pi_correct]) is in [(0, 4]]. *)
Lemma awe_pi_shl :
  forall n p k q,
  level_ok n -> DyadicConsts.pi n = Some p -> -2 <= k <= -1 -> Dyadic.encl_shl n p k = Some q ->
  encl_ok n q /\ encl_small q /\
  (wid q <= 2 * eps n * bpow radix2 k)%R /\ (amax q <= (4 + 2 * eps n) * bpow radix2 k)%R.
Proof.
intros n p k q Hn Hp Hk Hq.
destruct (pi_correct n p Hn Hp) as (Op & HpE & Hpv).
pose proof (pi_width n p Hn Hp) as Wp.
assert (E2 : bpow radix2 (2 - dprec n) = (2 * eps n)%R).
{ unfold eps. replace (2 - dprec n) with (1 + (1 - dprec n)) by ring.
  rewrite bpow_plus. reflexivity. }
rewrite E2 in Wp.
assert (Sp : encl_small p) by (apply (encl_le_small (2 ^ 15)); [lia | exact HpE]).
assert (Hk62 : - 2 ^ 62 <= k <= 2 ^ 62) by lia.
assert (Hk20 : - 2 ^ 20 <= k <= 2 ^ 20) by lia.
assert (HE : 0 <= 2 ^ 15 <= 2 ^ 60) by lia.
destruct (shl_step n p k q (2 ^ 15) Hn Op HpE HE Hk20 Hq) as (Oq & HqE & _).
split; [exact Oq |].
split; [apply (encl_le_small (2 ^ 15 + Z.abs k)); [lia | exact HqE] |].
rewrite (encl_shl_width n p k q Hn Op Sp Hk62 Hq), (encl_shl_amax n p k q Hn Op Sp Hk62 Hq).
pose proof (bpow_ge_0 radix2 k) as Hb.
assert (Ma : (amax p <= 4 + 2 * eps n)%R).
{ apply (amax_le n); [exact Op | |];
    unfold wid in Wp; unfold encl_has in Hpv; unfold lo_R, hi_R in *;
    pose proof PI_RGT_0; pose proof PI_4; lra. }
split; apply Rmult_le_compat_r; try exact Hb; [exact Wp | exact Ma].
Qed.

(** [atan_series] of an argument [u] that [atan_encl_arg2],
    [atan_encl_arg3] or [atan_encl_arg4] bounds: the result is small
    ([atan_series_correct]) and [atan_series_width] applies. *)
Lemma awe_series :
  forall n u s E,
  level_ok n -> encl_ok n u -> encl_le E u -> 0 <= E <= 2 ^ 32 ->
  (0 <= hi_R u)%R -> (wid u <= 11 * eps n)%R -> (amax u <= 21 / 50)%R ->
  DyadicAtan.atan_series n u = Some s ->
  encl_ok n s /\ encl_small s /\
  (wid s <= 8 / 5 * wid u + 18 * amax u * eps n)%R /\ (amax s <= 6 / 5 * amax u)%R.
Proof.
intros n u s E Hn Hu HuE HE Hh Hw Hm Hs.
pose proof (sw_eps n Hn) as He.
assert (Hl : encl_has u (lo_R u)).
{ pose proof (encl_lo_le_hi n u Hu). unfold encl_has. unfold lo_R, hi_R in *. lra. }
destruct (atan_series_correct n u s E (lo_R u) Hn Hu HuE HE Hl Hs) as (Os & HsE & _).
split; [exact Os |].
split; [apply (encl_le_small (2 ^ 50)); [lia | exact HsE] |].
destruct (amax_bounds u).
assert (Hh' : (0 <= hi_R u <= 21 / 50)%R) by lra.
assert (Hw' : (wid u <= / 1024)%R) by lra.
exact (atan_series_width n u s E Hn Hu HuE HE Hh' Hw' Hs).
Qed.

(** ** The four cases of [atan_encl] *)

(** [w <= T1]: [atan_series] at [w], whose [amax] is [hi w]. *)
Lemma awe_case1 :
  forall n w E c,
  level_ok n -> encl_ok n w -> encl_le E w -> 0 <= E <= 2 ^ 30 ->
  (wid w <= 8 * lo_R w * eps n)%R -> (0 <= lo_R w)%R -> (hi_R w <= 53 / 128)%R ->
  DyadicAtan.atan_series n w = Some c ->
  (wid c <= 56 * atan (lo_R w) * eps n)%R /\ (wid c <= 24 * eps n)%R.
Proof.
intros n w E c Hn Hw HwE HE Hww Hl Hh Hc.
pose proof (sw_eps n Hn) as He.
pose proof (encl_lo_le_hi n w Hw) as HLH.
assert (Ew : wid w = (hi_R w - lo_R w)%R) by reflexivity.
assert (HE' : 0 <= E <= 2 ^ 32) by lia.
assert (HLe : (lo_R w * eps n <= 53 / 128 * eps n)%R) by (apply Rmult_le_compat_r; lra).
assert (Hh' : (0 <= hi_R w <= 21 / 50)%R) by lra.
assert (Hw' : (wid w <= / 1024)%R) by lra.
destruct (atan_series_width n w c E Hn Hw HwE HE' Hh' Hw' Hc) as (Wc & _).
assert (Hm : (amax w <= hi_R w)%R) by (apply (amax_le n); [exact Hw | lra | lra]).
assert (Hme : (amax w * eps n <= hi_R w * eps n)%R) by (apply Rmult_le_compat_r; lra).
apply (aw_case1 (lo_R w) (hi_R w) (eps n) (wid c)); lra.
Qed.

(** [T1 < w < 1]: [π/4 - atan u] with [u = (1 - w)/(1 + w)], at most
    [20.3 eps] wide by [aw_fin]. As [lo w >= hi w - 8 eps > 0.414],
    [atan (lo w) >= 0.414 - 0.414^3/3 > 0.3903] ([aw_atan_lb]), so that
    is below [56 atan (lo w) eps] (at least [21.85 eps]) and [24 eps]. *)
Lemma awe_case2 :
  forall n w E one_e a b u p p4 s c,
  level_ok n -> encl_ok n w -> encl_le E w -> 0 <= E <= 2 ^ 30 ->
  (wid w <= 8 * lo_R w * eps n)%R -> (53 / 128 < hi_R w < 1)%R ->
  Dyadic.encl_point n DyadicExp.one = Some one_e ->
  Dyadic.encl_sub n one_e w = Some a -> Dyadic.encl_add n one_e w = Some b ->
  Dyadic.encl_div n a b = Some u -> DyadicConsts.pi n = Some p ->
  Dyadic.encl_shl n p (-2) = Some p4 -> DyadicAtan.atan_series n u = Some s ->
  Dyadic.encl_sub n p4 s = Some c ->
  (wid c <= 56 * atan (lo_R w) * eps n)%R /\ (wid c <= 24 * eps n)%R.
Proof.
intros n w E one_e a b u p p4 s c Hn Hw HwE HE Hww Hh E1 Ea Eb Eu Ep Ep4 Es Ec.
pose proof (sw_eps n Hn) as He.
pose proof (encl_lo_le_hi n w Hw) as HLH.
destruct (atan_encl_arg2 n w E one_e a b u Hn Hw HwE HE Hww Hh E1 Ea Eb Eu)
  as (Ou & HuE & Hu0 & Wu & Mu).
assert (HE' : 0 <= 2 * E + 2 ^ 16 <= 2 ^ 32) by lia.
assert (Wu' : (wid u <= 11 * eps n)%R) by lra.
assert (Mu' : (amax u <= 21 / 50)%R) by lra.
destruct (awe_series n u s _ Hn Ou HuE HE' Hu0 Wu' Mu' Es) as (Os & Ss & Ws & Ms).
assert (Hk : -2 <= -2 <= -1) by lia.
destruct (awe_pi_shl n p (-2) p4 Hn Ep Hk Ep4) as (Op4 & Sp4 & Wp4 & Mp4).
change (bpow radix2 (-2)) with (/ 4)%R in Wp4, Mp4.
assert (Wp : (wid p4 <= 1 / 2 * eps n)%R) by lra.
assert (Mp : (amax p4 <= 1001 / 1000)%R) by lra.
pose proof (encl_sub_width_amax n p4 s c Hn Op4 Os Sp4 Ss Ec) as Wc.
assert (He0 : (0 <= eps n)%R) by lra.
pose proof (aw_fin _ _ _ _ _ _ _ _ _ _ _ _ He0 Mp Wp Wu Mu Ws Ms Wc) as F.
(* [lo w >= hi w - 8 eps >= 0.414], as [lo w <= 1]. *)
assert (HLe : (lo_R w * eps n <= 1 * eps n)%R) by (apply Rmult_le_compat_r; lra).
assert (HL : (414 / 1000 <= lo_R w)%R) by (unfold wid in Hww; lra).
pose proof (aw_atan_le (414 / 1000) (lo_R w) HL) as A1.
pose proof (aw_atan_lb (414 / 1000) ltac:(lra)) as A2.
assert (A3 : (3903 / 10000 <= atan (lo_R w))%R) by (cbn [pow] in A2; lra).
assert (A4 : (3903 / 10000 * eps n <= atan (lo_R w) * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
split; lra.
Qed.

(** [1 <= hi w] and [lo w <= T2]: [π/4 + atan u] with [u = (w - 1)/(w +
    1)], at most [28.1 eps] wide by [aw_fin], and at most [13.2 eps]
    where [hi w <= 6/5]. As [lo w >= hi w - 20 eps >= 3/4], [atan (lo w)
    >= 3/4 - (3/4)^3/3 > 0.609] ([aw_atan_lb]), and [56 atan (lo w) eps]
    is above [34.1 eps]. *)
Lemma awe_case3 :
  forall n w E one_e a b u p p4 s c,
  level_ok n -> encl_ok n w -> encl_le E w -> 0 <= E <= 2 ^ 30 ->
  (wid w <= 8 * lo_R w * eps n)%R -> (1 <= hi_R w)%R -> (lo_R w <= 309 / 128)%R ->
  Dyadic.encl_point n DyadicExp.one = Some one_e ->
  Dyadic.encl_sub n w one_e = Some a -> Dyadic.encl_add n w one_e = Some b ->
  Dyadic.encl_div n a b = Some u -> DyadicConsts.pi n = Some p ->
  Dyadic.encl_shl n p (-2) = Some p4 -> DyadicAtan.atan_series n u = Some s ->
  Dyadic.encl_add n p4 s = Some c ->
  (wid c <= 56 * atan (lo_R w) * eps n)%R /\ ((hi_R w <= 6 / 5)%R -> (wid c <= 24 * eps n)%R).
Proof.
intros n w E one_e a b u p p4 s c Hn Hw HwE HE Hww Hh Hl E1 Ea Eb Eu Ep Ep4 Es Ec.
pose proof (sw_eps n Hn) as He.
pose proof (encl_lo_le_hi n w Hw) as HLH.
destruct (atan_encl_arg3 n w E one_e a b u Hn Hw HwE HE Hww Hh Hl E1 Ea Eb Eu)
  as (Ou & HuE & Hu0 & Wu & Mu & H65u).
assert (HE' : 0 <= 2 * E + 2 ^ 16 <= 2 ^ 32) by lia.
assert (Wu' : (wid u <= 11 * eps n)%R) by lra.
assert (Mu' : (amax u <= 21 / 50)%R) by lra.
destruct (awe_series n u s _ Hn Ou HuE HE' Hu0 Wu' Mu' Es) as (Os & Ss & Ws & Ms).
assert (Hk : -2 <= -2 <= -1) by lia.
destruct (awe_pi_shl n p (-2) p4 Hn Ep Hk Ep4) as (Op4 & Sp4 & Wp4 & Mp4).
change (bpow radix2 (-2)) with (/ 4)%R in Wp4, Mp4.
assert (Wp : (wid p4 <= 1 / 2 * eps n)%R) by lra.
assert (Mp : (amax p4 <= 1001 / 1000)%R) by lra.
pose proof (encl_add_width_amax n p4 s c Hn Op4 Os Sp4 Ss Ec) as Wc.
assert (He0 : (0 <= eps n)%R) by lra.
pose proof (aw_fin _ _ _ _ _ _ _ _ _ _ _ _ He0 Mp Wp Wu Mu Ws Ms Wc) as F.
(* [lo w >= hi w - 8 (309/128) eps >= 3/4]. *)
assert (HLe : (lo_R w * eps n <= 309 / 128 * eps n)%R) by (apply Rmult_le_compat_r; lra).
assert (HL : (3 / 4 <= lo_R w)%R) by (unfold wid in Hww; lra).
pose proof (aw_atan_le (3 / 4) (lo_R w) HL) as A1.
pose proof (aw_atan_lb (3 / 4) ltac:(lra)) as A2.
assert (A3 : (609 / 1000 <= atan (lo_R w))%R) by (cbn [pow] in A2; lra).
assert (A4 : (609 / 1000 * eps n <= atan (lo_R w) * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
split; [lra |].
intros H65. destruct (H65u H65) as (Wu2 & Mu2).
pose proof (aw_fin _ _ _ _ _ _ _ _ _ _ _ _ He0 Mp Wp Wu2 Mu2 Ws Ms Wc) as F2.
lra.
Qed.

(** [T2 < lo w]: [π/2 - atan u] with [u = 1/w], at most [20.2 eps] wide
    by [aw_fin], below [56 atan (lo w) eps] as in [awe_case3]. Here [hi w]
    is above [6/5]. *)
Lemma awe_case4 :
  forall n w E one_e p p2 u s c,
  level_ok n -> encl_ok n w -> encl_le E w -> 0 <= E <= 2 ^ 30 ->
  (wid w <= 8 * lo_R w * eps n)%R -> (309 / 128 < lo_R w)%R ->
  Dyadic.encl_point n DyadicExp.one = Some one_e -> DyadicConsts.pi n = Some p ->
  Dyadic.encl_shl n p (-1) = Some p2 -> Dyadic.encl_div n one_e w = Some u ->
  DyadicAtan.atan_series n u = Some s -> Dyadic.encl_sub n p2 s = Some c ->
  (wid c <= 56 * atan (lo_R w) * eps n)%R.
Proof.
intros n w E one_e p p2 u s c Hn Hw HwE HE Hww Hl E1 Ep Ep2 Eu Es Ec.
pose proof (sw_eps n Hn) as He.
destruct (atan_encl_arg4 n w E one_e u Hn Hw HwE HE Hww Hl E1 Eu)
  as (Ou & HuE & Hu0 & Wu & Mu).
assert (HE' : 0 <= 2 * E + 2 ^ 16 <= 2 ^ 32) by lia.
assert (Wu' : (wid u <= 11 * eps n)%R) by lra.
assert (Mu' : (amax u <= 21 / 50)%R) by lra.
destruct (awe_series n u s _ Hn Ou HuE HE' Hu0 Wu' Mu' Es) as (Os & Ss & Ws & Ms).
assert (Hk : -2 <= -1 <= -1) by lia.
destruct (awe_pi_shl n p (-1) p2 Hn Ep Hk Ep2) as (Op2 & Sp2 & Wp2 & Mp2).
change (bpow radix2 (-1)) with (/ 2)%R in Wp2, Mp2.
assert (Wp : (wid p2 <= 1 * eps n)%R) by lra.
assert (Mp : (amax p2 <= 2001 / 1000)%R) by lra.
pose proof (encl_sub_width_amax n p2 s c Hn Op2 Os Sp2 Ss Ec) as Wc.
assert (He0 : (0 <= eps n)%R) by lra.
pose proof (aw_fin _ _ _ _ _ _ _ _ _ _ _ _ He0 Mp Wp Wu Mu Ws Ms Wc) as F.
assert (HL : (3 / 4 <= lo_R w)%R) by lra.
pose proof (aw_atan_le (3 / 4) (lo_R w) HL) as A1.
pose proof (aw_atan_lb (3 / 4) ltac:(lra)) as A2.
assert (A3 : (609 / 1000 <= atan (lo_R w))%R) by (cbn [pow] in A2; lra).
assert (A4 : (609 / 1000 * eps n <= atan (lo_R w) * eps n)%R)
  by (apply Rmult_le_compat_r; lra).
lra.
Qed.

Lemma atan_encl_width :
  forall n w c E,
  level_ok n -> encl_ok n w -> encl_le E w -> 0 <= E <= 2 ^ 30 ->
  (wid w <= 8 * lo_R w * eps n)%R -> DyadicAtan.atan_encl n w = Some c ->
  (wid c <= 56 * atan (lo_R w) * eps n)%R /\ ((hi_R w <= 6 / 5)%R -> (wid c <= 24 * eps n)%R).
Proof.
intros n w c E Hn Hw HwE HE Hww H. unfold DyadicAtan.atan_encl in H.
destruct (Dyadic.dy_neg (Dyadic.en_lo w)) eqn:Ng; [discriminate H|].
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate H].
destruct (Dyadic.from_f64 n DyadicAtan.t1) as [t1_d|] eqn:Et1; [|discriminate H].
pose proof Hw as (Olo & Ohi & _).
assert (Hl0 : (0 <= lo_R w)%R) by exact (dy_R_nonneg _ (proj1 Olo) Ng).
pose proof (encl_lo_le_hi n w Hw) as HLH.
destruct (from_f64_step n _ _ Hn Et1) as (Ot1 & _ & Vt1 & _). rewrite awe_t1_R in Vt1.
destruct (point_step n _ _ Hn E1) as (Ho & _ & _ & Hoh & _).
rewrite dexp_one_R in Hoh. unfold hi_R in Hoh.
pose proof Ho as (_ & Oho & _).
destruct (negb (DyadicExp.dy_gt n (Dyadic.en_hi w) t1_d)) eqn:B1.
{ (* [w <= T1]: the series at [w] *)
  assert (B1' : DyadicExp.dy_gt n (Dyadic.en_hi w) t1_d = false).
  { destruct (DyadicExp.dy_gt n (Dyadic.en_hi w) t1_d); [discriminate B1 | reflexivity]. }
  pose proof (sw_not_gt n _ _ Hn Ohi Ot1 B1') as Hh. rewrite Vt1 in Hh.
  destruct (awe_case1 n w E c Hn Hw HwE HE Hww Hl0 Hh H) as (W1 & W2).
  split; [exact W1 | intros _; exact W2]. }
assert (B1' : DyadicExp.dy_gt n (Dyadic.en_hi w) t1_d = true).
{ destruct (DyadicExp.dy_gt n (Dyadic.en_hi w) t1_d); [reflexivity | discriminate B1]. }
pose proof (ac_gt n _ _ Hn Ohi Ot1 B1') as Ht1. rewrite Vt1 in Ht1.
destruct (DyadicExp.dy_lt n (Dyadic.en_hi w) (Dyadic.en_hi one_e)) eqn:B2.
{ (* [w < 1]: [π/4 - atan((1 - w)/(1 + w))] *)
  pose proof (awe_lt n _ _ Hn Ohi Oho B2) as Hh. rewrite Hoh in Hh.
  destruct (Dyadic.encl_sub n one_e w) as [a|] eqn:Ea; [|discriminate H].
  destruct (Dyadic.encl_add n one_e w) as [b|] eqn:Eb; [|discriminate H].
  destruct (Dyadic.encl_div n a b) as [u|] eqn:Eu; [|discriminate H].
  destruct (DyadicConsts.pi n) as [p|] eqn:Ep; [|discriminate H].
  destruct (Dyadic.encl_shl n p (-2)) as [p4|] eqn:Ep4; [|discriminate H].
  destruct (DyadicAtan.atan_series n u) as [s|] eqn:Es; [|discriminate H].
  assert (Hh2 : (53 / 128 < hi_R w < 1)%R) by (unfold hi_R; lra).
  destruct (awe_case2 n w E one_e a b u p p4 s c Hn Hw HwE HE Hww Hh2 E1 Ea Eb Eu Ep Ep4 Es H)
    as (W1 & W2).
  split; [exact W1 | intros _; exact W2]. }
pose proof (awe_not_lt n _ _ Hn Ohi Oho B2) as Hh. rewrite Hoh in Hh.
destruct (Dyadic.from_f64 n DyadicAtan.t2) as [t2_d|] eqn:Et2; [|discriminate H].
destruct (from_f64_step n _ _ Hn Et2) as (Ot2 & _ & Vt2 & _). rewrite ac_t2_R in Vt2.
destruct (negb (DyadicExp.dy_gt n (Dyadic.en_lo w) t2_d)) eqn:B3.
{ (* [1 <= w <= T2]: [π/4 + atan((w - 1)/(w + 1))] *)
  assert (B3' : DyadicExp.dy_gt n (Dyadic.en_lo w) t2_d = false).
  { destruct (DyadicExp.dy_gt n (Dyadic.en_lo w) t2_d); [discriminate B3 | reflexivity]. }
  pose proof (sw_not_gt n _ _ Hn Olo Ot2 B3') as Hl. rewrite Vt2 in Hl.
  destruct (Dyadic.encl_sub n w one_e) as [a|] eqn:Ea; [|discriminate H].
  destruct (Dyadic.encl_add n w one_e) as [b|] eqn:Eb; [|discriminate H].
  destruct (Dyadic.encl_div n a b) as [u|] eqn:Eu; [|discriminate H].
  destruct (DyadicConsts.pi n) as [p|] eqn:Ep; [|discriminate H].
  destruct (Dyadic.encl_shl n p (-2)) as [p4|] eqn:Ep4; [|discriminate H].
  destruct (DyadicAtan.atan_series n u) as [s|] eqn:Es; [|discriminate H].
  exact (awe_case3 n w E one_e a b u p p4 s c Hn Hw HwE HE Hww Hh Hl E1 Ea Eb Eu Ep Ep4 Es H). }
(* [T2 < w]: [π/2 - atan(1/w)] *)
assert (B3' : DyadicExp.dy_gt n (Dyadic.en_lo w) t2_d = true).
{ destruct (DyadicExp.dy_gt n (Dyadic.en_lo w) t2_d); [reflexivity | discriminate B3]. }
pose proof (ac_gt n _ _ Hn Olo Ot2 B3') as Hl. rewrite Vt2 in Hl.
destruct (DyadicConsts.pi n) as [p|] eqn:Ep; [|discriminate H].
destruct (Dyadic.encl_shl n p (-1)) as [p2|] eqn:Ep2; [|discriminate H].
destruct (Dyadic.encl_div n one_e w) as [u|] eqn:Eu; [|discriminate H].
destruct (DyadicAtan.atan_series n u) as [s|] eqn:Es; [|discriminate H].
split; [exact (awe_case4 n w E one_e p p2 u s c Hn Hw HwE HE Hww Hl E1 Ep Ep2 Eu Es H) |].
intros H65. unfold lo_R, hi_R in *. lra.
Qed.
