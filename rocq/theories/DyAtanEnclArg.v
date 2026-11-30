(** * The arguments of [atan_series] in [atan_encl] of the dyadic kernel

    In its last three cases, [atan_encl] of [DyadicAtan] in [Model.v]
    takes [atan_series] of [u = (1 - w)/(1 + w)] (where [53/128 < hi w <
    1]), [(w - 1)/(w + 1)] (where [1 <= hi w] and [lo w <= 309/128]) or
    [1/w] (where [309/128 < lo w]). Where [w] is narrow relative to its
    lower bound, [u] is at most a few [eps n] wide and at most [21/50] in
    magnitude ([atan_encl_arg2], [atan_encl_arg3], [atan_encl_arg4]), so
    that [atan_series_width] of [DySeriesWidth.v] applies to it. The
    arithmetic is in [DyAtanWidthArith.v]. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal AtanhSeries DyRound DyConv DyOps
  DyDriver DyGrow DyConst DyExpCore DyExp DyExpRules DyLogRules DyLogCore DyLogHyp AtanSeries
  AtanIdent DyConstPi DyAtanCore DyWidth DySeriesWidth DyAtanWidthArith.

Open Scope Z_scope.

(** ** Helpers *)

(** The point [1] is [[1, 1]]. *)
Lemma aea_one :
  forall n one_e,
  level_ok n -> Dyadic.encl_point n DyadicExp.one = Some one_e ->
  encl_ok n one_e /\ encl_le (2 ^ 13) one_e /\ lo_R one_e = 1%R /\ hi_R one_e = 1%R /\
  wid one_e = 0%R /\ amax one_e = 1%R.
Proof.
intros n one_e Hn H.
destruct (sw_point_one n one_e Hn H) as (Ho & HoE & Hh & Hw & Ha).
change (lo_R one_e <= 1 <= hi_R one_e)%R in Hh. unfold wid in Hw.
split; [exact Ho |]. split; [exact HoE |]. split; [lra |]. split; [lra |].
split; [unfold wid; exact Hw | exact Ha].
Qed.

(** A lower bound [c] on [L] from one on [H], as [H <= L (1 + 8 e)]. *)
Lemma aea_lo :
  forall L H e c,
  (0 < e <= / 1048576 -> 0 <= c -> H - L <= 8 * L * e -> c + 8 * c / 1048576 < H -> c <= L)%R.
Proof.
intros L H e c He Hc HW HH.
destruct (Rle_or_lt c L) as [Hl | Hl]; [exact Hl |].
assert (L * e <= c * e)%R by (apply Rmult_le_compat_r; lra).
assert (c * e <= c * / 1048576)%R by (apply Rmult_le_compat_l; lra).
lra.
Qed.

(** [(1 + L) (1 - e) <= RD (1 + L)] for [0 <= 1 + L]. *)
Lemma aea_round_lo :
  forall n r,
  level_ok n -> (0 <= r)%R -> (r * (1 - eps n) <= dround n false r)%R.
Proof.
intros n r Hn Hr.
pose proof (aw_round_le _ _ _ (dround_err n false r Hn)) as B.
rewrite (Rabs_pos_eq r Hr) in B. lra.
Qed.

(** [0 <= x / y] for [0 <= x] and [0 < y]. *)
Lemma aea_div_nonneg : forall x y, (0 <= x -> 0 < y -> 0 <= x / y)%R.
Proof.
intros x y Hx Hy. unfold Rdiv. apply Rmult_le_pos; [exact Hx |].
apply Rlt_le, Rinv_0_lt_compat, Hy.
Qed.

(** ** The three arguments *)

(** [u = (1 - w) / (1 + w)]: [a = 1 - w = [RD (1 - H), RU (1 - L)]] and
    [b = 1 + w], with [lo b = RD (1 + L)], and [aw_case2_u]. [L >= 414/1000]
    as [53/128 < H <= L (1 + 8 e)]. *)
Lemma atan_encl_arg2 :
  forall n w E one_e a b u,
  level_ok n -> encl_ok n w -> encl_le E w -> 0 <= E <= 2 ^ 30 ->
  (wid w <= 8 * lo_R w * eps n)%R -> (53 / 128 < hi_R w < 1)%R ->
  Dyadic.encl_point n DyadicExp.one = Some one_e ->
  Dyadic.encl_sub n one_e w = Some a -> Dyadic.encl_add n one_e w = Some b ->
  Dyadic.encl_div n a b = Some u ->
  encl_ok n u /\ encl_le (2 * E + 2 ^ 16) u /\ (0 <= hi_R u)%R /\
  (wid u <= 583 / 100 * eps n)%R /\ (amax u <= 415 / 1000)%R.
Proof.
intros n w E one_e a b u Hn Hw HwE HE HWw HHw E1 Ea Eb Eu.
destruct (aea_one n one_e Hn E1) as (Ho & HoE & Hlo & Hho & Hwo & Hao).
assert (HE1 : 0 <= E <= 2 ^ 60) by lia.
assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
destruct (sub_step n one_e w a _ _ Hn Ho Hw HoE HwE HE13 HE1 Ea) as (Ha & HaE & Hav).
destruct (add_step n one_e w b _ _ Hn Ho Hw HoE HwE HE13 HE1 Eb) as (Hb & HbE & Hbv).
assert (HE2 : 0 <= Z.max (2 ^ 13) E + 2 ^ 13 <= 2 ^ 60) by lia.
destruct (div_step n a b u _ _ Hn Ha Hb HaE HbE HE2 HE2 Eu) as (Hu & HuE & Huv).
assert (So : encl_small one_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact HoE]).
assert (Sw : encl_small w) by (apply (encl_le_small E); [lia | exact HwE]).
assert (Sa : encl_small a)
  by (apply (encl_le_small (Z.max (2 ^ 13) E + 2 ^ 13)); [lia | exact HaE]).
assert (Sb : encl_small b)
  by (apply (encl_le_small (Z.max (2 ^ 13) E + 2 ^ 13)); [lia | exact HbE]).
pose proof (sw_eps n Hn) as He.
assert (He' : (0 < eps n <= / 1000000)%R) by lra.
pose proof (encl_lo_le_hi n w Hw) as HLH.
unfold wid in HWw.
assert (HL : (414 / 1000 <= lo_R w)%R).
{ apply (aea_lo (lo_R w) (hi_R w) (eps n)); [exact He | lra | exact HWw | lra]. }
(* The exact bounds of [a] and [b] *)
destruct (encl_sub_correct n one_e w Hn Ho Hw So Sw) as (a' & Ea' & _ & Vla & Vha & _).
rewrite Ea in Ea'. injection Ea' as <-.
destruct (encl_add_correct n one_e w Hn Ho Hw So Sw) as (b' & Eb' & _ & Vlb & _ & _).
rewrite Eb in Eb'. injection Eb' as <-.
rewrite Hlo in Vla, Vlb. rewrite Hho in Vha.
pose proof (dround_err n false (1 - hi_R w) Hn) as Ela. rewrite <- Vla in Ela.
pose proof (dround_err n true (1 - lo_R w) Hn) as Eha. rewrite <- Vha in Eha.
(* [amax a <= (1 - L) (1 + e)] *)
destruct (aw_case2_amax (lo_R w) (hi_R w) (eps n) (lo_R a) (hi_R a) HLH (proj2 HHw) He' Ela Eha)
  as (Ala & Aha).
assert (HMa : (amax a <= (1 - lo_R w) * (1 + eps n))%R) by (apply (amax_le n); assumption).
(* [wid a <= (H - L) + (|1 - H| + |1 - L|) e] *)
pose proof (encl_sub_width n one_e w a Hn Ho Hw So Sw Ea) as HWa.
rewrite Hlo in HWa. rewrite Hho in HWa. fold (eps n) in HWa.
(* [wid b <= (H - L) + 2 (1 + H) e], as [amax w = H] *)
pose proof (encl_add_width_amax n one_e w b Hn Ho Hw So Sw Eb) as HWb.
rewrite Hwo, Hao in HWb. unfold wid in HWb at 2.
assert (HAw : (amax w <= hi_R w)%R) by (apply (amax_le n); [exact Hw | lra | lra]).
assert (HAwe : (amax w * eps n <= hi_R w * eps n)%R) by (apply Rmult_le_compat_r; lra).
(* [lo b >= (1 + L) (1 - e)] *)
assert (HBb : ((1 + lo_R w) * (1 - eps n) <= lo_R b)%R)
  by (rewrite Vlb; apply aea_round_lo; [exact Hn | lra]).
assert (HB0 : (0 < (1 + lo_R w) * (1 - eps n))%R) by (apply Rmult_lt_0_compat; lra).
assert (Hb0 : (0 < lo_R b)%R) by lra.
pose proof (encl_div_width n a b u Hn Ha Hb Sa Sb Hb0 Eu) as HWu.
pose proof (encl_div_amax n a b u Hn Ha Hb Sa Sb Hb0 Eu) as HMu.
assert (WM : (wid u <= 583 / 100 * eps n)%R /\ (amax u <= 415 / 1000)%R).
{ apply (aw_case2_u (lo_R w) (hi_R w) (eps n) (wid a) (amax a) (wid b) (lo_R b));
    [lra | exact (proj2 HHw) | exact HWw | exact He' | unfold wid; lra
    | exact (wid_nonneg n a Ha) | split; [apply amax_nonneg | exact HMa]
    | split; [exact (wid_nonneg n b Hb) | lra] | exact HBb | exact HWu | exact HMu]. }
destruct WM as (Wu & Mu).
split; [exact Hu |]. split.
{ apply (encl_le_mono (Z.max (2 ^ 13) E + 2 ^ 13 + (Z.max (2 ^ 13) E + 2 ^ 13) + 2 ^ 13));
    [lia | exact HuE]. }
split; [| split; [exact Wu | exact Mu]].
(* [(1 - H) / (1 + H) >= 0] lies in [u] *)
assert (Ho1 : encl_has one_e 1%R) by (unfold encl_has; change (lo_R one_e <= 1 <= hi_R one_e)%R; lra).
assert (HwH : encl_has w (hi_R w)) by (unfold encl_has; change (lo_R w <= hi_R w <= hi_R w)%R; lra).
pose proof (Huv _ _ (Hav _ _ Ho1 HwH) (Hbv _ _ Ho1 HwH)) as Hq.
unfold encl_has in Hq. change (lo_R u <= (1 - hi_R w) / (1 + hi_R w) <= hi_R u)%R in Hq.
pose proof (aea_div_nonneg (1 - hi_R w) (1 + hi_R w) ltac:(lra) ltac:(lra)). lra.
Qed.

(** [u = (w - 1) / (w + 1)]: [a = w - 1 = [RD (L - 1), RU (H - 1)]] and
    [b = w + 1], with [lo b = RD (L + 1)], and [aw_case3_u] twice. [L >= 3/4]
    as [1 <= H <= L (1 + 8 e)]. *)
Lemma atan_encl_arg3 :
  forall n w E one_e a b u,
  level_ok n -> encl_ok n w -> encl_le E w -> 0 <= E <= 2 ^ 30 ->
  (wid w <= 8 * lo_R w * eps n)%R -> (1 <= hi_R w)%R -> (lo_R w <= 309 / 128)%R ->
  Dyadic.encl_point n DyadicExp.one = Some one_e ->
  Dyadic.encl_sub n w one_e = Some a -> Dyadic.encl_add n w one_e = Some b ->
  Dyadic.encl_div n a b = Some u ->
  encl_ok n u /\ encl_le (2 * E + 2 ^ 16) u /\ (0 <= hi_R u)%R /\
  (wid u <= 106 / 10 * eps n)%R /\ (amax u <= 21 / 50)%R /\
  ((hi_R w <= 6 / 5)%R -> (wid u <= 54 / 10 * eps n)%R /\ (amax u <= / 10)%R).
Proof.
intros n w E one_e a b u Hn Hw HwE HE HWw HHw HLw E1 Ea Eb Eu.
destruct (aea_one n one_e Hn E1) as (Ho & HoE & Hlo & Hho & Hwo & Hao).
assert (HE1 : 0 <= E <= 2 ^ 60) by lia.
assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
destruct (sub_step n w one_e a _ _ Hn Hw Ho HwE HoE HE1 HE13 Ea) as (Ha & HaE & Hav).
destruct (add_step n w one_e b _ _ Hn Hw Ho HwE HoE HE1 HE13 Eb) as (Hb & HbE & Hbv).
assert (HE2 : 0 <= Z.max E (2 ^ 13) + 2 ^ 13 <= 2 ^ 60) by lia.
destruct (div_step n a b u _ _ Hn Ha Hb HaE HbE HE2 HE2 Eu) as (Hu & HuE & Huv).
assert (So : encl_small one_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact HoE]).
assert (Sw : encl_small w) by (apply (encl_le_small E); [lia | exact HwE]).
assert (Sa : encl_small a)
  by (apply (encl_le_small (Z.max E (2 ^ 13) + 2 ^ 13)); [lia | exact HaE]).
assert (Sb : encl_small b)
  by (apply (encl_le_small (Z.max E (2 ^ 13) + 2 ^ 13)); [lia | exact HbE]).
pose proof (sw_eps n Hn) as He.
assert (He' : (0 < eps n <= / 1000000)%R) by lra.
pose proof (encl_lo_le_hi n w Hw) as HLH.
unfold wid in HWw.
assert (HL : (3 / 4 <= lo_R w)%R).
{ apply (aea_lo (lo_R w) (hi_R w) (eps n)); [exact He | lra | exact HWw | lra]. }
(* The exact bounds of [a] and [b] *)
destruct (encl_sub_correct n w one_e Hn Hw Ho Sw So) as (a' & Ea' & _ & Vla & Vha & _).
rewrite Ea in Ea'. injection Ea' as <-.
destruct (encl_add_correct n w one_e Hn Hw Ho Sw So) as (b' & Eb' & _ & Vlb & _ & _).
rewrite Eb in Eb'. injection Eb' as <-.
rewrite Hho in Vla. rewrite Hlo in Vha. rewrite Hlo in Vlb.
pose proof (dround_err n false (lo_R w - 1) Hn) as Ela. rewrite <- Vla in Ela.
pose proof (dround_err n true (hi_R w - 1) Hn) as Eha. rewrite <- Vha in Eha.
(* [amax a <= L - 1 + 70 / 1000000] *)
assert (HL' : (3 / 4 <= lo_R w <= 309 / 128)%R) by lra.
destruct (aw_case3_amax (lo_R w) (hi_R w) (eps n) (lo_R a) (hi_R a) HL' HLH HHw HWw He' Ela Eha)
  as (Ala & Aha).
assert (HMa : (amax a <= lo_R w - 1 + 70 / 1000000)%R) by (apply (amax_le n); assumption).
(* [wid a <= (H - L) + (|L - 1| + |H - 1|) e] *)
pose proof (encl_sub_width n w one_e a Hn Hw Ho Sw So Ea) as HWa.
rewrite Hho in HWa. rewrite Hlo in HWa. fold (eps n) in HWa.
(* [wid b <= (H - L) + 2 (H + 1) e], as [amax w = H] *)
pose proof (encl_add_width_amax n w one_e b Hn Hw Ho Sw So Eb) as HWb.
rewrite Hwo, Hao in HWb. unfold wid in HWb at 2.
assert (HAw : (amax w <= hi_R w)%R) by (apply (amax_le n); [exact Hw | lra | lra]).
assert (HAwe : (amax w * eps n <= hi_R w * eps n)%R) by (apply Rmult_le_compat_r; lra).
(* [lo b >= (1 + L) (1 - e)] *)
assert (HBb : ((1 + lo_R w) * (1 - eps n) <= lo_R b)%R).
{ rewrite Vlb. replace (1 + lo_R w)%R with (lo_R w + 1)%R by ring.
  apply aea_round_lo; [exact Hn | lra]. }
assert (HB0 : (0 < (1 + lo_R w) * (1 - eps n))%R) by (apply Rmult_lt_0_compat; lra).
assert (Hb0 : (0 < lo_R b)%R) by lra.
pose proof (encl_div_width n a b u Hn Ha Hb Sa Sb Hb0 Eu) as HWu.
pose proof (encl_div_amax n a b u Hn Ha Hb Sa Sb Hb0 Eu) as HMu.
assert (HA : forall K Ku,
  ((12 * lo_R w - 4 + 200 / 1000000) * ((1 + lo_R w) * (1 - / 1000000))
   + (lo_R w - 1 + 70 / 1000000) * (10 * lo_R w + 2 + 40 / 1000000)
   <= K * ((1 + lo_R w) * (1 - / 1000000) * ((1 + lo_R w) * (1 - / 1000000))))%R ->
  ((lo_R w - 1 + 70 / 1000000) * (1 + / 1000000) <= Ku * ((1 + lo_R w) * (1 - / 1000000)))%R ->
  (wid u <= K * eps n)%R /\ (amax u <= Ku)%R).
{ intros K Ku HP HK.
  apply (aw_case3_u (lo_R w) (hi_R w) (eps n) (wid a) (amax a) (wid b) (lo_R b));
    [lra | exact HLH | exact HHw | exact HWw | exact He' | unfold wid; lra
    | exact (wid_nonneg n a Ha) | split; [apply amax_nonneg | exact HMa]
    | split; [exact (wid_nonneg n b Hb) | lra] | exact HBb | exact HWu | exact HMu
    | exact HP | exact HK]. }
assert (WM : (wid u <= 106 / 10 * eps n)%R /\ (amax u <= 21 / 50)%R).
{ apply HA; [apply aw_case3_poly_T2; lra | lra]. }
destruct WM as (Wu & Mu).
split; [exact Hu |]. split.
{ apply (encl_le_mono (Z.max E (2 ^ 13) + 2 ^ 13 + (Z.max E (2 ^ 13) + 2 ^ 13) + 2 ^ 13));
    [lia | exact HuE]. }
split; [| split; [exact Wu | split; [exact Mu |]]].
- (* [(H - 1) / (H + 1) >= 0] lies in [u] *)
  assert (Ho1 : encl_has one_e 1%R)
    by (unfold encl_has; change (lo_R one_e <= 1 <= hi_R one_e)%R; lra).
  assert (HwH : encl_has w (hi_R w))
    by (unfold encl_has; change (lo_R w <= hi_R w <= hi_R w)%R; lra).
  pose proof (Huv _ _ (Hav _ _ HwH Ho1) (Hbv _ _ HwH Ho1)) as Hq.
  unfold encl_has in Hq. change (lo_R u <= (hi_R w - 1) / (hi_R w + 1) <= hi_R u)%R in Hq.
  pose proof (aea_div_nonneg (hi_R w - 1) (hi_R w + 1) ltac:(lra) ltac:(lra)). lra.
- intros H65. apply HA; [apply aw_case3_poly_65; lra | lra].
Qed.

(** [u = 1 / w], and [aw_case4_u] with [wid 1 = 0] and [amax 1 = 1]. *)
Lemma atan_encl_arg4 :
  forall n w E one_e u,
  level_ok n -> encl_ok n w -> encl_le E w -> 0 <= E <= 2 ^ 30 ->
  (wid w <= 8 * lo_R w * eps n)%R -> (309 / 128 < lo_R w)%R ->
  Dyadic.encl_point n DyadicExp.one = Some one_e ->
  Dyadic.encl_div n one_e w = Some u ->
  encl_ok n u /\ encl_le (2 * E + 2 ^ 16) u /\ (0 <= hi_R u)%R /\
  (wid u <= 42 / 10 * eps n)%R /\ (amax u <= 415 / 1000)%R.
Proof.
intros n w E one_e u Hn Hw HwE HE HWw HLw E1 Eu.
destruct (aea_one n one_e Hn E1) as (Ho & HoE & Hlo & Hho & Hwo & Hao).
assert (HE1 : 0 <= E <= 2 ^ 60) by lia.
assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
destruct (div_step n one_e w u _ _ Hn Ho Hw HoE HwE HE13 HE1 Eu) as (Hu & HuE & Huv).
assert (So : encl_small one_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact HoE]).
assert (Sw : encl_small w) by (apply (encl_le_small E); [lia | exact HwE]).
pose proof (sw_eps n Hn) as He.
assert (He' : (0 < eps n <= / 1000000)%R) by lra.
pose proof (encl_lo_le_hi n w Hw) as HLH.
assert (Hw0 : (0 < lo_R w)%R) by lra.
pose proof (encl_div_width n one_e w u Hn Ho Hw So Sw Hw0 Eu) as HWu.
pose proof (encl_div_amax n one_e w u Hn Ho Hw So Sw Hw0 Eu) as HMu.
rewrite Hwo, Hao in HWu. rewrite Hao in HMu.
unfold wid in HWw.
assert (WM : (wid u <= 42 / 10 * eps n)%R /\ (amax u <= 415 / 1000)%R).
{ apply (aw_case4_u (lo_R w) (hi_R w) (eps n));
    [lra | exact HWw | exact He' | exact HWu | exact HMu]. }
destruct WM as (Wu & Mu).
split; [exact Hu |]. split.
{ apply (encl_le_mono (2 ^ 13 + E + 2 ^ 13)); [lia | exact HuE]. }
split; [| split; [exact Wu | exact Mu]].
(* [1 / H >= 0] lies in [u] *)
assert (Ho1 : encl_has one_e 1%R)
  by (unfold encl_has; change (lo_R one_e <= 1 <= hi_R one_e)%R; lra).
assert (HwH : encl_has w (hi_R w))
  by (unfold encl_has; change (lo_R w <= hi_R w <= hi_R w)%R; lra).
pose proof (Huv _ _ Ho1 HwH) as Hq.
unfold encl_has in Hq. change (lo_R u <= 1 / hi_R w <= hi_R u)%R in Hq.
pose proof (aea_div_nonneg 1 (hi_R w) ltac:(lra) ltac:(lra)). lra.
Qed.
