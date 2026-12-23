(** * The width of the enclosure of tan in the dyadic kernel

    [ev_tan] of [DyadicTrig] in [Model.v] reduces [|x|] to [ρ] in
    [[0, 4/5]] with [|x| = k π/2 ± ρ], takes [s], the series of [sin] at
    [ρ], and [c = sqrt ((1 - s) (1 + s))], and divides [s] by [c] for [k]
    even and [c] by [s] for [k] odd ([ev_tan_correct] of [DyTrig.v],
    [tan_div_pos] of [DyTrigPos.v]). [s] is at most
    [2^(63 - min (dprec n) 3199)] wide relative to [sin ρ]
    ([tre_series_sin] of [DyTrigEvWidth.v]) and [c] at most
    [2^(11 - min (dprec n) 3199)] wide, with [cos ρ >= 2/3]. For [k] odd,
    the division by [s] multiplies the relative width of [s] by
    [(sin ρ / lo s)^2], at most 4, as [lo s >= sin ρ / 2]. So the
    enclosure of [tan x] at level [n] is at most
    [2^(66 - min (dprec n) 3199)] wide relative to [tan x]
    ([ev_tan_width]). This bounds the model's enclosure; it says nothing
    of which level passes a rounding test. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal DyRound DyConv DyOps DyDriver DyGrow
  DyConst DyExpCore DyExpRules DyExp ExpReal DyHypRules DyLogRules DyLogCore DyLog DyLogHyp
  TrigSeries DyTrigTiny DyCosSmall DySinSmall DyTanSmall DyTrigReduce DyTrigCore MpfrRound DyTrig
  DyTrigSign DyTrigSeriesPos DyTrigZivSign DyTrigPos KahanMcDonald DyWidth DyTrigReduceWidth
  DyTrigSeriesWidth DyTrigEvWidth.

Open Scope Z_scope.

(** ** Helpers *)

(** [|tan y| = |tan |y||], as [tan] is odd. *)
Lemma trt_abs_tan : forall y, Rabs (tan y) = Rabs (tan (Rabs y)).
Proof.
intros y. destruct (Rle_or_lt 0 y) as [H|H].
- rewrite (Rabs_pos_eq y H). reflexivity.
- rewrite (Rabs_left y H), tan_neg, Rabs_Ropp. reflexivity.
Qed.

(** [c = sqrt ((1 - s) (1 + s))] holds [cos ρ] and is at most [2048 B]
    wide, for an [s] that holds [sin ρ] and is at most [64 B] wide, with
    [eps n <= 2 B] and [B] small: [|s| <= 2], so [1 - s] and [1 + s] are
    at most [76 B] wide with [amax <= 4], their product [p] at most
    [672 B] wide, and it holds [cos^2 ρ >= 4/9] ([tre_cos_ge]), so
    [sqrt (hi p) >= cos ρ >= 2/3] and [encl_sqrt_width] gives at most
    [3/2 672 B + 2 5 2 B]. *)
Lemma trt_cos_width :
  forall n one_e s a b p c rho B,
  level_ok n -> (0 <= B)%R -> (eps n <= 2 * B)%R -> (B <= / 1048576)%R ->
  Dyadic.encl_point n DyadicExp.one = Some one_e ->
  encl_ok n s -> encl_le (2 ^ 50) s -> encl_has s (sin rho) -> (0 <= rho <= 4 / 5)%R ->
  (wid s <= 64 * B)%R ->
  Dyadic.encl_sub n one_e s = Some a -> Dyadic.encl_add n one_e s = Some b ->
  Dyadic.encl_mul n a b = Some p -> Dyadic.encl_sqrt n p = Some c ->
  encl_ok n c /\ encl_le (2 ^ 54) c /\ encl_has c (cos rho) /\ (wid c <= 2048 * B)%R.
Proof.
intros n one_e s a b p c rho B Hn B0 HE HB E1 Os Ls Hs Hb Ws Ea Eb Ep Ec.
assert (F1 : is_finite DyadicExp.one = true) by (vm_compute; reflexivity).
destruct (point_has n _ one_e Hn E1) as (O1 & L1 & H1).
rewrite dexp_one_R in H1.
pose proof (encl_point_width n _ one_e Hn F1 E1) as W1.
pose proof (encl_point_amax n _ one_e Hn F1 E1) as M1.
rewrite dexp_one_R, Rabs_R1 in M1.
(* The steps of [ev_tan_correct]. *)
destruct (sub_step n one_e s a _ _ Hn O1 Os L1 Ls ltac:(lia) ltac:(lia) Ea) as (Oa & La & Ha).
specialize (Ha _ _ H1 Hs).
assert (La' : encl_le (2 ^ 51) a) by (eapply encl_le_mono; [|exact La]; lia).
destruct (add_step n one_e s b _ _ Hn O1 Os L1 Ls ltac:(lia) ltac:(lia) Eb) as (Ob & Lb & Hb').
specialize (Hb' _ _ H1 Hs).
assert (Lb' : encl_le (2 ^ 51) b) by (eapply encl_le_mono; [|exact Lb]; lia).
destruct (mul_step n a b p _ _ Hn Oa Ob La' Lb' ltac:(lia) ltac:(lia) Ep) as (Op & Lp & Hp).
specialize (Hp _ _ Ha Hb').
assert (Lp' : encl_le (2 ^ 53) p) by (eapply encl_le_mono; [|exact Lp]; lia).
assert (S1 : encl_small one_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact L1]).
assert (Ss : encl_small s) by (apply (encl_le_small (2 ^ 50)); [lia | exact Ls]).
assert (Sa : encl_small a) by (apply (encl_le_small (2 ^ 51)); [lia | exact La']).
assert (Sb : encl_small b) by (apply (encl_le_small (2 ^ 51)); [lia | exact Lb']).
assert (Sp : encl_small p) by (apply (encl_le_small (2 ^ 53)); [lia | exact Lp']).
pose proof (eps_pos n) as Ep0.
pose proof (SIN_bound rho) as Sb1.
pose proof (tre_sin_ge rho Hb) as S0.
pose proof (tre_cos_ge rho Hb) as C0.
pose proof (COS_bound rho) as Cb1.
pose proof (wid_nonneg n s Os) as Ws0.
(* [|s| <= 2], then [1 - s] and [1 + s]. *)
assert (Ms : (amax s <= 2)%R).
{ apply (amax_le n s 2 Os); unfold encl_has, wid, lo_R, hi_R in *; lra. }
pose proof (amax_nonneg s) as Ms0.
pose proof (encl_sub_width_amax n one_e s a Hn O1 Os S1 Ss Ea) as Wa.
pose proof (encl_sub_amax n one_e s a Hn O1 Os S1 Ss Ea) as Ma.
pose proof (encl_add_width_amax n one_e s b Hn O1 Os S1 Ss Eb) as Wb.
pose proof (encl_add_amax n one_e s b Hn O1 Os S1 Ss Eb) as Mb.
rewrite W1 in Wa, Wb. rewrite M1 in Wa, Ma, Wb, Mb.
assert (K1 : ((1 + amax s) * eps n <= 3 * (2 * B))%R) by (apply Rmult_le_compat; lra).
assert (K2 : ((1 + amax s) * (1 + eps n) <= 3 * (4 / 3))%R) by (apply Rmult_le_compat; lra).
assert (Wa' : (wid a <= 76 * B)%R) by lra.
assert (Wb' : (wid b <= 76 * B)%R) by lra.
assert (Ma' : (amax a <= 4)%R) by lra.
assert (Mb' : (amax b <= 4)%R) by lra.
(* The product [p]. *)
pose proof (amax_nonneg a). pose proof (amax_nonneg b).
pose proof (wid_nonneg n a Oa). pose proof (wid_nonneg n b Ob).
pose proof (encl_mul_width n a b p Hn Oa Ob Sa Sb Ep) as Wp.
pose proof (encl_mul_amax n a b p Hn Oa Ob Sa Sb Ep) as Mp.
assert (T1 : (wid a * amax b <= 76 * B * 4)%R) by (apply Rmult_le_compat; lra).
assert (T2 : (amax a * wid b <= 4 * (76 * B))%R) by (apply Rmult_le_compat; lra).
assert (T3 : (amax a * amax b <= 4 * 4)%R) by (apply Rmult_le_compat; lra).
assert (T4 : (amax a * amax b * eps n <= 4 * 4 * (2 * B))%R)
  by (apply Rmult_le_compat; try lra; apply Rmult_le_pos; lra).
assert (T5 : (amax a * amax b * (1 + eps n) <= 4 * 4 * (4 / 3))%R)
  by (apply Rmult_le_compat; try lra; apply Rmult_le_pos; lra).
assert (Wp' : (wid p <= 672 * B)%R) by lra.
destruct (amax_bounds p) as (_ & Hp2).
(* [p] holds [cos^2 ρ >= 4/9]. *)
assert (PC : ((1 - sin rho) * (1 + sin rho) = cos rho * cos rho)%R)
  by (pose proof (sin2_cos2 rho) as E; unfold Rsqr in E; lra).
rewrite PC in Hp.
assert (C49 : (2 / 3 * (2 / 3) <= cos rho * cos rho)%R) by (apply Rmult_le_compat; lra).
assert (Pl : (0 <= lo_R p)%R) by (unfold encl_has, wid, lo_R, hi_R in *; lra).
assert (Ph : (0 < hi_R p)%R) by (unfold encl_has, wid, lo_R, hi_R in *; lra).
destruct (sqrt_step n p c _ Hn Op Lp' ltac:(lia) (Rlt_le _ _ Ph) Ec) as (Oc & Lc & Hc).
specialize (Hc (cos rho * cos rho)%R ltac:(apply Rmult_le_pos; lra) Hp).
rewrite sqrt_square in Hc by lra.
split; [exact Oc|]. split; [eapply encl_le_mono; [|exact Lc]; lia|]. split; [exact Hc|].
(* The square root. *)
pose proof (encl_sqrt_width n p c Hn Op Sp Pl Ph Ec) as Wc.
pose proof (sqrt_pos (lo_R p)) as Q0.
assert (Q1 : (cos rho <= sqrt (hi_R p))%R).
{ rewrite <- (sqrt_square (cos rho)) by lra. apply sqrt_le_1_alt.
  unfold encl_has, hi_R in *. lra. }
assert (Q2 : (sqrt (hi_R p) <= 5)%R).
{ destruct (Rle_or_lt (sqrt (hi_R p)) 5) as [Q|Q]; [exact Q|exfalso].
  pose proof (sqrt_sqrt (hi_R p) (Rlt_le _ _ Ph)) as Q'.
  pose proof (Rmult_le_0_lt_compat 5 (sqrt (hi_R p)) 5 (sqrt (hi_R p))
    ltac:(lra) ltac:(lra) Q Q).
  lra. }
assert (D : (/ (sqrt (lo_R p) + sqrt (hi_R p)) <= 3 / 2)%R).
{ replace (3 / 2)%R with (/ (2 / 3))%R by field. apply Rinv_le_contravar; lra. }
assert (D0 : (0 <= / (sqrt (lo_R p) + sqrt (hi_R p)))%R)
  by (apply Rlt_le, Rinv_0_lt_compat; lra).
pose proof (wid_nonneg n p Op).
assert (T6 : (wid p * / (sqrt (lo_R p) + sqrt (hi_R p)) <= 672 * B * (3 / 2))%R)
  by (apply Rmult_le_compat; lra).
assert (T7 : (sqrt (hi_R p) * eps n <= 5 * (2 * B))%R) by (apply Rmult_le_compat; lra).
unfold Rdiv in Wc. lra.
Qed.

(** The quotient [s / c] for [k] even: [1 / lo c <= 2] gives
    [wid s / lo c <= 2 sin ρ S], and the other two terms of
    [encl_div_width] are at most [16400 sin ρ B <= 6 sin ρ S], for
    [amax s <= 2 sin ρ]; [cos ρ <= 1]. *)
Lemma trt_even_num :
  forall sg cg ws wc ms lc B S E,
  (0 <= sg)%R -> (0 < cg <= 1)%R -> (0 <= B)%R -> (1048576 * B <= S)%R ->
  (0 <= E <= 2 * B)%R -> (0 <= ws <= sg * S)%R -> (0 <= wc <= 2048 * B)%R ->
  (0 <= ms <= 2 * sg)%R -> (1 / 2 <= lc)%R ->
  (ws / lc + ms * wc / (lc * lc) + 2 * (ms / lc) * E <= sg / cg * (8 * S))%R.
Proof.
intros sg cg ws wc ms lc B S E Hs Hc HB HBS HE Hws Hwc Hms Hlc.
assert (U : (0 < / lc <= 2)%R).
{ split; [apply Rinv_0_lt_compat; lra|].
  replace 2%R with (/ (1 / 2))%R by field. apply Rinv_le_contravar; lra. }
assert (G : (1 <= / cg)%R) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra).
unfold Rdiv. rewrite Rinv_mult.
set (u := (/ lc)%R) in *. set (ic := (/ cg)%R) in *. clearbody u ic.
assert (T1 : (ws * u <= sg * S * 2)%R) by (apply Rmult_le_compat; lra).
assert (T2a : (ms * wc <= 2 * sg * (2048 * B))%R) by (apply Rmult_le_compat; lra).
assert (T2b : (u * u <= 2 * 2)%R) by (apply Rmult_le_compat; lra).
assert (T2 : (ms * wc * (u * u) <= 2 * sg * (2048 * B) * (2 * 2))%R)
  by (apply Rmult_le_compat; try lra; apply Rmult_le_pos; lra).
assert (T3a : (ms * u <= 2 * sg * 2)%R) by (apply Rmult_le_compat; lra).
assert (T3 : (ms * u * E <= 2 * sg * 2 * (2 * B))%R)
  by (apply Rmult_le_compat; try lra; apply Rmult_le_pos; lra).
assert (K : (sg * (1048576 * B) <= sg * S)%R) by (apply Rmult_le_compat_l; lra).
assert (KB : (0 <= sg * B)%R) by (apply Rmult_le_pos; lra).
assert (L : (sg * S * 1 <= sg * S * ic)%R)
  by (apply Rmult_le_compat_l; [apply Rmult_le_pos; lra | lra]).
lra.
Qed.

(** The quotient [c / s] for [k] odd, times [sin ρ]: with
    [q = sin ρ / lo s <= 2] and [wid s / sin ρ <= S], it is
    [wid c q + amax c (wid s / sin ρ) q^2 + 2 amax c q E], at most
    [2 wid c + 4 (cos ρ + wid c) S + 8 (cos ρ + wid c) B
    <= 4 cos ρ S + 24584 B <= 8 cos ρ S], as [cos ρ >= 2/3]. *)
Lemma trt_odd_num :
  forall sg cg ws wc mc ls B S E,
  (0 < sg)%R -> (2 / 3 <= cg <= 1)%R -> (0 <= B)%R -> (1048576 * B <= S)%R -> (S <= 1 / 2)%R ->
  (0 <= E <= 2 * B)%R -> (0 <= ws <= sg * S)%R -> (0 <= wc <= 2048 * B)%R ->
  (0 <= mc <= cg + wc)%R -> (sg / 2 <= ls)%R ->
  (wc / ls + mc * ws / (ls * ls) + 2 * (mc / ls) * E <= cg / sg * (8 * S))%R.
Proof.
intros sg cg ws wc mc ls B S E Hs Hc HB HBS HS HE Hws Hwc Hmc Hls.
assert (L0 : (0 < ls)%R) by lra.
assert (Q : (0 <= sg / ls <= 2)%R).
{ split; [apply Rlt_le, Rdiv_lt_0_compat; lra|].
  apply Rmult_le_reg_r with ls; [exact L0|].
  unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
assert (R : (0 <= ws / sg <= S)%R).
{ split; [apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]|].
  apply Rmult_le_reg_r with sg; [exact Hs|].
  unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
apply Rmult_le_reg_l with sg; [exact Hs|].
replace (sg * (cg / sg * (8 * S)))%R with (8 * (cg * S))%R
  by (field; apply Rgt_not_eq; lra).
replace (sg * (wc / ls + mc * ws / (ls * ls) + 2 * (mc / ls) * E))%R
  with (wc * (sg / ls) + mc * (ws / sg) * ((sg / ls) * (sg / ls)) + 2 * (mc * (sg / ls)) * E)%R
  by (field; split; apply Rgt_not_eq; lra).
set (q := (sg / ls)%R) in *. set (r := (ws / sg)%R) in *. clearbody q r.
assert (T1 : (wc * q <= wc * 2)%R) by (apply Rmult_le_compat_l; lra).
assert (T2a : (mc * r <= (cg + wc) * S)%R) by (apply Rmult_le_compat; lra).
assert (T2b : (q * q <= 2 * 2)%R) by (apply Rmult_le_compat; lra).
assert (T2 : (mc * r * (q * q) <= (cg + wc) * S * (2 * 2))%R)
  by (apply Rmult_le_compat; try lra; apply Rmult_le_pos; lra).
assert (T3a : (mc * q <= (cg + wc) * 2)%R) by (apply Rmult_le_compat; lra).
assert (T3 : (mc * q * E <= (cg + wc) * 2 * (2 * B))%R)
  by (apply Rmult_le_compat; try lra; apply Rmult_le_pos; lra).
assert (K1 : (wc * S <= wc * (1 / 2))%R) by (apply Rmult_le_compat_l; lra).
assert (K2 : (cg * B <= 1 * B)%R) by (apply Rmult_le_compat_r; lra).
assert (K3 : (wc * B <= wc * 1)%R) by (apply Rmult_le_compat_l; lra).
assert (K4 : (2 / 3 * S <= cg * S)%R) by (apply Rmult_le_compat_r; lra).
lra.
Qed.

(** ** The theorem *)

(** By the steps of [ev_tan_correct]: [s] holds [sin ρ] and is at most
    [sin ρ S] and [64 B] wide ([tre_series_sin]), for
    [B = 2^-min (dprec n) 3199] and [S = 2^63 B <= 1/2]; [c] holds
    [cos ρ >= 2/3] and is at most [2048 B] wide ([trt_cos_width]), so
    [lo c >= 1/2]. For [k] even, [s / c] is at most [8 S sin ρ / cos ρ]
    wide ([trt_even_num]); for [k] odd, [lo s > 0] ([tan_div_pos]) and
    [lo s >= sin ρ (1 - S) >= sin ρ / 2], so [c / s] is at most
    [8 S cos ρ / sin ρ] wide ([trt_odd_num]). That quotient is
    [|tan |x|| = |tan x|] ([tan_quad]), and [encl_neg] keeps the width. *)
Theorem ev_tan_width :
  forall x n a,
  level_ok n -> is_finite x = true -> DyadicTrig.ev_tan x n = Some a ->
  (wid a <= Rabs (tan (B2R x)) * bpow radix2 (66 - Z.min (dprec n) 3199))%R.
Proof.
intros x n a Hn Fx H. unfold DyadicTrig.ev_tan in H.
destruct (DyadicTrig.reduce n (fabs x)) as [[[quad neg] r]|] eqn:Er; [|discriminate H].
cbv beta iota zeta in H.
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate H].
destruct (DyadicTrig.series n r true) as [s|] eqn:Es; [|discriminate H].
destruct (Dyadic.encl_sub n one_e s) as [ea|] eqn:Ea; [|discriminate H].
destruct (Dyadic.encl_add n one_e s) as [eb|] eqn:Eb; [|discriminate H].
destruct (Dyadic.encl_mul n ea eb) as [p|] eqn:Ep; [|discriminate H].
destruct (Dyadic.encl_sqrt n p) as [c|] eqn:Ec; [|discriminate H].
cbv beta iota zeta in H.
destruct (if (quad mod 2 =? 1) then _ else _) as [v|] eqn:Ev in H; [|discriminate H].
cbv beta iota in H. injection H as <-.
pose proof (trg_fabs_finite x Fx) as Ft.
destruct (reduce_correct n (fabs x) quad neg r Hn Ft (trg_fabs_pos x) Er) as (Or & Lr & _).
destruct (tre_series_sin n (fabs x) quad neg r s Hn Ft (trg_fabs_pos x) Er Es)
  as (k & rho & Hk & Hr & Hb & Ht & Ws1 & Ws2).
destruct (series_correct n r true s (2 ^ 15) rho Hn Or Lr ltac:(lia) Hr ltac:(lra) Es)
  as (Os & Ls & Hs).
cbn [trig_fn] in Hs.
destruct (tan_div_pos x n quad neg r one_e s ea eb p c Hn Fx Er E1 Es Ea Eb Ep Ec) as (Ps & _).
(* The constants: [B = 2^-pm], [S = 2^(63 - pm) = 2^63 B <= 1/2],
   [eps n <= 2 B]. *)
set (pm := Z.min (dprec n) 3199) in *.
pose proof (dprec_bounds n Hn) as Dp.
assert (Pm : 64 <= pm <= dprec n) by (unfold pm; lia).
set (B := bpow radix2 (- pm)).
assert (B0 : (0 < B)%R) by apply bpow_gt_0.
assert (BS : bpow radix2 (63 - pm) = (9223372036854775808 * B)%R).
{ unfold B. replace (63 - pm) with (63 + - pm) by lia. rewrite bpow_plus. reflexivity. }
assert (B6 : bpow radix2 (6 - pm) = (64 * B)%R).
{ unfold B. replace (6 - pm) with (6 + - pm) by lia. rewrite bpow_plus. reflexivity. }
assert (B66 : bpow radix2 (66 - pm) = (8 * bpow radix2 (63 - pm))%R).
{ replace (66 - pm) with (3 + (63 - pm)) by lia. rewrite bpow_plus. reflexivity. }
assert (SS : (bpow radix2 (63 - pm) <= / 2)%R).
{ change (/ 2)%R with (bpow radix2 (-1)). apply bpow_le. lia. }
assert (HE : (eps n <= 2 * B)%R).
{ unfold eps, B. apply Rle_trans with (bpow radix2 (1 - pm)); [apply bpow_le; lia|].
  replace (1 - pm) with (1 + - pm) by lia. rewrite bpow_plus. apply Rle_refl. }
rewrite B66. rewrite B6 in Ws2.
set (S := bpow radix2 (63 - pm)) in *.
pose proof (eps_pos n) as E0.
assert (HB : (B <= / 1048576)%R) by lra.
assert (HBS : (1048576 * B <= S)%R) by lra.
(* [s] and [c]. *)
pose proof (tre_sin_ge rho Hb) as S0.
pose proof (tre_cos_ge rho Hb) as C0.
pose proof (COS_bound rho) as Cb1.
pose proof (wid_nonneg n s Os) as Ws0.
assert (SgS : (sin rho * S <= sin rho * (1 / 2))%R) by (apply Rmult_le_compat_l; lra).
destruct (trt_cos_width n one_e s ea eb p c rho B Hn (Rlt_le _ _ B0) HE HB E1 Os Ls Hs Hb Ws2
  Ea Eb Ep Ec) as (Oc & Lc & Hc & Wc).
pose proof (wid_nonneg n c Oc) as Wc0.
assert (Lc2 : (1 / 2 <= lo_R c)%R) by (unfold encl_has, wid, lo_R, hi_R in *; lra).
assert (Sc : encl_small c) by (apply (encl_le_small (2 ^ 54)); [lia | exact Lc]).
assert (Ss : encl_small s) by (apply (encl_le_small (2 ^ 50)); [lia | exact Ls]).
(* The quotient. *)
assert (Hv : encl_ok n v /\ encl_small v /\
  (wid v <= (if quad mod 2 =? 1 then cos rho / sin rho else sin rho / cos rho) * (8 * S))%R).
{ destruct (quad mod 2 =? 1) eqn:Q.
  - destruct (div_step n c s v _ _ Hn Oc Os Lc Ls ltac:(lia) ltac:(lia) Ev) as (Ov & Lv & _).
    split; [exact Ov|]. split; [eapply encl_le_small; [|exact Lv]; lia|].
    assert (Ps' : (0 < lo_R s)%R) by (apply Ps; apply Z.eqb_eq; exact Q).
    pose proof (encl_div_width n c s v Hn Oc Os Sc Ss Ps' Ev) as Wv.
    eapply Rle_trans; [exact Wv|].
    assert (Mc : (amax c <= cos rho + wid c)%R).
    { apply (amax_le n c _ Oc); unfold encl_has, wid, lo_R, hi_R in *; lra. }
    pose proof (amax_nonneg c).
    apply (trt_odd_num _ _ _ _ _ _ B S (eps n)); unfold encl_has, wid, lo_R, hi_R in *; lra.
  - destruct (div_step n s c v _ _ Hn Os Oc Ls Lc ltac:(lia) ltac:(lia) Ev) as (Ov & Lv & _).
    split; [exact Ov|]. split; [eapply encl_le_small; [|exact Lv]; lia|].
    pose proof (encl_div_width n s c v Hn Os Oc Ss Sc ltac:(lra) Ev) as Wv.
    eapply Rle_trans; [exact Wv|].
    assert (Ms : (amax s <= 2 * sin rho)%R).
    { apply (amax_le n s _ Os); unfold encl_has, wid, lo_R, hi_R in *; lra. }
    pose proof (amax_nonneg s).
    apply (trt_even_num _ _ _ _ _ _ B S (eps n)); lra. }
destruct Hv as (Ov & Sv & Wv).
(* [|tan x| = |tan |x||] is the quotient. *)
assert (W0 : (0 <= if quad mod 2 =? 1 then cos rho / sin rho else sin rho / cos rho)%R).
{ destruct (quad mod 2 =? 1) eqn:Q.
  - assert (Ps' : (0 < lo_R s)%R) by (apply Ps; apply Z.eqb_eq; exact Q).
    apply Rlt_le, Rdiv_lt_0_compat; unfold encl_has, lo_R in *; lra.
  - unfold Rdiv. apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]. }
rewrite trt_abs_tan, <- trg_fabs_R, Ht, (tan_quad k quad neg rho (trg_mod4 k quad Hk)).
rewrite Rabs_mult.
replace (Rabs (if xorb neg (quad mod 2 =? 1) then -1 else 1)) with 1%R
  by (destruct (xorb neg (quad mod 2 =? 1)); unfold Rabs; destruct (Rcase_abs _); lra).
rewrite Rmult_1_l, (Rabs_pos_eq _ W0).
destruct (xorb (xorb neg (quad mod 2 =? 1)) (lt x zero)); [|exact Wv].
rewrite (encl_neg_width n v Hn Ov Sv). exact Wv.
Qed.
