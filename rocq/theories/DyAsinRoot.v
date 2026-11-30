(** * The width of the root in [asin_parts] of the dyadic kernel

    [asin_parts] of [DyadicAtan] in [Model.v] takes, at an [f64] [t]
    with [0 <= t <= 1], [r = √((1 - t)(1 + t))] in enclosures:
    [a = 1 - t], [b = 1 + t], [p = a b] and [r = √p]. Each is a few
    [eps n] wide relative to the number it encloses, so [r] is at most
    [51/10 eps n] wide relative to [√(1 - t^2)] ([asin_root]). *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal AtanhSeries DyRound DyConv DyOps
  DyDriver DyGrow DyConst DyExpCore DyExp DyExpRules DyLogRules DyLogCore DyLogHyp AtanSeries
  AtanIdent DyConstPi DyAtanCore DyWidth DySeriesWidth.

Open Scope Z_scope.

(** ** Arithmetic *)

(** The bound of [encl_mul_width] on [p = a b], for [a] at most [u e]
    wide with [amax] at most [u (1 + e)], and [b] alike with [v]: it is
    [u v e (4 + 6 e + 2 e^2) <= 5 u v e]. *)
Lemma asr_mul :
  forall e u v wa wb ma mb,
  (0 < e <= / 1048576)%R -> (0 <= u)%R -> (0 <= v)%R ->
  (0 <= wa <= u * e)%R -> (0 <= wb <= v * e)%R ->
  (0 <= ma <= u * (1 + e))%R -> (0 <= mb <= v * (1 + e))%R ->
  (wa * mb + ma * wb + 2 * (ma * mb) * e <= 5 * (u * v) * e)%R.
Proof.
intros e u v wa wb ma mb He Hu Hv Ha Hb Hma Hmb.
assert (H1 : (wa * mb <= (u * e) * (v * (1 + e)))%R) by (apply Rmult_le_compat; lra).
assert (H2 : (ma * wb <= (u * (1 + e)) * (v * e))%R) by (apply Rmult_le_compat; lra).
assert (H3 : (ma * mb <= (u * (1 + e)) * (v * (1 + e)))%R) by (apply Rmult_le_compat; lra).
assert (H4 : (ma * mb * e <= (u * (1 + e)) * (v * (1 + e)) * e)%R)
  by (apply Rmult_le_compat_r; lra).
assert (Ee : (e * e <= e)%R) by nra.
assert (Huv : (0 <= u * v * e)%R) by (apply Rmult_le_pos; [apply Rmult_le_pos |]; lra).
assert (H5 : (0 <= u * v * e * (1 - 6 * e - 2 * (e * e)))%R) by (apply Rmult_le_pos; lra).
lra.
Qed.

(** The bound of [encl_sqrt_width] on [r = √p], for [p] holding [P] and
    at most [5 P e] wide: [lo p >= P (1 - 5 e)] and [hi p <= P (1 + 5 e)],
    so [√lo p >= R (1 - 5 e)] and [√hi p <= R (1 + 5 e)] with [R = √P],
    and the width of [p] over [√lo p + √hi p >= R (2 - 5 e)] is at most
    [26/10 R e]. *)
Lemma asr_sqrt :
  forall e P lp hp,
  (0 < e <= / 1048576)%R -> (0 <= P)%R -> (lp <= P <= hp)%R ->
  (hp - lp <= 5 * P * e)%R -> (0 < hp)%R ->
  (0 <= lp)%R /\
  ((hp - lp) / (sqrt lp + sqrt hp) + 2 * sqrt hp * e <= 51 / 10 * sqrt P * e)%R.
Proof.
intros e P lp hp He HP Hlh Hw Hh.
assert (HPe : (0 <= P * e)%R) by (apply Rmult_le_pos; lra).
assert (H5 : (5 * P * e <= P / 1000)%R).
{ assert (0 <= P * (/ 1048576 - e))%R by (apply Rmult_le_pos; lra). lra. }
assert (Hlp : (0 <= lp)%R) by lra.
split; [exact Hlp |].
assert (HP0 : (0 < P)%R) by lra.
set (R := sqrt P).
assert (HR : (R * R = P)%R) by (unfold R; apply sqrt_sqrt; lra).
assert (HR0 : (0 < R)%R) by (unfold R; apply sqrt_lt_R0; exact HP0).
assert (HA : (0 <= R * (1 - 5 * e))%R) by (apply Rmult_le_pos; lra).
assert (Hsl : (R * (1 - 5 * e) <= sqrt lp)%R).
{ rewrite <- (sqrt_square (R * (1 - 5 * e))) by exact HA.
  apply sqrt_le_1_alt.
  replace (R * (1 - 5 * e) * (R * (1 - 5 * e)))%R with (P * ((1 - 5 * e) * (1 - 5 * e)))%R
    by (rewrite <- HR; ring).
  assert (B : (0 <= P * e * (1 - 5 * e))%R) by (apply Rmult_le_pos; lra).
  lra. }
assert (Hsh : (sqrt hp <= R * (1 + 5 * e))%R).
{ assert (A : (0 <= R * (1 + 5 * e))%R) by (apply Rmult_le_pos; lra).
  rewrite <- (sqrt_square (R * (1 + 5 * e))) by exact A.
  apply sqrt_le_1_alt.
  replace (R * (1 + 5 * e) * (R * (1 + 5 * e)))%R with (P * ((1 + 5 * e) * (1 + 5 * e)))%R
    by (rewrite <- HR; ring).
  assert (B : (0 <= P * e * e)%R) by (apply Rmult_le_pos; lra).
  lra. }
assert (HsP : (R <= sqrt hp)%R) by (unfold R; apply sqrt_le_1_alt; lra).
assert (HD : (R * (1 - 5 * e) + R <= sqrt lp + sqrt hp)%R) by lra.
assert (HRe : (0 <= 26 / 10 * R * e)%R) by (apply Rmult_le_pos; [apply Rmult_le_pos |]; lra).
assert (Hq : ((hp - lp) / (sqrt lp + sqrt hp) <= 26 / 10 * R * e)%R).
{ apply sw_div_le; [lra |].
  assert (D1 : (26 / 10 * R * e * (R * (1 - 5 * e) + R) <=
                26 / 10 * R * e * (sqrt lp + sqrt hp))%R)
    by (apply Rmult_le_compat_l; [exact HRe | exact HD]).
  replace (26 / 10 * R * e * (R * (1 - 5 * e) + R))%R with (26 / 10 * P * e * (2 - 5 * e))%R
    in D1 by (rewrite <- HR; ring).
  assert (B : (0 <= P * e * (/ 5 - 13 * e))%R) by (apply Rmult_le_pos; lra).
  lra. }
assert (Hr : (2 * sqrt hp * e <= 2 * (R * (1 + 5 * e)) * e)%R)
  by (apply Rmult_le_compat_r; lra).
assert (B : (0 <= R * e * (/ 2 - 10 * e))%R)
  by (apply Rmult_le_pos; [apply Rmult_le_pos |]; lra).
lra.
Qed.

(** ** The root

    [x] and [1] are points, so [a = [RD(1 - t), RU(1 - t)]] and
    [b = [RD(1 + t), RU(1 + t)]] are at most [(1 - t) eps] and
    [(1 + t) eps] wide ([dround_width]), with bounds in
    [[0, (1 -+ t)(1 + eps)]]. Then [p = a b] is at most [5 P eps] wide
    with [P = (1 - t)(1 + t)] ([encl_mul_width], [asr_mul]), and [r = √p]
    at most [51/10 √P eps] ([encl_sqrt_width], [asr_sqrt]). At [hi p = 0]
    (so at [t = 1]) [r] is [[0, 0]] ([encl_sqrt_amax]). The exponents and
    the containment are those of [asin_parts_correct] of [DyAtanCore.v]. *)
Lemma asin_root :
  forall n t x one_e a b p r,
  level_ok n -> is_finite t = true -> (0 <= B2R t <= 1)%R ->
  Dyadic.encl_point n t = Some x -> Dyadic.encl_point n DyadicExp.one = Some one_e ->
  Dyadic.encl_sub n one_e x = Some a -> Dyadic.encl_add n one_e x = Some b ->
  Dyadic.encl_mul n a b = Some p -> Dyadic.encl_sqrt n p = Some r ->
  encl_ok n r /\ encl_le (2 ^ 20) r /\ encl_has r (sqrt (1 - B2R t * B2R t)) /\
  (0 <= lo_R r)%R /\ (wid r <= 51 / 10 * sqrt (1 - B2R t * B2R t) * eps n)%R.
Proof.
intros n t x one_e a b p r Hn Ft Ht01 Ex E1 Ea Eb Ep Er.
pose proof (sw_eps n Hn) as He.
replace (1 - B2R t * B2R t)%R with ((1 - B2R t) * (1 + B2R t))%R by ring.
(* The exponents and the containment, as in [asin_parts_correct]. *)
destruct (point_step n _ _ Hn Ex) as (Hx & HxE & Hxl & Hxh & _).
destruct (point_step n _ _ Hn E1) as (Ho & HoE & Hol & Hoh & _).
rewrite dexp_one_R in Hol, Hoh.
assert (Hxv : encl_has x (B2R t)) by (unfold encl_has; unfold lo_R, hi_R in Hxl, Hxh; lra).
assert (Ho1 : encl_has one_e 1) by (unfold encl_has; unfold lo_R, hi_R in Hol, Hoh; lra).
assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
destruct (sub_step n one_e x a _ _ Hn Ho Hx HoE HxE HE13 HE13 Ea) as (Ha & HaE & Hav).
destruct (add_step n one_e x b _ _ Hn Ho Hx HoE HxE HE13 HE13 Eb) as (Hb & HbE & Hbv).
assert (HaE' : encl_le (2 ^ 14) a) by (apply (encl_le_mono (Z.max (2 ^ 13) (2 ^ 13) + 2 ^ 13));
  [lia | exact HaE]).
assert (HbE' : encl_le (2 ^ 14) b) by (apply (encl_le_mono (Z.max (2 ^ 13) (2 ^ 13) + 2 ^ 13));
  [lia | exact HbE]).
assert (HE14 : 0 <= 2 ^ 14 <= 2 ^ 60) by lia.
destruct (mul_step n a b p _ _ Hn Ha Hb HaE' HbE' HE14 HE14 Ep) as (Hp & HpE & Hpv).
pose proof (Hpv _ _ (Hav _ _ Ho1 Hxv) (Hbv _ _ Ho1 Hxv)) as Hph.
assert (Hpp : (0 <= (1 - B2R t) * (1 + B2R t))%R) by (apply Rmult_le_pos; lra).
assert (Hph' : (lo_R p <= (1 - B2R t) * (1 + B2R t) <= hi_R p)%R) by exact Hph.
assert (Hp0 : (0 <= hi_R p)%R) by lra.
assert (HE15 : 0 <= 2 ^ 14 + 2 ^ 14 + 2 ^ 13 <= 2 ^ 60) by lia.
destruct (sqrt_step n p r _ Hn Hp HpE HE15 Hp0 Er) as (Hr & HrE & Hrv).
split; [exact Hr |]. split.
{ apply (encl_le_mono (2 ^ 14 + 2 ^ 14 + 2 ^ 13 + 2 ^ 13)); [lia | exact HrE]. }
split; [apply Hrv; [exact Hpp | exact Hph] |].
(* [encl_small] of the operands, for the width lemmas. *)
assert (So : encl_small one_e) by (apply (encl_le_small (2 ^ 13)); [lia | exact HoE]).
assert (Sx : encl_small x) by (apply (encl_le_small (2 ^ 13)); [lia | exact HxE]).
assert (Sa : encl_small a) by (apply (encl_le_small (2 ^ 14)); [lia | exact HaE']).
assert (Sb : encl_small b) by (apply (encl_le_small (2 ^ 14)); [lia | exact HbE']).
assert (Sp : encl_small p)
  by (apply (encl_le_small (2 ^ 14 + 2 ^ 14 + 2 ^ 13)); [lia | exact HpE]).
(* [lo r = RD(√(max lo p 0)) >= 0]. *)
assert (Hlr : (0 <= lo_R r)%R).
{ destruct (encl_sqrt_correct n p Hn Hp Sp Hp0) as (r' & Er' & _ & Vlo & _ & _).
  rewrite Er in Er'. injection Er' as <-.
  rewrite Vlo.
  pose proof (sqrt_pos (Rmax (lo_R p) 0)) as Sq.
  pose proof (dround_err n false (sqrt (Rmax (lo_R p) 0)) Hn) as D.
  rewrite (Rabs_pos_eq (sqrt (Rmax (lo_R p) 0))) in D by exact Sq.
  apply Rabs_le_inv in D.
  assert (0 <= sqrt (Rmax (lo_R p) 0) * (1 - eps n))%R by (apply Rmult_le_pos; lra).
  lra. }
split; [exact Hlr |].
(* [a = [RD(1 - t), RU(1 - t)]] and [b = [RD(1 + t), RU(1 + t)]]. *)
destruct (encl_sub_correct n one_e x Hn Ho Hx So Sx) as (a' & Ea' & _ & Hal & Hah & _).
rewrite Ea in Ea'. injection Ea' as <-.
destruct (encl_add_correct n one_e x Hn Ho Hx So Sx) as (b' & Eb' & _ & Hbl & Hbh & _).
rewrite Eb in Eb'. injection Eb' as <-.
rewrite Hol, Hxh in Hal. rewrite Hoh, Hxl in Hah.
rewrite Hol, Hxl in Hbl. rewrite Hoh, Hxh in Hbh.
set (T := B2R t) in *.
set (e := eps n) in *.
pose proof (dround_width n (1 - T) Hn) as Wa. pose proof (dround_bounds n (1 - T) Hn) as Ba.
pose proof (dround_width n (1 + T) Hn) as Wb. pose proof (dround_bounds n (1 + T) Hn) as Bb.
fold (eps n) in Wa, Wb. fold e in Wa, Wb.
rewrite Rabs_pos_eq in Wa by lra. rewrite Rabs_pos_eq in Wb by lra.
assert (Eu : (0 <= (1 - T) * e)%R) by (apply Rmult_le_pos; lra).
assert (Eu' : (0 <= (1 - T) * (1 - e))%R) by (apply Rmult_le_pos; lra).
assert (Ev : (0 <= (1 + T) * e)%R) by (apply Rmult_le_pos; lra).
assert (Ev' : (0 <= (1 + T) * (1 - e))%R) by (apply Rmult_le_pos; lra).
assert (Hwa : (0 <= wid a <= (1 - T) * e)%R)
  by (split; [apply (wid_nonneg n a Ha) | unfold wid; lra]).
assert (Hwb : (0 <= wid b <= (1 + T) * e)%R)
  by (split; [apply (wid_nonneg n b Hb) | unfold wid; lra]).
assert (Hma : (0 <= amax a <= (1 - T) * (1 + e))%R).
{ split; [apply amax_nonneg |]. apply (amax_le n a _ Ha); lra. }
assert (Hmb : (0 <= amax b <= (1 + T) * (1 + e))%R).
{ split; [apply amax_nonneg |]. apply (amax_le n b _ Hb); lra. }
(* [p = a b]. *)
pose proof (encl_mul_width n a b p Hn Ha Hb Sa Sb Ep) as Wp. fold e in Wp.
assert (Hu : (0 <= 1 - T)%R) by lra. assert (Hv : (0 <= 1 + T)%R) by lra.
pose proof (asr_mul e (1 - T) (1 + T) _ _ _ _ He Hu Hv Hwa Hwb Hma Hmb) as Wp'.
assert (Hwp : (hi_R p - lo_R p <= 5 * ((1 - T) * (1 + T)) * e)%R)
  by (change (hi_R p - lo_R p)%R with (wid p); lra).
(* [r = √p]. *)
destruct (Rle_lt_dec (hi_R p) 0) as [Hh | Hh].
- pose proof (encl_sqrt_amax n p r Hn Hp Sp Er) as Mr.
  replace (hi_R p) with 0%R in Mr by lra. rewrite sqrt_0, Rmult_0_l in Mr.
  destruct (amax_bounds r).
  pose proof (sqrt_pos ((1 - T) * (1 + T))).
  assert (0 <= 51 / 10 * sqrt ((1 - T) * (1 + T)) * e)%R
    by (apply Rmult_le_pos; [apply Rmult_le_pos |]; lra).
  unfold wid. lra.
- destruct (asr_sqrt e _ _ _ He Hpp Hph' Hwp Hh) as (Hlp & Hb').
  pose proof (encl_sqrt_width n p r Hn Hp Sp Hlp Hh Er) as Wr. fold e in Wr.
  unfold wid in Wr |- *. lra.
Qed.
