(** * Widths of the enclosures of exp, exp2 and exp10 in the dyadic kernel

    [ev_exp], [ev_exp2] and [ev_exp10] of [DyadicExp] in [Model.v] reduce
    [x] to [y = k ln 2 - x c] with [k] an integer and [c] 1, [ln 2]
    or [ln 10], take [e^-y] by [exp_neg], and scale it by [2^k]
    ([ev_exp_correct], [ev_exp2_correct] and [ev_exp10_correct] of
    [DyExp.v]). The reduction leaves [y] at most [2^(17 - dprec n)]
    wide, a bound in absolute terms that [exp_neg] turns into one
    relative to [e^-y], doubled by each of its up to 16 squarings
    ([exp_neg_width] of [DyExpCoreWidth.v]). So their enclosures at
    level [n] are at most [2^(22 - dprec n)] wide relative to [e^x],
    [2^x] and [10^x] ([ev_exp_width], [ev_exp2_width],
    [ev_exp10_width]). These bound the model's enclosures; they say
    nothing of which level passes a rounding test. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary ExpReal DyRound DyConv DyOps DyDriver
  DyGrow DyConst DyExpCore DyExpRules FastExp DyExp DyWidth DyWidthMore DyConstWidth
  DyExpCoreWidth TwoSum TwoProduct FastExpErr.

Open Scope Z_scope.

(** ** The reduction's integer *)

(** The literals [log2_e] and [log2_10]. *)
Lemma ew_log2_e :
  is_finite DyadicExp.log2_e = true /\
  B2R DyadicExp.log2_e = (6497320848556798 / 4503599627370496)%R.
Proof.
split; [vm_compute; reflexivity|].
rewrite <- SF2R_B2SF.
replace (B2SF DyadicExp.log2_e) with (SpecFloat.S754_finite false 6497320848556798 (-52))
  by (vm_compute; reflexivity).
unfold SF2R, F2R. cbn [Fnum Fexp SpecFloat.cond_Zopp].
change (bpow radix2 (-52)) with (/ 4503599627370496)%R.
lra.
Qed.

Lemma ew_log2_10 :
  is_finite DyadicExp.log2_10 = true /\
  B2R DyadicExp.log2_10 = (7480317065143153 / 2251799813685248)%R.
Proof.
split; [vm_compute; reflexivity|].
rewrite <- SF2R_B2SF.
replace (B2SF DyadicExp.log2_10) with (SpecFloat.S754_finite false 7480317065143153 (-51))
  by (vm_compute; reflexivity).
unfold SF2R, F2R. cbn [Fnum Fexp SpecFloat.cond_Zopp].
change (bpow radix2 (-51)) with (/ 2251799813685248)%R.
lra.
Qed.

(** [k = ceil (RN (x L))]: the product is finite, as [to_k] of an
    infinity is [None], and its ceiling is [k]. *)
Lemma ew_to_k :
  forall x L k,
  is_finite x = true -> is_finite L = true ->
  DyadicExp.to_k (fceil (mul x L)) = Some k ->
  (IZR k - 1 < RN (B2R x * B2R L) <= IZR k)%R /\ - 2048 <= k <= 2048.
Proof.
intros x L k Fx FL Hk.
destruct (to_k_bound _ _ Hk) as (Hkb & _).
assert (Fm : is_finite (mul x L) = true).
{ generalize (@Bmult_correct 53 1024 _ _ mode_NE x L).
  destruct (Rlt_bool _ _).
  - intros (_ & HF & _). unfold mul. rewrite HF, Fx, FL. reflexivity.
  - intros HO. exfalso. revert Hk HO. unfold mul.
    destruct (Bmult mode_NE x L) as [s|s| |s mx ex Hm]; intros Hk HO;
      cbn [B2SF binary_overflow overflow_to_inf] in HO; try discriminate HO.
    unfold fceil in Hk. cbn [Bnearbyint] in Hk.
    destruct s; vm_compute in Hk; discriminate Hk. }
assert (Fc : is_finite (fceil (mul x L)) = true).
{ unfold fceil. rewrite (proj1 (proj2 (Bnearbyint_correct 53 1024 _ mode_UP _))). exact Fm. }
pose proof (to_k_int _ k _ Fc (fceil_IZR _) Hk) as Hc.
rewrite fceil_IZR in Hc. apply eq_IZR in Hc.
rewrite (mul_B2R x L Fx FL Fm) in Hc.
pose proof (Zceil_ub (RN (B2R x * B2R L))) as U.
pose proof (Zceil_lb (RN (B2R x * B2R L))) as V.
rewrite Hc in U, V.
split; [lra | exact Hkb].
Qed.

(** For [exp]: [k ln 2 - x] is in [[-2^-20, ln 2 + 2^-20]], and
    [|x| <= 1500]. It is [ln 2 (k - RN (x L)) + ln 2 (RN (x L) - x L) +
    x (L ln 2 - 1)] for [L = log2_e], with [|L ln 2 - 1| <= 10^-10] by
    [ln2_bounds]. *)
Lemma ew_k_e :
  forall x k,
  is_finite x = true -> DyadicExp.to_k (fceil (mul x DyadicExp.log2_e)) = Some k ->
  (- / 1048576 <= IZR k * ln 2 - B2R x <= ln 2 + / 1048576)%R /\
  (Rabs (B2R x) <= 1500)%R /\ - 2048 <= k <= 2048.
Proof.
intros x k Fx Hk.
destruct ew_log2_e as (FL & VL).
destruct (ew_to_k x _ k Fx FL Hk) as (HM & Hkb).
pose proof (rn_err (B2R x * B2R DyadicExp.log2_e)) as Herr.
rewrite VL in HM, Herr.
revert HM Herr.
generalize (RN (B2R x * (6497320848556798 / 4503599627370496))) as M.
intros M HM Herr.
change (bpow radix2 (-53)) with (/ 9007199254740992)%R in Herr.
pose proof (bpow_le radix2 (-1075) (-53) ltac:(lia)) as B.
change (bpow radix2 (-53)) with (/ 9007199254740992)%R in B.
pose proof (bpow_gt_0 radix2 (-1075)) as B0.
revert Herr B B0. generalize (bpow radix2 (-1075)) as t. intros t Herr B B0.
assert (Hk2 : (-2048 <= IZR k <= 2048)%R) by (split; apply IZR_le; lia).
pose proof ln2_bounds as L2.
assert (HXL : (Rabs (B2R x * (6497320848556798 / 4503599627370496)) <= 2050)%R)
  by (revert Herr; split_Rabs; lra).
assert (HX : (Rabs (B2R x) <= 1500)%R) by (revert HXL; split_Rabs; lra).
assert (F1 : (0 <= ln 2 * (IZR k - M) <= ln 2 * 1)%R)
  by (split; [apply Rmult_le_pos | apply Rmult_le_compat_l]; lra).
assert (F2 : (Rabs (ln 2 * (M - B2R x * (6497320848556798 / 4503599627370496))) <=
  / 9007199254740992 * 2051)%R).
{ rewrite Rabs_mult, (Rabs_pos_eq (ln 2)) by lra.
  apply Rle_trans with (1 * Rabs (M - B2R x * (6497320848556798 / 4503599627370496)))%R;
    [apply Rmult_le_compat_r; [apply Rabs_pos | lra] | lra]. }
assert (F3 : (Rabs (B2R x * (ln 2 * (6497320848556798 / 4503599627370496) - 1)) <=
  1500 * / 10000000000)%R).
{ rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; [exact HX|].
  split_Rabs; lra. }
apply Rabs_le_inv in F2. apply Rabs_le_inv in F3.
split; [lra|]. split; [exact HX | exact Hkb].
Qed.

(** For [exp10]: [k ln 2 - x ln 10] is in [[-2^-20, ln 2 + 2^-20]], and
    [|x| <= 620], as for [exp], with [|L ln 2 - ln 10| <= 3 10^-10] for
    [L = log2_10] by [ln2_bounds] and [ln10_bounds]. *)
Lemma ew_k_10 :
  forall x k,
  is_finite x = true -> DyadicExp.to_k (fceil (mul x DyadicExp.log2_10)) = Some k ->
  (- / 1048576 <= IZR k * ln 2 - B2R x * ln 10 <= ln 2 + / 1048576)%R /\
  (Rabs (B2R x) <= 620)%R /\ - 2048 <= k <= 2048.
Proof.
intros x k Fx Hk.
destruct ew_log2_10 as (FL & VL).
destruct (ew_to_k x _ k Fx FL Hk) as (HM & Hkb).
pose proof (rn_err (B2R x * B2R DyadicExp.log2_10)) as Herr.
rewrite VL in HM, Herr.
revert HM Herr.
generalize (RN (B2R x * (7480317065143153 / 2251799813685248))) as M.
intros M HM Herr.
change (bpow radix2 (-53)) with (/ 9007199254740992)%R in Herr.
pose proof (bpow_le radix2 (-1075) (-53) ltac:(lia)) as B.
change (bpow radix2 (-53)) with (/ 9007199254740992)%R in B.
pose proof (bpow_gt_0 radix2 (-1075)) as B0.
revert Herr B B0. generalize (bpow radix2 (-1075)) as t. intros t Herr B B0.
assert (Hk2 : (-2048 <= IZR k <= 2048)%R) by (split; apply IZR_le; lia).
pose proof ln2_bounds as L2. pose proof ln10_bounds as L10.
assert (HXL : (Rabs (B2R x * (7480317065143153 / 2251799813685248)) <= 2050)%R)
  by (revert Herr; split_Rabs; lra).
assert (HX : (Rabs (B2R x) <= 620)%R) by (revert HXL; split_Rabs; lra).
assert (F1 : (0 <= ln 2 * (IZR k - M) <= ln 2 * 1)%R)
  by (split; [apply Rmult_le_pos | apply Rmult_le_compat_l]; lra).
assert (F2 : (Rabs (ln 2 * (M - B2R x * (7480317065143153 / 2251799813685248))) <=
  / 9007199254740992 * 2051)%R).
{ rewrite Rabs_mult, (Rabs_pos_eq (ln 2)) by lra.
  apply Rle_trans with (1 * Rabs (M - B2R x * (7480317065143153 / 2251799813685248)))%R;
    [apply Rmult_le_compat_r; [apply Rabs_pos | lra] | lra]. }
assert (F3 : (Rabs (B2R x * (ln 2 * (7480317065143153 / 2251799813685248) - ln 10)) <=
  620 * (3 / 10000000000))%R).
{ rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; [exact HX|].
  split_Rabs; lra. }
apply Rabs_le_inv in F2. apply Rabs_le_inv in F3.
split; [lra|]. split; [exact HX | exact Hkb].
Qed.

(** ** [scaled] *)

Lemma ew_exp_le : forall a b, (a <= b)%R -> (exp a <= exp b)%R.
Proof.
intros a b H. destruct (Rle_lt_or_eq_dec a b H) as [L|<-].
- apply Rlt_le, exp_increasing, L.
- apply Rle_refl.
Qed.

(** The point [[h, h]]. *)
Lemma ew_hh :
  forall h,
  wid {| Dyadic.en_lo := h; Dyadic.en_hi := h |} = 0%R /\
  amax {| Dyadic.en_lo := h; Dyadic.en_hi := h |} = Rabs (Dyadic.dy_R h) /\
  lo_R {| Dyadic.en_lo := h; Dyadic.en_hi := h |} = Dyadic.dy_R h.
Proof.
intros h. unfold wid, amax, lo_R, hi_R; cbn [Dyadic.en_lo Dyadic.en_hi].
split; [ring|]. split; [apply Rmax_left, Rle_refl | reflexivity].
Qed.

(** The heads [h] of ln 2 and ln 10 are within [2^(12 - dprec n)] and
    [2^(55 - dprec n)] of them ([ln2_width], [ln10_width]). *)
Lemma ew_ln2_h :
  forall n h l,
  level_ok n -> DyadicConsts.ln2 n = Some (h, l) -> (69 / 100 <= Dyadic.dy_R h <= 7 / 10)%R.
Proof.
intros n h l Hn El.
destruct (ln2_correct n h l Hn El) as (_ & _ & _ & _ & Hhl).
destruct (ln2_width n h l Hn El) as (_ & Al).
destruct (amax_bounds l) as (A1 & A2).
pose proof (eps_le n Hn) as He. pose proof ln2_bounds.
rewrite bpow_eps in Al. change (bpow radix2 (12 - 1)) with 2048%R in Al.
change (bpow radix2 (-63)) with (/ 9223372036854775808)%R in He.
unfold encl_has, lo_R, hi_R in *. lra.
Qed.

Lemma ew_ln10_h :
  forall n h l,
  level_ok n -> DyadicConsts.ln10 n = Some (h, l) -> (23 / 10 <= Dyadic.dy_R h <= 231 / 100)%R.
Proof.
intros n h l Hn El.
destruct (ln10_correct n h l Hn El) as (_ & _ & _ & _ & Hhl).
destruct (ln10_width n h l Hn El) as (_ & Al).
destruct (amax_bounds l) as (A1 & A2).
pose proof (eps_le n Hn) as He. pose proof ln10_bounds.
rewrite bpow_eps in Al. change (bpow radix2 (55 - 1)) with 18014398509481984%R in Al.
change (bpow radix2 (-63)) with (/ 9223372036854775808)%R in He.
unfold encl_has, lo_R, hi_R in *. lra.
Qed.

(** The end of [scaled], from the check of [y] on: [exp_neg_width], then
    the exact shift by [k], with [e^-hi y <= e^-yv]. *)
Lemma ew_scaled_tail :
  forall n y k c E yv,
  level_ok n -> encl_ok n y -> encl_le E y -> 0 <= E <= 2 ^ 21 -> encl_has y yv ->
  - 2 ^ 20 <= k <= 2 ^ 20 -> (hi_R y <= 7 / 10)%R -> (wid y <= bpow radix2 (19 - dprec n))%R ->
  (let* two_d := Dyadic.from_f64 n DyadicExp.two in
   if DyadicExp.dy_lt n (Dyadic.en_lo y) (Dyadic.dy_zero n)
      || DyadicExp.dy_gt n (Dyadic.en_hi y) two_d then None else
   let* e := DyadicExp.exp_neg n y in
   Dyadic.encl_shl n e k) = Some c ->
  (wid c <= 3 * bpow radix2 (20 - dprec n) * (bpow radix2 k * exp (- yv)))%R.
Proof.
intros n y k c E yv Hn Hy HE HE0 Hyv Hk Hhi Hw H.
destruct (Dyadic.from_f64 n DyadicExp.two) as [two_d|] eqn:Et; [|discriminate H].
cbv beta iota in H.
destruct (DyadicExp.dy_lt n (Dyadic.en_lo y) (Dyadic.dy_zero n)) eqn:L1;
  cbn [orb] in H; [discriminate H|].
destruct (DyadicExp.dy_gt n (Dyadic.en_hi y) two_d) eqn:L2; cbn [orb] in H; [discriminate H|].
destruct (DyadicExp.exp_neg n y) as [e|] eqn:Ee; [|discriminate H].
destruct (dy_zero_ok n) as (Oz & Vz & _).
assert (Hlo : (0 <= lo_R y)%R).
{ destruct Hy as (Olo & _ & _).
  unfold DyadicExp.dy_lt in L1. rewrite (cmp_correct n _ _ Hn Olo Oz), Vz in L1.
  unfold lo_R. destruct (Rcompare_spec (Dyadic.dy_R (Dyadic.en_lo y)) 0);
    [discriminate L1 | lra | lra]. }
pose proof (eps_le n Hn) as He. pose proof (eps_pos n) as He0.
change (bpow radix2 (-63)) with (/ 9223372036854775808)%R in He.
rewrite bpow_eps in Hw. change (bpow radix2 (19 - 1)) with 262144%R in Hw.
assert (Hw' : (wid y <= / 1024)%R) by lra.
assert (Hyv02 : (0 <= yv <= 2)%R) by (unfold encl_has, lo_R, hi_R in *; lra).
destruct (exp_neg_correct n y e E yv Hn Hy HE ltac:(lia) Hyv Hyv02 Ee) as (Oe & Le & _).
pose proof (exp_neg_width n y e E Hn Hy HE ltac:(lia) Hlo Hhi Hw' Ee) as We.
assert (Se : encl_small e) by (apply (encl_le_small (2 ^ 25 * (E + 2 ^ 16))); [lia | exact Le]).
rewrite (encl_shl_width n e k c Hn Oe Se ltac:(lia) H).
rewrite !bpow_eps in We |- *.
change (bpow radix2 (21 - 1)) with 1048576%R in We.
change (bpow radix2 (20 - 1)) with 524288%R.
pose proof (wid_nonneg n y Hy).
apply Rle_trans with (3 * (524288 * eps n) * exp (- yv) * bpow radix2 k)%R; [|right; ring].
apply Rmult_le_compat_r; [apply bpow_ge_0|].
apply Rle_trans with (1 := We).
apply Rmult_le_compat; [lra | apply Rlt_le, exp_pos | lra |].
apply ew_exp_le. unfold encl_has, hi_R in *. lra.
Qed.

(** [scaled] at a [y] that holds [yv] in [[-2^-20, ln 2 + 2^-20]], at
    most [2^(17 - dprec n)] wide: the branch [y + ln 2] at [lo y < 0]
    adds at most [15 eps] to the width, and both branches have
    [hi y' <= 7/10]. *)
Lemma ew_scaled_width :
  forall n y k h l c E yv,
  level_ok n -> encl_ok n y -> encl_le E y -> 0 <= E <= 2 ^ 20 ->
  DyadicConsts.ln2 n = Some (h, l) -> - 2 ^ 14 <= k <= 2 ^ 14 -> encl_has y yv ->
  (- / 1048576 <= yv <= ln 2 + / 1048576)%R -> (wid y <= bpow radix2 (17 - dprec n))%R ->
  DyadicExp.scaled n y k h l = Some c ->
  (wid c <= 3 * bpow radix2 (20 - dprec n) * (bpow radix2 k * exp (- yv)))%R.
Proof.
intros n y k h l c E yv Hn Hy HEy HE El Hk Hyv Hyb Hw H.
destruct (ln2_correct n h l Hn El) as (Hh & Heh & Hl & HEl & Hhl).
destruct (ln2_width n h l Hn El) as (Wl & Al).
pose proof (ew_ln2_h n h l Hn El) as Vh.
pose proof (eps_le n Hn) as He. pose proof (eps_pos n) as He0.
change (bpow radix2 (-63)) with (/ 9223372036854775808)%R in He.
pose proof ln2_bounds as L2.
assert (Hw19 : (wid y <= bpow radix2 (19 - dprec n))%R).
{ rewrite bpow_eps in Hw |- *.
  change (bpow radix2 (17 - 1)) with 65536%R in Hw.
  change (bpow radix2 (19 - 1)) with 262144%R. lra. }
assert (Hw16 : (wid y <= 65536 * eps n)%R).
{ rewrite bpow_eps in Hw. change (bpow radix2 (17 - 1)) with 65536%R in Hw. exact Hw. }
pose proof (wid_nonneg n y Hy) as Wy0.
unfold DyadicExp.scaled in H.
destruct (DyadicExp.dy_lt n (Dyadic.en_lo y) (Dyadic.dy_zero n)) eqn:Lt0.
- (* [y < 0]: [y + ln 2] and [k + 1]. *)
  destruct (Dyadic.encl_add n y {| Dyadic.en_lo := h; Dyadic.en_hi := h |}) as [y1|] eqn:E1;
    [|discriminate H].
  destruct (Dyadic.encl_add n y1 l) as [y2|] eqn:E2; [|discriminate H].
  cbv beta iota in H.
  destruct (hh_correct n h (2 ^ 14) Hh ltac:(lia)) as (Ohh & Lhh & Hhh).
  destruct (add_step n y _ y1 E _ Hn Hy Ohh HEy Lhh ltac:(lia) ltac:(lia) E1)
    as (O1 & L1 & H1).
  destruct (add_step n y1 l y2 _ _ Hn O1 Hl L1 HEl ltac:(lia) ltac:(lia) E2)
    as (O2 & L2' & H2).
  specialize (H2 _ _ (H1 _ _ Hyv Hhh) Hhl).
  replace (yv + Dyadic.dy_R h + (ln 2 - Dyadic.dy_R h))%R with (yv + ln 2)%R in H2 by ring.
  assert (Hlo : (lo_R y < 0)%R).
  { destruct Hy as (Olo & _ & _). destruct (dy_zero_ok n) as (Oz & Vz & _).
    unfold DyadicExp.dy_lt in Lt0. rewrite (cmp_correct n _ _ Hn Olo Oz), Vz in Lt0.
    unfold lo_R. destruct (Rcompare_spec (Dyadic.dy_R (Dyadic.en_lo y)) 0);
      [lra | discriminate Lt0 | discriminate Lt0]. }
  assert (Sy : encl_small y) by (apply (encl_le_small E); [lia | exact HEy]).
  assert (Shh : encl_small {| Dyadic.en_lo := h; Dyadic.en_hi := h |})
    by (apply (encl_le_small (2 ^ 14)); [lia | exact Lhh]).
  assert (S1 : encl_small y1) by (eapply encl_le_small; [| exact L1]; lia).
  assert (Sl : encl_small l) by (apply (encl_le_small (2 ^ 14)); [lia | exact HEl]).
  destruct (ew_hh h) as (Whh & Ahh & _).
  pose proof (encl_add_width_amax n _ _ y1 Hn Hy Ohh Sy Shh E1) as W1.
  pose proof (encl_add_amax n _ _ y1 Hn Hy Ohh Sy Shh E1) as A1.
  pose proof (encl_add_width_amax n _ _ y2 Hn O1 Hl S1 Sl E2) as W2.
  rewrite Whh, Ahh in W1. rewrite Ahh in A1.
  rewrite Rabs_pos_eq in W1, A1 by lra.
  (* [|y| <= 1], as [yv >= -2^-20] and [hi y < wid y]. *)
  assert (Ay : (amax y <= 1)%R).
  { apply (amax_le n y 1 Hy); unfold wid, encl_has, lo_R, hi_R in *; lra. }
  assert (Ay1 : (amax y1 <= 3)%R).
  { apply Rle_trans with (1 := A1).
    apply Rle_trans with (2 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra]. }
  rewrite bpow_eps in Wl, Al.
  change (bpow radix2 (-40 - 1)) with (/ 2199023255552)%R in Wl.
  change (bpow radix2 (12 - 1)) with 2048%R in Al.
  pose proof (Rmult_le_compat_r (eps n) _ _ (Rlt_le _ _ He0) Ay) as Ay'.
  pose proof (Rmult_le_compat_r (eps n) _ _ (Rlt_le _ _ He0) Ay1) as Ay1'.
  assert (Al' : (amax l * eps n <= 1 * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (Vh' : (Dyadic.dy_R h * eps n <= 1 * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  pose proof (wid_nonneg n l Hl).
  assert (Wy2 : (wid y2 <= wid y + 15 * eps n)%R) by lra.
  assert (Hy2 : (hi_R y2 <= 7 / 10)%R)
    by (unfold wid, encl_has, lo_R, hi_R in *; lra).
  assert (Hw2 : (wid y2 <= bpow radix2 (19 - dprec n))%R).
  { rewrite bpow_eps. change (bpow radix2 (19 - 1)) with 262144%R. lra. }
  assert (Ly2 : encl_le (2 ^ 21) y2) by (eapply encl_le_mono; [| exact L2']; lia).
  pose proof (ew_scaled_tail n y2 (k + 1) c _ _ Hn O2 Ly2 ltac:(lia) H2 ltac:(lia) Hy2 Hw2 H)
    as Hc.
  replace (bpow radix2 (k + 1) * exp (- (yv + ln 2)))%R
    with (bpow radix2 k * exp (- yv))%R in Hc; [exact Hc|].
  rewrite bpow_plus, Ropp_plus_distr, exp_plus, (exp_Ropp (ln 2)), exp_ln by lra.
  change (bpow radix2 1) with 2%R. field.
- assert (Hhi : (hi_R y <= 7 / 10)%R).
  { unfold wid, encl_has, lo_R, hi_R in *. lra. }
  assert (L : encl_le (2 ^ 21) y) by (apply (encl_le_mono E); [lia | exact HEy]).
  exact (ew_scaled_tail n y k c _ yv Hn Hy L ltac:(lia) Hyv ltac:(lia) Hhi Hw19 H).
Qed.

(** ** The reductions *)

(** [k h] for the head [h] of ln 2 and [|k| <= 2048]: one rounding of
    at most [1434]. *)
Lemma ew_mul_int_h :
  forall n h l k a,
  level_ok n -> DyadicConsts.ln2 n = Some (h, l) -> - 2048 <= k <= 2048 ->
  DyadicExp.mul_int n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} k = Some a ->
  (wid a <= 1434 * eps n)%R /\ (amax a <= 1435)%R.
Proof.
intros n h l k a Hn El Hk Ea.
destruct (ln2_correct n h l Hn El) as (Hh & Heh & _).
destruct (hh_correct n h (2 ^ 13) Hh Heh) as (Ohh & Lhh & _).
pose proof (ew_ln2_h n h l Hn El) as Vh.
pose proof (eps_le n Hn) as He. pose proof (eps_pos n) as He0.
change (bpow radix2 (-63)) with (/ 9223372036854775808)%R in He.
destruct (ew_hh h) as (Whh & _ & Lohh).
assert (Shh : encl_small {| Dyadic.en_lo := h; Dyadic.en_hi := h |})
  by (apply (encl_le_small (2 ^ 13)); [lia | exact Lhh]).
destruct (mul_int_point_width n _ k a Hn Ohh Shh ltac:(lia) Whh Ea) as (Wa & Aa).
rewrite Lohh in Wa, Aa.
assert (HKr : (Rabs (IZR k) <= 2048)%R)
  by (rewrite <- abs_IZR; apply IZR_le; lia).
assert (Hhk : (Rabs (Dyadic.dy_R h * IZR k) <= 1434)%R).
{ rewrite Rabs_mult. apply Rle_trans with (7 / 10 * 2048)%R; [|lra].
  apply Rmult_le_compat; try apply Rabs_pos; [rewrite Rabs_pos_eq; lra | exact HKr]. }
split.
- apply Rle_trans with (1 := Wa). apply Rmult_le_compat_r; lra.
- apply Rle_trans with (1 := Aa).
  apply Rle_trans with (1434 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra].
Qed.

(** [k l] for the rest [l] of ln 2: below [eps n] wide and [1] in
    magnitude. *)
Lemma ew_mul_int_l :
  forall n h l k c,
  level_ok n -> DyadicConsts.ln2 n = Some (h, l) -> - 2048 <= k <= 2048 ->
  DyadicExp.mul_int n l k = Some c ->
  (wid c <= eps n)%R /\ (amax c <= 1)%R.
Proof.
intros n h l k c Hn El Hk Ec.
destruct (ln2_correct n h l Hn El) as (_ & _ & Hl & HEl & _).
destruct (ln2_width n h l Hn El) as (Wl & Al).
pose proof (eps_le n Hn) as He. pose proof (eps_pos n) as He0.
change (bpow radix2 (-63)) with (/ 9223372036854775808)%R in He.
rewrite bpow_eps in Wl, Al.
change (bpow radix2 (-40 - 1)) with (/ 2199023255552)%R in Wl.
change (bpow radix2 (12 - 1)) with 2048%R in Al.
destruct (mul_int_width n l k c _ Hn Hl HEl ltac:(lia) ltac:(lia) Ec) as (Wc & Ac).
pose proof (wid_nonneg n l Hl) as Wl0. pose proof (amax_nonneg l) as Al0.
assert (HKr : (Rabs (IZR k) <= 2048)%R)
  by (rewrite <- abs_IZR; apply IZR_le; lia).
assert (K0 : (Rabs (IZR k) * wid l <= 2048 * (/ 2199023255552 * eps n))%R)
  by (apply Rmult_le_compat; try apply Rabs_pos; lra).
assert (K1 : (Rabs (IZR k) * amax l <= / 1024)%R).
{ apply Rle_trans with (2048 * (2048 * eps n))%R; [|lra].
  apply Rmult_le_compat; try apply Rabs_pos; lra. }
pose proof (Rmult_le_compat_r (eps n) _ _ (Rlt_le _ _ He0) K1) as K2.
split; [lra|].
apply Rle_trans with (1 := Ac).
apply Rle_trans with (/ 1024 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra].
Qed.

(** [mul_f64 a x] is [|x| a], negated for [x < 0]. *)
Lemma ew_mul_f64_width :
  forall n a x c E,
  level_ok n -> encl_ok n a -> encl_le E a -> 0 <= E <= 2 ^ 59 ->
  DyadicExp.mul_f64 n a x = Some c ->
  (wid c <= Rabs (B2R x) * wid a + 2 * (Rabs (B2R x) * amax a) * eps n)%R /\
  (amax c <= Rabs (B2R x) * amax a * (1 + eps n))%R.
Proof.
intros n a x c E Hn Ha HE HE0 H. unfold DyadicExp.mul_f64 in H.
destruct (Dyadic.encl_point n (fabs x)) as [px|] eqn:Hpx; [|discriminate H].
destruct (Dyadic.encl_mul n px a) as [p|] eqn:Hp; [|discriminate H].
injection H as <-.
destruct (point_step n (fabs x) px Hn Hpx) as (Opx & Lpx & _ & _ & Fpx).
pose proof (encl_point_width n _ px Hn Fpx Hpx) as Wpx.
pose proof (encl_point_amax n _ px Hn Fpx Hpx) as Apx.
rewrite B2R_Babs, Rabs_Rabsolu in Apx.
destruct (mul_step n px a p (2 ^ 13) E Hn Opx Ha Lpx HE ltac:(lia) ltac:(lia) Hp)
  as (Op & Lp & _).
assert (Spx : encl_small px) by (apply (encl_le_small (2 ^ 13)); [lia | exact Lpx]).
assert (Sa : encl_small a) by (apply (encl_le_small E); [lia | exact HE]).
assert (Sp : encl_small p) by (eapply encl_le_small; [| exact Lp]; lia).
pose proof (encl_mul_width n px a p Hn Opx Ha Spx Sa Hp) as Wp.
pose proof (encl_mul_amax n px a p Hn Opx Ha Spx Sa Hp) as Ap.
rewrite Wpx, Apx in Wp. rewrite Apx in Ap.
destruct (lt x zero).
- rewrite (encl_neg_width n p Hn Op Sp), (encl_neg_amax n p Hn Op Sp).
  split; [lra | exact Ap].
- split; [lra | exact Ap].
Qed.

(** [exp_encl], which [ev_exp], [ev_cosh], [ev_sinh] and [ev_tanh] call. *)
Lemma exp_encl_width :
  forall n x c,
  level_ok n -> DyadicExp.exp_encl n x = Some c ->
  (wid c <= 3 * bpow radix2 (20 - dprec n) * exp (B2R x))%R.
Proof.
intros n x c Hn H. unfold DyadicExp.exp_encl in H.
destruct (DyadicExp.to_k (fceil (mul x DyadicExp.log2_e))) as [k|] eqn:Ek; [|discriminate H].
destruct (DyadicConsts.ln2 n) as [[h l]|] eqn:El; [|discriminate H].
destruct (DyadicExp.mul_int n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} k) as [a|] eqn:Ea;
  [|discriminate H].
destruct (Dyadic.encl_point n x) as [px|] eqn:Ep; [|discriminate H].
destruct (Dyadic.encl_sub n a px) as [b|] eqn:Eb; [|discriminate H].
destruct (DyadicExp.mul_int n l k) as [c'|] eqn:Ec; [|discriminate H].
destruct (Dyadic.encl_add n b c') as [y|] eqn:Ey; [|discriminate H].
cbv beta iota in H.
destruct (point_step n x px Hn Ep) as (Op & Lp & _ & _ & Fx).
destruct (ew_k_e x k Fx Ek) as (Hyv & HX & Hk).
destruct (ln2_correct n h l Hn El) as (Hh & Heh & Hl & HEl & Hhl).
destruct (hh_correct n h (2 ^ 13) Hh Heh) as (Ohh & Lhh & Hhh).
destruct (mul_int_step n _ k a _ Hn Ohh Lhh ltac:(lia) Hk Ea) as (Oa & La & Ha).
destruct (point_has n x px Hn Ep) as (_ & _ & Hp).
destruct (sub_step n a px b _ _ Hn Oa Op La Lp ltac:(lia) ltac:(lia) Eb) as (Ob & Lb & Hb).
destruct (mul_int_step n l k c' _ Hn Hl HEl ltac:(lia) Hk Ec) as (Oc & Lc & Hc).
destruct (add_step n b c' y _ _ Hn Ob Oc Lb Lc ltac:(lia) ltac:(lia) Ey) as (Oy & Ly & Hy).
(* [y] holds [k ln 2 - x]. *)
specialize (Hy _ _ (Hb _ _ (Ha _ Hhh) Hp) (Hc _ Hhl)).
replace (Dyadic.dy_R h * IZR k - B2R x + (ln 2 - Dyadic.dy_R h) * IZR k)%R
  with (IZR k * ln 2 - B2R x)%R in Hy by ring.
(* Its width: [wid b <= 7304 eps] and [wid y <= 13179 eps]. *)
pose proof (eps_pos n) as He0.
destruct (ew_mul_int_h n h l k a Hn El Hk Ea) as (Wa & Aa).
destruct (ew_mul_int_l n h l k c' Hn El Hk Ec) as (Wc & Ac).
pose proof (encl_point_width n x px Hn Fx Ep) as Wp.
pose proof (encl_point_amax n x px Hn Fx Ep) as Ap.
assert (Sa : encl_small a) by (eapply encl_le_small; [| exact La]; lia).
assert (Sp : encl_small px) by (apply (encl_le_small (2 ^ 13)); [lia | exact Lp]).
assert (Sb : encl_small b) by (eapply encl_le_small; [| exact Lb]; lia).
assert (Sc : encl_small c') by (eapply encl_le_small; [| exact Lc]; lia).
pose proof (encl_sub_width_amax n a px b Hn Oa Op Sa Sp Eb) as Wb.
pose proof (encl_sub_amax n a px b Hn Oa Op Sa Sp Eb) as Ab.
rewrite Wp, Ap in Wb. rewrite Ap in Ab.
assert (Wb' : (wid b <= 7304 * eps n)%R).
{ assert ((amax a + Rabs (B2R x)) * eps n <= 2935 * eps n)%R
    by (apply Rmult_le_compat_r; lra).
  lra. }
assert (Ab' : (amax b <= 2936)%R).
{ pose proof (eps_le n Hn) as He.
  change (bpow radix2 (-63)) with (/ 9223372036854775808)%R in He.
  apply Rle_trans with (1 := Ab).
  apply Rle_trans with (2935 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra]. }
pose proof (encl_add_width_amax n b c' y Hn Ob Oc Sb Sc Ey) as Wy.
assert ((amax b + amax c') * eps n <= 2937 * eps n)%R by (apply Rmult_le_compat_r; lra).
assert (Wy' : (wid y <= bpow radix2 (17 - dprec n))%R).
{ rewrite bpow_eps. change (bpow radix2 (17 - 1)) with 65536%R. lra. }
pose proof (ew_scaled_width n y k h l c _ _ Hn Oy Ly ltac:(lia) El ltac:(lia) Hy Hyv Wy' H)
  as W.
rewrite (bpow_exp2 k), <- exp_plus in W.
replace (IZR k * ln 2 + - (IZR k * ln 2 - B2R x))%R with (B2R x) in W by ring.
exact W.
Qed.

(** The last step of each [Eval]: [3 2^20 <= 2^22]. *)
Lemma ew_final :
  forall n w r,
  (0 < r)%R -> (w <= 3 * bpow radix2 (20 - dprec n) * r)%R ->
  (w <= Rabs r * bpow radix2 (22 - dprec n))%R.
Proof.
intros n w r Hr H. rewrite Rabs_pos_eq by lra.
replace (22 - dprec n) with (2 + (20 - dprec n)) by lia. rewrite bpow_plus.
change (bpow radix2 2) with 4%R.
pose proof (Rmult_le_pos _ _ (bpow_ge_0 radix2 (20 - dprec n)) (Rlt_le _ _ Hr)).
lra.
Qed.

Theorem ev_exp_width :
  forall x n a,
  level_ok n -> is_finite x = true -> DyadicExp.ev_exp x n = Some a ->
  (wid a <= Rabs (exp (B2R x)) * bpow radix2 (22 - dprec n))%R.
Proof.
intros x n a Hn _ H. unfold DyadicExp.ev_exp in H.
exact (ew_final n _ _ (exp_pos _) (exp_encl_width n x a Hn H)).
Qed.

(** [y = (ceil x - x) ln 2], with [ceil x - x] rounded once. *)
Theorem ev_exp2_width :
  forall x n a,
  level_ok n -> is_finite x = true -> DyadicExp.ev_exp2 x n = Some a ->
  (wid a <= Rabs (Rexp2 (B2R x)) * bpow radix2 (22 - dprec n))%R.
Proof.
intros x n a Hn Fx H. unfold DyadicExp.ev_exp2 in H. cbv zeta in H.
destruct (DyadicExp.to_k (fceil x)) as [m|] eqn:Em; [|discriminate H].
destruct (DyadicConsts.ln2 n) as [[h l]|] eqn:El; [|discriminate H].
destruct (Dyadic.encl_add n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} l) as [ln2e|] eqn:E2;
  [|discriminate H].
destruct (Dyadic.encl_point n (fceil x)) as [pc|] eqn:Epc; [|discriminate H].
destruct (Dyadic.encl_point n x) as [px|] eqn:Epx; [|discriminate H].
destruct (Dyadic.encl_sub n pc px) as [g|] eqn:Eg; [|discriminate H].
destruct (Dyadic.encl_mul n g ln2e) as [y|] eqn:Ey; [|discriminate H].
cbv beta iota in H.
destruct (to_k_bound _ _ Em) as (Hk & _).
destruct (ln2_sum_width n h l ln2e Hn El E2) as (O2 & L2 & H2 & W2 & Lo2 & Hi2).
destruct (point_step n (fceil x) pc Hn Epc) as (Opc & Lpc & Vpc & _ & Fc).
destruct (point_step n x px Hn Epx) as (Opx & Lpx & Vpx & _ & _).
destruct (point_has n (fceil x) pc Hn Epc) as (_ & _ & Hpc).
destruct (point_has n x px Hn Epx) as (_ & _ & Hpx).
destruct (sub_step n pc px g _ _ Hn Opc Opx Lpc Lpx ltac:(lia) ltac:(lia) Eg) as (Og & Lg & Hg).
destruct (mul_step n g ln2e y _ _ Hn Og O2 Lg L2 ltac:(lia) ltac:(lia) Ey) as (Oy & Ly & Hy).
(* [ceil x] is the integer [m], and [x <= m < x + 1]. *)
pose proof (to_k_int _ m _ Fc (fceil_IZR x) Em) as Vm.
assert (Hm : (B2R x <= IZR m < B2R x + 1)%R).
{ pose proof (fceil_IZR x) as C. rewrite Vm in C. apply eq_IZR in C. rewrite C.
  split; [apply Zceil_ub | apply Zceil_lb]. }
rewrite Vm in Hpc, Vpc.
specialize (Hy _ _ (Hg _ _ Hpc Hpx) H2).
pose proof ln2_bounds as L2b.
assert (Hyv : (- / 1048576 <= (IZR m - B2R x) * ln 2 <= ln 2 + / 1048576)%R).
{ split.
  - apply Rle_trans with 0%R; [lra | apply Rmult_le_pos; lra].
  - apply Rle_trans with (1 * ln 2)%R; [apply Rmult_le_compat_r; lra | lra]. }
(* Its width: [wid g <= eps] and [wid y <= 15 / 2 eps]. *)
pose proof (eps_le n Hn) as He. pose proof (eps_pos n) as He0.
change (bpow radix2 (-63)) with (/ 9223372036854775808)%R in He.
assert (Spc : encl_small pc) by (apply (encl_le_small (2 ^ 13)); [lia | exact Lpc]).
assert (Spx : encl_small px) by (apply (encl_le_small (2 ^ 13)); [lia | exact Lpx]).
assert (Sg : encl_small g) by (eapply encl_le_small; [| exact Lg]; lia).
assert (S2 : encl_small ln2e) by (eapply encl_le_small; [| exact L2]; lia).
destruct (encl_sub_point_width n pc px g Hn Opc Opx Spc Spx
  (encl_point_width n _ pc Hn Fc Epc) (encl_point_width n x px Hn Fx Epx) Eg) as (Wg & Ag).
rewrite Vpc, Vpx in Wg, Ag.
rewrite Rabs_pos_eq in Wg, Ag by lra.
assert (Wg' : (wid g <= eps n)%R)
  by (apply Rle_trans with (1 := Wg); rewrite <- (Rmult_1_l (eps n)) at 2;
      apply Rmult_le_compat_r; lra).
assert (Ag' : (amax g <= 2)%R).
{ apply Rle_trans with (1 := Ag).
  apply Rle_trans with (1 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra]. }
assert (A2 : (amax ln2e <= 7 / 10)%R) by (apply (amax_le n ln2e); [exact O2 | lra | lra]).
pose proof (wid_nonneg n g Og). pose proof (wid_nonneg n ln2e O2).
pose proof (amax_nonneg g). pose proof (amax_nonneg ln2e).
pose proof (encl_mul_width n g ln2e y Hn Og O2 Sg S2 Ey) as Wy.
assert (P1 : (wid g * amax ln2e <= eps n * (7 / 10))%R) by (apply Rmult_le_compat; lra).
assert (P2 : (amax g * wid ln2e <= 2 * (2 * eps n))%R) by (apply Rmult_le_compat; lra).
assert (P3 : (amax g * amax ln2e * eps n <= 2 * (7 / 10) * eps n)%R).
{ apply Rmult_le_compat_r; [lra|]. apply Rmult_le_compat; lra. }
assert (Wy' : (wid y <= bpow radix2 (17 - dprec n))%R).
{ rewrite bpow_eps. change (bpow radix2 (17 - 1)) with 65536%R. lra. }
pose proof (ew_scaled_width n y m h l a _ _ Hn Oy Ly ltac:(lia) El ltac:(lia) Hy Hyv Wy' H)
  as W.
rewrite (bpow_exp2 m), <- exp_plus in W.
replace (IZR m * ln 2 + - ((IZR m - B2R x) * ln 2))%R with (B2R x * ln 2)%R in W by ring.
unfold Rexp2, Rpower.
exact (ew_final n _ _ (exp_pos _) W).
Qed.

(** As [exp_encl], with [x ln 10] by [mul_f64]. *)
Theorem ev_exp10_width :
  forall x n a,
  level_ok n -> is_finite x = true -> DyadicExp.ev_exp10 x n = Some a ->
  (wid a <= Rabs (Rexp10 (B2R x)) * bpow radix2 (22 - dprec n))%R.
Proof.
intros x n a Hn Fx H. unfold DyadicExp.ev_exp10 in H.
destruct (DyadicExp.to_k (fceil (mul x DyadicExp.log2_10))) as [k|] eqn:Ek; [|discriminate H].
destruct (DyadicConsts.ln2 n) as [[h2 l2]|] eqn:El2; [|discriminate H].
destruct (DyadicConsts.ln10 n) as [[h10 l10]|] eqn:El10; [|discriminate H].
destruct (DyadicExp.mul_int n {| Dyadic.en_lo := h2; Dyadic.en_hi := h2 |} k) as [a'|] eqn:Ea;
  [|discriminate H].
destruct (DyadicExp.mul_f64 n {| Dyadic.en_lo := h10; Dyadic.en_hi := h10 |} x) as [b|] eqn:Eb;
  [|discriminate H].
destruct (Dyadic.encl_sub n a' b) as [ab|] eqn:Eab; [|discriminate H].
destruct (DyadicExp.mul_int n l2 k) as [c|] eqn:Ec; [|discriminate H].
destruct (DyadicExp.mul_f64 n l10 x) as [d|] eqn:Ed; [|discriminate H].
destruct (Dyadic.encl_sub n c d) as [cd|] eqn:Ecd; [|discriminate H].
destruct (Dyadic.encl_add n ab cd) as [y|] eqn:Ey; [|discriminate H].
cbv beta iota in H.
destruct (ew_k_10 x k Fx Ek) as (Hyv & HX & Hk).
destruct (ln2_correct n h2 l2 Hn El2) as (Hh2 & Heh2 & Hl2 & HEl2 & Hhl2).
destruct (ln10_correct n h10 l10 Hn El10) as (Hh10 & Heh10 & Hl10 & HEl10 & Hhl10).
destruct (hh_correct n h2 (2 ^ 13) Hh2 Heh2) as (Ohh2 & Lhh2 & Hhh2).
destruct (hh_correct n h10 (2 ^ 13) Hh10 Heh10) as (Ohh10 & Lhh10 & Hhh10).
destruct (mul_int_step n _ k a' _ Hn Ohh2 Lhh2 ltac:(lia) Hk Ea) as (Oa & La & Ha).
destruct (mul_f64_step n _ x b _ Hn Ohh10 Lhh10 ltac:(lia) Eb) as (Ob & Lb & Hb).
destruct (sub_step n a' b ab _ _ Hn Oa Ob La Lb ltac:(lia) ltac:(lia) Eab)
  as (Oab & Lab & Hab).
destruct (mul_int_step n l2 k c _ Hn Hl2 HEl2 ltac:(lia) Hk Ec) as (Oc & Lc & Hc).
destruct (mul_f64_step n l10 x d _ Hn Hl10 HEl10 ltac:(lia) Ed) as (Od & Ld & Hd).
destruct (sub_step n c d cd _ _ Hn Oc Od Lc Ld ltac:(lia) ltac:(lia) Ecd) as (Ocd & Lcd & Hcd).
destruct (add_step n ab cd y _ _ Hn Oab Ocd Lab Lcd ltac:(lia) ltac:(lia) Ey) as (Oy & Ly & Hy).
(* [y] holds [k ln 2 - x ln 10]. *)
specialize (Hy _ _ (Hab _ _ (Ha _ Hhh2) (Hb _ Hhh10)) (Hcd _ _ (Hc _ Hhl2) (Hd _ Hhl10))).
replace (Dyadic.dy_R h2 * IZR k - B2R x * Dyadic.dy_R h10 +
         ((ln 2 - Dyadic.dy_R h2) * IZR k - B2R x * (ln 10 - Dyadic.dy_R h10)))%R
  with (IZR k * ln 2 - B2R x * ln 10)%R in Hy by ring.
(* Its width: [wid ab <= 10038 eps], [wid cd <= 15 eps], [wid y <= 15803 eps]. *)
pose proof (eps_le n Hn) as He. pose proof (eps_pos n) as He0.
change (bpow radix2 (-63)) with (/ 9223372036854775808)%R in He.
pose proof (Rabs_pos (B2R x)) as HX0.
destruct (ew_mul_int_h n h2 l2 k a' Hn El2 Hk Ea) as (Wa & Aa).
destruct (ew_mul_int_l n h2 l2 k c Hn El2 Hk Ec) as (Wc & Ac).
pose proof (ew_ln10_h n h10 l10 Hn El10) as Vh10.
destruct (ew_hh h10) as (Whh & Ahh & _).
destruct (ew_mul_f64_width n _ x b _ Hn Ohh10 Lhh10 ltac:(lia) Eb) as (Wb & Ab).
rewrite Whh in Wb. rewrite Ahh, (Rabs_pos_eq (Dyadic.dy_R h10)) in Wb, Ab by lra.
assert (Xh : (Rabs (B2R x) * Dyadic.dy_R h10 <= 1433)%R).
{ apply Rle_trans with (620 * (231 / 100))%R; [apply Rmult_le_compat; lra | lra]. }
assert (Wb' : (wid b <= 2866 * eps n)%R).
{ pose proof (Rmult_le_compat_r (eps n) _ _ (Rlt_le _ _ He0) Xh). lra. }
assert (Ab' : (amax b <= 1434)%R).
{ apply Rle_trans with (1 := Ab).
  apply Rle_trans with (1433 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra]. }
destruct (ln10_width n h10 l10 Hn El10) as (Wl & Al).
rewrite bpow_eps in Wl, Al.
change (bpow radix2 (-8 - 1)) with (/ 512)%R in Wl.
change (bpow radix2 (55 - 1)) with 18014398509481984%R in Al.
pose proof (wid_nonneg n l10 Hl10). pose proof (amax_nonneg l10).
destruct (ew_mul_f64_width n _ x d _ Hn Hl10 HEl10 ltac:(lia) Ed) as (Wd & Ad).
assert (X1 : (Rabs (B2R x) * wid l10 <= 620 * (/ 512 * eps n))%R)
  by (apply Rmult_le_compat; lra).
assert (X2 : (Rabs (B2R x) * amax l10 <= 2)%R).
{ apply Rle_trans with (620 * (18014398509481984 * eps n))%R; [|lra].
  apply Rmult_le_compat; lra. }
assert (Wd' : (wid d <= 6 * eps n)%R).
{ pose proof (Rmult_le_compat_r (eps n) _ _ (Rlt_le _ _ He0) X2). lra. }
assert (Ad' : (amax d <= 3)%R).
{ apply Rle_trans with (1 := Ad).
  apply Rle_trans with (2 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra]. }
assert (Sa : encl_small a') by (eapply encl_le_small; [| exact La]; lia).
assert (Sb : encl_small b) by (eapply encl_le_small; [| exact Lb]; lia).
assert (Sc : encl_small c) by (eapply encl_le_small; [| exact Lc]; lia).
assert (Sd : encl_small d) by (eapply encl_le_small; [| exact Ld]; lia).
assert (Sab : encl_small ab) by (eapply encl_le_small; [| exact Lab]; lia).
assert (Scd : encl_small cd) by (eapply encl_le_small; [| exact Lcd]; lia).
pose proof (encl_sub_width_amax n a' b ab Hn Oa Ob Sa Sb Eab) as Wab.
pose proof (encl_sub_amax n a' b ab Hn Oa Ob Sa Sb Eab) as Aab.
pose proof (encl_sub_width_amax n c d cd Hn Oc Od Sc Sd Ecd) as Wcd.
pose proof (encl_sub_amax n c d cd Hn Oc Od Sc Sd Ecd) as Acd.
pose proof (encl_add_width_amax n ab cd y Hn Oab Ocd Sab Scd Ey) as Wy.
assert (Wab' : (wid ab <= 10038 * eps n)%R).
{ assert ((amax a' + amax b) * eps n <= 2869 * eps n)%R by (apply Rmult_le_compat_r; lra).
  lra. }
assert (Aab' : (amax ab <= 2870)%R).
{ apply Rle_trans with (1 := Aab).
  apply Rle_trans with (2869 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra]. }
assert (Wcd' : (wid cd <= 15 * eps n)%R).
{ assert ((amax c + amax d) * eps n <= 4 * eps n)%R by (apply Rmult_le_compat_r; lra).
  lra. }
assert (Acd' : (amax cd <= 5)%R).
{ apply Rle_trans with (1 := Acd).
  apply Rle_trans with (4 * (1 + eps n))%R; [apply Rmult_le_compat_r; lra | lra]. }
assert ((amax ab + amax cd) * eps n <= 2875 * eps n)%R by (apply Rmult_le_compat_r; lra).
assert (Wy' : (wid y <= bpow radix2 (17 - dprec n))%R).
{ rewrite bpow_eps. change (bpow radix2 (17 - 1)) with 65536%R. lra. }
pose proof (ew_scaled_width n y k h2 l2 a _ _ Hn Oy Ly ltac:(lia) El2 ltac:(lia) Hy Hyv Wy' H)
  as W.
rewrite (bpow_exp2 k), <- exp_plus in W.
replace (IZR k * ln 2 + - (IZR k * ln 2 - B2R x * ln 10))%R with (B2R x * ln 10)%R in W
  by ring.
unfold Rexp10, Rpower.
exact (ew_final n _ _ (exp_pos _) W).
Qed.
