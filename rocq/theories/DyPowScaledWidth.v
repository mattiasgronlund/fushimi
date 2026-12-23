(** * The width of [scaled] at the reduced argument of [x^y]

    [ev_pow x y] of [DyadicPow] in [Model.v] ends as [ev_exp] does, in
    [scaled n w k h l] of [DyadicExp]: [w] or [w + ln 2], [exp_neg] of
    it, and the shift by [k] or [k + 1] ([scaled_gen] of [DyExp.v]).
    [ew_scaled_width] of [DyExpWidth.v] bounds it for the [w] of [exp],
    with exponents within [2^20] and a width of at most [2^(17 - dprec
    n)]. The [w] of [pow] has exponents within [2^29 + 2^19], as
    [ev_pow_correct] of [DyPowCore.v] bounds them, and a width of up to
    [2^(21 - dprec n)], and holds a value in [[-2^-10, ln 2 + 2^-10]]
    ([pow_k_range] of [DyPowRange.v]). Both branches still give
    [exp_neg] an enclosure in [[0, 7/10]], so [exp_neg_width] of
    [DyExpCoreWidth.v] holds, and the result is at most [2^(23 - dprec
    n)] wide relative to [2^k e^-yv] ([pow_scaled_width]). *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary ExpReal DyRound DyConv DyOps DyDriver
  DyGrow DyConst DyExpCore DyExpRules DyExp DyWidth DyWidthMore DyConstWidth DyExpCoreWidth
  DyExpWidth.

Open Scope Z_scope.

(** The end of [scaled], from the check of [y] on, as [ew_scaled_tail]
    of [DyExpWidth.v], for exponents within [2^29 + 2^20] and a width
    of at most [(2^20 + 15) eps]: [exp_neg_width] gives at most
    [(2 (2^20 + 15) + 2^20) eps <= 2^22 eps] relative to [e^-hi y <=
    e^-yv], and the shift by [k] is exact. *)
Lemma psw_scaled_tail :
  forall n y k c E yv,
  level_ok n -> encl_ok n y -> encl_le E y -> 0 <= E <= 2 ^ 29 + 2 ^ 20 -> encl_has y yv ->
  - 2 ^ 20 <= k <= 2 ^ 20 -> (hi_R y <= 7 / 10)%R -> (wid y <= (1048576 + 15) * eps n)%R ->
  (let* two_d := Dyadic.from_f64 n DyadicExp.two in
   if DyadicExp.dy_lt n (Dyadic.en_lo y) (Dyadic.dy_zero n)
      || DyadicExp.dy_gt n (Dyadic.en_hi y) two_d then None else
   let* e := DyadicExp.exp_neg n y in
   Dyadic.encl_shl n e k) = Some c ->
  (wid c <= bpow radix2 (23 - dprec n) * (bpow radix2 k * exp (- yv)))%R.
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
assert (Hw' : (wid y <= / 1024)%R) by lra.
assert (Hyv02 : (0 <= yv <= 2)%R) by (unfold encl_has, lo_R, hi_R in *; lra).
destruct (exp_neg_correct n y e E yv Hn Hy HE ltac:(lia) Hyv Hyv02 Ee) as (Oe & Le & _).
pose proof (exp_neg_width n y e E Hn Hy HE ltac:(lia) Hlo Hhi Hw' Ee) as We.
assert (Se : encl_small e) by (apply (encl_le_small (2 ^ 25 * (E + 2 ^ 16))); [lia | exact Le]).
rewrite (encl_shl_width n e k c Hn Oe Se ltac:(lia) H).
rewrite !bpow_eps in We |- *.
change (bpow radix2 (21 - 1)) with 1048576%R in We.
change (bpow radix2 (23 - 1)) with 4194304%R.
pose proof (wid_nonneg n y Hy).
apply Rle_trans with (4194304 * eps n * exp (- yv) * bpow radix2 k)%R; [|right; ring].
apply Rmult_le_compat_r; [apply bpow_ge_0|].
apply Rle_trans with (1 := We).
apply Rmult_le_compat; [lra | apply Rlt_le, exp_pos | lra |].
apply ew_exp_le. unfold encl_has, hi_R in *. lra.
Qed.

(** [scaled] at a [y] that holds [yv] in [[-2^-10, ln 2 + 2^-10]], at
    most [2^(21 - dprec n)] wide, as [ew_scaled_width]: the branch
    [y + ln 2] at [lo y < 0] adds at most [15 eps] to the width and
    [2^14] to the exponents, and both branches have [hi y' <= 7/10]. *)
Lemma pow_scaled_width :
  forall n y k h l c E yv,
  level_ok n -> encl_ok n y -> encl_le E y -> 0 <= E <= 2 ^ 29 + 2 ^ 19 ->
  DyadicConsts.ln2 n = Some (h, l) -> - 2 ^ 14 <= k <= 2 ^ 14 -> encl_has y yv ->
  (- / 1024 <= yv <= ln 2 + / 1024)%R -> (wid y <= bpow radix2 (21 - dprec n))%R ->
  DyadicExp.scaled n y k h l = Some c ->
  (wid c <= bpow radix2 (23 - dprec n) * (bpow radix2 k * exp (- yv)))%R.
Proof.
intros n y k h l c E yv Hn Hy HEy HE El Hk Hyv Hyb Hw H.
destruct (ln2_correct n h l Hn El) as (Hh & Heh & Hl & HEl & Hhl).
destruct (ln2_width n h l Hn El) as (Wl & Al).
pose proof (ew_ln2_h n h l Hn El) as Vh.
pose proof (eps_le n Hn) as He. pose proof (eps_pos n) as He0.
change (bpow radix2 (-63)) with (/ 9223372036854775808)%R in He.
pose proof ln2_bounds as L2.
assert (Hw20 : (wid y <= 1048576 * eps n)%R).
{ rewrite bpow_eps in Hw. change (bpow radix2 (21 - 1)) with 1048576%R in Hw. exact Hw. }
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
  (* [|y| <= 1], as [yv >= -2^-10] and [hi y < wid y]. *)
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
  assert (Hw2 : (wid y2 <= (1048576 + 15) * eps n)%R) by lra.
  assert (Ly2 : encl_le (2 ^ 29 + 2 ^ 20) y2) by (eapply encl_le_mono; [| exact L2']; lia).
  pose proof (psw_scaled_tail n y2 (k + 1) c _ _ Hn O2 Ly2 ltac:(lia) H2 ltac:(lia) Hy2 Hw2 H)
    as Hc.
  replace (bpow radix2 (k + 1) * exp (- (yv + ln 2)))%R
    with (bpow radix2 k * exp (- yv))%R in Hc; [exact Hc|].
  rewrite bpow_plus, Ropp_plus_distr, exp_plus, (exp_Ropp (ln 2)), exp_ln by lra.
  change (bpow radix2 1) with 2%R. field.
- assert (Hhi : (hi_R y <= 7 / 10)%R).
  { unfold wid, encl_has, lo_R, hi_R in *. lra. }
  assert (L : encl_le (2 ^ 29 + 2 ^ 20) y) by (apply (encl_le_mono E); [lia | exact HEy]).
  assert (Hw' : (wid y <= (1048576 + 15) * eps n)%R) by lra.
  exact (psw_scaled_tail n y k c _ yv Hn Hy L ltac:(lia) Hyv ltac:(lia) Hhi Hw' H).
Qed.
