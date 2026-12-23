(** * The width of the reduction of sin, cos and tan in the dyadic kernel

    [reduce n t] of [DyadicTrig] in [Model.v], for a finite [t >= 0],
    returns [quad], [neg] and an enclosure [r] of [ρ] with
    [t = k π/2 ± ρ], [k mod 4 = quad] and [ρ] in [[0, 4/5]]
    ([reduce_correct] of [DyTrigReduce.v], [reduce_bounds] of
    [DyTrigSign.v]). It forms [t - k π/2] exactly in integers from the top
    [l] limbs [P] of π, rounds it once down and once up at [n] limbs, and
    widens that by [[0, K]], [K] the integer [k] times [2^-(s+1)] rounded
    up, as π lies in [[P, P + 1) 2^-s]. Below the cap of 66 limbs
    [K <= 2^-dprec n], at it [K <= 2^-3199], as [t < 2^1024], and [K = 0]
    if [k = 0]. Where [k <> 0], [ρ >= 2^-61] ([km_distance] of
    [KahanMcDonald.v]), so [r] is at most [2^(62 - min (dprec n) 3199)]
    wide relative to [ρ], beside the roundings ([trig_reduce_width]). *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Knuth Elementary DyRound DyConv DyOps DyDriver DyGrow
  DyConst DyExpCore DyExp DyExpRules DyConstPi DyAtanCore DyTrigReduce KahanMcDonald DyTrigSign
  DyWidth.

Open Scope Z_scope.

(** ** Helpers *)

(** One rounding up of [y] at [n] limbs is at most [|y| eps n] above it,
    and one rounding down at most that below it ([dround_err]). *)
Lemma trr_ru : forall n y, level_ok n -> (dround n true y <= y + Rabs y * eps n)%R.
Proof.
intros n y Hn. pose proof (dround_err n true y Hn) as H.
apply Rabs_le_inv in H. lra.
Qed.

Lemma trr_rd : forall n y, level_ok n -> (y - Rabs y * eps n <= dround n false y)%R.
Proof.
intros n y Hn. pose proof (dround_err n false y Hn) as H.
apply Rabs_le_inv in H. lra.
Qed.

(** The width of what [reduce] returns from [x0 = center 2^e], rounded
    both ways into [w], and from [kd = [0, RU kr]]: [w + kd] if [up], and
    [w - kd] otherwise. With [ρ = x0 ± y0] and [y0] in [[0, kr]], it is at
    most [4 ρ eps n + 2 kr]: [w] is at most [x0 eps n] wide, the outer
    roundings add about [2 x0 eps n], and [kd] adds [RU kr], or [x0 = ρ +
    y0 <= ρ + kr] where [ρ = x0 - y0]. *)
Lemma trr_wid :
  forall n (up : bool) x0 kr y0,
  level_ok n -> (0 <= x0)%R -> (0 <= y0 <= kr)%R ->
  ((if up then dround n true (dround n true x0 + dround n true kr)
    else dround n true (dround n true x0 - 0)) -
   (if up then dround n false (dround n false x0 + 0)
    else dround n false (dround n false x0 - dround n true kr))
   <= 4 * (if up then x0 + y0 else x0 - y0) * eps n + 2 * kr)%R.
Proof.
intros n up x0 kr y0 Hn Hx0 Hy0.
pose proof (eps_pos n) as HE0. pose proof (eps_le n Hn) as HE1.
assert (HM : (bpow radix2 (-63) <= / 1000)%R) by (cbn [bpow radix_val radix2]; lra).
assert (HE : (eps n <= / 1000)%R) by lra.
assert (Hkr0 : (0 <= kr)%R) by lra.
pose proof (dround_bounds n x0 Hn) as Bx. pose proof (dround_bounds n kr Hn) as Bk.
pose proof (dround_width n x0 Hn) as Wx. fold (eps n) in Wx.
rewrite Rabs_pos_eq in Wx by exact Hx0.
pose proof (trr_ru n x0 Hn) as Ux. pose proof (trr_rd n x0 Hn) as Dx.
pose proof (trr_ru n kr Hn) as Uk.
rewrite Rabs_pos_eq in Ux, Dx by exact Hx0. rewrite Rabs_pos_eq in Uk by exact Hkr0.
set (u := dround n true x0) in *. set (d := dround n false x0) in *.
set (K := dround n true kr) in *.
(* The products with [eps n] that [lra] takes as atoms. *)
assert (P1 : (0 <= x0 * eps n)%R) by (apply Rmult_le_pos; lra).
assert (P2 : (0 <= kr * eps n)%R) by (apply Rmult_le_pos; lra).
assert (P3 : (0 <= y0 * eps n)%R) by (apply Rmult_le_pos; lra).
assert (P4 : (x0 * eps n * eps n <= x0 * eps n * / 1000)%R) by (apply Rmult_le_compat_l; lra).
assert (P5 : (kr * eps n * eps n <= kr * eps n * / 1000)%R) by (apply Rmult_le_compat_l; lra).
assert (P6 : (kr * eps n <= kr * / 1000)%R) by (apply Rmult_le_compat_l; lra).
assert (P7 : (y0 * eps n <= kr * eps n)%R) by (apply Rmult_le_compat_r; lra).
assert (P8 : (x0 * eps n <= x0 * / 1000)%R) by (apply Rmult_le_compat_l; lra).
destruct up.
- pose proof (trr_ru n (u + K) Hn) as A. pose proof (trr_rd n (d + 0) Hn) as B.
  rewrite Rabs_pos_eq in A by lra. rewrite Rabs_pos_eq in B by lra.
  assert (C : ((u + K) * eps n <= (x0 + x0 * eps n + (kr + kr * eps n)) * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (D : ((d + 0) * eps n <= x0 * eps n)%R) by (apply Rmult_le_compat_r; lra).
  lra.
- pose proof (trr_ru n (u - 0) Hn) as A. pose proof (trr_rd n (d - K) Hn) as B.
  rewrite Rabs_pos_eq in A by lra.
  assert (C : ((u - 0) * eps n <= (x0 + x0 * eps n) * eps n)%R)
    by (apply Rmult_le_compat_r; lra).
  assert (D : (Rabs (d - K) * eps n <= (x0 + (kr + kr * eps n)) * eps n)%R).
  { apply Rmult_le_compat_r; [lra |]. apply Rabs_le. lra. }
  lra.
Qed.

(** What [reduce] computes, as [reduce_bounds] of [DyTrigSign.v] walks
    it: [t] itself if [t <= 201/256], and otherwise, with [k = q'], [x0 =
    center 2^e], [kr = q' 2^e] and [y0 = q' (π/2 - P 2^e)], the bounds of
    the enclosure and [t = k π/2 ± (x0 ∓ y0)] ([reduce_correct] of
    [DyTrigReduce.v]). [kr] is at most [3/4 2^-min (dprec n) 3199]:
    [q <= 2/3 t] as [P 2^e > 3/2], [t 2^e < 2^-min (dprec n) 3199] (the
    bound [2^-64] of [reduce_bounds] at every level), and [2^e] is far
    below that. *)
Lemma trr_reduce_parts :
  forall n t quad neg r,
  level_ok n -> is_finite t = true -> (0 <= B2R t)%R ->
  DyadicTrig.reduce n t = Some (quad, neg, r) ->
  (quad = 0 /\ neg = false /\ lo_R r = B2R t /\ hi_R r = B2R t) \/
  exists k x0 kr y0,
    k mod 4 = quad /\ (0 <= x0)%R /\ (0 <= y0 <= kr)%R /\
    (kr <= 3 / 4 * bpow radix2 (- Z.min (dprec n) 3199))%R /\ (k = 0 -> kr = 0%R) /\
    lo_R r = (if neg then dround n false (dround n false x0 + 0)
              else dround n false (dround n false x0 - dround n true kr))%R /\
    hi_R r = (if neg then dround n true (dround n true x0 + dround n true kr)
              else dround n true (dround n true x0 - 0))%R /\
    B2R t = (IZR k * (PI / 2) + (if neg then - (x0 + y0) else x0 - y0))%R.
Proof.
intros n t quad neg r Hn Ft Ht0 H.
pose proof (dprec_bounds n Hn) as Hp.
destruct no_reduce_R as [Fnr Vnr].
unfold DyadicTrig.reduce in H.
lazymatch type of H with
| ((if ?E then _ else _) = _) => destruct E eqn:Hle
end.
- (* [t <= 201/256]: [ρ = t] is a point. *)
  destruct (Dyadic.encl_point n t) as [c |] eqn:Ec; [| discriminate H].
  cbv beta iota in H. injection H as Hq Hng Hr. subst quad neg r.
  destruct (point_step n t c Hn Ec) as (_ & _ & Hlo & Hhi & _).
  left. split; [reflexivity |]. split; [reflexivity |]. split; assumption.
- pose proof (ac_not_le t DyadicTrig.no_reduce Ft Fnr Hle) as Hgt. rewrite Vnr in Hgt.
  assert (H1 : level_ok 1) by (unfold level_ok; lia).
  destruct (Dyadic.from_f64 1 t) as [d |] eqn:Ed; [| discriminate H].
  destruct (from_f64_step 1 t d H1 Ed) as (Hd & Hde & Hdv & _).
  destruct Hd as (Hm & Hml & _ & _).
  pose proof (val_bounds _ Hm) as Hmb. rewrite Hml in Hmb.
  change (64 * Z.of_nat 1) with 64 in Hmb.
  (* [t > 0], so [d] is positive: [t = m 2^exp] with [m < 2^64]. *)
  assert (HdR : B2R t = (IZR (Limbs.val (Dyadic.dy_m d)) * bpow radix2 (Dyadic.dy_exp d))%R).
  { assert (0 <= IZR (Limbs.val (Dyadic.dy_m d)) * bpow radix2 (Dyadic.dy_exp d))%R
      by (apply Rmult_le_pos; [apply IZR_le; lia | apply bpow_ge_0]).
    rewrite <- Hdv. unfold Dyadic.dy_R in Hdv |- *. cbv zeta in Hdv |- *.
    destruct (Dyadic.dy_neg d); lra. }
  (* [t > 1/2], so [exp >= -64], and the shift below is not negative. *)
  assert (Hexp : -64 <= Dyadic.dy_exp d).
  { destruct (Z_lt_le_dec (Dyadic.dy_exp d) (-64)) as [Hlt | Hge]; [exfalso | exact Hge].
    assert (A : (IZR (Limbs.val (Dyadic.dy_m d)) < bpow radix2 64)%R)
      by (rewrite <- IZR_pow2 by lia; apply IZR_lt; lia).
    assert (B : (bpow radix2 (Dyadic.dy_exp d) <= bpow radix2 (-65))%R)
      by (apply bpow_le; lia).
    assert (C : (bpow radix2 64 * bpow radix2 (-65) = / 2)%R)
      by (rewrite <- bpow_plus; reflexivity).
    assert (M0 : (0 <= IZR (Limbs.val (Dyadic.dy_m d)))%R) by (apply IZR_le; lia).
    assert (D1 : (IZR (Limbs.val (Dyadic.dy_m d)) * bpow radix2 (Dyadic.dy_exp d) <=
                  IZR (Limbs.val (Dyadic.dy_m d)) * bpow radix2 (-65))%R)
      by (apply Rmult_le_compat_l; lra).
    assert (D2 : (IZR (Limbs.val (Dyadic.dy_m d)) * bpow radix2 (-65) <=
                  bpow radix2 64 * bpow radix2 (-65))%R)
      by (apply Rmult_le_compat_r; [apply bpow_ge_0 | lra]).
    lra. }
  (* [t < 2^(exp + 64)], as [m < 2^64]. *)
  assert (Htb : (B2R t < bpow radix2 (Dyadic.dy_exp d + 64))%R).
  { rewrite HdR, Z.add_comm, bpow_plus.
    apply Rmult_lt_compat_r; [apply bpow_gt_0 |].
    rewrite <- IZR_pow2 by lia. apply IZR_lt. lia. }
  cbv beta iota zeta in H.
  set (b := Z.to_nat (Dyadic.dy_exp d + 64)) in H.
  set (bq := (b / 64)%nat) in H.
  set (l := Nat.min (n + DyadicTrig.guard_limbs + bq) 66) in H.
  set (s := 64 * Z.of_nat l - 2) in H.
  set (nx := (l + 1 + bq)%nat) in H.
  set (p := skipn (66 - l) DyadicConsts.PI) in H.
  set (x := Limbs.shl_into nx (Dyadic.dy_m d) (Dyadic.dy_exp d + s + 1)) in H.
  set (e := - (s + 1)) in H.
  assert (Hb : Z.of_nat b = Dyadic.dy_exp d + 64) by (unfold b; lia).
  assert (Hbq : (64 * bq <= b < 64 * bq + 64)%nat).
  { unfold bq. pose proof (Nat.div_mod_eq b 64).
    pose proof (Nat.mod_upper_bound b 64 ltac:(lia)). lia. }
  assert (Hbq2 : (bq <= 129)%nat) by lia.
  assert (Hl : (2 <= l <= 66)%nat)
    by (unfold l, DyadicTrig.guard_limbs; unfold level_ok in Hn; lia).
  assert (Hlmin : l = Nat.min (n + 1 + bq) 66) by reflexivity.
  assert (Hnx : nx = (l + 1 + bq)%nat) by reflexivity.
  assert (He : e = 1 - 64 * Z.of_nat l) by (unfold e, s; lia).
  assert (Hs : s = 64 * Z.of_nat l - 2) by reflexivity.
  clearbody b bq l s nx e.
  (* [t 2^e < 2^-min (dprec n) 3199]: [t < 2^b] with [b + e <= -dprec n]
     below the cap of 66 limbs, and [t < 2^1024] with [e = -4223] at it.
     And [2^e <= 2^-63 2^-min (dprec n) 3199]. *)
  assert (Hte : (B2R t * bpow radix2 e < bpow radix2 (- Z.min (dprec n) 3199))%R).
  { assert (A : (B2R t < bpow radix2 (Z.min (Z.of_nat b) 1024))%R).
    { destruct (Z.min_spec (Z.of_nat b) 1024) as [[_ ->] | [_ ->]].
      - rewrite Hb. exact Htb.
      - pose proof (abs_B2R_lt_emax _ _ t) as M. rewrite Rabs_pos_eq in M by lra. exact M. }
    apply Rlt_le_trans with (bpow radix2 (Z.min (Z.of_nat b) 1024) * bpow radix2 e)%R.
    - apply Rmult_lt_compat_r; [apply bpow_gt_0 | exact A].
    - rewrite <- bpow_plus. apply bpow_le. unfold level_ok, dprec in *. lia. }
  assert (Hbe3 : (bpow radix2 e <=
                  bpow radix2 (-63) * bpow radix2 (- Z.min (dprec n) 3199))%R).
  { rewrite <- bpow_plus. apply bpow_le. unfold level_ok, dprec in *. lia. }
  (* The top [l] limbs [P] of [PI]: π/2 in [[P, P + 1) 2^e]. *)
  assert (Hpok : limbs_ok p) by (apply limbs_ok_skipn, PI_ok).
  assert (Hpl : length p = l) by (unfold p; rewrite length_skipn, PI_length; lia).
  destruct (PI_top l ltac:(lia)) as [HP1 HP2].
  change (skipn (66 - l) DyadicConsts.PI) with p in HP1, HP2.
  rewrite <- He in HP1, HP2.
  clearbody p.
  pose proof (bpow_gt_0 radix2 e) as Hbe.
  pose proof (val_nonneg p Hpok) as Hp0.
  assert (Hbe2 : (bpow radix2 e <= bpow radix2 (-127))%R) by (apply bpow_le; lia).
  assert (HM : (bpow radix2 (-63) <= / 1000 /\ 0 < bpow radix2 (-127) <= bpow radix2 (-63))%R)
    by (cbn [bpow radix_val radix2]; lra).
  pose proof ts_PI as HPI.
  (* [P >= 2], as π/2 > 1 and [2^e <= 1/4]. *)
  assert (Hp2 : 2 <= Limbs.val p).
  { destruct (Z_lt_le_dec (Limbs.val p) 2) as [Hlt | Hge]; [exfalso | exact Hge].
    pose proof PI2_1.
    assert (A : (bpow radix2 e <= bpow radix2 (-2))%R) by (apply bpow_le; lia).
    change (bpow radix2 (-2)) with (/ 4)%R in A.
    assert (B : (IZR (Limbs.val p) <= 1)%R) by (apply IZR_le; lia).
    assert (C : ((IZR (Limbs.val p) + 1) * bpow radix2 e <= 2 * bpow radix2 e)%R)
      by (apply Rmult_le_compat_r; lra).
    lra. }
  (* [X = m 2^(exp + s + 1)]: below [2^(b + 64 l - 1) <= 2^(64 nx)], so
     no bit falls off the top. *)
  assert (Hsh : 0 <= Dyadic.dy_exp d + s + 1) by lia.
  destruct (shl_into_correct nx (Dyadic.dy_m d) (Dyadic.dy_exp d + s + 1) Hm Hsh)
    as (Hxok & Hxl & Hxv).
  change (Limbs.shl_into nx (Dyadic.dy_m d) (Dyadic.dy_exp d + s + 1)) with x in Hxok, Hxl, Hxv.
  assert (Hxv' : Limbs.val x = Limbs.val (Dyadic.dy_m d) * 2 ^ (Dyadic.dy_exp d + s + 1)).
  { rewrite Hxv. apply Z.mod_small. split.
    - apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia].
    - apply Z.lt_le_trans with (2 ^ 64 * 2 ^ (Dyadic.dy_exp d + s + 1)).
      + apply Z.mul_lt_mono_pos_r; first [lia | apply Z.pow_pos_nonneg; lia].
      + rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
  clearbody x.
  assert (HtX : B2R t = (IZR (Limbs.val x) * bpow radix2 e)%R).
  { rewrite HdR, Hxv', mult_IZR, IZR_pow2 by lia. rewrite Rmult_assoc, <- bpow_plus.
    f_equal. f_equal. lia. }
  pose proof (val_bounds _ Hxok) as Hxb. rewrite Hxl in Hxb.
  assert (Hx2 : 2 ^ 1 <= 2 ^ (64 * Z.of_nat nx)) by (apply Z.pow_le_mono_r; lia).
  (* [X = q P + R] *)
  destruct (div_rem_correct x p Hxok Hpok ltac:(lia))
    as (q & R & Edr & Hqok & HRok & Hql & HRl & Hqv & HRv).
  rewrite Edr in H. cbv beta iota in H.
  pose proof (Z.mod_pos_bound (Limbs.val x) (Limbs.val p) ltac:(lia)) as HRm.
  rewrite <- HRv in HRm.
  pose proof (Z.div_mod (Limbs.val x) (Limbs.val p) ltac:(lia)) as Hdm.
  rewrite <- Hqv, <- HRv in Hdm.
  pose proof (val_nonneg q Hqok) as Hq0.
  (* [q 2^e <= 2/3 t 2^e]: [q P 2^e <= t] with [P 2^e > π/2 - 2^e >= 3/2]. *)
  assert (Hqe : (IZR (Limbs.val q) * bpow radix2 e <= 2 / 3 * (B2R t * bpow radix2 e))%R).
  { assert (A : (IZR (Limbs.val q) * (IZR (Limbs.val p) * bpow radix2 e) <= B2R t)%R).
    { rewrite HtX, Hdm, plus_IZR, mult_IZR.
      assert (0 <= IZR (Limbs.val R) * bpow radix2 e)%R
        by (apply Rmult_le_pos; [apply IZR_le; lia | lra]).
      lra. }
    assert (B : (3 / 2 <= IZR (Limbs.val p) * bpow radix2 e)%R) by lra.
    assert (Q0 : (0 <= IZR (Limbs.val q))%R) by (apply IZR_le; lia).
    assert (C : (IZR (Limbs.val q) * (3 / 2) <=
                 IZR (Limbs.val q) * (IZR (Limbs.val p) * bpow radix2 e))%R)
      by (apply Rmult_le_compat_l; lra).
    assert (D : (IZR (Limbs.val q) <= 2 / 3 * B2R t)%R) by lra.
    apply Rmult_le_compat_r with (r := bpow radix2 e) in D; [| lra]. lra. }
  (* [c = P - R], without a borrow, as [R < P]. *)
  destruct (Limbs.sub_assign p R false) as [c cb] eqn:Esub. cbn [fst] in H.
  destruct (sub_assign_correct p R false c cb Hpok HRok ltac:(lia) Esub) as (Hcok & Hcl & Hcv).
  pose proof (val_bounds _ Hcok) as Hcb. rewrite Hcl, Hpl in Hcb.
  pose proof (val_bounds _ HRok) as HRb. rewrite HRl, Hpl in HRb.
  pose proof (val_bounds _ Hpok) as Hpb. rewrite Hpl in Hpb.
  assert (Hcv' : Limbs.val c = Limbs.val p - Limbs.val R).
  { rewrite Hpl in Hcv. destruct cb; cbn [Z.b2z] in Hcv; lia. }
  (* [up] iff [R > P - R] *)
  rewrite (Fushimi.Limbs.cmp_correct R c HRok Hcok) in H.
  set (up := match Limbs.val R ?= Limbs.val c with Gt => true | _ => false end) in H.
  assert (Hup : up = true <-> Limbs.val c < Limbs.val R).
  { unfold up. destruct (Z.compare_spec (Limbs.val R) (Limbs.val c)); split; intro;
      first [reflexivity | discriminate | lia | (exfalso; lia)]. }
  clearbody up.
  (* [q' = q + 1] if [up], without a carry, as [2 q <= X < 2^(64 nx)]. *)
  set (q' := if up then fst (Limbs.add_assign q (1 :: nil)) else q) in H.
  assert (Hq' : limbs_ok q' /\ length q' = nx /\
                Limbs.val q' = Limbs.val q + (if up then 1 else 0)).
  { unfold q'. destruct up; cbv beta iota.
    - destruct (Limbs.add_assign q (1 :: nil)) as [q1 cq] eqn:Eadd. cbn [fst].
      assert (H1ok : limbs_ok (1 :: nil))
        by (apply limbs_ok_cons; split; [lia | constructor]).
      destruct (add_assign_correct q (1 :: nil) q1 cq Hqok H1ok ltac:(cbn [length]; lia) Eadd)
        as (Hq1ok & Hq1l & Hq1v).
      cbn [Limbs.val] in Hq1v. rewrite Hql, Hxl in Hq1v.
      pose proof (val_bounds _ Hq1ok) as Hq1b. rewrite Hq1l, Hql, Hxl in Hq1b.
      assert (A : 2 * Limbs.val q <= Limbs.val p * Limbs.val q)
        by (apply Z.mul_le_mono_nonneg_r; lia).
      split; [exact Hq1ok |]. split; [lia |].
      destruct cq; cbn [Z.b2z] in Hq1v; lia.
    - split; [exact Hqok |]. split; lia. }
  set (center := if up then c else R) in H.
  assert (Hcen : limbs_ok center /\ Limbs.val center < 2 ^ (64 * Z.of_nat l) /\
                 Limbs.val center = (if up then Limbs.val c else Limbs.val R)).
  { unfold center. destruct up; cbv beta iota; repeat split; first [assumption | lia]. }
  clearbody q' center.
  destruct Hq' as (Hq'ok & Hq'l & Hq'v). destruct Hcen as (Hcenok & Hcenb & Hcenv).
  pose proof (val_bounds _ Hq'ok) as Hq'b. rewrite Hq'l in Hq'b.
  pose proof (val_nonneg q' Hq'ok) as Hq'0. pose proof (val_nonneg center Hcenok) as Hcen0.
  (* The three roundings, of [q' 2^e] up and of [center 2^e] both ways. *)
  destruct (Dyadic.round n false q' e false true) as [K |] eqn:EK; [| discriminate H].
  cbv beta iota in H.
  destruct (round_int n q' e (64 * Z.of_nat nx) true K Hn Hq'ok ltac:(lia) ltac:(lia) (proj2 Hq'b) EK)
    as (HKok & HKv).
  assert (HKe : - 2 ^ 14 <= Dyadic.dy_exp K <= 2 ^ 14).
  { apply (grow_exp_of_win n K true _ e (64 * Z.of_nat nx + e) (2 ^ 14) Hn HKok HKv);
      [apply int_win; lia | lia | lia | lia]. }
  destruct (Dyadic.round n false center e false false) as [lo |] eqn:Elo; [| discriminate H].
  cbv beta iota in H.
  destruct (round_int n center e (64 * Z.of_nat l) false lo Hn Hcenok ltac:(lia) ltac:(lia)
              Hcenb Elo) as (Hlook & Hlov).
  assert (Hloe : - 2 ^ 14 <= Dyadic.dy_exp lo <= 2 ^ 14).
  { apply (grow_exp_of_win n lo false _ e (64 * Z.of_nat l + e) (2 ^ 14) Hn Hlook Hlov);
      [apply int_win; lia | lia | lia | lia]. }
  destruct (Dyadic.round n false center e false true) as [hi |] eqn:Ehi; [| discriminate H].
  cbv beta iota in H.
  destruct (round_int n center e (64 * Z.of_nat l) true hi Hn Hcenok ltac:(lia) ltac:(lia)
              Hcenb Ehi) as (Hhiok & Hhiv).
  assert (Hhie : - 2 ^ 14 <= Dyadic.dy_exp hi <= 2 ^ 14).
  { apply (grow_exp_of_win n hi true _ e (64 * Z.of_nat l + e) (2 ^ 14) Hn Hhiok Hhiv);
      [apply int_win; lia | lia | lia | lia]. }
  (* [w] is [center 2^e] rounded both ways, and [kd = [0, K]] with [K]
     the rounding up of [q' 2^e]. *)
  set (x0 := (IZR (Limbs.val center) * bpow radix2 e)%R) in *.
  set (kr := (IZR (Limbs.val q') * bpow radix2 e)%R) in *.
  set (w := {| Dyadic.en_lo := lo; Dyadic.en_hi := hi |}) in H.
  set (kd := {| Dyadic.en_lo := Dyadic.dy_zero n; Dyadic.en_hi := K |}) in H.
  destruct (dy_zero_ok n) as (Hz & HzR & _).
  assert (Hw : encl_ok n w /\ encl_small w /\
               lo_R w = dround n false x0 /\ hi_R w = dround n true x0).
  { pose proof (dround_bounds n x0 Hn).
    unfold w, encl_ok, encl_small, exp_small, lo_R, hi_R; cbn [Dyadic.en_lo Dyadic.en_hi].
    rewrite Hlov, Hhiv. split; [split; [exact Hlook | split; [exact Hhiok | lra]] |].
    split; [split; lia | split; reflexivity]. }
  assert (Hkd : encl_ok n kd /\ encl_small kd /\ lo_R kd = 0%R /\ hi_R kd = dround n true kr).
  { pose proof (dround_bounds n kr Hn).
    assert (0 <= kr)%R by (unfold kr; apply Rmult_le_pos; [apply IZR_le; lia | lra]).
    unfold kd, encl_ok, encl_small, exp_small, lo_R, hi_R; cbn [Dyadic.en_lo Dyadic.en_hi].
    rewrite HzR, HKv. split; [split; [exact Hz | split; [exact HKok | lra]] |].
    split; [cbn [Dyadic.dy_zero Dyadic.dy_exp]; split; lia | split; reflexivity]. }
  destruct Hw as (Hwok & Hws & Hwlo & Hwhi). destruct Hkd as (Hkdok & Hkds & Hkdlo & Hkdhi).
  (* [ρ = w + kd] if [up], and [w - kd] otherwise. *)
  lazymatch type of H with
  | (match ?E with Some _ => _ | None => _ end = _) => destruct E as [rho |] eqn:Erho
  end; [| discriminate H].
  assert (Hrho :
    lo_R rho = (if up then dround n false (lo_R w + lo_R kd)
                else dround n false (lo_R w - hi_R kd)) /\
    hi_R rho = (if up then dround n true (hi_R w + hi_R kd)
                else dround n true (hi_R w - lo_R kd))).
  { destruct up.
    - destruct (encl_add_correct n w kd Hn Hwok Hkdok Hws Hkds) as (c' & E' & _ & Vlo & Vhi & _).
      rewrite Erho in E'. injection E' as <-. split; assumption.
    - destruct (encl_sub_correct n w kd Hn Hwok Hkdok Hws Hkds) as (c' & E' & _ & Vlo & Vhi & _).
      rewrite Erho in E'. injection E' as <-. split; assumption. }
  clear Erho.
  cbv beta iota in H.
  (* The two tests of the [assert!] leave [ρ] as it is. *)
  destruct (Dyadic.from_f64 n DyadicExp.m_one) as [m1 |] eqn:Em1; [| discriminate H].
  cbv beta iota in H.
  destruct (DyadicExp.dy_lt n (Dyadic.en_lo rho) m1) eqn:Elt; [discriminate H |].
  cbv beta iota in H.
  destruct (Dyadic.from_f64 n DyadicExp.one) as [p1 |] eqn:Ep1; [| discriminate H].
  cbv beta iota in H.
  destruct (DyadicExp.dy_gt n (Dyadic.en_hi rho) p1) eqn:Egt; [discriminate H |].
  cbv beta iota in H.
  injection H as Hq Hng Hr. subst quad neg r.
  destruct Hrho as [Hrlo Hrhi].
  rewrite Hkdlo, Hkdhi, Hwlo in Hrlo. rewrite Hkdlo, Hkdhi, Hwhi in Hrhi.
  (* [kr = (q + [up]) 2^e <= 2/3 t 2^e + 2^e < (2/3 + 2^-63) 2^-min (dprec n) 3199] *)
  assert (Hkr : (kr <= 3 / 4 * bpow radix2 (- Z.min (dprec n) 3199))%R).
  { assert (A : (bpow radix2 (-63) * bpow radix2 (- Z.min (dprec n) 3199) <=
                 / 1000 * bpow radix2 (- Z.min (dprec n) 3199))%R)
      by (apply Rmult_le_compat_r; [apply bpow_ge_0 | lra]).
    assert (0 <= IZR (if up then 1 else 0) <= 1)%R by (destruct up; cbv beta iota; lra).
    assert (C : (IZR (if up then 1 else 0) * bpow radix2 e <= 1 * bpow radix2 e)%R)
      by (apply Rmult_le_compat_r; lra).
    pose proof (bpow_gt_0 radix2 (- Z.min (dprec n) 3199)).
    unfold kr. rewrite Hq'v, plus_IZR, Rmult_plus_distr_r.
    lra. }
  (* [k = q'], and [y0 = q' (π/2 - P 2^e)] is in [[0, q' 2^e]]. *)
  set (delta := (PI / 2 - IZR (Limbs.val p) * bpow radix2 e)%R).
  set (y0 := (IZR (Limbs.val q') * delta)%R).
  assert (Hy0 : (0 <= y0 <= kr)%R).
  { assert (0 <= IZR (Limbs.val q'))%R by (apply IZR_le; lia).
    unfold y0, kr. split; [apply Rmult_le_pos; unfold delta; lra |].
    apply Rmult_le_compat_l; [lra | unfold delta; lra]. }
  right. exists (Limbs.val q'), x0, kr, y0.
  split.
  { (* [Z.land (limb q' 0) 3 = (q' mod 2^64) mod 4 = q' mod 4] *)
    rewrite (limb_val q' 0 Hq'ok). change (64 * Z.of_nat 0) with 0.
    rewrite Z.pow_0_r, Z.div_1_r. change 3 with (Z.ones 2). rewrite Z.land_ones by lia.
    change (2 ^ 2) with 4. symmetry. apply Z.mod_mod_divide. exists (2 ^ 62). reflexivity. }
  split; [unfold x0; apply Rmult_le_pos; [apply IZR_le; lia | lra] |].
  split; [exact Hy0 |]. split; [exact Hkr |].
  split; [intro Hk0; unfold kr; rewrite Hk0; apply Rmult_0_l |].
  split; [exact Hrlo |]. split; [exact Hrhi |].
  (* [X = q P + R]: if [up], [t = q' π/2 - ((P - R) 2^e + y0)], and
     otherwise [t = q π/2 + (R 2^e - y0)]. *)
  rewrite HtX, Hdm. unfold x0, y0, delta.
  rewrite Hq'v, Hcenv. destruct up; cbv beta iota.
  + rewrite Hcv'. rewrite !plus_IZR, !mult_IZR, minus_IZR. ring.
  + rewrite !plus_IZR, !mult_IZR. ring.
Qed.

(** The enclosure [r] of [ρ] that [reduce] returns is at most
    [4 ρ eps n + 2^(1 - min (dprec n) 3199)] wide, and at most
    [ρ (4 eps n + 2^(62 - min (dprec n) 3199))]. *)
Lemma trig_reduce_width :
  forall n t quad neg r,
  level_ok n -> is_finite t = true -> (0 <= B2R t)%R ->
  DyadicTrig.reduce n t = Some (quad, neg, r) ->
  exists k rho,
    k mod 4 = quad /\ encl_has r rho /\ (0 <= rho <= 4 / 5)%R /\
    B2R t = (IZR k * (PI / 2) + (if neg then - rho else rho))%R /\
    (wid r <= 4 * rho * eps n + 2 * bpow radix2 (- Z.min (dprec n) 3199))%R /\
    (wid r <= rho * (4 * eps n + bpow radix2 (62 - Z.min (dprec n) 3199)))%R.
Proof.
intros n t quad neg r Hn Ft Ht0 H.
destruct (reduce_bounds n t quad neg r Hn Ft Ht0 H) as (Hlo0 & Hhi45 & _).
pose proof (eps_pos n) as HE0.
pose proof (bpow_gt_0 radix2 (- Z.min (dprec n) 3199)) as HB0.
pose proof (bpow_gt_0 radix2 (62 - Z.min (dprec n) 3199)) as HD0.
destruct (trr_reduce_parts n t quad neg r Hn Ft Ht0 H)
  as [(Hq & Hng & Hlo & Hhi) | (k & x0 & kr & y0 & Hk & Hx0 & Hy0 & Hkr & Hk0 & Hlo & Hhi & Ht)].
- (* [t <= 201/256]: [r] is the point [t], with [k = 0] and [ρ = t]. *)
  subst quad neg. rewrite Hlo in Hlo0. rewrite Hhi in Hhi45.
  exists 0, (B2R t).
  assert (Hw : wid r = 0%R) by (unfold wid; rewrite Hlo, Hhi; ring).
  assert (A : (0 <= B2R t * eps n)%R) by (apply Rmult_le_pos; lra).
  assert (B : (0 <= B2R t * (4 * eps n + bpow radix2 (62 - Z.min (dprec n) 3199)))%R)
    by (apply Rmult_le_pos; lra).
  split; [reflexivity |].
  split; [unfold encl_has; fold (lo_R r) (hi_R r); rewrite Hlo, Hhi; lra |].
  split; [lra |]. split; [cbv beta iota; ring |].
  rewrite Hw. split; lra.
- remember (if neg then x0 + y0 else x0 - y0)%R as rho eqn:Hrv.
  assert (Hhas : encl_has r rho).
  { unfold encl_has. fold (lo_R r) (hi_R r). rewrite Hlo, Hhi, Hrv.
    pose proof (dround_bounds n x0 Hn). pose proof (dround_bounds n kr Hn).
    destruct neg.
    - pose proof (dround_bounds n (dround n false x0 + 0) Hn).
      pose proof (dround_bounds n (dround n true x0 + dround n true kr) Hn). lra.
    - pose proof (dround_bounds n (dround n false x0 - dround n true kr) Hn).
      pose proof (dround_bounds n (dround n true x0 - 0) Hn). lra. }
  assert (Hrho : (0 <= rho <= 4 / 5)%R) by (unfold encl_has, lo_R, hi_R in *; lra).
  assert (Hw : (wid r <= 4 * rho * eps n + 2 * kr)%R).
  { unfold wid. rewrite Hlo, Hhi, Hrv. apply trr_wid; assumption. }
  assert (Ht' : (B2R t - IZR k * (PI / 2) = if neg then - rho else rho)%R)
    by (rewrite Ht, Hrv; destruct neg; cbv beta iota; ring).
  (* [2 kr <= ρ 2^(62 - min (dprec n) 3199)]: [kr = 0] if [k = 0], and
     otherwise [ρ >= 2^-61] ([km_distance]) and [kr < 2^-min (dprec n) 3199]. *)
  assert (Hkd : (2 * kr <= rho * bpow radix2 (62 - Z.min (dprec n) 3199))%R).
  { destruct (Z.eq_dec k 0) as [Hz | Hnz].
    - rewrite (Hk0 Hz).
      assert (0 <= rho * bpow radix2 (62 - Z.min (dprec n) 3199))%R
        by (apply Rmult_le_pos; lra).
      lra.
    - pose proof (km_distance t k Ft Hnz) as Hkm. rewrite Ht' in Hkm.
      assert (Hr61 : (bpow radix2 (-61) <= rho)%R).
      { destruct neg; [rewrite Rabs_Ropp in Hkm |]; rewrite Rabs_pos_eq in Hkm by lra; exact Hkm. }
      assert (A : (bpow radix2 (-61) * bpow radix2 (62 - Z.min (dprec n) 3199) <=
                   rho * bpow radix2 (62 - Z.min (dprec n) 3199))%R)
        by (apply Rmult_le_compat_r; lra).
      assert (C : (bpow radix2 (-61) * bpow radix2 (62 - Z.min (dprec n) 3199) =
                   2 * bpow radix2 (- Z.min (dprec n) 3199))%R).
      { rewrite <- bpow_plus.
        replace (-61 + (62 - Z.min (dprec n) 3199)) with (1 + - Z.min (dprec n) 3199) by lia.
        rewrite bpow_plus. reflexivity. }
      lra. }
  exists k, rho.
  split; [exact Hk |]. split; [exact Hhas |]. split; [exact Hrho |].
  split; [rewrite Ht, Hrv; destruct neg; cbv beta iota; ring |].
  split; lra.
Qed.
