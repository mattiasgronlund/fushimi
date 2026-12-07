(** The accurate stage of asin ([src/dyadic/atan/acc.rs]):
    [DyadicAtan.acc_asin_bounds], bounds on asin x from atan(t / √(1 -
    t^2)), or π/2 - atan(√(1 - t^2) / t) above [asin_s], for t = |x|, and
    [DyadicAtan.acc_asin_dir] and [DyadicAtan.acc_asin_near], the result
    where both bounds round to the same [f64], as [AccAtan.v] does for
    atan.

    [acc_asin_bounds_correct]: for a finite x, the two [Dyadic<2>]s that
    [acc_asin_bounds] gives bound asin x. The stage checks its own domain,
    2^-27 <= t < 1 ([le tiny_asin t && lt t DyadicExp.one]), and declines
    outside it, so the theorems need no range premise. There
    [DyadicAtan.acc_split] reads t as m 2^-k with 53 <= k <= 126 and m <
    2^k ([AccAtanFront.acc_split_unit]), so that tb = [m << 75] at 2^(-k -
    75) is t exactly, with [u128] bounds, and [DyadicAtan.sqrt1m m k]
    bounds √(1 - (m 2^-k)^2) = √((1 - t)(1 + t)) > 0
    ([AccAtanFront.sqrt1m_correct]). The two arms use
    [AccAtanAngle.acc_angle_correct], which holds for any estimate q, so
    neither needs the value of [asin_s] nor of the floats [rf] and [div]:
    - at or below [asin_s], atan(t / √((1 - t)(1 + t))) = asin t
      ([AtanIdent.asin_as_atan]), and [acc_turn 0 false] keeps the bounds;
    - above it, atan(√((1 - t)(1 + t)) / t) = acos t
      ([AtanIdent.acos_as_atan]), and [acc_turn 1 true] bounds π/2 - acos
      t = asin t (Stdlib [acos_asin]).
    The sign: for x < 0 ([lt x zero]), asin x = -asin |x| (Stdlib
    [asin_opp]), which [AccAtan.to_dyadics_correct] takes with [neg].

    [acc_asin_dir_correct] and [acc_asin_near_correct]: the [f64] where
    both bounds round to the same bits is the rounding of asin x
    ([AccAtan.round_dir_correct], [AccAtan.round_near_correct]);
    [acc_asin_dir_some] and [acc_asin_near_some]: neither panics on a
    finite x ([AccAtan.round_dir_some], [AccAtan.round_near_some]; where
    [acc_asin] declines, the result is [Some None]).

    [Assumptions.v] prints the lemmas of this file that
    [rocq/README.md] names. *)

From Stdlib Require Import ZArith Reals Lra Lia.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs DyRound DyConv DyDriver NearF64 DyConvNear
  DyDriverNear AccAtanArith AccAtanAngle AccAtanFront AccAtan.
From Fushimi Require AtanIdent.

Open Scope R_scope.

(** ** Helpers *)

Local Lemma pow2_R : forall s, (0 <= s)%Z -> IZR (2 ^ s) = bpow radix2 s.
Proof. intros s Hs. change (2 ^ s)%Z with (Zpower radix2 s). apply IZR_Zpower. exact Hs. Qed.

(** The [f64] literals [TINY_ASIN] = 2^-27 and [1.0], as
    [DyAtanTiny.asin_lit_tiny] and [DyExp.one_B2R]. *)
Local Lemma tiny_asin_lit :
  is_finite DyadicAtan.tiny_asin = true /\ B2R DyadicAtan.tiny_asin = bpow radix2 (-27).
Proof.
split; [vm_compute; reflexivity |].
rewrite <- (SF2R_B2SF _ _ DyadicAtan.tiny_asin).
let s := eval vm_compute in (B2SF DyadicAtan.tiny_asin) in
replace (B2SF DyadicAtan.tiny_asin) with s by (vm_compute; reflexivity).
cbn [SF2R cond_Zopp]; unfold F2R; cbn [Fnum Fexp].
change (IZR 4503599627370496) with (bpow radix2 52). rewrite <- bpow_plus.
reflexivity.
Qed.

Local Lemma one_lit : is_finite DyadicExp.one = true /\ B2R DyadicExp.one = 1.
Proof.
split; [vm_compute; reflexivity |].
rewrite <- SF2R_B2SF.
replace (B2SF DyadicExp.one) with (SpecFloat.S754_finite false 4503599627370496 (-52))
  by (vm_compute; reflexivity).
unfold SF2R, F2R. cbn [Fnum Fexp SpecFloat.cond_Zopp].
change (bpow radix2 (-52)) with (/ 4503599627370496)%R.
lra.
Qed.

(** ** The front: t and √((1 - t)(1 + t)) *)

(** For 2^-74 <= t < 1, tb = [m << 75] at 2^(-k - 75) is t, and the
    bounds of [sqrt1m m k] bound √((1 - t)(1 + t)), each a [u128]. *)
Local Lemma asin_front :
  forall t m k l h e,
  is_finite t = true -> bpow radix2 (-74) <= B2R t < 1 ->
  DyadicAtan.acc_split t = (m, k) -> DyadicAtan.sqrt1m m k = Some (l, h, e) ->
  (0 <= Z.shiftl m 75 < 2 ^ 128)%Z /\
  IZR (Z.shiftl m 75) * bpow radix2 (- k - 75) = B2R t /\
  (0 <= l < 2 ^ 128)%Z /\ (0 <= h < 2 ^ 128)%Z /\
  IZR l * bpow radix2 e <= sqrt ((1 - B2R t) * (1 + B2R t)) <= IZR h * bpow radix2 e.
Proof.
intros t m k l h e Ft Ht S R.
pose proof (acc_split_unit t Ft Ht) as U. rewrite S in U.
destruct U as (Hm & Hk & Hmk & Hv).
rewrite Z.shiftl_mul_pow2 by lia.
split.
{ (* m < 2^53, so m 2^75 < 2^128. *)
  assert (P75 : (0 < 2 ^ 75)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (E : (2 ^ 128 = 2 ^ 53 * 2 ^ 75)%Z) by reflexivity.
  split; [lia |]. rewrite E. apply Z.mul_lt_mono_pos_r; [exact P75 | lia]. }
split.
{ rewrite mult_IZR, pow2_R by lia. rewrite Rmult_assoc, <- bpow_plus.
  replace (75 + (- k - 75))%Z with (- k)%Z by ring. symmetry. exact Hv. }
destruct (sqrt1m_correct m k l h e ltac:(lia) Hmk R) as (Hl & Hh & B).
replace ((1 - B2R t) * (1 + B2R t)) with (1 - (IZR m * bpow radix2 (- k)) ^ 2)
  by (rewrite Hv; ring).
split; [exact Hl |]. split; [exact Hh | exact B].
Qed.

(** ** [acc_asin] *)

(** Where [acc_asin] gives [(rl, rh, neg)], the pairs bound asin |x| at
    2^-190, and [neg] gives the sign of asin x. *)
Local Lemma acc_asin_pairs :
  forall x rl rh neg,
  is_finite x = true -> DyadicAtan.acc_asin x = Some (rl, rh, neg) ->
  pair_ok rl /\ pair_ok rh /\
  IZR (pv rl) * bpow radix2 (-190) <= asin (Rabs (B2R x)) <= IZR (pv rh) * bpow radix2 (-190) /\
  (if neg then - asin (Rabs (B2R x)) else asin (Rabs (B2R x))) = asin (B2R x).
Proof.
intros x rl rh neg Fx H.
unfold DyadicAtan.acc_asin in H. cbv zeta in H.
assert (Ft : is_finite (Model.fabs x) = true)
  by (unfold Model.fabs; rewrite is_finite_Babs; exact Fx).
assert (Vt : B2R (Model.fabs x) = Rabs (B2R x)) by (unfold Model.fabs; apply B2R_Babs).
set (t := Model.fabs x) in H, Ft, Vt. clearbody t.
(* The sign: asin x = -asin |x| for x < 0. *)
assert (Sg : (if Model.lt x Model.zero then - asin (Rabs (B2R x)) else asin (Rabs (B2R x))) =
             asin (B2R x)).
{ unfold Model.lt. rewrite Bltb_correct by (exact Fx || reflexivity).
  change (B2R Model.zero) with 0.
  destruct (Rlt_bool_spec (B2R x) 0) as [X0 | X0].
  - rewrite Rabs_left by exact X0. rewrite asin_opp. ring.
  - rewrite Rabs_right by lra. reflexivity. }
(* The domain test: 2^-27 <= t < 1. *)
destruct tiny_asin_lit as [Fa Va]. destruct one_lit as [F1 V1].
destruct (Model.le DyadicAtan.tiny_asin t && Model.lt t DyadicExp.one) eqn:D;
  cbv beta iota delta [negb] in H; [| discriminate H].
apply andb_prop in D as [D1 D2].
unfold Model.le in D1. unfold Model.lt in D2.
rewrite Bleb_correct, Va in D1 by first [exact Fa | exact Ft].
rewrite Bltb_correct, V1 in D2 by first [exact Ft | exact F1].
destruct (Rle_bool_spec (bpow radix2 (-27)) (B2R t)) as [T0 | T0]; [| discriminate D1].
destruct (Rlt_bool_spec (B2R t) 1) as [T1 | T1]; [| discriminate D2].
assert (T74 : bpow radix2 (-74) <= B2R t)
  by (apply Rle_trans with (bpow radix2 (-27)); [apply bpow_le; lia | exact T0]).
assert (Tpos : 0 < B2R t) by (pose proof (bpow_gt_0 radix2 (-27)); lra).
assert (Spos : 0 < sqrt ((1 - B2R t) * (1 + B2R t))) by (apply sqrt_lt_R0; nra).
(* The front: tb is t, and [sqrt1m] bounds √((1 - t)(1 + t)). *)
destruct (DyadicAtan.acc_split t) as [m k] eqn:S. cbv beta iota in H.
destruct (DyadicAtan.sqrt1m m k) as [[[l h] e] |] eqn:R; cbv beta iota in H; [| discriminate H].
destruct (asin_front t m k l h e Ft (conj T74 T1) S R) as (Tb & Tv & Hl & Hh & Hs).
assert (Tn : IZR (Z.shiftl m 75) * bpow radix2 (- k - 75) <= B2R t <=
             IZR (Z.shiftl m 75) * bpow radix2 (- k - 75)) by (rewrite Tv; lra).
rewrite <- Vt.
destruct (Model.le t DyadicAtan.asin_s); cbv beta iota in H.
- (* at or below [asin_s]: asin t = atan(t / √((1 - t)(1 + t))), turn 0 *)
  match type of H with context [DyadicAtan.acc_angle ?a ?b ?c] =>
    destruct (DyadicAtan.acc_angle a b c) as [[al ah] |] eqn:A end;
    cbv beta iota in H; [| discriminate H].
  destruct (acc_angle_correct _ _ _ l h e _ al ah (B2R t) (sqrt ((1 - B2R t) * (1 + B2R t)))
    Tb Tb Hl Hh ltac:(lra) Spos Tn Hs A) as (Pl & Ph & Ah & Ha).
  rewrite <- (AtanIdent.asin_as_atan (B2R t)) in Ha by lra.
  pose proof (acc_turn_correct 0 false al ah (asin (B2R t)) ltac:(lia)
    ltac:(intros M; discriminate M) Pl Ph Ah Ha) as T.
  destruct (DyadicAtan.acc_turn 0 false (al, ah)) as [pl ph].
  injection H as <- <- <-.
  destruct T as (P1 & P2 & B). cbv beta iota in B. cbn [fst snd].
  split; [exact P1 |]. split; [exact P2 |]. split; [lra | rewrite Vt; exact Sg].
- (* above it: acos t = atan(√((1 - t)(1 + t)) / t), and π/2 - acos t =
     asin t, turn 1 minus *)
  match type of H with context [DyadicAtan.acc_angle ?a ?b ?c] =>
    destruct (DyadicAtan.acc_angle a b c) as [[al ah] |] eqn:A end;
    cbv beta iota in H; [| discriminate H].
  destruct (acc_angle_correct l h e _ _ _ _ al ah (sqrt ((1 - B2R t) * (1 + B2R t))) (B2R t)
    Hl Hh Tb Tb (sqrt_pos _) Tpos Hs Tn A) as (Pl & Ph & Ah & Ha).
  rewrite <- (AtanIdent.acos_as_atan (B2R t)) in Ha by lra.
  pose proof (acc_turn_correct 1 true al ah (acos (B2R t)) ltac:(lia)
    ltac:(intros _; lia) Pl Ph Ah Ha) as T.
  destruct (DyadicAtan.acc_turn 1 true (al, ah)) as [pl ph].
  injection H as <- <- <-.
  destruct T as (P1 & P2 & B). cbv beta iota in B. cbn [fst snd].
  rewrite (acos_asin (B2R t)) in B by lra.
  split; [exact P1 |]. split; [exact P2 |]. split; [lra | rewrite Vt; exact Sg].
Qed.

(** ** The theorems *)

Theorem acc_asin_bounds_correct :
  forall x l h, is_finite x = true ->
  DyadicAtan.acc_asin_bounds x = Some (Some (l, h)) ->
  dy_ok 2 l /\ dy_ok 2 h /\ Dyadic.dy_R l <= asin (B2R x) <= Dyadic.dy_R h.
Proof.
intros x l h Fx B.
unfold DyadicAtan.acc_asin_bounds in B.
destruct (DyadicAtan.acc_asin x) as [[[rl rh] neg] |] eqn:P; cbv beta iota in B;
  [| discriminate B].
destruct (acc_asin_pairs x rl rh neg Fx P) as (Pl & Ph & Hb & Hs).
destruct (to_dyadics_correct neg rl rh _ Pl Ph Hb) as (dl & dh & E & Hl & Hh & Hd).
rewrite E in B. cbv beta iota in B. injection B as <- <-.
rewrite Hs in Hd.
split; [exact Hl |]. split; [exact Hh | exact Hd].
Qed.

(** [acc_asin_bounds] never panics on a finite x: where [acc_asin]
    declines, it is [Some None]. *)
Local Lemma acc_asin_bounds_some :
  forall x, is_finite x = true -> DyadicAtan.acc_asin_bounds x <> None.
Proof.
intros x Fx. unfold DyadicAtan.acc_asin_bounds.
destruct (DyadicAtan.acc_asin x) as [[[rl rh] neg] |] eqn:P; cbv beta iota; [| discriminate].
destruct (acc_asin_pairs x rl rh neg Fx P) as (Pl & Ph & Hb & _).
destruct (to_dyadics_correct neg rl rh _ Pl Ph Hb) as (dl & dh & E & _).
rewrite E. cbv beta iota. discriminate.
Qed.

Theorem acc_asin_dir_correct :
  forall x (up : bool) v, is_finite x = true ->
  DyadicAtan.acc_asin_dir x up = Some (Some v) -> rounds up (asin (B2R x)) v.
Proof.
intros x up v Fx A.
unfold DyadicAtan.acc_asin_dir in A.
destruct (DyadicAtan.acc_asin_bounds x) as [[[l h] |] |] eqn:B; cbv beta iota in A.
- destruct (acc_asin_bounds_correct x l h Fx B) as (Hl & Hh & Hb).
  exact (round_dir_correct l h _ up v Hl Hh Hb A).
- cbv beta iota delta [DyadicAtan.round_dir] in A. discriminate A.
- discriminate A.
Qed.

Theorem acc_asin_near_correct :
  forall x v, is_finite x = true ->
  DyadicAtan.acc_asin_near x = Some (Some v) -> near_round (asin (B2R x)) v.
Proof.
intros x v Fx A.
unfold DyadicAtan.acc_asin_near in A.
destruct (DyadicAtan.acc_asin_bounds x) as [[[l h] |] |] eqn:B; cbv beta iota in A.
- destruct (acc_asin_bounds_correct x l h Fx B) as (Hl & Hh & Hb).
  exact (round_near_correct l h _ v Hl Hh Hb A).
- cbv beta iota delta [DyadicAtan.round_near] in A. discriminate A.
- discriminate A.
Qed.

Theorem acc_asin_dir_some :
  forall x (up : bool), is_finite x = true -> DyadicAtan.acc_asin_dir x up <> None.
Proof.
intros x up Fx. unfold DyadicAtan.acc_asin_dir.
destruct (DyadicAtan.acc_asin_bounds x) as [[[l h] |] |] eqn:B; cbv beta iota.
- destruct (acc_asin_bounds_correct x l h Fx B) as (Hl & Hh & _).
  exact (round_dir_some l h up Hl Hh).
- cbv beta iota delta [DyadicAtan.round_dir]. discriminate.
- exfalso. exact (acc_asin_bounds_some x Fx B).
Qed.

Theorem acc_asin_near_some :
  forall x, is_finite x = true -> DyadicAtan.acc_asin_near x <> None.
Proof.
intros x Fx. unfold DyadicAtan.acc_asin_near.
destruct (DyadicAtan.acc_asin_bounds x) as [[[l h] |] |] eqn:B; cbv beta iota.
- destruct (acc_asin_bounds_correct x l h Fx B) as (Hl & Hh & _).
  exact (round_near_some l h Hl Hh).
- cbv beta iota delta [DyadicAtan.round_near]. discriminate.
- exfalso. exact (acc_asin_bounds_some x Fx B).
Qed.
