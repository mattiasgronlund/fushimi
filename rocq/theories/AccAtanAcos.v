(** The accurate stage of acos ([src/dyadic/atan/acc.rs]):
    [DyadicAtan.acc_acos_bounds], bounds on acos x from k π/2 ± atan(t /
    √(1 - t^2)) or atan(√(1 - t^2) / t), for t = |x| and k in [[0, 2]] by
    the sign of x and the side of [asin_s], and [DyadicAtan.acc_acos_dir]
    and [DyadicAtan.acc_acos_near], the result where both bounds round to
    the same [f64], as [AccAtan.v] does for atan.

    [acc_acos_bounds_correct]: for a finite x where [acc_acos_bounds]
    gives two [Dyadic<2>]s, they bound acos x. The stage checks its own
    domain, 2^-74 <= t < 1, and gives [Some None] outside it, so the
    theorems need no range. In it, t = m 2^-k exactly
    ([AccAtanFront.acc_split_unit]), which [tb = (m 2^75, m 2^75, -k -
    75)] stands for with [u128] bounds, and [sqrt1m m k] bounds r = √(1 -
    (m 2^-k)^2) = √((1 - t)(1 + t)) > 0 ([AccAtanFront.sqrt1m_correct]).
    [acc_angle r tb] then bounds atan(r / t) = acos t
    ([AtanIdent.acos_as_atan]), and [acc_angle tb r] bounds atan(t / r) =
    asin t ([AtanIdent.asin_as_atan]), at 2^-190 with the high bound below
    2^190 ([AccAtanAngle.acc_angle_correct], whatever the estimate [div rf
    t] or [div t rf]). [acc_turn k minus] ([AccAtanAngle.acc_turn_correct])
    makes of them, by Stdlib's [acos_asin] (acos t = π/2 - asin t) and
    [acos_opp] (acos(-t) = π - acos t):
    - x >= 0, t >= [asin_s]: 0 π/2 + acos t = acos x;
    - x >= 0, t < [asin_s]: π/2 - asin t = acos x;
    - x < 0, t < [asin_s]: π/2 + asin t = π - acos t = acos x;
    - x < 0, t >= [asin_s]: 2 π/2 - acos t = acos x.
    No arm needs the value of [asin_s]. [AccAtan.to_dyadics_correct] makes
    [Dyadic<2>]s of the bounds.

    [acc_acos_dir_correct] and [acc_acos_near_correct]: the [f64] where
    both bounds round to the same bits is the rounding of acos x
    ([AccAtan.round_dir_correct], [AccAtan.round_near_correct]), as
    [AccPow.v] does for pow; [acc_acos_dir_some] and [acc_acos_near_some]:
    neither panics on a finite x.

    [Assumptions.v] prints the lemmas of this file that
    [rocq/README.md] names. *)

From Stdlib Require Import ZArith Reals Lra Lia.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs DyRound DyConv DyDriver NearF64 DyConvNear
  DyDriverNear AccAtanArith AccAtanAngle AccAtanFront AccAtan.
From Fushimi Require AtanIdent.

Open Scope R_scope.

(** ** Helpers *)

(** [Some x = Some y] gives [x = y] with [x] as it is, as in
    [AccAtanArith.v]. *)
Local Lemma some_eq : forall (A : Type) (x y : A), Some x = Some y -> x = y.
Proof. intros A x y H. injection H. intros E. exact E. Qed.

Local Lemma pow2_R : forall s, (0 <= s)%Z -> IZR (2 ^ s) = bpow radix2 s.
Proof. intros s Hs. change (2 ^ s)%Z with (Zpower radix2 s). apply IZR_Zpower. exact Hs. Qed.

Local Lemma le_true :
  forall x y, is_finite x = true -> is_finite y = true -> Model.le x y = true -> B2R x <= B2R y.
Proof.
intros x y Fx Fy H. unfold Model.le in H. rewrite Bleb_correct in H by assumption.
destruct (Rle_bool_spec (B2R x) (B2R y)); [assumption | discriminate].
Qed.

Local Lemma lt_true :
  forall x y, is_finite x = true -> is_finite y = true -> Model.lt x y = true -> B2R x < B2R y.
Proof.
intros x y Fx Fy H. unfold Model.lt in H. rewrite Bltb_correct in H by assumption.
destruct (Rlt_bool_spec (B2R x) (B2R y)); [assumption | discriminate].
Qed.

Local Lemma ge_true :
  forall x y, is_finite x = true -> is_finite y = true -> Model.ge x y = true -> B2R y <= B2R x.
Proof.
intros x y Fx Fy H. unfold Model.ge in H. rewrite Bleb_correct in H by assumption.
destruct (Rle_bool_spec (B2R y) (B2R x)); [assumption | discriminate].
Qed.

Local Lemma ge_false :
  forall x y, is_finite x = true -> is_finite y = true -> Model.ge x y = false -> B2R x < B2R y.
Proof.
intros x y Fx Fy H. unfold Model.ge in H. rewrite Bleb_correct in H by assumption.
destruct (Rle_bool_spec (B2R y) (B2R x)); [discriminate | assumption].
Qed.

(** The [f64] literals [TINY_ACOS], 2^-74, and [1.0], as
    [DyAtanTiny.asin_lit_tiny] and [DyExp.one_B2R]. *)
Local Lemma tiny_acos_R :
  is_finite DyadicAtan.tiny_acos = true /\ B2R DyadicAtan.tiny_acos = bpow radix2 (-74).
Proof.
split; [vm_compute; reflexivity |].
rewrite <- (SF2R_B2SF _ _ DyadicAtan.tiny_acos).
let s := eval vm_compute in (B2SF DyadicAtan.tiny_acos) in
replace (B2SF DyadicAtan.tiny_acos) with s by (vm_compute; reflexivity).
cbn [SF2R cond_Zopp]; unfold F2R; cbn [Fnum Fexp].
change (IZR 4503599627370496) with (bpow radix2 52). rewrite <- bpow_plus.
reflexivity.
Qed.

Local Lemma one_R : is_finite DyadicExp.one = true /\ B2R DyadicExp.one = 1.
Proof.
split; [vm_compute; reflexivity |].
rewrite <- SF2R_B2SF.
replace (B2SF DyadicExp.one) with (SpecFloat.S754_finite false 4503599627370496 (-52))
  by (vm_compute; reflexivity).
unfold SF2R, F2R. cbn [Fnum Fexp SpecFloat.cond_Zopp].
change (bpow radix2 (-52)) with (/ 4503599627370496).
lra.
Qed.

(** ** The front: t and √((1 - t)(1 + t)) *)

(** For t in [2^-74, 1), [tb] stands for t exactly with [u128] bounds,
    and [sqrt1m] bounds √((1 - t)(1 + t)), which is positive. *)
Local Lemma acos_front :
  forall t m k l h e,
  is_finite t = true -> bpow radix2 (-74) <= B2R t < 1 ->
  DyadicAtan.acc_split t = (m, k) -> DyadicAtan.sqrt1m m k = Some (l, h, e) ->
  (0 <= Z.shiftl m 75 < 2 ^ 128)%Z /\
  IZR (Z.shiftl m 75) * bpow radix2 (- k - 75) = B2R t /\
  (0 <= l < 2 ^ 128)%Z /\ (0 <= h < 2 ^ 128)%Z /\
  IZR l * bpow radix2 e <= sqrt ((1 - B2R t) * (1 + B2R t)) <= IZR h * bpow radix2 e /\
  0 < sqrt ((1 - B2R t) * (1 + B2R t)).
Proof.
intros t m k l h e Ft Ht Sp S.
pose proof (acc_split_unit t Ft Ht) as U. rewrite Sp in U.
destruct U as (Hm & Hk & Hmk & Hv).
rewrite Z.shiftl_mul_pow2 by lia.
assert (P75 : (0 < 2 ^ 75)%Z) by reflexivity.
assert (P128 : (2 ^ 128 = 2 ^ 53 * 2 ^ 75)%Z) by reflexivity.
split; [nia |].
split.
{ rewrite Hv, mult_IZR, (pow2_R 75) by lia.
  rewrite Rmult_assoc, <- bpow_plus.
  replace (75 + (- k - 75))%Z with (- k)%Z by lia. reflexivity. }
destruct (sqrt1m_correct m k l h e ltac:(lia) Hmk S) as (Hl & Hh & Hs).
rewrite <- Hv in Hs.
replace (1 - B2R t ^ 2) with ((1 - B2R t) * (1 + B2R t)) in Hs by ring.
split; [exact Hl |]. split; [exact Hh |]. split; [exact Hs |].
apply sqrt_lt_R0.
pose proof (bpow_gt_0 radix2 (-74)).
apply Rmult_lt_0_compat; lra.
Qed.

(** ** The turn *)

(** Bounds on y from [acc_angle], where it gives them, and [acc_turn kk
    minus] of them bound kk π/2 ± y. *)
Local Lemma turn_some :
  forall (o : option (DyadicAtan.Pair * DyadicAtan.Pair)) kk minus y rl rh,
  (forall lo hi, o = Some (lo, hi) ->
   pair_ok lo /\ pair_ok hi /\ (pv hi < 2 ^ 190)%Z /\
   IZR (pv lo) * bpow radix2 (-190) <= y <= IZR (pv hi) * bpow radix2 (-190)) ->
  (0 <= kk <= 2)%Z -> (minus = true -> (1 <= kk)%Z) ->
  match o with Some a => Some (DyadicAtan.acc_turn kk minus a) | None => None end =
    Some (rl, rh) ->
  pair_ok rl /\ pair_ok rh /\
  IZR (pv rl) * bpow radix2 (-190) <= IZR kk * (PI / 2) + (if minus then - y else y) <=
  IZR (pv rh) * bpow radix2 (-190).
Proof.
intros o kk minus y rl rh Ho Hk Hm H.
destruct o as [[lo hi] |]; cbv beta iota in H; [| discriminate H].
destruct (Ho lo hi eq_refl) as (Pl & Ph & Hh & Hy).
pose proof (acc_turn_correct kk minus lo hi y Hk Hm Pl Ph Hh Hy) as T.
apply some_eq in H. rewrite H in T. exact T.
Qed.

(** ** [acc_acos] *)

(** Where [acc_acos] gives two pairs, they bound acos x at 2^-190. *)
Local Lemma acc_acos_pairs :
  forall x rl rh,
  is_finite x = true -> DyadicAtan.acc_acos x = Some (rl, rh) ->
  pair_ok rl /\ pair_ok rh /\
  IZR (pv rl) * bpow radix2 (-190) <= acos (B2R x) <= IZR (pv rh) * bpow radix2 (-190).
Proof.
intros x rl rh Fx H.
unfold DyadicAtan.acc_acos in H. cbv zeta in H.
assert (Ft : is_finite (fabs x) = true) by (unfold fabs; rewrite is_finite_Babs; exact Fx).
assert (Et : B2R (fabs x) = Rabs (B2R x)) by (unfold fabs; apply B2R_Babs).
set (t := fabs x) in *. clearbody t.
(* The domain: 2^-74 <= t < 1. *)
destruct (Model.le DyadicAtan.tiny_acos t && Model.lt t DyadicExp.one) eqn:D;
  cbv [negb] in H; [| discriminate H].
apply andb_prop in D as [D1 D2].
destruct tiny_acos_R as [Fs Es]. destruct one_R as [F1 E1].
apply le_true in D1; [| exact Fs | exact Ft]. apply lt_true in D2; [| exact Ft | exact F1].
rewrite Es in D1. rewrite E1 in D2.
assert (Ht : bpow radix2 (-74) <= B2R t < 1) by (split; assumption).
pose proof (bpow_gt_0 radix2 (-74)) as B74.
destruct (DyadicAtan.acc_split t) as [m k] eqn:Sp. cbv beta iota in H.
destruct (DyadicAtan.sqrt1m m k) as [[[l h] e] |] eqn:S; cbv beta iota in H;
  [| discriminate H].
destruct (acos_front t m k l h e Ft Ht Sp S) as (Hn & En & Hl & Hh & Hs & Rp).
assert (Hnb : IZR (Z.shiftl m 75) * bpow radix2 (- k - 75) <= B2R t <=
              IZR (Z.shiftl m 75) * bpow radix2 (- k - 75)) by lra.
(* The two angles: atan(r / t) = acos t and atan(t / r) = asin t. *)
assert (Aacos : forall q lo hi,
          DyadicAtan.acc_angle (l, h, e) (Z.shiftl m 75, Z.shiftl m 75, (- k - 75)%Z) q =
            Some (lo, hi) ->
          pair_ok lo /\ pair_ok hi /\ (pv hi < 2 ^ 190)%Z /\
          IZR (pv lo) * bpow radix2 (-190) <= acos (B2R t) <= IZR (pv hi) * bpow radix2 (-190)).
{ intros q lo hi A. rewrite (AtanIdent.acos_as_atan (B2R t)) by lra.
  exact (acc_angle_correct _ _ _ _ _ _ q lo hi (sqrt ((1 - B2R t) * (1 + B2R t))) (B2R t)
           Hl Hh Hn Hn (Rlt_le _ _ Rp) ltac:(lra) Hs Hnb A). }
assert (Aasin : forall q lo hi,
          DyadicAtan.acc_angle (Z.shiftl m 75, Z.shiftl m 75, (- k - 75)%Z) (l, h, e) q =
            Some (lo, hi) ->
          pair_ok lo /\ pair_ok hi /\ (pv hi < 2 ^ 190)%Z /\
          IZR (pv lo) * bpow radix2 (-190) <= asin (B2R t) <= IZR (pv hi) * bpow radix2 (-190)).
{ intros q lo hi A. rewrite (AtanIdent.asin_as_atan (B2R t)) by lra.
  exact (acc_angle_correct _ _ _ _ _ _ q lo hi (B2R t) (sqrt ((1 - B2R t) * (1 + B2R t)))
           Hn Hn Hl Hh ltac:(lra) Rp Hnb Hs A). }
pose proof (acos_asin (B2R t) ltac:(lra)) as Aa.
destruct (Model.ge x Model.zero) eqn:G; cbv beta iota in H.
- (* x >= 0, so x = t. *)
  apply ge_true in G; [| exact Fx | reflexivity].
  change (B2R Model.zero) with 0 in G.
  rewrite Rabs_pos_eq in Et by exact G. rewrite <- Et.
  destruct (Model.ge t DyadicAtan.asin_s); cbv beta iota in H.
  + (* acos t *)
    destruct (turn_some _ 0 false _ rl rh (Aacos _) ltac:(lia)
                ltac:(intros M; discriminate M) H) as (Pl & Ph & B1 & B2).
    cbv beta iota in B1, B2.
    split; [exact Pl |]. split; [exact Ph |]. split; lra.
  + (* π/2 - asin t *)
    destruct (turn_some _ 1 true _ rl rh (Aasin _) ltac:(lia) ltac:(intros _; lia) H)
      as (Pl & Ph & B1 & B2).
    cbv beta iota in B1, B2.
    split; [exact Pl |]. split; [exact Ph |]. rewrite Aa. split; lra.
- (* x < 0, so x = -t. *)
  apply ge_false in G; [| exact Fx | reflexivity].
  change (B2R Model.zero) with 0 in G.
  rewrite Rabs_left in Et by exact G.
  replace (B2R x) with (- B2R t) by lra. rewrite acos_opp.
  destruct (Model.lt t DyadicAtan.asin_s); cbv beta iota in H.
  + (* π/2 + asin t *)
    destruct (turn_some _ 1 false _ rl rh (Aasin _) ltac:(lia)
                ltac:(intros M; discriminate M) H) as (Pl & Ph & B1 & B2).
    cbv beta iota in B1, B2.
    split; [exact Pl |]. split; [exact Ph |]. rewrite Aa. split; lra.
  + (* π - acos t *)
    destruct (turn_some _ 2 true _ rl rh (Aacos _) ltac:(lia) ltac:(intros _; lia) H)
      as (Pl & Ph & B1 & B2).
    cbv beta iota in B1, B2.
    split; [exact Pl |]. split; [exact Ph |]. split; lra.
Qed.

(** ** The theorems *)

Theorem acc_acos_bounds_correct :
  forall x l h,
  is_finite x = true -> DyadicAtan.acc_acos_bounds x = Some (Some (l, h)) ->
  dy_ok 2 l /\ dy_ok 2 h /\ Dyadic.dy_R l <= acos (B2R x) <= Dyadic.dy_R h.
Proof.
intros x l h Fx B.
unfold DyadicAtan.acc_acos_bounds in B.
destruct (DyadicAtan.acc_acos x) as [[rl rh] |] eqn:A; cbv beta iota in B;
  [| discriminate B].
destruct (acc_acos_pairs x rl rh Fx A) as (Pl & Ph & Hb).
destruct (to_dyadics_correct false rl rh _ Pl Ph Hb) as (l' & h' & E & Hl & Hh & Hy).
rewrite E in B. cbv beta iota in B.
apply some_eq, some_eq in B. apply pair_equal_spec in B as [<- <-].
split; [exact Hl |]. split; [exact Hh | exact Hy].
Qed.

Theorem acc_acos_dir_correct :
  forall x (up : bool) v,
  is_finite x = true -> DyadicAtan.acc_acos_dir x up = Some (Some v) ->
  rounds up (acos (B2R x)) v.
Proof.
intros x up v Fx A.
unfold DyadicAtan.acc_acos_dir in A.
destruct (DyadicAtan.acc_acos_bounds x) as [[[l h] |] |] eqn:B; cbv beta iota in A.
- destruct (acc_acos_bounds_correct x l h Fx B) as (Hl & Hh & Hb).
  exact (round_dir_correct l h _ up v Hl Hh Hb A).
- cbv [DyadicAtan.round_dir] in A. discriminate A.
- discriminate A.
Qed.

Theorem acc_acos_near_correct :
  forall x v,
  is_finite x = true -> DyadicAtan.acc_acos_near x = Some (Some v) ->
  near_round (acos (B2R x)) v.
Proof.
intros x v Fx A.
unfold DyadicAtan.acc_acos_near in A.
destruct (DyadicAtan.acc_acos_bounds x) as [[[l h] |] |] eqn:B; cbv beta iota in A.
- destruct (acc_acos_bounds_correct x l h Fx B) as (Hl & Hh & Hb).
  exact (round_near_correct l h _ v Hl Hh Hb A).
- cbv [DyadicAtan.round_near] in A. discriminate A.
- discriminate A.
Qed.

(** Neither panics: [acc_acos_bounds] gives [Some None] where [acc_acos]
    gives [None], and two normalized [Dyadic<2>]s otherwise. *)
Theorem acc_acos_dir_some :
  forall x (up : bool), is_finite x = true -> DyadicAtan.acc_acos_dir x up <> None.
Proof.
intros x up Fx.
unfold DyadicAtan.acc_acos_dir, DyadicAtan.acc_acos_bounds.
destruct (DyadicAtan.acc_acos x) as [[rl rh] |] eqn:A; cbv beta iota.
- destruct (acc_acos_pairs x rl rh Fx A) as (Pl & Ph & Hb).
  destruct (to_dyadics_correct false rl rh _ Pl Ph Hb) as (l & h & E & Hl & Hh & _).
  rewrite E. cbv beta iota. exact (round_dir_some l h up Hl Hh).
- cbv [DyadicAtan.round_dir]. discriminate.
Qed.

Theorem acc_acos_near_some :
  forall x, is_finite x = true -> DyadicAtan.acc_acos_near x <> None.
Proof.
intros x Fx.
unfold DyadicAtan.acc_acos_near, DyadicAtan.acc_acos_bounds.
destruct (DyadicAtan.acc_acos x) as [[rl rh] |] eqn:A; cbv beta iota.
- destruct (acc_acos_pairs x rl rh Fx A) as (Pl & Ph & Hb).
  destruct (to_dyadics_correct false rl rh _ Pl Ph Hb) as (l & h & E & Hl & Hh & _).
  rewrite E. cbv beta iota. exact (round_near_some l h Hl Hh).
- cbv [DyadicAtan.round_near]. discriminate.
Qed.
