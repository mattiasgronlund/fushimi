(** The accurate stage of atan, asin and acos ([src/dyadic/atan/acc.rs]),
    which the drivers of [src/dyadic/atan.rs] try after the fast path and
    before [ziv] and [ziv_near]: bounds on the result at 2^-190, rounded
    outward to [Dyadic<2>]s ([DyadicAtan.to_dyadics]), and a result only
    where both round to the same [f64] ([DyadicAtan.round_dir] and
    [DyadicAtan.round_near]), as in [AccPow.v].

    The last step, which asin ([AccAtanAsin.v]) and acos ([AccAtanAcos.v])
    share: [to_dyadics_correct], that the [Dyadic<2>]s of two 256-bit
    bounds [rl 2^-190 <= y <= rh 2^-190] bound [y], or [-y] for a negative
    result; [round_dir_correct] and [round_near_correct], that the [f64]
    where both [Dyadic<2>]s round to the same bits is the rounding of any
    [y] between them, as in the rounding test of [ziv]
    ([DyDriver.round_between], [DyDriverNear.near_between]); and
    [round_dir_some] and [round_near_some], that neither panics.

    The stage of atan, for every finite x: [acc_atan_bounds_correct], that
    the [Dyadic<2>]s of [DyadicAtan.acc_atan_bounds], where it gives them,
    bound atan x; [acc_atan_dir_correct] and [acc_atan_near_correct], that
    a result of [DyadicAtan.acc_atan_dir] or [DyadicAtan.acc_atan_near] is
    the rounding of atan x; and [acc_atan_dir_some] and
    [acc_atan_near_some], that neither panics. The stage checks its own
    domain 2^-27 <= t < 2^54, t = |x|, and gives [Some None] outside it,
    so the theorems need no range. Inside it, t = m 2^-k exactly
    ([AccAtanFront.acc_split_correct]), so [(m 2^75, m 2^75, -k - 75)]
    stands for t in [u128]s, and [(2^127, 2^127, -127)] for 1; for t <=
    1, [AccAtanAngle.acc_angle_correct] bounds atan(t / 1) and
    [acc_turn 0] keeps it; above 1, it bounds atan(1 / t) and [acc_turn 1]
    subtracts it from π/2, which gives atan t
    ([AtanIdent.atan_half_inv]). The sign of x comes last, by atan(-t) =
    -atan t ([acc_atan_pairs]).

    [Assumptions.v] prints the lemmas of this file that
    [rocq/README.md] names. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs DyRound DyConv DyDriver NearF64 DyConvNear
  DyDriverNear AccAtanArith.
From Fushimi Require Encoding AccAtanAngle AccAtanFront AtanIdent.

Open Scope R_scope.

(** The four limbs [[lo mod 2^64, lo >> 64, hi mod 2^64, hi >> 64]] of a
    pair [(hi, lo)] stand for [pv (hi, lo)], and [Dyadic.round] at 2
    limbs of them and the exponent -190, without a sticky bit, is
    [dround 2 up] of [pv (hi, lo) 2^-190], negated if [neg]. *)
Lemma pair_round_correct :
  forall neg hi lo up,
  pair_ok (hi, lo) ->
  exists d,
  Dyadic.round 2 neg
    (lo mod 2 ^ 64 :: Z.shiftr lo 64 :: hi mod 2 ^ 64 :: Z.shiftr hi 64 :: nil)%Z (-190) false up
    = Some d /\
  dy_ok 2 d /\
  Dyadic.dy_R d = dround 2 up (cond_Ropp neg (IZR (pv (hi, lo)) * bpow radix2 (-190))).
Proof.
intros neg hi lo up [Hh Hl]. cbn [fst snd] in Hh, Hl.
assert (L2 : level_ok 2) by (unfold level_ok; lia).
rewrite !Z.shiftr_div_pow2 by lia.
(* Each half of the pair is two limbs. *)
assert (Q : forall m, (0 <= m < 2 ^ 128)%Z ->
            (0 <= m mod 2 ^ 64 < 2 ^ 64)%Z /\ (0 <= m / 2 ^ 64 < 2 ^ 64)%Z /\
            m = (m mod 2 ^ 64 + 2 ^ 64 * (m / 2 ^ 64))%Z).
{ intros m Hm. split; [apply Z.mod_pos_bound; lia |]. split.
  - split; [apply Z.div_pos; lia |].
    apply Z.div_lt_upper_bound; [lia |]. rewrite <- Z.pow_add_r by lia. exact (proj2 Hm).
  - pose proof (Z.div_mod m (2 ^ 64) ltac:(lia)). lia. }
destruct (Q lo Hl) as (L0 & L1 & Lv). destruct (Q hi Hh) as (H0 & H1 & Hv).
set (x := (lo mod 2 ^ 64)%Z :: (lo / 2 ^ 64)%Z :: (hi mod 2 ^ 64)%Z :: (hi / 2 ^ 64)%Z :: nil).
assert (Hx : limbs_ok x) by (unfold limbs_ok, x; repeat constructor; lia).
assert (Hval : Limbs.val x = pv (hi, lo)).
{ unfold x, pv. cbn [Limbs.val fst snd]. lia. }
(* The exponent [-190 + bits(pv) - 128] of the result is far from the
   ends of [i64], as [pv < 2^256]. *)
assert (He : (Limbs.val x = 0 \/
              - 2 ^ 63 <= -190 + nat_bits (Limbs.val x) - dprec 2 < 2 ^ 63 - 1)%Z).
{ rewrite Hval. unfold nat_bits. change (dprec 2) with 128%Z.
  destruct (Z.eqb_spec (pv (hi, lo)) 0) as [E0 | E0]; [left; exact E0 | right].
  assert (Hb : (Z.log2 (pv (hi, lo)) < 256)%Z)
    by (apply Z.log2_lt_pow2; unfold pv in *; cbn [fst snd] in *; lia).
  pose proof (Z.log2_nonneg (pv (hi, lo))). lia. }
destruct (round_correct 2 neg x (-190)%Z false up 0 L2 Hx eq_refl He) as (d & Ed & Hd & Rd).
exists d. split; [exact Ed |]. split; [exact Hd |].
rewrite Rd, Hval, Rplus_0_r. reflexivity.
Qed.

(** Where two pairs bound [y] at 2^-190, [to_dyadics] gives two
    [Dyadic<2>]s that bound [y], or [-y] if [neg]: the bound below is
    rounded down, and the one above rounded up. *)
Theorem to_dyadics_correct :
  forall neg rl rh y,
  pair_ok rl -> pair_ok rh ->
  IZR (pv rl) * bpow radix2 (-190) <= y <= IZR (pv rh) * bpow radix2 (-190) ->
  exists l h,
  DyadicAtan.to_dyadics neg (rl, rh) = Some (l, h) /\ dy_ok 2 l /\ dy_ok 2 h /\
  Dyadic.dy_R l <= (if neg then - y else y) <= Dyadic.dy_R h.
Proof.
intros neg [hl ll] [hh lh] y Ol Oh Hy.
assert (L2 : level_ok 2) by (unfold level_ok; lia).
unfold DyadicAtan.to_dyadics. cbv beta iota zeta.
pose proof (dround_bounds 2 (cond_Ropp neg (IZR (pv (hh, lh)) * bpow radix2 (-190))) L2) as Bh.
pose proof (dround_bounds 2 (cond_Ropp neg (IZR (pv (hl, ll)) * bpow radix2 (-190))) L2) as Bl.
destruct neg.
- (* -y is between -(rh 2^-190) and -(rl 2^-190). *)
  destruct (pair_round_correct true hh lh false Oh) as (dl & El & Hl & Rl).
  destruct (pair_round_correct true hl ll true Ol) as (dh & Eh & Hh & Rh).
  rewrite El, Eh. exists dl, dh.
  split; [reflexivity |]. split; [exact Hl |]. split; [exact Hh |].
  rewrite Rl, Rh. cbn [cond_Ropp] in Bl, Bh |- *. lra.
- destruct (pair_round_correct false hl ll false Ol) as (dl & El & Hl & Rl).
  destruct (pair_round_correct false hh lh true Oh) as (dh & Eh & Hh & Rh).
  rewrite El, Eh. exists dl, dh.
  split; [reflexivity |]. split; [exact Hl |]. split; [exact Hh |].
  rewrite Rl, Rh. cbn [cond_Ropp] in Bl, Bh |- *. lra.
Qed.

(** Where both bounds round to the same bits, the result is the rounding
    of every [y] between them. *)
Theorem round_dir_correct :
  forall l h y up v,
  dy_ok 2 l -> dy_ok 2 h -> Dyadic.dy_R l <= y <= Dyadic.dy_R h ->
  DyadicAtan.round_dir (Some (l, h)) up = Some (Some v) -> rounds up y v.
Proof.
intros l h y up v Hl Hh Hb A.
assert (L2 : level_ok 2) by (unfold level_ok; lia).
unfold DyadicAtan.round_dir in A. cbv beta iota in A.
destruct (to_f64_correct 2 l up L2 Hl) as (a & Ea & Ra).
destruct (to_f64_correct 2 h up L2 Hh) as (b & Eb & Rb).
rewrite Ea, Eb in A. cbv beta iota in A.
destruct (Z.eqb_spec (to_bits a) (to_bits b)) as [Q |]; cbv beta iota in A;
  [| discriminate A].
injection A as <-.
(* The same bits are the same [f64], which [eq] takes as equal to itself
   as it is not a NaN. *)
assert (a = b) as <-.
{ rewrite <- (Encoding.from_to_bits a), <- (Encoding.from_to_bits b), Q. reflexivity. }
exact (round_between _ _ _ _ _ _ Hb Ra Rb (round_same _ _ _ _ Ra Ra)).
Qed.

Theorem round_near_correct :
  forall l h y v,
  dy_ok 2 l -> dy_ok 2 h -> Dyadic.dy_R l <= y <= Dyadic.dy_R h ->
  DyadicAtan.round_near (Some (l, h)) = Some (Some v) -> near_round y v.
Proof.
intros l h y v Hl Hh Hb A.
assert (L2 : level_ok 2) by (unfold level_ok; lia).
unfold DyadicAtan.round_near in A. cbv beta iota in A.
destruct (to_f64_near_correct 2 l L2 Hl) as (a & Ea & Ra & _).
destruct (to_f64_near_correct 2 h L2 Hh) as (b & Eb & Rb & _).
rewrite Ea, Eb in A. cbv beta iota in A.
destruct (Z.eqb_spec (to_bits a) (to_bits b)) as [Q |]; cbv beta iota in A;
  [| discriminate A].
injection A as <-.
assert (a = b) as <-.
{ rewrite <- (Encoding.from_to_bits a), <- (Encoding.from_to_bits b), Q. reflexivity. }
exact (near_between _ _ _ _ Hb Ra Rb).
Qed.

(** Neither panics on two normalized [Dyadic<2>]s. *)
Theorem round_dir_some :
  forall l h up, dy_ok 2 l -> dy_ok 2 h -> DyadicAtan.round_dir (Some (l, h)) up <> None.
Proof.
intros l h up Hl Hh.
assert (L2 : level_ok 2) by (unfold level_ok; lia).
unfold DyadicAtan.round_dir. cbv beta iota.
destruct (to_f64_correct 2 l up L2 Hl) as (a & Ea & _).
destruct (to_f64_correct 2 h up L2 Hh) as (b & Eb & _).
rewrite Ea, Eb. cbv beta iota. discriminate.
Qed.

Theorem round_near_some :
  forall l h, dy_ok 2 l -> dy_ok 2 h -> DyadicAtan.round_near (Some (l, h)) <> None.
Proof.
intros l h Hl Hh.
assert (L2 : level_ok 2) by (unfold level_ok; lia).
unfold DyadicAtan.round_near. cbv beta iota.
destruct (to_f64_near_correct 2 l L2 Hl) as (a & Ea & _).
destruct (to_f64_near_correct 2 h L2 Hh) as (b & Eb & _).
rewrite Ea, Eb. cbv beta iota. discriminate.
Qed.

(** ** The stage of atan *)

(** [Some x = Some y] gives [x = y] with [x] as it is, as in
    [AccAtanArith.v]. *)
Local Lemma some_eq : forall (A : Type) (x y : A), Some x = Some y -> x = y.
Proof. intros A x y H. injection H. intros E. exact E. Qed.

Local Lemma pow2_R : forall s, (0 <= s)%Z -> IZR (2 ^ s) = bpow radix2 s.
Proof. intros s Hs. change (2 ^ s)%Z with (Zpower radix2 s). apply IZR_Zpower. exact Hs. Qed.

(** The literals [TINY_ASIN] = 2^-27 and [1.0], as
    [DyAtanTiny.asin_lit_tiny] and [DyExp.one_B2R]. *)
Local Lemma tiny_facts :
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

Local Lemma one_facts : is_finite DyadicExp.one = true /\ B2R DyadicExp.one = 1.
Proof.
split; [vm_compute; reflexivity |].
rewrite <- SF2R_B2SF.
replace (B2SF DyadicExp.one) with (SpecFloat.S754_finite false 4503599627370496 (-52))
  by (vm_compute; reflexivity).
unfold SF2R, F2R. cbn [Fnum Fexp SpecFloat.cond_Zopp].
change (bpow radix2 (-52)) with (/ 4503599627370496).
lra.
Qed.

(** Where [acc_atan] gives two pairs and a sign, the pairs bound atan |x|
    at 2^-190, and the sign takes it to atan x. *)
Local Lemma acc_atan_pairs :
  forall x rl rh neg,
  is_finite x = true ->
  DyadicAtan.acc_atan x = Some (rl, rh, neg) ->
  pair_ok rl /\ pair_ok rh /\
  IZR (pv rl) * bpow radix2 (-190) <= atan (Rabs (B2R x)) <= IZR (pv rh) * bpow radix2 (-190) /\
  (if neg then - atan (Rabs (B2R x)) else atan (Rabs (B2R x))) = atan (B2R x).
Proof.
intros x rl rh neg Fx A.
unfold DyadicAtan.acc_atan in A. cbv zeta in A.
(* t = |x| *)
assert (Ft : is_finite (fabs x) = true) by (unfold fabs; rewrite is_finite_Babs; exact Fx).
assert (Bt : B2R (fabs x) = Rabs (B2R x)) by (unfold fabs; apply B2R_Babs).
set (t := fabs x) in *.
(* The domain: 2^-27 <= t; t < 2^54 is not needed. *)
destruct (Model.le DyadicAtan.tiny_asin t) eqn:G; cbn [andb negb] in A; [| discriminate A].
destruct (Model.lt t DyadicAtan.huge_atan); cbn [negb] in A; [| discriminate A].
assert (Lt : bpow radix2 (-27) <= B2R t).
{ destruct tiny_facts as [Fy Hy]. unfold Model.le in G. rewrite Bleb_correct in G by assumption.
  rewrite Hy in G. destruct (Rle_bool_spec (bpow radix2 (-27)) (B2R t)) as [L | L];
    [exact L | discriminate G]. }
assert (Tp : 0 < B2R t) by (pose proof (bpow_gt_0 radix2 (-27)); lra).
assert (Ht : bpow radix2 (-1022) <= B2R t)
  by (apply Rle_trans with (bpow radix2 (-27)); [apply bpow_le; lia | exact Lt]).
(* t = m 2^-k, so [tb] stands for t, and [one] for 1. *)
pose proof (AccAtanFront.acc_split_correct t Ft Ht) as Sp.
destruct (DyadicAtan.acc_split t) as [m k]. destruct Sp as [Hm Hv].
cbv beta iota in A.
assert (Tb : (0 <= Z.shiftl m 75 < 2 ^ 128)%Z) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
assert (Tv : IZR (Z.shiftl m 75) * bpow radix2 (- k - 75) = B2R t).
{ rewrite Hv, Z.shiftl_mul_pow2, mult_IZR, pow2_R by lia.
  rewrite Rmult_assoc, <- bpow_plus. replace (75 + (- k - 75))%Z with (- k)%Z by ring.
  reflexivity. }
assert (Ob : (0 <= 2 ^ 127 < 2 ^ 128)%Z) by lia.
assert (Ov : IZR (2 ^ 127) * bpow radix2 (-127) = 1).
{ rewrite pow2_R by lia. rewrite <- bpow_plus. reflexivity. }
(* The pairs of the arm, and the sign *)
lazymatch type of A with
| (match ?S with _ => _ end) = _ => destruct S as [[ul uh] |] eqn:ER; [| discriminate A]
end.
cbn [fst snd] in A. apply some_eq in A. apply pair_equal_spec in A as [A Hs].
apply pair_equal_spec in A as [A1 A2]. subst rl rh neg.
assert (Hs : (if Model.lt x Model.zero then - atan (Rabs (B2R x)) else atan (Rabs (B2R x)))
             = atan (B2R x)).
{ assert (Fz : is_finite Model.zero = true) by reflexivity.
  assert (Bz : B2R Model.zero = 0) by reflexivity.
  unfold Model.lt. rewrite Bltb_correct, Bz by assumption.
  destruct (Rlt_bool_spec (B2R x) 0) as [N | N].
  - rewrite Rabs_left by exact N. rewrite atan_opp. cbv beta iota. ring.
  - rewrite Rabs_pos_eq by lra. reflexivity. }
cut (pair_ok ul /\ pair_ok uh /\
     IZR (pv ul) * bpow radix2 (-190) <= atan (B2R t) <= IZR (pv uh) * bpow radix2 (-190)).
{ rewrite Bt. intros (P1 & P2 & Hb). split; [exact P1 |]. split; [exact P2 |].
  split; [exact Hb | exact Hs]. }
destruct (Model.le t DyadicExp.one) eqn:Le1; cbv beta iota in ER.
- (* t <= 1: atan(t / 1), turn 0 *)
  lazymatch type of ER with
  | (match ?S with _ => _ end) = _ => destruct S as [[al ah] |] eqn:Ang; [| discriminate ER]
  end.
  cbv beta iota in ER. apply some_eq in ER.
  assert (Hn : IZR (Z.shiftl m 75) * bpow radix2 (- k - 75) <= B2R t <=
               IZR (Z.shiftl m 75) * bpow radix2 (- k - 75)) by (rewrite Tv; lra).
  assert (Hd : IZR (2 ^ 127) * bpow radix2 (-127) <= 1 <= IZR (2 ^ 127) * bpow radix2 (-127))
    by (rewrite Ov; lra).
  destruct (AccAtanAngle.acc_angle_correct _ _ _ _ _ _ _ _ _ _ _ Tb Tb Ob Ob (Rlt_le _ _ Tp)
              Rlt_0_1 Hn Hd Ang) as (Pal & Pah & Hah & Ha).
  replace (B2R t / 1) with (B2R t) in Ha by field.
  pose proof (AccAtanAngle.acc_turn_correct 0%Z false al ah (atan (B2R t)) ltac:(lia)
                ltac:(intros E; discriminate E) Pal Pah Hah Ha) as T.
  rewrite ER in T. cbv beta iota in T. destruct T as (P1 & P2 & Hb).
  rewrite Rmult_0_l, Rplus_0_l in Hb.
  split; [exact P1 |]. split; [exact P2 | exact Hb].
- (* t > 1: π/2 - atan(1 / t), turn 1 minus *)
  assert (T1 : 1 < B2R t).
  { destruct one_facts as [Fo Ho]. unfold Model.le in Le1. rewrite Bleb_correct in Le1 by assumption.
    rewrite Ho in Le1. destruct (Rle_bool_spec (B2R t) 1) as [L | L]; [discriminate Le1 | exact L]. }
  lazymatch type of ER with
  | (match ?S with _ => _ end) = _ => destruct S as [[al ah] |] eqn:Ang; [| discriminate ER]
  end.
  cbv beta iota in ER. apply some_eq in ER.
  assert (Hd : IZR (Z.shiftl m 75) * bpow radix2 (- k - 75) <= B2R t <=
               IZR (Z.shiftl m 75) * bpow radix2 (- k - 75)) by (rewrite Tv; lra).
  assert (Hn : IZR (2 ^ 127) * bpow radix2 (-127) <= 1 <= IZR (2 ^ 127) * bpow radix2 (-127))
    by (rewrite Ov; lra).
  destruct (AccAtanAngle.acc_angle_correct _ _ _ _ _ _ _ _ _ _ _ Ob Ob Tb Tb Rle_0_1 Tp Hn Hd Ang)
    as (Pal & Pah & Hah & Ha).
  pose proof (AccAtanAngle.acc_turn_correct 1%Z true al ah (atan (1 / B2R t)) ltac:(lia)
                ltac:(intros _; lia) Pal Pah Hah Ha) as T.
  rewrite ER in T. cbv beta iota in T. destruct T as (P1 & P2 & Hb).
  rewrite (AtanIdent.atan_half_inv (B2R t) Tp).
  replace (1 * (PI / 2) + - atan (1 / B2R t)) with (PI / 2 - atan (1 / B2R t)) in Hb by ring.
  split; [exact P1 |]. split; [exact P2 | exact Hb].
Qed.

Theorem acc_atan_bounds_correct :
  forall x l h,
  is_finite x = true ->
  DyadicAtan.acc_atan_bounds x = Some (Some (l, h)) ->
  dy_ok 2 l /\ dy_ok 2 h /\ Dyadic.dy_R l <= atan (B2R x) <= Dyadic.dy_R h.
Proof.
intros x l h Fx B.
unfold DyadicAtan.acc_atan_bounds in B.
destruct (DyadicAtan.acc_atan x) as [[[rl rh] neg] |] eqn:A; cbv beta iota in B;
  [| discriminate B].
destruct (acc_atan_pairs x rl rh neg Fx A) as (Pl & Ph & Hy & Hs).
destruct (to_dyadics_correct neg rl rh _ Pl Ph Hy) as (l' & h' & E & Hl & Hh & Hb).
rewrite E in B. cbv beta iota in B. apply some_eq, some_eq in B.
apply pair_equal_spec in B as [<- <-].
rewrite Hs in Hb.
split; [exact Hl |]. split; [exact Hh | exact Hb].
Qed.

Theorem acc_atan_dir_correct :
  forall x (up : bool) v,
  is_finite x = true ->
  DyadicAtan.acc_atan_dir x up = Some (Some v) ->
  rounds up (atan (B2R x)) v.
Proof.
intros x up v Fx A.
unfold DyadicAtan.acc_atan_dir in A.
destruct (DyadicAtan.acc_atan_bounds x) as [[[l h] |] |] eqn:B; cbv beta iota in A.
- destruct (acc_atan_bounds_correct x l h Fx B) as (Hl & Hh & Hb).
  exact (round_dir_correct l h _ up v Hl Hh Hb A).
- unfold DyadicAtan.round_dir in A. discriminate A.
- discriminate A.
Qed.

Theorem acc_atan_near_correct :
  forall x v,
  is_finite x = true ->
  DyadicAtan.acc_atan_near x = Some (Some v) ->
  near_round (atan (B2R x)) v.
Proof.
intros x v Fx A.
unfold DyadicAtan.acc_atan_near in A.
destruct (DyadicAtan.acc_atan_bounds x) as [[[l h] |] |] eqn:B; cbv beta iota in A.
- destruct (acc_atan_bounds_correct x l h Fx B) as (Hl & Hh & Hb).
  exact (round_near_correct l h _ v Hl Hh Hb A).
- unfold DyadicAtan.round_near in A. discriminate A.
- discriminate A.
Qed.

(** Neither panics: where [acc_atan] gives pairs, [to_dyadics] gives
    normalized [Dyadic<2>]s ([to_dyadics_correct]). *)
Theorem acc_atan_dir_some :
  forall x (up : bool), is_finite x = true -> DyadicAtan.acc_atan_dir x up <> None.
Proof.
intros x up Fx.
unfold DyadicAtan.acc_atan_dir, DyadicAtan.acc_atan_bounds.
destruct (DyadicAtan.acc_atan x) as [[[rl rh] neg] |] eqn:A; cbv beta iota.
- destruct (acc_atan_pairs x rl rh neg Fx A) as (Pl & Ph & Hy & _).
  destruct (to_dyadics_correct neg rl rh _ Pl Ph Hy) as (l & h & E & Hl & Hh & _).
  rewrite E. cbv beta iota. exact (round_dir_some l h up Hl Hh).
- unfold DyadicAtan.round_dir. cbv beta iota. discriminate.
Qed.

Theorem acc_atan_near_some :
  forall x, is_finite x = true -> DyadicAtan.acc_atan_near x <> None.
Proof.
intros x Fx.
unfold DyadicAtan.acc_atan_near, DyadicAtan.acc_atan_bounds.
destruct (DyadicAtan.acc_atan x) as [[[rl rh] neg] |] eqn:A; cbv beta iota.
- destruct (acc_atan_pairs x rl rh neg Fx A) as (Pl & Ph & Hy & _).
  destruct (to_dyadics_correct neg rl rh _ Pl Ph Hy) as (l & h & E & Hl & Hh & _).
  rewrite E. cbv beta iota. exact (round_near_some l h Hl Hh).
- unfold DyadicAtan.round_near. cbv beta iota. discriminate.
Qed.
