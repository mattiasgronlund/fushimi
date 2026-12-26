(** The accurate stage of atan2 ([src/dyadic/atan/acc_atan2.rs]), which
    the drivers of [src/dyadic/atan.rs] try after the fast path and before
    [ziv] and [ziv_near] ([DyadicAtan.fast_acc_atan2_dir2] and
    [DyadicAtan.acc_ziv_atan2_near_with]): bounds on atan2(y, x) at 2^-190
    as [AccAtan.v] gives for atan, but from an exact quotient of 256 bits
    and a polynomial of 13 terms, written exactly as [Dyadic<3>]s
    ([AccAtan2Arith.wide_dyadic_correct]), and a result only where both
    round to the same [f64].

    [wide_angle_correct]: [DyadicAtan.wide_angle] bounds atan(n / d) at
    2^-190, as [AccAtanAngle.acc_angle_correct], whose reduction it copies
    (the index i, the table row and the exact sums and differences of
    pairs); only the quotient differs. Where [to_bounds] takes both |A|
    and B to single [u128]s a and b at 2^ea and 2^eb, which it checks,
    [wide_quot a b] puts a / b in [[ql, qh]] at 2^-254
    ([AccAtan2Arith.wide_quot_correct]), so that |u| = |A| / B lies in
    [[ql, qh]] at 2^(ea - eb - 254), and [wide_small] bounds atan |u| at
    2^-190 with [hi <= 2^183 + 2^165] ([AccAtan2Poly.wide_small_correct]),
    the bound that [sub_pair t xh] needs.

    [acc_atan2_bounds_correct]: the [Dyadic<3>]s of
    [DyadicAtan.acc_atan2_bounds], where it gives them, bound atan2(y, x)
    for every [y] and [x]. The stage checks that |y| and |x| are normal
    and finite, so the theorems need no range: there |y| = my 2^-ky and
    |x| = mx 2^-kx exactly ([AccAtanFront.acc_split_correct]). For |y| <=
    |x|, [wide_angle] bounds atan(|y| / |x|), which is atan2(|y|, x) for
    x > 0 ([AtanReal.Ratan2_pos_x]) and π - atan(|y| / |x|) for x < 0
    ([AtanReal.Ratan2_neg_x_ge]), [acc_turn 0] and [acc_turn 2] minus
    ([AccAtanAngle.acc_turn_correct]); above, it bounds atan(|x| / |y|),
    and atan2(|y|, x) is π/2 - atan(x / |y|) ([AtanReal.ar_up]), [acc_turn
    1] minus for x > 0 and plus for x < 0. The sign of y comes last, by
    atan2(-y, x) = -atan2(y, x) ([AtanIdent.Ratan2_opp_y]).

    [wide_round_dir_correct] and [wide_round_near_correct]: the [f64]
    where both [Dyadic<3>]s round to the same bits is the rounding of
    every value between them, as [AccAtan.round_dir_correct] at level 2;
    [acc_atan2_dir_correct] and [acc_atan2_near_correct], that a result of
    [DyadicAtan.acc_atan2_dir] or [DyadicAtan.acc_atan2_near] is the
    rounding of atan2(y, x); and [acc_atan2_dir_some] and
    [acc_atan2_near_some], that neither panics. [fast_acc_atan2_dir_correct]
    and [fast_acc_atan2_dir_some] take those of [acc_atan2_dir], the first
    with [FastAtan.fast_atan2_dir_correct], to the fast path and the stage
    together, and [fast_acc_atan2_dir2_correct] and
    [fast_acc_atan2_dir2_some] to the second stage of the fast path and
    the stage, which run where the rounding test of stage 0 fails, for the
    drivers in the directions ([DyAtan.v], [DyAtanSome.v]). The driver to
    nearest runs the stage apart from the fast path
    ([DyadicAtan.acc_ziv_atan2_near_with]), so its proofs ([DyAtanNear.v],
    [DyAtanSome.v]) take [acc_atan2_near_correct] and
    [acc_atan2_near_some] themselves.

    [Assumptions.v] prints the lemmas of this file that
    [rocq/README.md] names. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary AtanReal DyRound DyConv DyDriver NearF64
  DyConvNear DyDriverNear AccAtanArith AccAtan2Arith AccAtan2Poly.
From Fushimi Require Encoding AccAtanAngle AccAtanFront AtanIdent FastAtan.

Open Scope R_scope.

(** ** Helpers *)

Local Lemma pow2_R : forall s, (0 <= s)%Z -> IZR (2 ^ s) = bpow radix2 s.
Proof. intros s Hs. change (2 ^ s)%Z with (Zpower radix2 s). apply IZR_Zpower. exact Hs. Qed.

(** [Some x = Some y] gives [x = y] with [x] as it is, as in
    [AccAtanArith.v]. *)
Local Lemma some_eq : forall (A : Type) (x y : A), Some x = Some y -> x = y.
Proof. intros A x y H. injection H. intros E. exact E. Qed.

Local Lemma pv_nonneg : forall p, pair_ok p -> (0 <= pv p)%Z.
Proof. intros [h l] [Hh Hl]. unfold pv. cbn [fst snd] in *. lia. Qed.

Local Lemma pv_low : forall c, pv (0%Z, c) = c.
Proof. intros c. unfold pv. cbn [fst snd]. ring. Qed.

Local Lemma pair_ok_low : forall c, (0 <= c < 2 ^ 128)%Z -> pair_ok (0%Z, c).
Proof. intros c Hc. unfold pair_ok. cbn [fst snd]. lia. Qed.

(** ** The rounding *)

(** Where both bounds round to the same bits, the result is the rounding
    of every [y] between them. *)
Theorem wide_round_dir_correct :
  forall l h y up v,
  dy_ok 3 l -> dy_ok 3 h -> Dyadic.dy_R l <= y <= Dyadic.dy_R h ->
  DyadicAtan.wide_round_dir (Some (l, h)) up = Some (Some v) -> rounds up y v.
Proof.
intros l h y up v Hl Hh Hb A.
assert (L3 : level_ok 3) by (unfold level_ok; lia).
unfold DyadicAtan.wide_round_dir in A. cbv beta iota in A.
destruct (to_f64_correct 3 l up L3 Hl) as (a & Ea & Ra).
destruct (to_f64_correct 3 h up L3 Hh) as (b & Eb & Rb).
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

Theorem wide_round_near_correct :
  forall l h y v,
  dy_ok 3 l -> dy_ok 3 h -> Dyadic.dy_R l <= y <= Dyadic.dy_R h ->
  DyadicAtan.wide_round_near (Some (l, h)) = Some (Some v) -> near_round y v.
Proof.
intros l h y v Hl Hh Hb A.
assert (L3 : level_ok 3) by (unfold level_ok; lia).
unfold DyadicAtan.wide_round_near in A. cbv beta iota in A.
destruct (to_f64_near_correct 3 l L3 Hl) as (a & Ea & Ra & _).
destruct (to_f64_near_correct 3 h L3 Hh) as (b & Eb & Rb & _).
rewrite Ea, Eb in A. cbv beta iota in A.
destruct (Z.eqb_spec (to_bits a) (to_bits b)) as [Q |]; cbv beta iota in A;
  [| discriminate A].
injection A as <-.
assert (a = b) as <-.
{ rewrite <- (Encoding.from_to_bits a), <- (Encoding.from_to_bits b), Q. reflexivity. }
exact (near_between _ _ _ _ Hb Ra Rb).
Qed.

(** Neither panics on two normalized [Dyadic<3>]s. *)
Lemma wide_round_dir_some :
  forall l h up, dy_ok 3 l -> dy_ok 3 h -> DyadicAtan.wide_round_dir (Some (l, h)) up <> None.
Proof.
intros l h up Hl Hh.
assert (L3 : level_ok 3) by (unfold level_ok; lia).
unfold DyadicAtan.wide_round_dir. cbv beta iota.
destruct (to_f64_correct 3 l up L3 Hl) as (a & Ea & _).
destruct (to_f64_correct 3 h up L3 Hh) as (b & Eb & _).
rewrite Ea, Eb. cbv beta iota. discriminate.
Qed.

Lemma wide_round_near_some :
  forall l h, dy_ok 3 l -> dy_ok 3 h -> DyadicAtan.wide_round_near (Some (l, h)) <> None.
Proof.
intros l h Hl Hh.
assert (L3 : level_ok 3) by (unfold level_ok; lia).
unfold DyadicAtan.wide_round_near. cbv beta iota.
destruct (to_f64_near_correct 3 l L3 Hl) as (a & Ea & _).
destruct (to_f64_near_correct 3 h L3 Hh) as (b & Eb & _).
rewrite Ea, Eb. cbv beta iota. discriminate.
Qed.

(** ** The quotient |u| = |A| / B *)

(** From bounds on |A| >= 0 at 2^ea and on B > 0 at 2^eb that [to_bounds]
    takes to single [u128]s, [wide_quot] and [wide_small] bound
    atan(|A| / B). *)
Local Lemma wide_quot_part :
  forall al ah ea bl bh eb (A B : R) al' ah' ea' bl' bh' eb' ql qh xl xh,
  pair_ok al -> pair_ok ah -> pair_ok bl -> pair_ok bh -> 0 <= A -> 0 < B ->
  A <= IZR (pv ah) * bpow radix2 ea -> IZR (pv al) * bpow radix2 ea <= A ->
  B <= IZR (pv bh) * bpow radix2 eb -> IZR (pv bl) * bpow radix2 eb <= B ->
  DyadicAtan.to_bounds al ah ea = Some (al', ah', ea') ->
  DyadicAtan.to_bounds bl bh eb = Some (bl', bh', eb') ->
  al' = ah' -> bl' = bh' ->
  DyadicAtan.wide_quot al' bl' = Some (ql, qh) ->
  DyadicAtan.wide_small ql qh (ea' - eb' - 254) = Some (xl, xh) ->
  pair_ok xl /\ pair_ok xh /\ (pv xh <= 2 ^ 183 + 2 ^ 165)%Z /\
  IZR (pv xl) * bpow radix2 (-190) <= atan (A / B) <= IZR (pv xh) * bpow radix2 (-190).
Proof.
intros al ah ea bl bh eb A B al' ah' ea' bl' bh' eb' ql qh xl xh
  Pal Pah Pbl Pbh HA HB HA2 HA1 HB2 HB1 T1 T2 Ea Eb Q S.
destruct (to_bounds_correct al ah ea al' ah' ea' Pal Pah T1) as (Ha1 & Ha2 & _ & La & Ua).
destruct (to_bounds_correct bl bh eb bl' bh' eb' Pbl Pbh T2) as (Hb1 & Hb2 & _ & Lb & Ub).
subst ah' bh'.
(* A = al' 2^ea' and B = bl' 2^eb' exactly *)
assert (HAe : A = IZR al' * bpow radix2 ea') by lra.
assert (HBe : B = IZR bl' * bpow radix2 eb') by lra.
destruct (wide_quot_correct al' bl' ql qh Ha1 Hb1 Q) as (Pql & Pqh & [C1 C2] & Dqh).
apply IZR_le in C1. apply IZR_le in C2.
rewrite !mult_IZR, pow2_R in C1, C2 by lia.
assert (W : bpow radix2 254 * bpow radix2 (ea' - 254) = bpow radix2 ea').
{ rewrite <- bpow_plus. f_equal. ring. }
assert (Eb' : bpow radix2 (ea' - eb' - 254) * bpow radix2 eb' = bpow radix2 (ea' - 254)).
{ rewrite <- bpow_plus. f_equal. ring. }
assert (Pr : 0 < bpow radix2 (ea' - 254)) by apply bpow_gt_0.
assert (Hu : IZR (pv ql) * bpow radix2 (ea' - eb' - 254) <= A / B <=
             IZR (pv qh) * bpow radix2 (ea' - eb' - 254)).
{ split.
  - apply Rmult_le_reg_r with B; [exact HB |].
    replace (A / B * B) with A by (field; lra).
    replace (IZR (pv ql) * bpow radix2 (ea' - eb' - 254) * B)
      with (IZR (pv ql) * IZR bl' * bpow radix2 (ea' - 254)) by (rewrite HBe, <- Eb'; ring).
    apply Rle_trans with (IZR al' * bpow radix2 254 * bpow radix2 (ea' - 254)).
    { apply Rmult_le_compat_r; lra. }
    rewrite Rmult_assoc, W. lra.
  - apply Rmult_le_reg_r with B; [exact HB |].
    replace (A / B * B) with A by (field; lra).
    replace (IZR (pv qh) * bpow radix2 (ea' - eb' - 254) * B)
      with (IZR (pv qh) * IZR bl' * bpow radix2 (ea' - 254)) by (rewrite HBe, <- Eb'; ring).
    apply Rle_trans with (IZR al' * bpow radix2 254 * bpow radix2 (ea' - 254)).
    { rewrite Rmult_assoc, W. lra. }
    apply Rmult_le_compat_r; lra. }
exact (wide_small_correct ql qh (ea' - eb' - 254) xl xh (A / B) Pql Pqh Dqh Hu S).
Qed.

(** ** [wide_angle] *)

(** As [AccAtanAngle.acc_angle_correct], with the quotient of
    [wide_quot_part]. *)
Lemma wide_angle_correct :
  forall nl nh en dl dh ed q lo hi n d,
  (0 <= nl < 2 ^ 128)%Z -> (0 <= nh < 2 ^ 128)%Z ->
  (0 <= dl < 2 ^ 128)%Z -> (0 <= dh < 2 ^ 128)%Z ->
  0 <= n -> 0 < d ->
  IZR nl * bpow radix2 en <= n <= IZR nh * bpow radix2 en ->
  IZR dl * bpow radix2 ed <= d <= IZR dh * bpow radix2 ed ->
  DyadicAtan.wide_angle (nl, nh, en) (dl, dh, ed) q = Some (lo, hi) ->
  pair_ok lo /\ pair_ok hi /\ (pv hi < 2 ^ 190)%Z /\
  IZR (pv lo) * bpow radix2 (-190) <= atan (n / d) <= IZR (pv hi) * bpow radix2 (-190).
Proof.
intros nl nh en dl dh ed q lo hi n d Hnl Hnh Hdl Hdh Hn Hd [Hn1 Hn2] [Hd1 Hd2] H.
unfold DyadicAtan.wide_angle in H. cbv beta iota zeta in H.
(* the index [i], in [[0, 64]], whatever [q] *)
match type of H with context [Z.to_nat ?i] =>
  assert (Hk : (0 <= i <= 64)%Z) by apply AccAtanAngle.idx_range; set (k := i) in H, Hk end.
clearbody k.
assert (Knn : 0 <= IZR k) by (apply IZR_le; lia).
assert (Lnn : (nl <= nh)%Z).
{ apply le_IZR. apply (Rmult_le_reg_r (bpow radix2 en)); [apply bpow_gt_0 | lra]. }
assert (Ldd : (dl <= dh)%Z).
{ apply le_IZR. apply (Rmult_le_reg_r (bpow radix2 ed)); [apply bpow_gt_0 | lra]. }
(* |A| in [[al, ah]] at 2^ea, B in [[bl, bh]] at 2^eb, and whether A < 0 *)
lazymatch type of H with
| (match ?S with _ => _ end) = _ =>
  destruct S as [[[[[[[al ah] ea] bl] bh] eb] neg] |] eqn:ES; [| discriminate H]
end.
cbv beta iota in H.
assert (F1 : pair_ok al /\ pair_ok ah /\ pair_ok bl /\ pair_ok bh /\ (neg = true -> (1 <= k)%Z) /\
  exists A B, 0 <= A /\ 0 < B /\
  IZR (pv al) * bpow radix2 ea <= A <= IZR (pv ah) * bpow radix2 ea /\
  IZR (pv bl) * bpow radix2 eb <= B <= IZR (pv bh) * bpow radix2 eb /\
  atan (n / d) = atan (IZR k / 64) + (if neg then - atan (A / B) else atan (A / B))).
{ revert ES. destruct (Z.eqb_spec k 0) as [K0 | K0]; intros ES; cbv beta iota in ES.
  - (* [i = 0]: |A| = n and B = d *)
    apply some_eq in ES.
    apply pair_equal_spec in ES as [ES <-]. apply pair_equal_spec in ES as [ES <-].
    apply pair_equal_spec in ES as [ES <-]. apply pair_equal_spec in ES as [ES <-].
    apply pair_equal_spec in ES as [ES <-]. apply pair_equal_spec in ES as [<- <-].
    subst k.
    split; [apply pair_ok_low; exact Hnl |]. split; [apply pair_ok_low; exact Hnh |].
    split; [apply pair_ok_low; exact Hdl |]. split; [apply pair_ok_low; exact Hdh |].
    split; [intros C; discriminate C |].
    exists n, d. rewrite !pv_low.
    split; [exact Hn |]. split; [exact Hd |]. split; [split; lra |]. split; [split; lra |].
    replace (IZR 0 / 64) with 0 by field. rewrite atan_0. cbv beta iota. ring.
  - (* [i >= 1]: n and d at 2^e *)
    set (e := Z.min en ed) in ES. clearbody e.
    destruct ((0 <=? en - e) && (en - e <=? 64))%Z eqn:Csn; [| discriminate ES].
    cbv beta iota in ES.
    destruct ((0 <=? ed - e) && (ed - e <=? 64))%Z eqn:Csd; [| discriminate ES].
    cbv beta iota in ES.
    rewrite Bool.andb_true_iff, !Z.leb_le in Csn, Csd.
    assert (Hk1 : (1 <= k)%Z) by lia.
    destruct (AccAtanAngle.scaled_full nl 64 (en - e) e en Hnl ltac:(lia) ltac:(lia) ltac:(lia))
      as (Ppl & Vpl & Bpl & Rpl).
    destruct (AccAtanAngle.scaled_full nh 64 (en - e) e en Hnh ltac:(lia) ltac:(lia) ltac:(lia))
      as (Pph & Vph & Bph & Rph).
    destruct (AccAtanAngle.scaled_full dl k (ed - e) e ed Hdl Hk ltac:(lia) ltac:(lia))
      as (Pml & Vml & Bml & Rml).
    destruct (AccAtanAngle.scaled_full dh k (ed - e) e ed Hdh Hk ltac:(lia) ltac:(lia))
      as (Pmh & Vmh & Bmh & Rmh).
    destruct (AccAtanAngle.scaled_full dl 64 (ed - e) e ed Hdl ltac:(lia) ltac:(lia) ltac:(lia))
      as (Pd1 & Vd1 & Bd1 & Rd1).
    destruct (AccAtanAngle.scaled_full dh 64 (ed - e) e ed Hdh ltac:(lia) ltac:(lia) ltac:(lia))
      as (Pd2 & Vd2 & Bd2 & Rd2).
    destruct (AccAtanAngle.scaled_full nl k (en - e) e en Hnl Hk ltac:(lia) ltac:(lia))
      as (Pn1 & Vn1 & Bn1 & Rn1).
    destruct (AccAtanAngle.scaled_full nh k (en - e) e en Hnh Hk ltac:(lia) ltac:(lia))
      as (Pn2 & Vn2 & Bn2 & Rn2).
    destruct (add_pair_correct _ _ Pd1 Pn1 ltac:(lia)) as [Pbl Vbl].
    destruct (add_pair_correct _ _ Pd2 Pn2 ltac:(lia)) as [Pbh Vbh].
    pose proof (AccAtanAngle.pv_add_R _ _ _ (bpow radix2 e) Vbl) as Rbl.
    pose proof (AccAtanAngle.pv_add_R _ _ _ (bpow radix2 e) Vbh) as Rbh.
    assert (M1 : (dl * k * 2 ^ (ed - e) <= dh * k * 2 ^ (ed - e))%Z).
    { apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg; lia |].
      apply Z.mul_le_mono_nonneg_r; lia. }
    assert (M2 : (nl * 64 * 2 ^ (en - e) <= nh * 64 * 2 ^ (en - e))%Z).
    { apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg; lia |].
      apply Z.mul_le_mono_nonneg_r; lia. }
    assert (KD1 : IZR k * (IZR dl * bpow radix2 ed) <= IZR k * d)
      by (apply Rmult_le_compat_l; lra).
    assert (KD2 : IZR k * d <= IZR k * (IZR dh * bpow radix2 ed))
      by (apply Rmult_le_compat_l; lra).
    assert (KN1 : IZR k * (IZR nl * bpow radix2 en) <= IZR k * n)
      by (apply Rmult_le_compat_l; lra).
    assert (KN2 : IZR k * n <= IZR k * (IZR nh * bpow radix2 en))
      by (apply Rmult_le_compat_l; lra).
    assert (KN0 : 0 <= IZR k * n) by (apply Rmult_le_pos; lra).
    revert ES. rewrite (pair_le_correct _ _ Pmh Ppl).
    match goal with |- context [(?a <=? ?b)%Z] => destruct (Z.leb_spec a b) as [C1 | C1] end;
      intros ES; cbv beta iota in ES.
    + (* [A >= 0] *)
      apply some_eq in ES.
      apply pair_equal_spec in ES as [ES <-]. apply pair_equal_spec in ES as [ES <-].
      apply pair_equal_spec in ES as [ES <-]. apply pair_equal_spec in ES as [ES <-].
      apply pair_equal_spec in ES as [ES <-]. apply pair_equal_spec in ES as [<- <-].
      destruct (sub_pair_correct _ _ Ppl Pmh C1) as [Pal Val].
      destruct (sub_pair_correct _ _ Pph Pml ltac:(lia)) as [Pah Vah].
      pose proof (AccAtanAngle.pv_sub_R _ _ _ (bpow radix2 e) Val) as Ral.
      pose proof (AccAtanAngle.pv_sub_R _ _ _ (bpow radix2 e) Vah) as Rah.
      pose proof (Rmult_le_pos _ _ (IZR_le _ _ (pv_nonneg _ Pal)) (bpow_ge_0 radix2 e)) as Nal.
      split; [exact Pal |]. split; [exact Pah |]. split; [exact Pbl |]. split; [exact Pbh |].
      split; [intros C; discriminate C |].
      exists (64 * n - IZR k * d), (64 * d + IZR k * n).
      split; [lra |]. split; [lra |]. split; [split; lra |]. split; [split; lra |].
      exact (AccAtanAngle.atan_split n d (IZR k) Hn Hd Knn).
    + (* [A <= 0] *)
      revert ES. rewrite (pair_le_correct _ _ Pph Pml).
      match goal with |- context [(?a <=? ?b)%Z] => destruct (Z.leb_spec a b) as [C2 | C2] end;
        intros ES; cbv beta iota in ES; [| discriminate ES].
      apply some_eq in ES.
      apply pair_equal_spec in ES as [ES <-]. apply pair_equal_spec in ES as [ES <-].
      apply pair_equal_spec in ES as [ES <-]. apply pair_equal_spec in ES as [ES <-].
      apply pair_equal_spec in ES as [ES <-]. apply pair_equal_spec in ES as [<- <-].
      destruct (sub_pair_correct _ _ Pml Pph C2) as [Pal Val].
      destruct (sub_pair_correct _ _ Pmh Ppl ltac:(lia)) as [Pah Vah].
      pose proof (AccAtanAngle.pv_sub_R _ _ _ (bpow radix2 e) Val) as Ral.
      pose proof (AccAtanAngle.pv_sub_R _ _ _ (bpow radix2 e) Vah) as Rah.
      pose proof (Rmult_le_pos _ _ (IZR_le _ _ (pv_nonneg _ Pal)) (bpow_ge_0 radix2 e)) as Nal.
      split; [exact Pal |]. split; [exact Pah |]. split; [exact Pbl |]. split; [exact Pbh |].
      split; [intros _; exact Hk1 |].
      exists (IZR k * d - 64 * n), (64 * d + IZR k * n).
      split; [lra |]. split; [lra |]. split; [split; lra |]. split; [split; lra |].
      rewrite (AccAtanAngle.atan_split n d (IZR k) Hn Hd Knn).
      replace ((64 * n - IZR k * d) / (64 * d + IZR k * n))
        with (- ((IZR k * d - 64 * n) / (64 * d + IZR k * n))) by (field; lra).
      rewrite atan_opp. reflexivity. }
clear ES.
destruct F1 as (Pal & Pah & Pbl & Pbh & Kneg & A & B & HA0 & HB0 & [HA1 HA2] & [HB1 HB2] & Eatan).
(* atan(|A| / B) in [[xl, xh]] at 2^-190 *)
lazymatch type of H with
| (match ?S with _ => _ end) = _ => destruct S as [[xl xh] |] eqn:EX; [| discriminate H]
end.
cbv beta iota in H.
assert (F2 : pair_ok xl /\ pair_ok xh /\ (pv xh <= 2 ^ 183 + 2 ^ 165)%Z /\
  IZR (pv xl) * bpow radix2 (-190) <= atan (A / B) <= IZR (pv xh) * bpow radix2 (-190)).
{ revert EX.
  destruct ((fst ah =? 0)%Z && (snd ah =? 0)%Z) eqn:Z0; intros EX; cbv beta iota in EX.
  - (* [A = 0] *)
    apply some_eq, pair_equal_spec in EX as [<- <-].
    apply andb_prop in Z0 as [Z1 Z2]. apply Z.eqb_eq in Z1. apply Z.eqb_eq in Z2.
    assert (Eah : pv ah = 0%Z) by (unfold pv; rewrite Z1, Z2; ring).
    rewrite Eah in HA2.
    assert (A0 : A = 0) by (apply Rle_antisym; lra).
    subst A. replace (0 / B) with 0 by (field; lra). rewrite atan_0, pv_low.
    split; [apply pair_ok_low; lia |]. split; [apply pair_ok_low; lia |].
    split; [lia |]. split; lra.
  - destruct (DyadicAtan.to_bounds al ah ea) as [[[al' ah'] ea'] |] eqn:T1; [| discriminate EX].
    destruct (DyadicAtan.to_bounds bl bh eb) as [[[bl' bh'] eb'] |] eqn:T2; [| discriminate EX].
    cbv beta iota in EX.
    destruct (negb (al' =? ah')%Z || negb (bl' =? bh')%Z) eqn:Ne; cbv beta iota in EX;
      [discriminate EX |].
    apply Bool.orb_false_iff in Ne as [Eq1 Eq2].
    apply Bool.negb_false_iff, Z.eqb_eq in Eq1. apply Bool.negb_false_iff, Z.eqb_eq in Eq2.
    destruct (DyadicAtan.wide_quot al' bl') as [[ql qh] |] eqn:Q; [| discriminate EX].
    exact (wide_quot_part al ah ea bl bh eb A B al' ah' ea' bl' bh' eb' ql qh xl xh
             Pal Pah Pbl Pbh HA0 HB0 HA2 HA1 HB2 HB1 T1 T2 Eq1 Eq2 Q EX). }
clear EX.
destruct F2 as (Pxl & Pxh & Bxh & X1 & X2).
(* atan(i / 64) in [[t, t + 1]] at 2^-190 *)
apply some_eq in H.
destruct (AccAtanAngle.acc_row_bounds k _ Hk eq_refl) as (Pt & Tlt & T1 & Tr1 & Tr2).
set (t := DyadicAtan.limbs_pair (nth (Z.to_nat k) DyadicAtan.ACC_ATAN nil)) in *.
pose proof (pv_nonneg xl Pxl) as Nxl.
assert (Bp : 0 < bpow radix2 (-190)) by apply bpow_gt_0.
assert (Lx : (pv xl <= pv xh)%Z).
{ apply le_IZR. apply (Rmult_le_reg_r (bpow radix2 (-190))); [exact Bp | lra]. }
assert (Pone : pair_ok (0%Z, 1%Z)) by (apply pair_ok_low; lia).
destruct (add_pair_correct t (0%Z, 1%Z) Pt Pone ltac:(rewrite pv_low; lia)) as [Pt1 Vt1].
rewrite pv_low in Vt1.
rewrite plus_IZR in Tr2.
destruct neg; cbv beta iota in H, Eatan; apply pair_equal_spec in H as [<- <-].
- (* [A < 0]: [t >= 2^183 + 2^182 > xh] *)
  specialize (T1 (Kneg eq_refl)).
  destruct (sub_pair_correct t xh Pt Pxh ltac:(lia)) as [Plo Vlo].
  destruct (sub_pair_correct _ xl Pt1 Pxl ltac:(lia)) as [Phi Vhi].
  split; [exact Plo |]. split; [exact Phi |]. split; [lia |].
  rewrite Vlo, Vhi, Vt1, !minus_IZR, plus_IZR, Eatan. split; lra.
- destruct (add_pair_correct t xl Pt Pxl ltac:(lia)) as [Plo Vlo].
  destruct (add_pair_correct _ xh Pt1 Pxh ltac:(lia)) as [Phi Vhi].
  split; [exact Plo |]. split; [exact Phi |]. split; [lia |].
  rewrite Vlo, Vhi, Vt1, !plus_IZR, Eatan. split; lra.
Qed.

(** ** The stage of atan2 *)

(** [f64::MIN_POSITIVE] is 2^-1022. *)
Local Lemma min_positive_facts :
  is_finite DyadicAtan.min_positive = true /\ B2R DyadicAtan.min_positive = bpow radix2 (-1022).
Proof.
split; [vm_compute; reflexivity |].
rewrite <- (SF2R_B2SF _ _ DyadicAtan.min_positive).
let s := eval vm_compute in (B2SF DyadicAtan.min_positive) in
replace (B2SF DyadicAtan.min_positive) with s by (vm_compute; reflexivity).
cbn [SF2R cond_Zopp]; unfold F2R; cbn [Fnum Fexp].
change (IZR 4503599627370496) with (bpow radix2 52). rewrite <- bpow_plus.
reflexivity.
Qed.

(** The check of [normal.contains(&t)]: [t] is finite and at least
    2^-1022. *)
Local Lemma normal_facts :
  forall t, (Model.le DyadicAtan.min_positive t && Model.le t DyadicExp.max_f64)%bool = true ->
  is_finite t = true /\ bpow radix2 (-1022) <= B2R t.
Proof.
intros t H. apply andb_prop in H as [H1 H2].
assert (Ft : is_finite t = true).
{ destruct t as [s|s| |s m e Hb];
    [reflexivity | destruct s; vm_compute in H1, H2; discriminate | vm_compute in H1; discriminate
    | reflexivity]. }
split; [exact Ft |].
destruct min_positive_facts as [Fm Hm].
unfold Model.le in H1. rewrite Bleb_correct in H1 by assumption.
rewrite Hm in H1. destruct (Rle_bool_spec (bpow radix2 (-1022)) (B2R t)) as [L | L];
  [exact L | discriminate H1].
Qed.

(** Where [acc_atan2] gives two pairs and a sign, the pairs bound atan2(|y|,
    x) at 2^-190, and the sign takes it to atan2(y, x). *)
Local Lemma acc_atan2_pairs :
  forall y x rl rh neg,
  DyadicAtan.acc_atan2 y x = Some (rl, rh, neg) ->
  pair_ok rl /\ pair_ok rh /\
  exists r, IZR (pv rl) * bpow radix2 (-190) <= r <= IZR (pv rh) * bpow radix2 (-190) /\
  (if neg then - r else r) = Ratan2 (B2R y) (B2R x).
Proof.
intros y x rl rh neg A.
unfold DyadicAtan.acc_atan2 in A. cbv zeta in A.
(* |y| and |x| are normal and finite *)
destruct (Model.le DyadicAtan.min_positive (fabs y) && Model.le (fabs y) DyadicExp.max_f64)%bool
  eqn:Gy; cbn [andb negb] in A; [| discriminate A].
destruct (Model.le DyadicAtan.min_positive (fabs x) && Model.le (fabs x) DyadicExp.max_f64)%bool
  eqn:Gx; cbn [andb negb] in A; [| discriminate A].
apply normal_facts in Gy as [Fay Hay]. apply normal_facts in Gx as [Fax Hax].
assert (Fy : is_finite y = true) by (unfold fabs in Fay; rewrite is_finite_Babs in Fay; exact Fay).
assert (Fx : is_finite x = true) by (unfold fabs in Fax; rewrite is_finite_Babs in Fax; exact Fax).
assert (By : B2R (fabs y) = Rabs (B2R y)) by (unfold fabs; apply B2R_Babs).
assert (Bx : B2R (fabs x) = Rabs (B2R x)) by (unfold fabs; apply B2R_Babs).
set (ay := fabs y) in *. set (ax := fabs x) in *.
assert (Py : 0 < B2R ay) by (pose proof (bpow_gt_0 radix2 (-1022)); lra).
assert (Px : 0 < B2R ax) by (pose proof (bpow_gt_0 radix2 (-1022)); lra).
assert (Y0 : B2R y <> 0) by (intros E; rewrite E, Rabs_R0 in By; lra).
assert (X0 : B2R x <> 0) by (intros E; rewrite E, Rabs_R0 in Bx; lra).
(* |y| = my 2^-ky and |x| = mx 2^-kx, as [u128]s at 2^(-ky - 75) and
   2^(-kx - 75) *)
pose proof (AccAtanFront.acc_split_correct ay Fay Hay) as Sy.
destruct (DyadicAtan.acc_split ay) as [my ky]. destruct Sy as [Hmy Hvy].
pose proof (AccAtanFront.acc_split_correct ax Fax Hax) as Sx.
destruct (DyadicAtan.acc_split ax) as [mx kx]. destruct Sx as [Hmx Hvx].
cbv beta iota in A.
assert (Tby : (0 <= Z.shiftl my 75 < 2 ^ 128)%Z) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
assert (Tbx : (0 <= Z.shiftl mx 75 < 2 ^ 128)%Z) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
assert (Tv : forall (m k : Z) (t : f64), B2R t = IZR m * bpow radix2 (- k) ->
             IZR (Z.shiftl m 75) * bpow radix2 (- k - 75) = B2R t).
{ intros m k t Hv. rewrite Hv, Z.shiftl_mul_pow2, mult_IZR, pow2_R by lia.
  rewrite Rmult_assoc, <- bpow_plus. replace (75 + (- k - 75))%Z with (- k)%Z by ring.
  reflexivity. }
assert (Hny : IZR (Z.shiftl my 75) * bpow radix2 (- ky - 75) <= B2R ay <=
              IZR (Z.shiftl my 75) * bpow radix2 (- ky - 75)) by (rewrite (Tv my ky ay Hvy); lra).
assert (Hnx : IZR (Z.shiftl mx 75) * bpow radix2 (- kx - 75) <= B2R ax <=
              IZR (Z.shiftl mx 75) * bpow radix2 (- kx - 75)) by (rewrite (Tv mx kx ax Hvx); lra).
(* The pairs of the arm, and the sign *)
lazymatch type of A with
| (match ?S with _ => _ end) = _ => destruct S as [[ul uh] |] eqn:ER; [| discriminate A]
end.
cbn [fst snd] in A. apply some_eq in A. apply pair_equal_spec in A as [A Hs].
apply pair_equal_spec in A as [A1 A2]. subst rl rh neg.
assert (Hs : (if Model.lt y Model.zero then - Ratan2 (B2R ay) (B2R x) else Ratan2 (B2R ay) (B2R x))
             = Ratan2 (B2R y) (B2R x)).
{ assert (Fz : is_finite Model.zero = true) by reflexivity.
  assert (Bz : B2R Model.zero = 0) by reflexivity.
  unfold Model.lt. rewrite Bltb_correct, Bz by assumption. rewrite By.
  destruct (Rlt_bool_spec (B2R y) 0) as [N | N].
  - rewrite Rabs_left by exact N. rewrite (AtanIdent.Ratan2_opp_y (B2R y) (B2R x) Y0). cbv beta iota. ring.
  - rewrite Rabs_pos_eq by lra. reflexivity. }
cut (pair_ok ul /\ pair_ok uh /\
     IZR (pv ul) * bpow radix2 (-190) <= Ratan2 (B2R ay) (B2R x) <=
     IZR (pv uh) * bpow radix2 (-190)).
{ intros (P1 & P2 & Hb). split; [exact P1 |]. split; [exact P2 |].
  exists (Ratan2 (B2R ay) (B2R x)). split; [exact Hb | exact Hs]. }
(* the sign of x *)
assert (Sx : (Model.gt x Model.zero = true /\ B2R x = B2R ax) \/
             (Model.gt x Model.zero = false /\ B2R x = - B2R ax)).
{ assert (Fz : is_finite Model.zero = true) by reflexivity.
  assert (Bz : B2R Model.zero = 0) by reflexivity.
  unfold Model.gt. rewrite Bltb_correct, Bz by assumption. rewrite Bx.
  destruct (Rlt_bool_spec 0 (B2R x)) as [G | G].
  - left. split; [reflexivity |]. rewrite Rabs_pos_eq by lra. reflexivity.
  - right. split; [reflexivity |]. rewrite Rabs_left1 by lra. ring. }
destruct (Model.le ay ax) eqn:Le; cbv beta iota in ER.
- (* |y| <= |x|: atan(|y| / |x|) *)
  lazymatch type of ER with
  | (match ?S with _ => _ end) = _ => destruct S as [[al ah] |] eqn:Ang; [| discriminate ER]
  end.
  cbv beta iota in ER. apply some_eq in ER.
  destruct (wide_angle_correct _ _ _ _ _ _ _ _ _ _ _ Tby Tby Tbx Tbx (Rlt_le _ _ Py) Px Hny Hnx Ang)
    as (Pal & Pah & Hah & Ha).
  destruct Sx as [[G E] | [G E]]; rewrite G in ER; cbv beta iota in ER.
  + (* x > 0: turn 0 *)
    pose proof (AccAtanAngle.acc_turn_correct 0%Z false al ah (atan (B2R ay / B2R ax)) ltac:(lia)
                  ltac:(intros C; discriminate C) Pal Pah Hah Ha) as T.
    rewrite ER in T. cbv beta iota in T. destruct T as (P1 & P2 & Hb).
    rewrite Rmult_0_l, Rplus_0_l in Hb.
    rewrite Ratan2_pos_x by lra. rewrite E.
    split; [exact P1 |]. split; [exact P2 | exact Hb].
  + (* x < 0: π - atan(|y| / |x|), turn 2 minus *)
    pose proof (AccAtanAngle.acc_turn_correct 2%Z true al ah (atan (B2R ay / B2R ax)) ltac:(lia)
                  ltac:(intros _; lia) Pal Pah Hah Ha) as T.
    rewrite ER in T. cbv beta iota in T. destruct T as (P1 & P2 & Hb).
    rewrite Ratan2_neg_x_ge by lra. rewrite E.
    replace (B2R ay / - B2R ax) with (- (B2R ay / B2R ax)) by (field; lra).
    rewrite atan_opp.
    replace (- atan (B2R ay / B2R ax) + PI) with (2 * (PI / 2) + - atan (B2R ay / B2R ax))
      by field.
    split; [exact P1 |]. split; [exact P2 | exact Hb].
- (* |y| > |x|: π/2 - atan(x / |y|) *)
  lazymatch type of ER with
  | (match ?S with _ => _ end) = _ => destruct S as [[al ah] |] eqn:Ang; [| discriminate ER]
  end.
  cbv beta iota in ER. apply some_eq in ER.
  destruct (wide_angle_correct _ _ _ _ _ _ _ _ _ _ _ Tbx Tbx Tby Tby (Rlt_le _ _ Px) Py Hnx Hny Ang)
    as (Pal & Pah & Hah & Ha).
  rewrite (ar_up (B2R ay) (B2R x) Py).
  destruct Sx as [[G E] | [G E]]; rewrite G in ER; cbv beta iota in ER.
  + (* x > 0: turn 1 minus *)
    pose proof (AccAtanAngle.acc_turn_correct 1%Z true al ah (atan (B2R ax / B2R ay)) ltac:(lia)
                  ltac:(intros _; lia) Pal Pah Hah Ha) as T.
    rewrite ER in T. cbv beta iota in T. destruct T as (P1 & P2 & Hb).
    rewrite E.
    replace (1 * (PI / 2) + - atan (B2R ax / B2R ay)) with (PI / 2 - atan (B2R ax / B2R ay))
      in Hb by ring.
    split; [exact P1 |]. split; [exact P2 | exact Hb].
  + (* x < 0: turn 1 plus *)
    pose proof (AccAtanAngle.acc_turn_correct 1%Z false al ah (atan (B2R ax / B2R ay)) ltac:(lia)
                  ltac:(intros C; discriminate C) Pal Pah Hah Ha) as T.
    rewrite ER in T. cbv beta iota in T. destruct T as (P1 & P2 & Hb).
    rewrite E.
    replace (- B2R ax / B2R ay) with (- (B2R ax / B2R ay)) by (field; lra).
    rewrite atan_opp.
    replace (PI / 2 - - atan (B2R ax / B2R ay)) with (1 * (PI / 2) + atan (B2R ax / B2R ay))
      by ring.
    split; [exact P1 |]. split; [exact P2 | exact Hb].
Qed.

Theorem acc_atan2_bounds_correct :
  forall y x l h,
  DyadicAtan.acc_atan2_bounds y x = Some (l, h) ->
  dy_ok 3 l /\ dy_ok 3 h /\ Dyadic.dy_R l <= Ratan2 (B2R y) (B2R x) <= Dyadic.dy_R h.
Proof.
intros y x l h B.
unfold DyadicAtan.acc_atan2_bounds in B.
destruct (DyadicAtan.acc_atan2 y x) as [[[rl rh] neg] |] eqn:A; cbv beta iota in B;
  [| discriminate B].
destruct (acc_atan2_pairs y x rl rh neg A) as (Pl & Ph & r & Hr & Hs).
rewrite <- Hs.
destruct neg; cbv beta iota in B |- *.
- destruct (DyadicAtan.wide_dyadic true rh) as [lo |] eqn:D1; [| discriminate B].
  destruct (DyadicAtan.wide_dyadic true rl) as [hi |] eqn:D2; [| discriminate B].
  apply some_eq, pair_equal_spec in B as [<- <-].
  destruct (wide_dyadic_correct true rh lo Ph D1) as [Ol Rl].
  destruct (wide_dyadic_correct true rl hi Pl D2) as [Oh Rh].
  split; [exact Ol |]. split; [exact Oh |].
  rewrite Rl, Rh. cbn [cond_Ropp]. lra.
- destruct (DyadicAtan.wide_dyadic false rl) as [lo |] eqn:D1; [| discriminate B].
  destruct (DyadicAtan.wide_dyadic false rh) as [hi |] eqn:D2; [| discriminate B].
  apply some_eq, pair_equal_spec in B as [<- <-].
  destruct (wide_dyadic_correct false rl lo Pl D1) as [Ol Rl].
  destruct (wide_dyadic_correct false rh hi Ph D2) as [Oh Rh].
  split; [exact Ol |]. split; [exact Oh |].
  rewrite Rl, Rh. cbn [cond_Ropp]. lra.
Qed.

Theorem acc_atan2_dir_correct :
  forall y x (up : bool) v,
  DyadicAtan.acc_atan2_dir y x up = Some (Some v) ->
  rounds up (Ratan2 (B2R y) (B2R x)) v.
Proof.
intros y x up v A.
unfold DyadicAtan.acc_atan2_dir in A.
destruct (DyadicAtan.acc_atan2_bounds y x) as [[l h] |] eqn:B.
- destruct (acc_atan2_bounds_correct y x l h B) as (Hl & Hh & Hb).
  exact (wide_round_dir_correct l h _ up v Hl Hh Hb A).
- unfold DyadicAtan.wide_round_dir in A. discriminate A.
Qed.

Theorem acc_atan2_near_correct :
  forall y x v,
  DyadicAtan.acc_atan2_near y x = Some (Some v) ->
  near_round (Ratan2 (B2R y) (B2R x)) v.
Proof.
intros y x v A.
unfold DyadicAtan.acc_atan2_near in A.
destruct (DyadicAtan.acc_atan2_bounds y x) as [[l h] |] eqn:B.
- destruct (acc_atan2_bounds_correct y x l h B) as (Hl & Hh & Hb).
  exact (wide_round_near_correct l h _ v Hl Hh Hb A).
- unfold DyadicAtan.wide_round_near in A. discriminate A.
Qed.

(** Neither panics: where [acc_atan2_bounds] gives [Dyadic<3>]s, they are
    normalized ([acc_atan2_bounds_correct]). *)
Theorem acc_atan2_dir_some :
  forall y x (up : bool), DyadicAtan.acc_atan2_dir y x up <> None.
Proof.
intros y x up.
unfold DyadicAtan.acc_atan2_dir.
destruct (DyadicAtan.acc_atan2_bounds y x) as [[l h] |] eqn:B.
- destruct (acc_atan2_bounds_correct y x l h B) as (Hl & Hh & _).
  exact (wide_round_dir_some l h up Hl Hh).
- unfold DyadicAtan.wide_round_dir. discriminate.
Qed.

Theorem acc_atan2_near_some :
  forall y x, DyadicAtan.acc_atan2_near y x <> None.
Proof.
intros y x.
unfold DyadicAtan.acc_atan2_near.
destruct (DyadicAtan.acc_atan2_bounds y x) as [[l h] |] eqn:B.
- destruct (acc_atan2_bounds_correct y x l h B) as (Hl & Hh & _).
  exact (wide_round_near_some l h Hl Hh).
- unfold DyadicAtan.wide_round_near. discriminate.
Qed.

(** ** The fast path and the stage *)

(** The second stage of the fast path alone, which the drivers call where
    the rounding test of stage 0 fails ([DyadicAtan.atan2_dir_with]).
    [FastAtan.fast_atan2_dir_correct] is of both stages. *)
Local Lemma fast_atan2_dir2_correct :
  forall fma y x up v,
  is_finite y = true -> is_finite x = true -> B2R y <> 0 -> B2R x <> 0 ->
  DyadicAtan.fast_atan2_dir2 fma y x up = Some v ->
  rounds up (Ratan2 (B2R y) (B2R x)) v.
Proof.
intros fma y x up v Fy Fx Hy Hx H.
rewrite <- (FastAtan.atan2_args y x Hy).
exact (FastAtan.signed_dir _ _ (lt y zero) up v (FastAtan.atan2_res fma y x Fy Fx Hy Hx) H).
Qed.

(** A result of [fast_acc_atan2_dir2] is the rounding of atan2(y, x): from
    the second stage of the fast path, or from the accurate stage. *)
Lemma fast_acc_atan2_dir2_correct :
  forall fma y x up v,
  is_finite y = true -> is_finite x = true -> B2R y <> 0 -> B2R x <> 0 ->
  DyadicAtan.fast_acc_atan2_dir2 fma y x up = Some (Some v) ->
  rounds up (Ratan2 (B2R y) (B2R x)) v.
Proof.
intros fma y x up v Fy Fx Hy Hx H.
unfold DyadicAtan.fast_acc_atan2_dir2 in H.
destruct (DyadicAtan.fast_atan2_dir2 fma y x up) as [w |] eqn:E2.
- apply some_eq, some_eq in H. subst w.
  exact (fast_atan2_dir2_correct fma y x up v Fy Fx Hy Hx E2).
- exact (acc_atan2_dir_correct y x up v H).
Qed.

(** It does not panic. *)
Lemma fast_acc_atan2_dir2_some :
  forall fma y x up, DyadicAtan.fast_acc_atan2_dir2 fma y x up <> None.
Proof.
intros fma y x up. unfold DyadicAtan.fast_acc_atan2_dir2.
destruct (DyadicAtan.fast_atan2_dir2 fma y x up); cbv beta iota; [discriminate |].
exact (acc_atan2_dir_some y x up).
Qed.

(** A result of [fast_acc_atan2_dir] is the rounding of atan2(y, x): from
    the first stage of the fast path, or from [fast_acc_atan2_dir2]. *)
Lemma fast_acc_atan2_dir_correct :
  forall fma y x up v,
  is_finite y = true -> is_finite x = true -> B2R y <> 0 -> B2R x <> 0 ->
  DyadicAtan.fast_acc_atan2_dir fma y x up = Some (Some v) ->
  rounds up (Ratan2 (B2R y) (B2R x)) v.
Proof.
intros fma y x up v Fy Fx Hy Hx H.
unfold DyadicAtan.fast_acc_atan2_dir in H.
destruct (DyadicAtan.fast_atan2_dir1 fma y x up) as [r |] eqn:E1.
- apply some_eq in H. subst r.
  apply (FastAtan.fast_atan2_dir_correct fma y x up v Fy Fx Hy Hx).
  unfold DyadicAtan.fast_atan2_dir. rewrite E1. reflexivity.
- exact (fast_acc_atan2_dir2_correct fma y x up v Fy Fx Hy Hx H).
Qed.

(** It does not panic. *)
Lemma fast_acc_atan2_dir_some :
  forall fma y x up, DyadicAtan.fast_acc_atan2_dir fma y x up <> None.
Proof.
intros fma y x up. unfold DyadicAtan.fast_acc_atan2_dir.
destruct (DyadicAtan.fast_atan2_dir1 fma y x up); cbv beta iota; [discriminate |].
exact (fast_acc_atan2_dir2_some fma y x up).
Qed.
