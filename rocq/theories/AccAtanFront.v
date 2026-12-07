(** The front ends of the accurate stage of atan, asin and acos
    ([src/dyadic/atan/acc.rs], [DyadicAtan] of [Model.v]).

    [DyadicAtan.acc_split t] reads the bits of a normal t > 0 as t = m
    2^-k with 2^52 <= m < 2^53 ([acc_split_correct]); for t in [2^-74,
    1), also 53 <= k <= 126 and m < 2^k ([acc_split_unit]).

    [DyadicAtan.sqrt1m m k], for 0 <= m < 2^k, gives [u128]s l and h with
    l 2^e <= √(1 - (m 2^-k)^2) <= h 2^e ([sqrt1m_correct]). It computes
    w = 2^(2k) - m^2 exactly in 256 bits and w' = w 2^(2 sh) < 2^254 for
    its shift sh, so that √w' = 2^(k + sh) √(1 - (m 2^-k)^2), with e =
    -(k + sh). As for [quot_dn] and [quot_up] in [AccAtanArith.v], the
    bounds rest on the last exact checks alone, rl^2 <= w' <= (rl + 1)^2
    for the result (rl, rl + 1, e): the float root and the Newton steps of
    [sqrt1m_loop] matter only for the range of s, which [checked_u 128]
    keeps in [[0, 2^128)], and rl < 2^127 follows from rl^2 <= w' <
    2^254.

    [Assumptions.v] prints the lemmas of this file that
    [rocq/README.md] names. *)

From Stdlib Require Import ZArith Reals Lra Lia.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Encoding AccAtanArith.
From Fushimi Require Limbs.

Open Scope R_scope.

(** ** Helpers *)

(** [Some x = Some y] gives [x = y] with [x] as it is, as in
    [AccAtanArith.v]. *)
Local Lemma some_eq : forall (A : Type) (x y : A), Some x = Some y -> x = y.
Proof. intros A x y H. injection H. intros E. exact E. Qed.

Local Lemma checked_u_range :
  forall w z q, checked_u w z = Some q -> q = z /\ (0 <= z < 2 ^ w)%Z.
Proof.
  intros w z q. unfold checked_u.
  destruct (Z.leb_spec 0 z) as [Z0 | Z0], (Z.ltb_spec z (2 ^ w)) as [Z1 | Z1]; cbn [andb];
    intros H; try discriminate H.
  apply some_eq in H. split; [symmetry; exact H | lia].
Qed.

Local Lemma to_u128_range : forall c, (0 <= DyadicAtan.to_u128 c < 2 ^ 128)%Z.
Proof.
  intros c. unfold DyadicAtan.to_u128.
  destruct c; repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia.
Qed.

Local Lemma pow2_R : forall s, (0 <= s)%Z -> IZR (2 ^ s) = bpow radix2 s.
Proof. intros s Hs. change (2 ^ s)%Z with (Zpower radix2 s). apply IZR_Zpower. exact Hs. Qed.

(** The bits of a positive finite float, as [FastLogReduce.pos_bits]. *)
Local Lemma pos_bits :
  forall x, is_finite x = true -> 0 < B2R x ->
  exists c, (0 < c < 2047 * 2 ^ 52)%Z /\ to_bits x = c /\ B2R x = magnitude c.
Proof.
  intros x Fx Hx.
  destruct (to_bits_finite x Fx) as (c & Hc & Hb).
  destruct (from_bits_finite (Bsign x) c Hc) as (_ & _ & Hv).
  rewrite <- Hb, from_to_bits in Hv.
  destruct (magnitude_bounds c (proj1 Hc)) as ((H0 & _) & _).
  destruct (Bsign x); cbv iota in Hv.
  - lra.
  - exists c.
    assert (Hc0 : c <> 0%Z) by (intros ->; rewrite magnitude_0 in Hv; lra).
    split; [lia |]. split; [unfold sign_bit in Hb; lia | exact Hv].
Qed.

(** ** [acc_split] *)

Lemma acc_split_correct :
  forall t, is_finite t = true -> bpow radix2 (-1022) <= B2R t ->
  let '(m, k) := DyadicAtan.acc_split t in
  (2 ^ 52 <= m < 2 ^ 53)%Z /\ B2R t = IZR m * bpow radix2 (- k).
Proof.
  intros t Ft Ht.
  assert (Hp : 0 < B2R t) by (pose proof (bpow_gt_0 radix2 (-1022)); lra).
  destruct (pos_bits t Ft Hp) as (c & Hc & Hb & Hv).
  unfold DyadicAtan.acc_split. rewrite Hb.
  (* The float is normal: its biased exponent is not 0. *)
  assert (HE0 : (c / 2 ^ 52 <> 0)%Z).
  { intros E0. destruct (magnitude_bounds c ltac:(lia)) as ((_ & Hlt) & _).
    rewrite E0 in Hlt. change (0 - 1022)%Z with (-1022)%Z in Hlt. lra. }
  destruct (split_52 c ltac:(lia)) as (Hcs & HE & HM).
  rewrite Z.shiftr_div_pow2 by lia.
  replace (2 ^ 52 - 1)%Z with (Z.ones 52) by reflexivity.
  rewrite Z.land_ones by lia.
  set (E := (c / 2 ^ 52)%Z) in *. set (M := (c mod 2 ^ 52)%Z) in *. clearbody E M.
  assert (L : Z.lor M (2 ^ 52) = (M + 2 ^ 52)%Z).
  { rewrite Z.lor_comm. pose proof (Limbs.lor_low 1 M 52 ltac:(lia) HM) as L.
    rewrite Z.mul_1_l in L. rewrite L. ring. }
  rewrite L. split; [lia |].
  rewrite Hv, Hcs, magnitude_split by lia.
  destruct (Z.eqb_spec E 0) as [E0 | E0]; [contradiction |].
  unfold F2R. cbn [Fnum Fexp]. f_equal. f_equal. lia.
Qed.

Lemma acc_split_unit :
  forall t, is_finite t = true -> bpow radix2 (-74) <= B2R t < 1 ->
  let '(m, k) := DyadicAtan.acc_split t in
  (2 ^ 52 <= m < 2 ^ 53)%Z /\ (53 <= k <= 126)%Z /\ (m < 2 ^ k)%Z /\
  B2R t = IZR m * bpow radix2 (- k).
Proof.
  intros t Ft [Hlo Hhi].
  assert (H1022 : bpow radix2 (-1022) <= B2R t).
  { apply Rle_trans with (bpow radix2 (-74)); [apply bpow_le; lia | exact Hlo]. }
  pose proof (acc_split_correct t Ft H1022) as H.
  destruct (DyadicAtan.acc_split t) as [m k].
  destruct H as [Hm Hv].
  assert (M52 : bpow radix2 52 <= IZR m) by (rewrite <- pow2_R by lia; apply IZR_le; lia).
  assert (M53 : IZR m < bpow radix2 53) by (rewrite <- pow2_R by lia; apply IZR_lt; lia).
  pose proof (bpow_gt_0 radix2 (- k)) as Bk.
  (* t >= 2^-74 with m < 2^53 gives k <= 126. *)
  assert (K1 : (k <= 126)%Z).
  { destruct (Z.le_gt_cases k 126) as [K | K]; [exact K | exfalso].
    assert (Ble : bpow radix2 (- k) <= bpow radix2 (-127)) by (apply bpow_le; lia).
    assert (E : bpow radix2 53 * bpow radix2 (-127) = bpow radix2 (-74))
      by (rewrite <- bpow_plus; reflexivity).
    pose proof (bpow_gt_0 radix2 53).
    assert (IZR m * bpow radix2 (- k) < bpow radix2 53 * bpow radix2 (-127)) by nra.
    lra. }
  (* t < 1 with m >= 2^52 gives k >= 53. *)
  assert (K0 : (53 <= k)%Z).
  { destruct (Z.le_gt_cases 53 k) as [K | K]; [exact K | exfalso].
    assert (Bge : bpow radix2 (-52) <= bpow radix2 (- k)) by (apply bpow_le; lia).
    assert (E : bpow radix2 52 * bpow radix2 (-52) = 1)
      by (rewrite <- bpow_plus; reflexivity).
    assert (bpow radix2 52 * bpow radix2 (-52) <= IZR m * bpow radix2 (- k))
      by (apply Rmult_le_compat; [apply bpow_ge_0 | apply bpow_ge_0 | exact M52 | exact Bge]).
    lra. }
  assert (P : (2 ^ 53 <= 2 ^ k)%Z) by (apply Z.pow_le_mono_r; lia).
  split; [exact Hm |]. split; [lia |]. split; [lia | exact Hv].
Qed.

(** ** [sqrt1m] *)

(** Each step of [sqrt1m_loop] keeps [s] a [u128] by its [checked_u 128]. *)
Local Lemma sqrt1m_loop_range :
  forall n w s0 s, (0 <= s0 < 2 ^ 128)%Z -> DyadicAtan.sqrt1m_loop n w s0 = Some s ->
  (0 <= s < 2 ^ 128)%Z.
Proof.
  induction n as [| n IH]; intros w s0 s Hs0 H; cbn [DyadicAtan.sqrt1m_loop] in H.
  - apply some_eq in H. lia.
  - destruct (DyadicAtan.pair_lt w (Wide.mul_wide s0 s0)); cbv beta iota in H;
      match type of H with
      | (match ?t with Some _ => _ | None => _ end) = _ =>
          destruct t as [s1 |] eqn:E; [| discriminate H]
      end;
      apply checked_u_range in E; exact (IH w s1 s ltac:(lia) H).
Qed.

Lemma sqrt1m_correct :
  forall m k l h e, (0 <= m)%Z -> (m < 2 ^ k)%Z ->
  DyadicAtan.sqrt1m m k = Some (l, h, e) ->
  (0 <= l < 2 ^ 128)%Z /\ (0 <= h < 2 ^ 128)%Z /\
  IZR l * bpow radix2 e <= sqrt (1 - (IZR m * bpow radix2 (- k)) ^ 2) <= IZR h * bpow radix2 e.
Proof.
  intros m k l h e Hm0 Hmk H.
  unfold DyadicAtan.sqrt1m in H.
  destruct (Z.leb_spec 0 k) as [K0 | K0], (Z.leb_spec k 126) as [K1 | K1]; cbn [andb] in H;
    try discriminate H.
  (* m is a [u128], and m^2 < 2^(2k). *)
  assert (Pk : (0 < 2 ^ k)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Pk126 : (2 ^ k <= 2 ^ 126)%Z) by (apply Z.pow_le_mono_r; lia).
  assert (P126 : (2 ^ 128 = 4 * 2 ^ 126)%Z) by reflexivity.
  assert (Hm : (0 <= m < 2 ^ 128)%Z) by lia.
  destruct (mul_wide_pair m m Hm Hm) as [Mok Mv].
  assert (Hmm : (m * m < 2 ^ k * 2 ^ k)%Z) by nia.
  (* a = 2^(2k). *)
  assert (Ook : pair_ok (0, 1)%Z) by (unfold pair_ok; cbn [fst snd]; lia).
  assert (P2k : (2 ^ (2 * k) = 2 ^ k * 2 ^ k)%Z)
    by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (P256 : (2 ^ 256 = 2 ^ 126 * 2 ^ 126 * 16)%Z) by reflexivity.
  destruct (shl_pair_correct (0, 1)%Z (2 * k) Ook ltac:(lia)) as [Aok Av].
  { unfold pv. cbn [fst snd]. rewrite P2k. nia. }
  set (a := DyadicAtan.shl_pair (0, 1)%Z (2 * k)) in *.
  assert (Ha : (pv a = 2 ^ k * 2 ^ k)%Z) by (rewrite Av, P2k; unfold pv; cbn [fst snd]; ring).
  clearbody a. clear Av.
  (* w = 2^(2k) - m^2, in [1, 2^252]. *)
  destruct (sub_pair_correct a (Wide.mul_wide m m) Aok Mok ltac:(lia)) as [Wok Wv].
  set (w := DyadicAtan.sub_pair a (Wide.mul_wide m m)) in *.
  clearbody w. rewrite Ha, Mv in Wv.
  (* The shift sh brings w' = w 2^(2 sh) below 2^254. *)
  destruct (bit_len_correct w Wok) as (L0 & L1 & L2).
  set (L := DyadicAtan.bit_len w) in *. clearbody L.
  assert (L253 : (L <= 253)%Z).
  { destruct (Z.le_gt_cases L 253) as [C | C]; [exact C | exfalso].
    assert (Q : (2 ^ 253 <= 2 ^ (L - 1))%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q' : (2 ^ 253 = 2 ^ 126 * 2 ^ 126 * 2)%Z) by reflexivity.
    specialize (L2 ltac:(lia)). nia. }
  set (sh := ((254 - L) / 2)%Z) in *.
  assert (Hsh : (0 <= sh /\ L + 2 * sh <= 254)%Z).
  { split; [apply Z.div_pos; lia |]. pose proof (Z.mul_div_le (254 - L) 2 ltac:(lia)). lia. }
  clearbody sh.
  assert (P2s : (0 < 2 ^ (2 * sh))%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Pls : (2 ^ L * 2 ^ (2 * sh) <= 2 ^ 254)%Z).
  { rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
  assert (P254 : (2 ^ 256 = 2 ^ 254 * 4)%Z) by reflexivity.
  assert (Hw2 : (pv w * 2 ^ (2 * sh) < 2 ^ 254)%Z) by nia.
  destruct (shl_pair_correct w (2 * sh) Wok ltac:(lia) ltac:(lia)) as [W'ok W'v].
  set (w' := DyadicAtan.shl_pair w (2 * sh)) in *. clearbody w'.
  (* The Newton steps leave s a [u128]. *)
  match type of H with
  | (match ?t with Some _ => _ | None => _ end) = _ =>
      destruct t as [s |] eqn:Ls; [| discriminate H]
  end.
  pose proof (sqrt1m_loop_range _ _ _ _ (to_u128_range _) Ls) as Hs. clear Ls.
  destruct (checked_u 128 (s + 1)) as [s1 |] eqn:E1; [| discriminate H].
  apply checked_u_range in E1 as [E1 Hs1]. subst s1.
  destruct (checked_u 128 (s + 2)) as [s2 |] eqn:E2; [| discriminate H].
  apply checked_u_range in E2 as [E2 Hs2]. subst s2.
  (* The exact checks give rl with rl^2 <= w' <= (rl + 1)^2. *)
  assert (R : exists rl, (0 <= rl)%Z /\ (rl * rl <= pv w' <= (rl + 1) * (rl + 1))%Z /\
    (rl, (rl + 1)%Z, (- (k + sh))%Z) = (l, h, e)).
  { destruct (mul_wide_pair s s Hs Hs) as [Q0ok Q0v].
    destruct (mul_wide_pair (s + 1) (s + 1) Hs1 Hs1) as [Q1ok Q1v].
    destruct (mul_wide_pair (s + 2) (s + 2) Hs2 Hs2) as [Q2ok Q2v].
    rewrite (pair_le_correct _ _ Q0ok W'ok), (pair_le_correct _ _ W'ok Q1ok),
      (pair_le_correct _ _ W'ok Q2ok), Q0v, Q1v, Q2v in H.
    destruct (Z.leb_spec (s * s) (pv w')) as [C0 | C0].
    - destruct (Z.leb_spec (pv w') ((s + 1) * (s + 1))) as [C1 | C1].
      + apply some_eq in H. exists s. split; [lia |]. split; [lia | exact H].
      + destruct (Z.leb_spec (pv w') ((s + 2) * (s + 2))) as [C2 | C2]; [| discriminate H].
        apply some_eq in H. exists (s + 1)%Z. split; [lia |]. split; [| exact H].
        split; [lia |]. replace (s + 1 + 1)%Z with (s + 2)%Z by ring. exact C2.
    - destruct (Z.eqb_spec s 0) as [Z0 | Z0]; cbn [negb andb] in H; [discriminate H |].
      assert (Hs0 : (0 <= s - 1 < 2 ^ 128)%Z) by lia.
      destruct (mul_wide_pair (s - 1) (s - 1) Hs0 Hs0) as [Q3ok Q3v].
      rewrite (pair_le_correct _ _ Q3ok W'ok), Q3v in H.
      destruct (Z.leb_spec ((s - 1) * (s - 1)) (pv w')) as [C3 | C3]; [| discriminate H].
      apply some_eq in H. exists (s - 1)%Z. split; [lia |]. split; [| exact H].
      split; [exact C3 |]. replace (s - 1 + 1)%Z with s by ring. lia. }
  clear H. destruct R as (rl & R0 & [R1 R2] & R3).
  apply pair_equal_spec in R3 as [R3 Re]. apply pair_equal_spec in R3 as [Rl Rh].
  subst l h e.
  (* rl^2 <= w' < 2^254 gives rl < 2^127. *)
  assert (P127 : (2 ^ 254 = 2 ^ 127 * 2 ^ 127 /\ 2 ^ 128 = 2 * 2 ^ 127)%Z)
    by (split; reflexivity).
  assert (R127 : (rl < 2 ^ 127)%Z) by nia.
  split; [lia |]. split; [lia |].
  (* 1 - t^2 = w' 2^(-2(k + sh)). *)
  assert (Ew' : (pv w' = (2 ^ k * 2 ^ k - m * m) * (2 ^ sh * 2 ^ sh))%Z).
  { rewrite W'v, Wv. f_equal. rewrite <- Z.pow_add_r by lia. f_equal. ring. }
  pose proof (bpow_gt_0 radix2 k) as Bk. pose proof (bpow_gt_0 radix2 sh) as Bs.
  assert (Rw' : IZR (pv w') = (bpow radix2 k * bpow radix2 k - IZR m * IZR m) *
    (bpow radix2 sh * bpow radix2 sh)).
  { rewrite Ew', mult_IZR, minus_IZR, !mult_IZR, !pow2_R by lia. reflexivity. }
  set (b := bpow radix2 (- (k + sh))).
  assert (Bb : b = / (bpow radix2 k * bpow radix2 sh))
    by (unfold b; rewrite bpow_opp, bpow_plus; reflexivity).
  assert (Bb0 : 0 < b) by apply bpow_gt_0.
  assert (E1 : 1 - (IZR m * bpow radix2 (- k)) ^ 2 = IZR (pv w') * (b * b)).
  { rewrite Rw', Bb, bpow_opp. field. lra. }
  assert (W0 : 0 <= IZR (pv w')) by (apply IZR_le; lia).
  rewrite E1, sqrt_mult by nra. rewrite sqrt_square by lra.
  (* rl <= √w' <= rl + 1. *)
  assert (S0 : IZR rl <= sqrt (IZR (pv w'))).
  { rewrite <- (sqrt_square (IZR rl)) by (apply IZR_le; lia).
    apply sqrt_le_1_alt. rewrite <- mult_IZR. apply IZR_le. exact R1. }
  assert (S1 : sqrt (IZR (pv w')) <= IZR (rl + 1)).
  { rewrite <- (sqrt_square (IZR (rl + 1))) by (apply IZR_le; lia).
    apply sqrt_le_1_alt. rewrite <- mult_IZR. apply IZR_le. exact R2. }
  split; apply Rmult_le_compat_r; lra.
Qed.
