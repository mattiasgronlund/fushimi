(** The core of the accurate stage of atan, asin and acos
    ([src/dyadic/atan/acc.rs]): [DyadicAtan.acc_angle], bounds at 2^-190
    on atan(n / d) from atan(i / 64) of the table [ACC_ATAN] and atan u of
    the small quotient u = (64 n - i d) / (64 d + i n), and
    [DyadicAtan.acc_turn], which adds or subtracts it from k π/2.

    [acc_angle_correct]: for n >= 0 in [[nl, nh]] at 2^en and d > 0 in
    [[dl, dh]] at 2^ed, each bound a [u128], the pairs [(lo, hi)] of
    [acc_angle], where it gives them, bound atan(n / d) at 2^-190, with
    [hi < 2^190], whatever the estimate [q] that picks i in [[0, 64]].
    With A = 64 n - i d and B = 64 d + i n, atan(n / d) = atan(i / 64) +
    atan(A / B) ([FastAtanIdent.atan_sub_table] at t = n / d and c = i /
    64), and atan(-x) = -atan x where A < 0. For i = 0, |A| and B are n
    and d. For i >= 1, n and d are taken exactly to the scale 2^e of the
    smaller exponent ([scaled], [AccAtanArith.scaled_correct]), so that
    the bounds on |A| and B are exact sums and differences of pairs, below
    2^200. [to_bounds], [quot_dn] and [quot_up] then put |u| = |A| / B in
    [[ql, qh]] at 2^(ea - eb - 127) ([acc_quot_part]), and
    [AccAtanPoly.atan_small_correct] bounds atan |u| by [[xl, xh]] at
    2^-190. Row i of [ACC_ATAN] is t = floor(atan(i / 64) 2^190)
    ([AccAtanTables.acc_atan_table_floor]), so atan(i / 64) lies in [[t, t
    + 1]], and the result is [[t + xl, t + 1 + xh]], or [[t - xh, t + 1 -
    xl]] where A < 0. There i >= 1, and t >= atan(1/64) 2^190, about
    2^183.9999, so that [sub_pair t xh] needs [xh <= 2^183 + 2^165]
    ([atan_small_hi]), tighter than [atan_small_correct]'s [xh < 2^184]:
    with s = -63 - e, (xh - 1) 2^s < qh sh and qh^2 <= vh 2^(2s - 1) in
    [atan_small], so 2 (xh - 1)^2 < vh sh^2 <= V_MAX (2^127 + 1)^2 <
    2^367 + 2^349.

    [acc_turn_correct]: for k in [[0, 2]], k >= 1 where [minus], and
    bounds [[al, ah]] at 2^-190 on a with [ah < 2^190], [acc_turn k minus]
    bounds k π/2 + a, or k π/2 - a where [minus], at 2^-190: π/2 lies in
    [[p, p + 1]] at 2^-190 ([AccAtanTables.acc_pio2_table_floor]), k p and
    k (p + 1) are below 2^193, and where [minus], k p > 2^190 > ah keeps
    both differences non-negative.

    The ranges of the table rows and of [ACC_PIO2] that these need are
    checked by [vm_compute] ([acc_rows_ok], [acc_pio2_ok]): every limb is
    below 2^64, row 0 is 0, rows 1 to 64 are at least 2^183 + 2^182, every
    row is below 2^190 - 2^187, and 2^190 < [ACC_PIO2] < 2^191.
    [Assumptions.v] prints the lemmas of this file that
    [rocq/README.md] names. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model AccPowArith AccAtanArith AccAtanPoly AccAtanTables FastAtanIdent.
From Fushimi Require ModelAccAtanTable.
Import ListNotations.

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

Local Lemma pow2_R : forall s, (0 <= s)%Z -> IZR (2 ^ s) = bpow radix2 s.
Proof.
intros s Hs. change (2 ^ s)%Z with (Zpower radix2 s). apply IZR_Zpower. exact Hs.
Qed.

Local Lemma pv_nonneg : forall p, pair_ok p -> (0 <= pv p)%Z.
Proof. intros [h l] [Hh Hl]. unfold pv. cbn [fst snd] in *. nia. Qed.

Local Lemma pv_low : forall c, pv (0%Z, c) = c.
Proof. intros c. unfold pv. cbn [fst snd]. ring. Qed.

Local Lemma pair_ok_low : forall c, (0 <= c < 2 ^ 128)%Z -> pair_ok (0%Z, c).
Proof. intros c Hc. unfold pair_ok. cbn [fst snd]. lia. Qed.

Local Lemma pv_add_R :
  forall r a b x, pv r = (pv a + pv b)%Z -> IZR (pv r) * x = IZR (pv a) * x + IZR (pv b) * x.
Proof. intros r a b x E. rewrite E, plus_IZR. ring. Qed.

Local Lemma pv_sub_R :
  forall r a b x, pv r = (pv a - pv b)%Z -> IZR (pv r) * x = IZR (pv a) * x - IZR (pv b) * x.
Proof. intros r a b x E. rewrite E, minus_IZR. ring. Qed.

(** From the scale 2^190 to 2^-190 *)
Local Lemma unscale_le : forall x y, x <= y * bpow radix2 190 -> x * bpow radix2 (-190) <= y.
Proof.
intros x y H.
assert (B : bpow radix2 190 * bpow radix2 (-190) = 1) by (rewrite <- bpow_plus; reflexivity).
pose proof (Rmult_le_compat_r (bpow radix2 (-190)) _ _ (bpow_ge_0 radix2 (-190)) H) as H'.
rewrite (Rmult_assoc y), B, Rmult_1_r in H'. exact H'.
Qed.

Local Lemma unscale_ge : forall x y, y * bpow radix2 190 <= x -> y <= x * bpow radix2 (-190).
Proof.
intros x y H.
assert (B : bpow radix2 190 * bpow radix2 (-190) = 1) by (rewrite <- bpow_plus; reflexivity).
pose proof (Rmult_le_compat_r (bpow radix2 (-190)) _ _ (bpow_ge_0 radix2 (-190)) H) as H'.
rewrite (Rmult_assoc y), B, Rmult_1_r in H'. exact H'.
Qed.

(** The index [i] of [acc_angle] is in [[0, 64]], whatever the float. *)
Local Lemma idx_range :
  forall f : f64,
  (0 <= match f with
        | B754_infinity s => if s then 0 else 64
        | _ => Z.max 0 (Z.min 64 (Btrunc f))
        end <= 64)%Z.
Proof.
intros f. destruct f; repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  lia.
Qed.

(** [scaled x c s] for [c <= 64] and [s <= 64] is x c 2^s, below 2^199,
    and at 2^e it is c (x 2^(e + s)). *)
Local Lemma scaled_full :
  forall x c s e ex, (0 <= x < 2 ^ 128)%Z -> (0 <= c <= 64)%Z -> (0 <= s <= 64)%Z ->
  ex = (e + s)%Z ->
  pair_ok (DyadicAtan.scaled x c s) /\ pv (DyadicAtan.scaled x c s) = (x * c * 2 ^ s)%Z /\
  (x * c * 2 ^ s < 2 ^ 199)%Z /\
  IZR (pv (DyadicAtan.scaled x c s)) * bpow radix2 e = IZR c * (IZR x * bpow radix2 ex).
Proof.
intros x c s e ex Hx Hc Hs Ee.
assert (P : (0 < 2 ^ s <= 2 ^ 64)%Z).
{ split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]. }
assert (B1 : (x * c <= (2 ^ 128 - 1) * 64)%Z) by (apply Z.mul_le_mono_nonneg; lia).
assert (B2 : (x * c * 2 ^ s <= (2 ^ 128 - 1) * 64 * 2 ^ 64)%Z).
{ apply Z.mul_le_mono_nonneg; [apply Z.mul_nonneg_nonneg; lia | exact B1 | lia | lia]. }
assert (B : (x * c * 2 ^ s < 2 ^ 199)%Z) by lia.
destruct (scaled_correct x c s Hx ltac:(lia) ltac:(lia) ltac:(lia)) as [Ok V].
split; [exact Ok |]. split; [exact V |]. split; [exact B |].
rewrite V, !mult_IZR, pow2_R by lia. subst ex. rewrite bpow_plus. ring.
Qed.

(** atan(n / d) = atan(c / 64) + atan((64 n - c d) / (64 d + c n)), from
    [atan_sub_table] at t = n / d. *)
Local Lemma atan_split :
  forall n d c, 0 <= n -> 0 < d -> 0 <= c ->
  atan (n / d) = atan (c / 64) + atan ((64 * n - c * d) / (64 * d + c * n)).
Proof.
intros n d c Hn Hd Hc.
assert (Hcn : 0 <= c * n) by (apply Rmult_le_pos; assumption).
assert (Ht : 0 <= n / d).
{ unfold Rdiv. apply Rmult_le_pos; [exact Hn | apply Rlt_le, Rinv_0_lt_compat; exact Hd]. }
rewrite (atan_sub_table (n / d) (c / 64) Ht ltac:(lra)).
f_equal. f_equal. field. repeat split; lra.
Qed.

(** ** The tables *)

Section Tables.

Local Open Scope Z_scope.

(** A list [[l0; l1; l2]] of limbs below 2^64 whose value is in [[lo, hi)] *)
Local Definition limbs_rangeb (r : list Z) (lo hi : Z) : bool :=
  match r with
  | [l0; l1; l2] =>
      (0 <=? l0) && (l0 <? 2 ^ 64) && (0 <=? l1) && (l1 <? 2 ^ 64) &&
      (0 <=? l2) && (l2 <? 2 ^ 64) &&
      (lo <=? l0 + l1 * 2 ^ 64 + l2 * 2 ^ 128) && (l0 + l1 * 2 ^ 64 + l2 * 2 ^ 128 <? hi)
  | _ => false
  end.

Local Lemma limbs_range :
  forall l0 l1 l2 lo hi, limbs_rangeb [l0; l1; l2] lo hi = true ->
  0 <= l0 < 2 ^ 64 /\ 0 <= l1 < 2 ^ 64 /\ 0 <= l2 < 2 ^ 64 /\
  lo <= l0 + l1 * 2 ^ 64 + l2 * 2 ^ 128 < hi.
Proof.
intros l0 l1 l2 lo hi H. cbv beta iota delta [limbs_rangeb] in H.
rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt in H. lia.
Qed.

(** The range of row [i] of [ACC_ATAN]: 0 for [i = 0], and from 2^183 +
    2^182 below 2^190 - 2^187 for the others *)
Local Definition row_lo (i : Z) : Z := if i =? 0 then 0 else 2 ^ 183 + 2 ^ 182.
Local Definition row_hi (i : Z) : Z := if i =? 0 then 1 else 2 ^ 190 - 2 ^ 187.

(** The rows of [t] from the row [i] on, as [rows_okb] of
    [AccAtanTables.v] *)
Local Fixpoint rows_rangeb (t : list (list Z)) (i : Z) : bool :=
  match t with
  | [] => true
  | r :: t => limbs_rangeb r (row_lo i) (row_hi i) && rows_rangeb t (i + 1)
  end.

Local Lemma rows_rangeb_nth :
  forall t i0 k, rows_rangeb t i0 = true -> (k < length t)%nat ->
  limbs_rangeb (nth k t []) (row_lo (i0 + Z.of_nat k)) (row_hi (i0 + Z.of_nat k)) = true.
Proof.
intros t; induction t as [|r t IH]; intros i0 k H Hk; [cbn [length] in Hk; lia|].
cbn [rows_rangeb] in H. apply andb_prop in H as [H1 H2].
destruct k as [|k]; cbn [nth].
- replace (i0 + Z.of_nat 0) with i0 by lia. exact H1.
- replace (i0 + Z.of_nat (S k)) with ((i0 + 1) + Z.of_nat k) by lia.
  apply IH; [exact H2 | cbn [length] in Hk; lia].
Qed.

Local Lemma acc_rows_ok : rows_rangeb ModelAccAtanTable.ACC_ATAN 0 = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma acc_rows_length : length ModelAccAtanTable.ACC_ATAN = 65%nat.
Proof. vm_compute. reflexivity. Qed.

Local Lemma acc_pio2_ok : limbs_rangeb ModelAccAtanTable.ACC_PIO2 (2 ^ 190 + 1) (2 ^ 191) = true.
Proof. vm_compute. reflexivity. Qed.

End Tables.

(** Row [i] of [ACC_ATAN] as the pair [t] of [acc_angle]: atan(i / 64)
    lies in [[t, t + 1]] at 2^-190. *)
Local Lemma acc_row_bounds :
  forall i t, (0 <= i <= 64)%Z ->
  t = DyadicAtan.limbs_pair (nth (Z.to_nat i) DyadicAtan.ACC_ATAN nil) ->
  pair_ok t /\ (pv t < 2 ^ 190 - 2 ^ 187)%Z /\ ((1 <= i)%Z -> (2 ^ 183 + 2 ^ 182 <= pv t)%Z) /\
  IZR (pv t) * bpow radix2 (-190) <= atan (IZR i / 64) /\
  atan (IZR i / 64) <= IZR (pv t + 1) * bpow radix2 (-190).
Proof.
intros i t Hi Et.
destruct (acc_atan_table_floor i Hi) as (l0 & l1 & l2 & E & F1 & F2).
pose proof (rows_rangeb_nth _ 0 (Z.to_nat i) acc_rows_ok
              ltac:(rewrite acc_rows_length; lia)) as R.
rewrite E, Z.add_0_l, Z2Nat.id in R by lia.
apply limbs_range in R as (R0 & R1 & R2 & R3).
unfold DyadicAtan.ACC_ATAN in Et. rewrite E in Et.
destruct (limbs_pair_correct l0 l1 l2 R0 R1 ltac:(lia)) as [Ok V].
rewrite <- Et in Ok, V.
split; [exact Ok |].
assert (Z1 : (pv t < 2 ^ 190 - 2 ^ 187 /\ (1 <= i -> 2 ^ 183 + 2 ^ 182 <= pv t))%Z).
{ rewrite V. unfold row_lo, row_hi in R3. revert R3.
  destruct (Z.eqb_spec i 0) as [I0 | I0]; intros R3; split; intros; lia. }
destruct Z1 as [Z1 Z2]. split; [exact Z1 |]. split; [exact Z2 |].
rewrite V, (plus_IZR _ 1). split; [apply unscale_le; exact F1 | apply unscale_ge; lra].
Qed.

(** [ACC_PIO2] as the pair [p] of [acc_turn]: π/2 lies in [[p, p + 1]]
    at 2^-190. *)
Local Lemma pio2_bounds :
  forall p, p = DyadicAtan.limbs_pair DyadicAtan.ACC_PIO2 ->
  pair_ok p /\ (2 ^ 190 < pv p < 2 ^ 191)%Z /\
  IZR (pv p) * bpow radix2 (-190) <= PI / 2 /\ PI / 2 <= IZR (pv p + 1) * bpow radix2 (-190).
Proof.
intros p Ep.
destruct acc_pio2_table_floor as (p0 & p1 & p2 & E & F1 & F2).
pose proof acc_pio2_ok as R. rewrite E in R.
apply limbs_range in R as (R0 & R1 & R2 & R3).
unfold DyadicAtan.ACC_PIO2 in Ep. rewrite E in Ep.
destruct (limbs_pair_correct p0 p1 p2 R0 R1 ltac:(lia)) as [Ok V].
rewrite <- Ep in Ok, V.
split; [exact Ok |]. rewrite V. split; [lia |].
rewrite (plus_IZR _ 1). split; [apply unscale_le; exact F1 | apply unscale_ge; lra].
Qed.

(** ** [atan_small]'s upper bound *)

(** The upper bound [hi] of [atan_small] is at most 2^183 + 2^165: with
    s' = -63 - e and s = -2e - 127 = 2 s' - 1, 2 qh^2 <= vh 2^(2 s') and
    (hi - 1) 2^s' < qh sh, so that 2 (hi - 1)^2 < vh sh^2 <= V_MAX (2^127
    + 1)^2, below 2 (2^183 + 2^164)^2. *)
Local Lemma atan_small_hi :
  forall ql qh e lo hi u, (0 <= ql < 2 ^ 128)%Z -> (0 <= qh < 2 ^ 128)%Z ->
  IZR ql * bpow radix2 e <= u <= IZR qh * bpow radix2 e ->
  DyadicAtan.atan_small ql qh e = Some (lo, hi) ->
  (pv hi <= 2 ^ 183 + 2 ^ 165)%Z.
Proof.
intros ql qh e lo hi u Hql Hqh [Hu1 Hu2] H.
unfold DyadicAtan.atan_small in H. cbv zeta in H.
rewrite (mul_wide_correct ql ql Hql Hql), (mul_wide_correct qh qh Hqh Hqh) in H.
destruct (mul_wide_pair ql ql Hql Hql) as [[Al Bl] Wl].
destruct (mul_wide_pair qh qh Hqh Hqh) as [[Ah Bh] Wh].
rewrite (mul_wide_correct ql ql Hql Hql) in Al, Bl, Wl.
rewrite (mul_wide_correct qh qh Hqh Hqh) in Ah, Bh, Wh.
unfold pv in Wl, Wh. cbn [fst snd] in Al, Bl, Wl, Ah, Bh, Wh.
match type of H with context [Wide.shr_dn ?p ?s] =>
  destruct (Wide.shr_dn p s) as [vl |] eqn:Evl; [| discriminate H] end.
match type of H with context [Wide.shr_up ?p ?s] =>
  destruct (Wide.shr_up p s) as [vh |] eqn:Evh; [| discriminate H] end.
destruct (shr_dn_correct _ _ _ _ Al Bl Evl) as [Hvl0 Hvl].
destruct (shr_up_correct _ _ _ _ Ah Bh Evh) as [Hvh0 Hvh].
rewrite Wl in Hvl. rewrite Wh in Hvh.
destruct (Z.ltb_spec DyadicAtan.V_MAX vh) as [V | V]; [discriminate H |].
(* [v = u^2] in [[vl, vh]] at 2^-127, as in [atan_small_correct] *)
assert (Hl0 : 0 <= IZR ql * bpow radix2 e)
  by (apply Rmult_le_pos; [apply IZR_le; lia | apply bpow_ge_0]).
assert (Hb : bpow radix2 (-127) =
             bpow radix2 (-2 * e - 127) * (bpow radix2 e * bpow radix2 e)).
{ rewrite <- !bpow_plus. f_equal. lia. }
assert (Hee : 0 <= bpow radix2 e * bpow radix2 e) by (apply Rmult_le_pos; apply bpow_ge_0).
assert (Hv1 : IZR vl * bpow radix2 (-127) <= u * u).
{ rewrite Hb, <- Rmult_assoc.
  apply Rle_trans with (IZR (ql * ql) * (bpow radix2 e * bpow radix2 e)).
  - apply Rmult_le_compat_r; [exact Hee | exact Hvl].
  - rewrite mult_IZR.
    replace (IZR ql * IZR ql * (bpow radix2 e * bpow radix2 e))
      with ((IZR ql * bpow radix2 e) * (IZR ql * bpow radix2 e)) by ring.
    apply Rmult_le_compat; lra. }
assert (Hv2 : u * u <= IZR vh * bpow radix2 (-127)).
{ rewrite Hb, <- Rmult_assoc.
  apply Rle_trans with (IZR (qh * qh) * (bpow radix2 e * bpow radix2 e)).
  - rewrite mult_IZR.
    replace (IZR qh * IZR qh * (bpow radix2 e * bpow radix2 e))
      with ((IZR qh * bpow radix2 e) * (IZR qh * bpow radix2 e)) by ring.
    apply Rmult_le_compat; lra.
  - apply Rmult_le_compat_r; [exact Hee | exact Hvh]. }
assert (Hvh1 : (vh <= 2 ^ 113 + 2 ^ 94)%Z) by (unfold DyadicAtan.V_MAX in V; lia).
pose proof (acc_q_atan vl vh (u * u) Hvl0 Hvh1 (conj Hv1 Hv2)) as HQ.
destruct (DyadicAtan.acc_q vl vh) as (sl, sh).
destruct HQ as (_ & Hsh & _).
(* the shift to 2^-190 *)
destruct (checked_u 32 (-63 - e)) as [s' |] eqn:Es; [| discriminate H].
apply checked_u_range in Es. destruct Es as [Es Hs'].
apply some_eq, pair_equal_spec in H. destruct H as [_ <-].
assert (Hsh' : (0 <= sh < 2 ^ 128)%Z) by lia.
destruct (mul_wide_pair qh sh Hqh Hsh') as [Ph Wsh].
destruct (shr_pair_up _ s' Ph ltac:(lia)) as (_ & _ & Up2).
rewrite Wsh in Up2.
set (R := DyadicAtan.shr_pair (Wide.mul_wide qh sh) s' true) in *.
assert (P : (0 < 2 ^ s')%Z) by (apply Z.pow_pos_nonneg; lia).
(* [2 qh^2 <= vh 2^(2 s')] *)
assert (Hq2 : (2 * (qh * qh) <= vh * (2 ^ s' * 2 ^ s'))%Z).
{ apply le_IZR. rewrite <- Z.pow_add_r by lia.
  rewrite (mult_IZR 2), (mult_IZR vh), (pow2_R (s' + s')) by lia.
  replace (s' + s')%Z with (1 + (-2 * e - 127))%Z by lia.
  rewrite bpow_plus. change (bpow radix2 1) with 2. lra. }
destruct (Z.le_gt_cases (pv R) 1) as [R1 | R1]; [lia |].
(* [2 (pv R - 1)^2 < vh sh^2] *)
assert (S1 : ((pv R - 1) * 2 ^ s' * ((pv R - 1) * 2 ^ s') < qh * sh * (qh * sh))%Z).
{ apply Z.mul_lt_mono_nonneg;
    [apply Z.mul_nonneg_nonneg; lia | exact Up2 | apply Z.mul_nonneg_nonneg; lia | exact Up2]. }
assert (S2 : (2 * (qh * qh) * (sh * sh) <= vh * (2 ^ s' * 2 ^ s') * (sh * sh))%Z).
{ apply Z.mul_le_mono_nonneg_r; [apply Z.mul_nonneg_nonneg; lia | exact Hq2]. }
assert (S3 : (2 * ((pv R - 1) * (pv R - 1)) < vh * (sh * sh))%Z).
{ apply (Z.mul_lt_mono_pos_r (2 ^ s' * 2 ^ s')); [apply Z.mul_pos_pos; lia |].
  replace (2 * ((pv R - 1) * (pv R - 1)) * (2 ^ s' * 2 ^ s'))%Z
    with (2 * ((pv R - 1) * 2 ^ s' * ((pv R - 1) * 2 ^ s')))%Z by ring.
  replace (vh * (sh * sh) * (2 ^ s' * 2 ^ s'))%Z
    with (vh * (2 ^ s' * 2 ^ s') * (sh * sh))%Z by ring.
  replace (2 * (qh * qh) * (sh * sh))%Z with (2 * (qh * sh * (qh * sh)))%Z in S2 by ring.
  lia. }
assert (S4 : (vh * (sh * sh) <= (2 ^ 113 + 2 ^ 94) * ((2 ^ 127 + 1) * (2 ^ 127 + 1)))%Z).
{ apply Z.mul_le_mono_nonneg; [lia | exact Hvh1 | apply Z.mul_nonneg_nonneg; lia |].
  apply Z.mul_le_mono_nonneg; lia. }
assert (K : ((2 ^ 113 + 2 ^ 94) * ((2 ^ 127 + 1) * (2 ^ 127 + 1)) <=
             2 * ((2 ^ 183 + 2 ^ 164) * (2 ^ 183 + 2 ^ 164)))%Z).
{ apply Z.leb_le. vm_compute. reflexivity. }
destruct (Z.lt_ge_cases (pv R - 1) (2 ^ 183 + 2 ^ 164)) as [C | C]; [lia | exfalso].
assert (C2 : ((2 ^ 183 + 2 ^ 164) * (2 ^ 183 + 2 ^ 164) <= (pv R - 1) * (pv R - 1))%Z)
  by (apply Z.mul_le_mono_nonneg; lia).
lia.
Qed.

(** ** The quotient |u| = |A| / B *)

(** From bounds on |A| >= 0 at 2^ea and on B > 0 at 2^eb, [to_bounds],
    [quot_dn], [quot_up] and [atan_small] bound atan(|A| / B). *)
Local Lemma acc_quot_part :
  forall al ah ea bl bh eb (A B : R) al' ah' ea' bl' bh' eb' ql qh xl xh,
  pair_ok al -> pair_ok ah -> pair_ok bl -> pair_ok bh -> 0 <= A -> 0 < B ->
  A <= IZR (pv ah) * bpow radix2 ea -> IZR (pv al) * bpow radix2 ea <= A ->
  B <= IZR (pv bh) * bpow radix2 eb -> IZR (pv bl) * bpow radix2 eb <= B ->
  DyadicAtan.to_bounds al ah ea = Some (al', ah', ea') ->
  DyadicAtan.to_bounds bl bh eb = Some (bl', bh', eb') ->
  DyadicAtan.quot_dn al' bh' = Some ql -> DyadicAtan.quot_up ah' bl' ql = Some qh ->
  DyadicAtan.atan_small ql qh (ea' - eb' - 127) = Some (xl, xh) ->
  pair_ok xl /\ pair_ok xh /\ (pv xh <= 2 ^ 183 + 2 ^ 165)%Z /\
  IZR (pv xl) * bpow radix2 (-190) <= atan (A / B) <= IZR (pv xh) * bpow radix2 (-190).
Proof.
intros al ah ea bl bh eb A B al' ah' ea' bl' bh' eb' ql qh xl xh
  Pal Pah Pbl Pbh HA HB HA2 HA1 HB2 HB1 T1 T2 Q1 Q2 S.
destruct (to_bounds_correct al ah ea al' ah' ea' Pal Pah T1) as (Ha1 & Ha2 & _ & La & Ua).
destruct (to_bounds_correct bl bh eb bl' bh' eb' Pbl Pbh T2) as (Hb1 & Hb2 & _ & Lb & Ub).
destruct (quot_dn_correct al' bh' ql Ha1 Hb2 Q1) as [Hql Cql].
destruct (quot_up_correct ah' bl' ql qh Ha2 Hb1 Q2) as [Hqh Cqh].
assert (W : bpow radix2 127 * bpow radix2 (ea' - 127) = bpow radix2 ea').
{ rewrite <- bpow_plus. f_equal. ring. }
assert (Eb : bpow radix2 (ea' - eb' - 127) * bpow radix2 eb' = bpow radix2 (ea' - 127)).
{ rewrite <- bpow_plus. f_equal. ring. }
apply IZR_le in Cql. apply IZR_le in Cqh.
rewrite !mult_IZR, pow2_R in Cql, Cqh by lia.
assert (Pp : 0 < bpow radix2 (ea' - eb' - 127)) by apply bpow_gt_0.
assert (Pq : 0 < bpow radix2 eb') by apply bpow_gt_0.
assert (Pr : 0 < bpow radix2 (ea' - 127)) by apply bpow_gt_0.
set (p := bpow radix2 (ea' - eb' - 127)) in *.
set (q := bpow radix2 eb') in *.
set (r := bpow radix2 (ea' - 127)) in *.
set (w := bpow radix2 127) in *.
set (s := bpow radix2 ea') in *.
assert (Hu : IZR ql * p <= A / B <= IZR qh * p).
{ split.
  - apply Rmult_le_reg_r with B; [exact HB |].
    replace (A / B * B) with A by (field; lra).
    apply Rle_trans with (IZR ql * p * (IZR bh' * q)).
    { apply Rmult_le_compat_l; [apply Rmult_le_pos; [apply IZR_le; lia | lra] | lra]. }
    replace (IZR ql * p * (IZR bh' * q)) with (IZR ql * IZR bh' * (p * q)) by ring.
    rewrite Eb.
    apply Rle_trans with (IZR al' * w * r).
    { apply Rmult_le_compat_r; [lra | exact Cql]. }
    replace (IZR al' * w * r) with (IZR al' * (w * r)) by ring. rewrite W. lra.
  - apply Rmult_le_reg_r with B; [exact HB |].
    replace (A / B * B) with A by (field; lra).
    apply Rle_trans with (IZR ah' * s); [lra |].
    rewrite <- W.
    replace (IZR ah' * (w * r)) with (IZR ah' * w * r) by ring.
    apply Rle_trans with (IZR qh * IZR bl' * r).
    { apply Rmult_le_compat_r; [lra | exact Cqh]. }
    rewrite <- Eb.
    replace (IZR qh * IZR bl' * (p * q)) with (IZR qh * p * (IZR bl' * q)) by ring.
    apply Rmult_le_compat_l; [apply Rmult_le_pos; [apply IZR_le; lia | lra] | lra]. }
destruct (atan_small_correct ql qh (ea' - eb' - 127) xl xh (A / B) Hql Hqh Hu S)
  as (P1 & P2 & _ & X1 & X2).
pose proof (atan_small_hi ql qh (ea' - eb' - 127) xl xh (A / B) Hql Hqh Hu S) as Hx.
split; [exact P1 |]. split; [exact P2 |]. split; [exact Hx |]. split; [exact X1 | exact X2].
Qed.

(** ** [acc_angle] *)

Lemma acc_angle_correct :
  forall nl nh en dl dh ed q lo hi n d,
  (0 <= nl < 2 ^ 128)%Z -> (0 <= nh < 2 ^ 128)%Z ->
  (0 <= dl < 2 ^ 128)%Z -> (0 <= dh < 2 ^ 128)%Z ->
  0 <= n -> 0 < d ->
  IZR nl * bpow radix2 en <= n <= IZR nh * bpow radix2 en ->
  IZR dl * bpow radix2 ed <= d <= IZR dh * bpow radix2 ed ->
  DyadicAtan.acc_angle (nl, nh, en) (dl, dh, ed) q = Some (lo, hi) ->
  pair_ok lo /\ pair_ok hi /\ (pv hi < 2 ^ 190)%Z /\
  IZR (pv lo) * bpow radix2 (-190) <= atan (n / d) <= IZR (pv hi) * bpow radix2 (-190).
Proof.
intros nl nh en dl dh ed q lo hi n d Hnl Hnh Hdl Hdh Hn Hd [Hn1 Hn2] [Hd1 Hd2] H.
unfold DyadicAtan.acc_angle in H. cbv beta iota zeta in H.
(* the index [i], in [[0, 64]], whatever [q] *)
match type of H with context [Z.to_nat ?i] =>
  assert (Hk : (0 <= i <= 64)%Z) by apply idx_range; set (k := i) in H, Hk end.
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
    destruct (scaled_full nl 64 (en - e) e en Hnl ltac:(lia) ltac:(lia) ltac:(lia))
      as (Ppl & Vpl & Bpl & Rpl).
    destruct (scaled_full nh 64 (en - e) e en Hnh ltac:(lia) ltac:(lia) ltac:(lia))
      as (Pph & Vph & Bph & Rph).
    destruct (scaled_full dl k (ed - e) e ed Hdl Hk ltac:(lia) ltac:(lia))
      as (Pml & Vml & Bml & Rml).
    destruct (scaled_full dh k (ed - e) e ed Hdh Hk ltac:(lia) ltac:(lia))
      as (Pmh & Vmh & Bmh & Rmh).
    destruct (scaled_full dl 64 (ed - e) e ed Hdl ltac:(lia) ltac:(lia) ltac:(lia))
      as (Pd1 & Vd1 & Bd1 & Rd1).
    destruct (scaled_full dh 64 (ed - e) e ed Hdh ltac:(lia) ltac:(lia) ltac:(lia))
      as (Pd2 & Vd2 & Bd2 & Rd2).
    destruct (scaled_full nl k (en - e) e en Hnl Hk ltac:(lia) ltac:(lia))
      as (Pn1 & Vn1 & Bn1 & Rn1).
    destruct (scaled_full nh k (en - e) e en Hnh Hk ltac:(lia) ltac:(lia))
      as (Pn2 & Vn2 & Bn2 & Rn2).
    destruct (add_pair_correct _ _ Pd1 Pn1 ltac:(lia)) as [Pbl Vbl].
    destruct (add_pair_correct _ _ Pd2 Pn2 ltac:(lia)) as [Pbh Vbh].
    pose proof (pv_add_R _ _ _ (bpow radix2 e) Vbl) as Rbl.
    pose proof (pv_add_R _ _ _ (bpow radix2 e) Vbh) as Rbh.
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
      pose proof (pv_sub_R _ _ _ (bpow radix2 e) Val) as Ral.
      pose proof (pv_sub_R _ _ _ (bpow radix2 e) Vah) as Rah.
      pose proof (Rmult_le_pos _ _ (IZR_le _ _ (pv_nonneg _ Pal)) (bpow_ge_0 radix2 e)) as Nal.
      split; [exact Pal |]. split; [exact Pah |]. split; [exact Pbl |]. split; [exact Pbh |].
      split; [intros C; discriminate C |].
      exists (64 * n - IZR k * d), (64 * d + IZR k * n).
      split; [lra |]. split; [lra |]. split; [split; lra |]. split; [split; lra |].
      exact (atan_split n d (IZR k) Hn Hd Knn).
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
      pose proof (pv_sub_R _ _ _ (bpow radix2 e) Val) as Ral.
      pose proof (pv_sub_R _ _ _ (bpow radix2 e) Vah) as Rah.
      pose proof (Rmult_le_pos _ _ (IZR_le _ _ (pv_nonneg _ Pal)) (bpow_ge_0 radix2 e)) as Nal.
      split; [exact Pal |]. split; [exact Pah |]. split; [exact Pbl |]. split; [exact Pbh |].
      split; [intros _; exact Hk1 |].
      exists (IZR k * d - 64 * n), (64 * d + IZR k * n).
      split; [lra |]. split; [lra |]. split; [split; lra |]. split; [split; lra |].
      rewrite (atan_split n d (IZR k) Hn Hd Knn).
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
    destruct (DyadicAtan.quot_dn al' bh') as [ql |] eqn:Q1; [| discriminate EX].
    destruct (DyadicAtan.quot_up ah' bl' ql) as [qh |] eqn:Q2; [| discriminate EX].
    exact (acc_quot_part al ah ea bl bh eb A B al' ah' ea' bl' bh' eb' ql qh xl xh
             Pal Pah Pbl Pbh HA0 HB0 HA2 HA1 HB2 HB1 T1 T2 Q1 Q2 EX). }
clear EX.
destruct F2 as (Pxl & Pxh & Bxh & X1 & X2).
(* atan(i / 64) in [[t, t + 1]] at 2^-190 *)
apply some_eq in H.
destruct (acc_row_bounds k _ Hk eq_refl) as (Pt & Tlt & T1 & Tr1 & Tr2).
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

(** ** [acc_turn] *)

(** The sum or difference of [acc_turn], from bounds [[pl, ph]] on x and
    [[al, ah]] on a, at 2^-190 *)
Local Lemma turn_tail :
  forall pl ph al ah (x a : R) (minus : bool),
  pair_ok pl -> pair_ok ph -> pair_ok al -> pair_ok ah ->
  (pv ph < 2 ^ 194)%Z -> (pv ah < 2 ^ 190)%Z -> (minus = true -> (2 ^ 190 <= pv pl)%Z) ->
  IZR (pv pl) * bpow radix2 (-190) <= x <= IZR (pv ph) * bpow radix2 (-190) ->
  IZR (pv al) * bpow radix2 (-190) <= a <= IZR (pv ah) * bpow radix2 (-190) ->
  let '(rl, rh) :=
    if minus then (DyadicAtan.sub_pair pl ah, DyadicAtan.sub_pair ph al)
    else (DyadicAtan.add_pair pl al, DyadicAtan.add_pair ph ah) in
  pair_ok rl /\ pair_ok rh /\
  IZR (pv rl) * bpow radix2 (-190) <= x + (if minus then - a else a) <=
  IZR (pv rh) * bpow radix2 (-190).
Proof.
intros pl ph al ah x a minus Ppl Pph Pal Pah Hph Hah Hm [Hx1 Hx2] [Ha1 Ha2].
assert (Bp : 0 < bpow radix2 (-190)) by apply bpow_gt_0.
assert (Lp : (pv pl <= pv ph)%Z).
{ apply le_IZR. apply (Rmult_le_reg_r (bpow radix2 (-190))); [exact Bp | lra]. }
assert (La : (pv al <= pv ah)%Z).
{ apply le_IZR. apply (Rmult_le_reg_r (bpow radix2 (-190))); [exact Bp | lra]. }
pose proof (pv_nonneg al Pal). pose proof (pv_nonneg pl Ppl).
destruct minus; cbv beta iota.
- specialize (Hm eq_refl).
  destruct (sub_pair_correct pl ah Ppl Pah ltac:(lia)) as [P1 V1].
  destruct (sub_pair_correct ph al Pph Pal ltac:(lia)) as [P2 V2].
  split; [exact P1 |]. split; [exact P2 |].
  rewrite V1, V2, !minus_IZR. split; lra.
- destruct (add_pair_correct pl al Ppl Pal ltac:(lia)) as [P1 V1].
  destruct (add_pair_correct ph ah Pph Pah ltac:(lia)) as [P2 V2].
  split; [exact P1 |]. split; [exact P2 |].
  rewrite V1, V2, !plus_IZR. split; lra.
Qed.

Lemma acc_turn_correct :
  forall k minus al ah a, (0 <= k <= 2)%Z -> (minus = true -> (1 <= k)%Z) ->
  pair_ok al -> pair_ok ah -> (pv ah < 2 ^ 190)%Z ->
  IZR (pv al) * bpow radix2 (-190) <= a <= IZR (pv ah) * bpow radix2 (-190) ->
  let '(rl, rh) := DyadicAtan.acc_turn k minus (al, ah) in
  pair_ok rl /\ pair_ok rh /\
  IZR (pv rl) * bpow radix2 (-190) <= IZR k * (PI / 2) + (if minus then - a else a) <=
  IZR (pv rh) * bpow radix2 (-190).
Proof.
intros k minus al ah a Hk Hm Pal Pah Hah Ha.
unfold DyadicAtan.acc_turn. cbv beta iota zeta.
destruct (pio2_bounds _ eq_refl) as (Pp & Prange & Pr1 & Pr2).
set (p := DyadicAtan.limbs_pair DyadicAtan.ACC_PIO2) in *.
rewrite plus_IZR in Pr2.
assert (Pone : pair_ok (0%Z, 1%Z)) by (apply pair_ok_low; lia).
destruct (add_pair_correct p (0%Z, 1%Z) Pp Pone ltac:(rewrite pv_low; lia)) as [Pp1 Vp1].
rewrite pv_low in Vp1.
destruct (Z.eqb_spec k 0) as [K0 | K0]; cbv beta iota.
- (* [k = 0], so not [minus] *)
  subst k.
  apply turn_tail; [apply pair_ok_low; lia | apply pair_ok_low; lia | exact Pal | exact Pah
    | rewrite pv_low; lia | exact Hah | intros M; specialize (Hm M); lia | | exact Ha].
  rewrite pv_low. split; lra.
- destruct (Z.eqb_spec k 1) as [K1 | K1]; cbv beta iota.
  + (* [k = 1]: π/2 in [[p, p + 1]] *)
    subst k.
    apply turn_tail; [exact Pp | exact Pp1 | exact Pal | exact Pah | lia | exact Hah
      | intros _; lia | | exact Ha].
    rewrite Vp1, plus_IZR. split; lra.
  + (* [k = 2]: π in [[2 p, 2 (p + 1)]] *)
    assert (K2 : k = 2%Z) by lia. subst k.
    destruct (shl_pair_correct p 1 Pp ltac:(lia) ltac:(lia)) as [Ps Vs].
    destruct (shl_pair_correct _ 1 Pp1 ltac:(lia) ltac:(lia)) as [Ps1 Vs1].
    rewrite Z.pow_1_r in Vs, Vs1.
    apply turn_tail; [exact Ps | exact Ps1 | exact Pal | exact Pah | lia | exact Hah
      | intros _; lia | | exact Ha].
    rewrite Vs, Vs1, Vp1, !mult_IZR, plus_IZR. split; lra.
Qed.
