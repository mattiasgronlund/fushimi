(** * The table and constant of the accurate stage of atan

    The accurate stage of atan ([src/dyadic/atan/acc.rs]) reads atan(i/64)
    for [i = 0, ..., 64], and π/2, at 2^-190, each rounded down to an
    integer [T]: the rows [[l0; l1; l2]] of [ModelAccAtanTable.ACC_ATAN],
    and [ModelAccAtanTable.ACC_PIO2], each [T = l0 + l1 2^64 + l2 2^128].
    [acc_atan_table_floor] and [acc_pio2_table_floor] show that each is
    that floor: [T <= atan(i/64) 2^190 < T + 1] and [T <= π/2 2^190 < T +
    1].

    [atan_floor_ok i T] and [pio2_floor_ok T] check such an entry by
    [vm_compute], and [atan_floor_sound] and [pio2_floor_sound] show that
    an entry that passes is that floor. The method is that of
    [FastAtanTables.v], at [P = 256] fractional bits instead of 160, with
    128 and 129 terms instead of 56 and 57: for [i <= 32] the series is
    taken at [i/64 <= 1/2]; for [i > 32], atan(i/64) = π/4 - atan((64 -
    i)/(64 + i)) ([AtanIdent.atan_quarter_minus]), with the series at [(64
    - i)/(64 + i) <= 31/97] and π from [DyConstPi.PI_bounds]. Both bounds
    are compared at the scale [2^-4224] of π/4, each within about 2^-248
    of atan(i/64) (below): an entry passes if they lie in the same unit at
    2^-190.
    π/2 is checked against [PI_bounds] at [2^-4223]. As there, the
    4,224-bit integer behind π stays behind a variable in every lemma that
    a tactic other than [vm_compute] works on.

    Only the partial sums differ from [FastAtanTables.v]. Its term [j] is
    one quotient of exact integers, [2^P a^(2j+1)] by [(2j+1) b^(2j+1)],
    which grow to about 1,800 bits at [j = 128], and a long division
    costs the product of their lengths. [ai_sum] carries the power from
    term to term instead: bounds on [2^P x^(2j+1)] at [x = a/b], each
    step multiplied by [a^2 / b^2] and rounded outwards, so that each
    division is of about [P] bits by [b^2] or [2j + 1]. For [x <= 1/2]
    these stay within [1 / (1 - x^2) <= 4/3] at [2^-P] of the power, and
    each term within [1 + 4/3 / (2j + 1)], so each sum within about 135
    at [2^-P]. The check of all 65 rows is one [vm_compute], which
    computes π once ([acc_rows_ok]). *)

From Stdlib Require Import ZArith Reals Lra Lia Bool List.
From Flocq Require Import Core.Core.
From Fushimi Require Import Model AtanSeries AtanIdent DyConstPi.
From Fushimi Require FastAtanTables ModelAccAtanTable.

Import ListNotations.

Open Scope R_scope.

(** ** Helpers *)

Local Lemma pow2_R : forall e, (0 <= e)%Z -> IZR (2 ^ e) = bpow radix2 e.
Proof. intros e He. rewrite <- IZR_Zpower by exact He. reflexivity. Qed.

(** [X 2^p <= Y 2^q], checked on integers at the scale [2^q] or [2^p],
    whichever is finer (as [at_cmp] of [FastAtanTables.v]) *)
Local Lemma cmp_dn :
  forall X Y p q, (q <= p)%Z -> (2 ^ (p - q) * X <= Y)%Z ->
  IZR X * bpow radix2 p <= IZR Y * bpow radix2 q.
Proof.
intros X Y p q Hp H.
apply IZR_le in H. rewrite mult_IZR, pow2_R in H by lia.
apply (Rmult_le_compat_r (bpow radix2 q)) in H; [|apply bpow_ge_0].
replace (bpow radix2 (p - q) * IZR X * bpow radix2 q)
  with (IZR X * (bpow radix2 (p - q) * bpow radix2 q)) in H by ring.
rewrite <- bpow_plus in H. replace (p - q + q)%Z with p in H by ring.
exact H.
Qed.

Local Lemma cmp_up :
  forall X Y p q, (p <= q)%Z -> (X <= 2 ^ (q - p) * Y)%Z ->
  IZR X * bpow radix2 p <= IZR Y * bpow radix2 q.
Proof.
intros X Y p q Hp H.
apply IZR_le in H. rewrite mult_IZR, pow2_R in H by lia.
apply (Rmult_le_compat_r (bpow radix2 p)) in H; [|apply bpow_ge_0].
replace (bpow radix2 (q - p) * IZR Y * bpow radix2 p)
  with (IZR Y * (bpow radix2 (q - p) * bpow radix2 p)) in H by ring.
rewrite <- bpow_plus in H. replace (q - p + p)%Z with q in H by ring.
exact H.
Qed.

(** From the scale 2^-190 to the integers *)
Local Lemma unscale :
  forall T A, IZR T * bpow radix2 (-190) <= A < (IZR T + 1) * bpow radix2 (-190) ->
  IZR T <= A * bpow radix2 190 < IZR T + 1.
Proof.
intros T A [H1 H2].
assert (HB : 0 < bpow radix2 190) by apply bpow_gt_0.
assert (HE : bpow radix2 (-190) * bpow radix2 190 = 1) by (rewrite <- bpow_plus; reflexivity).
split.
- apply (Rmult_le_compat_r (bpow radix2 190)) in H1; [| lra].
  rewrite Rmult_assoc, HE, Rmult_1_r in H1. exact H1.
- apply (Rmult_lt_compat_r (bpow radix2 190)) in H2; [| exact HB].
  rewrite Rmult_assoc, HE, Rmult_1_r in H2. exact H2.
Qed.

(** ** The partial sums of atan, the power carried from term to term *)

(** The term [j] of the series at [x], times [2^P], for [lo <= 2^P
    x^(2j+1) <= hi], [k = 2j + 1] and [neg] whether [j] is odd: [lo / k]
    or [hi / k], with its sign, rounded down, or up if [up]. A negative
    term takes the bound and the rounding that a positive one does not. *)
Definition ai_term (up neg : bool) (k lo hi : Z) : Z :=
  let d := xorb up neg in
  let t := FastAtanTables.at_div d (if d then hi else lo) k in
  if neg then (- t)%Z else t.

(** The sum of the [n] terms from the term [j] on, at [x = a/b], for
    [neg], [k], [lo] and [hi] as in [ai_term]: the next bounds are [lo
    a^2 / b^2] rounded down and [hi a^2 / b^2] rounded up. *)
Fixpoint ai_sum (up : bool) (a b : Z) (neg : bool) (k lo hi : Z) (n : nat) : Z :=
  match n with
  | O => 0%Z
  | S m =>
      (ai_term up neg k lo hi +
       ai_sum up a b (negb neg) (k + 2) (FastAtanTables.at_div false (lo * (a * a)) (b * b))
         (FastAtanTables.at_div true (hi * (a * a)) (b * b)) m)%Z
  end.

(** The sum of the first [n] terms of the series at [a / b], times [2^P],
    rounded down, or up if [up], as [FastAtanTables.az_sum] *)
Definition ai_sum0 (up : bool) (P a b : Z) (n : nat) : Z :=
  ai_sum up a b false 1 (FastAtanTables.at_div false (2 ^ P * a) b)
    (FastAtanTables.at_div true (2 ^ P * a) b) n.

Local Lemma ai_term_dir :
  forall (up neg : bool) (k lo hi : Z) (y : R), (0 < k)%Z -> IZR lo <= y <= IZR hi ->
  FastAtanTables.at_dir up ((if neg then -1 else 1) * y / IZR k) (IZR (ai_term up neg k lo hi)).
Proof.
intros up neg k lo hi y Hk [H1 H2].
assert (HK : 0 < / IZR k) by (apply Rinv_0_lt_compat, IZR_lt; exact Hk).
assert (L1 : IZR lo / IZR k <= y / IZR k) by (apply Rmult_le_compat_r; lra).
assert (L2 : y / IZR k <= IZR hi / IZR k) by (apply Rmult_le_compat_r; lra).
pose proof (FastAtanTables.at_div_dir false lo k Hk) as D1.
pose proof (FastAtanTables.at_div_dir true hi k Hk) as D2.
cbn [FastAtanTables.at_dir] in D1, D2.
unfold ai_term.
destruct up, neg; cbn [xorb FastAtanTables.at_dir]; rewrite ?opp_IZR;
  unfold Rdiv in *; lra.
Qed.

Local Lemma ai_pow_step :
  forall a b lo hi y, (0 < b)%Z -> IZR lo <= y <= IZR hi ->
  IZR (FastAtanTables.at_div false (lo * (a * a)) (b * b)) <= y * (IZR a / IZR b) ^ 2 <=
  IZR (FastAtanTables.at_div true (hi * (a * a)) (b * b)).
Proof.
intros a b lo hi y Hb [H1 H2].
assert (Hb2 : (0 < b * b)%Z) by (apply Z.mul_pos_pos; exact Hb).
assert (HB : IZR b <> 0) by (apply not_0_IZR; lia).
assert (E : forall z, IZR (z * (a * a)) / IZR (b * b) = IZR z * (IZR a / IZR b) ^ 2)
  by (intros z; rewrite !mult_IZR; field; exact HB).
pose proof (FastAtanTables.at_div_dir false (lo * (a * a)) (b * b) Hb2) as D1.
pose proof (FastAtanTables.at_div_dir true (hi * (a * a)) (b * b) Hb2) as D2.
cbn [FastAtanTables.at_dir] in D1, D2. rewrite E in D1, D2.
assert (X : 0 <= (IZR a / IZR b) ^ 2) by apply pow2_ge_0.
assert (L1 : IZR lo * (IZR a / IZR b) ^ 2 <= y * (IZR a / IZR b) ^ 2)
  by (apply Rmult_le_compat_r; assumption).
assert (L2 : y * (IZR a / IZR b) ^ 2 <= IZR hi * (IZR a / IZR b) ^ 2)
  by (apply Rmult_le_compat_r; assumption).
split; lra.
Qed.

(** [ai_sum] is below, or above if [up], [s] times the sum of the terms
    [j] to [j + n - 1] of the series at [a / b], for bounds [lo] and [hi]
    on [s x^(2j+1)]. *)
Local Lemma ai_sum_dir :
  forall (up : bool) (a b : Z) (s : R) (n j : nat) (neg : bool) (k lo hi : Z), (0 < b)%Z ->
  (-1) ^ j = (if neg then -1 else 1) -> k = Z.of_nat (2 * j + 1) ->
  IZR lo <= s * (IZR a / IZR b) ^ (2 * j + 1) <= IZR hi ->
  FastAtanTables.at_dir up
    (s * (atan_sum (j + n) (IZR a / IZR b) - atan_sum j (IZR a / IZR b)))
    (IZR (ai_sum up a b neg k lo hi n)).
Proof.
intros up a b s n. set (x := IZR a / IZR b).
induction n as [|m IH]; intros j neg k lo hi Hb Hn Hk Hp.
- cbn [ai_sum]. rewrite Nat.add_0_r. apply FastAtanTables.at_dir_eq. ring.
- cbn [ai_sum]. rewrite plus_IZR.
  replace (j + S m)%nat with (S j + m)%nat by lia.
  replace (s * (atan_sum (S j + m) x - atan_sum j x)) with
    ((if neg then -1 else 1) * (s * x ^ (2 * j + 1)) / IZR k +
     s * (atan_sum (S j + m) x - atan_sum (S j) x)).
  2: { change (atan_sum (S j) x)
         with (atan_sum j x + (-1) ^ j * x ^ (2 * j + 1) / INR (2 * j + 1)).
       rewrite Hn, INR_IZR_INZ, <- Hk. field. apply not_0_IZR. lia. }
  apply FastAtanTables.at_dir_plus.
  + apply ai_term_dir; [lia | exact Hp].
  + apply IH; [exact Hb | | lia |].
    * cbn [pow]. rewrite Hn. destruct neg; cbn [negb]; ring.
    * replace (2 * S j + 1)%nat with (2 * j + 1 + 2)%nat by lia.
      rewrite pow_add, <- Rmult_assoc. apply ai_pow_step; assumption.
Qed.

(** For [x >= 0], atan x lies between the sums of the first [2k] and [2k +
    1] terms (as in [FastAtanTables.az_atan_bounds]). *)
Local Lemma atan_between :
  forall k x, 0 <= x -> atan_sum (2 * k) x <= atan x <= atan_sum (S (2 * k)) x.
Proof.
intros k x Hx.
destruct (atan_tail_bounds (2 * k) x) as [T [[T0 T1] HT]].
rewrite pow_1_even, Rmult_1_l in HT.
set (p := x ^ (2 * (2 * k) + 1)) in *.
assert (Hp : 0 <= p) by (apply pow_le; exact Hx).
assert (HI : 0 < INR (2 * (2 * k) + 1)) by (apply lt_0_INR; lia).
split.
- assert (0 <= T * p) by (apply Rmult_le_pos; assumption). lra.
- cbn [atan_sum]. rewrite pow_1_even, Rmult_1_l. fold p.
  assert (T * p <= 1 / INR (2 * (2 * k) + 1) * p) by (apply Rmult_le_compat_r; assumption).
  replace (p / INR (2 * (2 * k) + 1)) with (1 / INR (2 * (2 * k) + 1) * p) by (field; lra).
  lra.
Qed.

(** For [a / b >= 0], atan(a / b) lies between the sums of the first [2k]
    and [2k + 1] terms, at [2^-P]. *)
Local Lemma ai_atan_bounds :
  forall P k a b, (0 <= P)%Z -> (0 <= a)%Z -> (0 < b)%Z ->
  IZR (ai_sum0 false P a b (2 * k)) * bpow radix2 (- P) <= atan (IZR a / IZR b) <=
  IZR (ai_sum0 true P a b (S (2 * k))) * bpow radix2 (- P).
Proof.
intros P k a b HP Ha Hb.
set (x := IZR a / IZR b).
assert (Hx : 0 <= x).
{ unfold x, Rdiv. apply Rmult_le_pos; [apply IZR_le; exact Ha |].
  apply Rlt_le, Rinv_0_lt_compat, IZR_lt. exact Hb. }
assert (H0 : IZR (FastAtanTables.at_div false (2 ^ P * a) b) <= bpow radix2 P * x ^ (2 * 0 + 1) <=
             IZR (FastAtanTables.at_div true (2 ^ P * a) b)).
{ pose proof (FastAtanTables.at_div_dir false (2 ^ P * a) b Hb) as D1.
  pose proof (FastAtanTables.at_div_dir true (2 ^ P * a) b Hb) as D2.
  cbn [FastAtanTables.at_dir] in D1, D2.
  replace (IZR (2 ^ P * a) / IZR b) with (bpow radix2 P * x ^ (2 * 0 + 1)) in D1, D2.
  2: { change (2 * 0 + 1)%nat with 1%nat. rewrite pow_1.
       unfold x. rewrite mult_IZR, pow2_R by exact HP. field. apply not_0_IZR. lia. }
  split; assumption. }
assert (HC : bpow radix2 P * bpow radix2 (- P) = 1).
{ rewrite <- bpow_plus, Z.add_opp_diag_r. reflexivity. }
assert (Hm : 0 <= bpow radix2 (- P)) by apply bpow_ge_0.
pose proof (ai_sum_dir false a b (bpow radix2 P) (2 * k) 0 false 1 _ _ Hb eq_refl eq_refl H0)
  as D1.
pose proof (ai_sum_dir true a b (bpow radix2 P) (S (2 * k)) 0 false 1 _ _ Hb eq_refl eq_refl H0)
  as D2.
cbn [FastAtanTables.at_dir] in D1, D2. fold x in D1, D2.
rewrite !Nat.add_0_l in D1, D2. change (atan_sum 0 x) with 0 in D1, D2.
destruct (atan_between k x Hx) as [L U].
unfold ai_sum0.
apply (Rmult_le_compat_r _ _ _ Hm) in D1. apply (Rmult_le_compat_r _ _ _ Hm) in D2.
replace (bpow radix2 P * (atan_sum (2 * k) x - 0) * bpow radix2 (- P))
  with (atan_sum (2 * k) x * (bpow radix2 P * bpow radix2 (- P))) in D1 by ring.
replace (bpow radix2 P * (atan_sum (S (2 * k)) x - 0) * bpow radix2 (- P))
  with (atan_sum (S (2 * k)) x * (bpow radix2 P * bpow radix2 (- P))) in D2 by ring.
rewrite HC, Rmult_1_r in D1, D2.
split; lra.
Qed.

(** ** The bounds of atan(i/64) *)

(** Half the number of terms *)
Definition acc_K : nat := 64.

(** The lower and upper bounds of [2^4224 atan(i/64)], for [Pi] the
    integer below [2^4222 π] *)
Definition acc_lo (Pi i : Z) : Z :=
  if (i <=? 32)%Z then (2 ^ 3968 * ai_sum0 false 256 i 64 (2 * acc_K))%Z
  else (Pi - 2 ^ 3968 * ai_sum0 true 256 (64 - i) (64 + i) (S (2 * acc_K)))%Z.

Definition acc_hi (Pi i : Z) : Z :=
  if (i <=? 32)%Z then (2 ^ 3968 * ai_sum0 true 256 i 64 (S (2 * acc_K)))%Z
  else (Pi + 1 - 2 ^ 3968 * ai_sum0 false 256 (64 - i) (64 + i) (2 * acc_K))%Z.

Local Lemma acc_scale :
  forall S, IZR (2 ^ 3968 * S) * bpow radix2 (-4224) = IZR S * bpow radix2 (-256).
Proof.
intros S. rewrite mult_IZR, pow2_R by lia.
replace (bpow radix2 (-256)) with (bpow radix2 3968 * bpow radix2 (-4224))
  by (rewrite <- bpow_plus; reflexivity).
ring.
Qed.

Lemma acc_bounds :
  forall Pi i,
  IZR Pi * bpow radix2 (-4222) <= PI < (IZR Pi + 1) * bpow radix2 (-4222) ->
  (0 <= i <= 64)%Z ->
  IZR (acc_lo Pi i) * bpow radix2 (-4224) <= atan (IZR i / 64) <=
  IZR (acc_hi Pi i) * bpow radix2 (-4224).
Proof.
intros Pi i [HP1 HP2] Hi.
unfold acc_lo, acc_hi.
destruct (Z.leb_spec i 32) as [Hle | Hgt].
- rewrite !acc_scale.
  exact (ai_atan_bounds 256 acc_K i 64 ltac:(lia) ltac:(lia) ltac:(lia)).
- (* atan(i/64) = π/4 - atan((64 - i)/(64 + i)) *)
  assert (HI : 1 <= IZR i) by (apply IZR_le; lia).
  rewrite (atan_quarter_minus (IZR i / 64)) by lra.
  replace ((1 - IZR i / 64) / (1 + IZR i / 64)) with (IZR (64 - i) / IZR (64 + i))
    by (rewrite minus_IZR, plus_IZR; field; lra).
  destruct (ai_atan_bounds 256 acc_K (64 - i) (64 + i) ltac:(lia) ltac:(lia) ltac:(lia))
    as [L U].
  change (Z.opp 256) with (-256)%Z in L, U.
  set (A := atan (IZR (64 - i) / IZR (64 + i))) in *.
  rewrite !minus_IZR, !plus_IZR, !Rmult_minus_distr_r, !acc_scale.
  assert (E : bpow radix2 (-4222) = 4 * bpow radix2 (-4224)).
  { replace (bpow radix2 (-4222)) with (bpow radix2 2 * bpow radix2 (-4224))
      by (rewrite <- bpow_plus; reflexivity).
    reflexivity. }
  rewrite E in HP1, HP2.
  split; lra.
Qed.

(** ** The checkers *)

(** [T] is floor(atan(i/64) 2^190), for [i] in [[0, 64]]: [T] and [T + 1]
    at 2^-190 bracket the bounds at 2^-4224. [atan_floor_okb] takes [Pi],
    the integer below [2^4222 π], so that a check of many entries computes
    it once. *)
Definition atan_floor_okb (Pi i T : Z) : bool :=
  (0 <=? i)%Z && (i <=? 64)%Z &&
  (2 ^ 4034 * T <=? acc_lo Pi i)%Z && (acc_hi Pi i + 1 <=? 2 ^ 4034 * (T + 1))%Z.

Definition atan_floor_ok (i T : Z) : bool := atan_floor_okb (Limbs.val DyadicConsts.PI) i T.

(** [T] is floor(π/2 2^190): [T] and [T + 1] at 2^-190 bracket the
    bounds of [PI_bounds] at 2^-4223. *)
Definition pio2_floor_ok (T : Z) : bool :=
  let Pi := Limbs.val DyadicConsts.PI in
  (2 ^ 4033 * T <=? Pi)%Z && (Pi + 1 <=? 2 ^ 4033 * (T + 1))%Z.

Lemma atan_floor_okb_sound :
  forall Pi i T,
  IZR Pi * bpow radix2 (-4222) <= PI < (IZR Pi + 1) * bpow radix2 (-4222) ->
  atan_floor_okb Pi i T = true ->
  IZR T <= atan (IZR i / 64) * bpow radix2 190 < IZR T + 1.
Proof.
intros Pi i T HPi H. unfold atan_floor_okb in H.
repeat rewrite andb_true_iff in H.
destruct H as [[[H1 H2] H3] H4].
apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.leb_le in H3. apply Z.leb_le in H4.
destruct (acc_bounds Pi i HPi ltac:(lia)) as [B1 B2].
assert (K1 : IZR T * bpow radix2 (-190) <= IZR (acc_lo Pi i) * bpow radix2 (-4224))
  by (apply cmp_dn; [lia | exact H3]).
assert (K2 : IZR (acc_hi Pi i + 1) * bpow radix2 (-4224) <= IZR (T + 1) * bpow radix2 (-190))
  by (apply cmp_up; [lia | exact H4]).
assert (HB : 0 < bpow radix2 (-4224)) by apply bpow_gt_0.
rewrite !plus_IZR in K2.
apply unscale. split; lra.
Qed.

Lemma atan_floor_sound :
  forall i T, atan_floor_ok i T = true ->
  IZR T <= atan (IZR i / 64) * bpow radix2 190 < IZR T + 1.
Proof.
intros i T. unfold atan_floor_ok.
generalize PI_bounds. generalize (Limbs.val DyadicConsts.PI). intros Pi HPi H.
exact (atan_floor_okb_sound Pi i T HPi H).
Qed.

Lemma pio2_floor_sound :
  forall T, pio2_floor_ok T = true -> IZR T <= PI / 2 * bpow radix2 190 < IZR T + 1.
Proof.
intros T H. unfold pio2_floor_ok in H. cbv zeta in H.
revert H. generalize PI_bounds. generalize (Limbs.val DyadicConsts.PI). intros Pi [HP1 HP2] H.
apply andb_true_iff in H as [H1 H2].
apply Z.leb_le in H1. apply Z.leb_le in H2.
assert (K1 : IZR T * bpow radix2 (-190) <= IZR Pi * bpow radix2 (-4223))
  by (apply cmp_dn; [lia | exact H1]).
assert (K2 : IZR (Pi + 1) * bpow radix2 (-4223) <= IZR (T + 1) * bpow radix2 (-190))
  by (apply cmp_up; [lia | exact H2]).
assert (E : bpow radix2 (-4222) = 2 * bpow radix2 (-4223)).
{ replace (bpow radix2 (-4222)) with (bpow radix2 1 * bpow radix2 (-4223))
    by (rewrite <- bpow_plus; reflexivity).
  reflexivity. }
rewrite E in HP1, HP2. rewrite !plus_IZR in K2.
apply unscale. split; lra.
Qed.

(** ** The table and constant of [ModelAccAtanTable.v] *)

(** The row [i] of [ACC_ATAN] passes [atan_floor_okb]. *)
Local Definition row_okb (Pi i : Z) (r : list Z) : bool :=
  match r with
  | [l0; l1; l2] => atan_floor_okb Pi i (l0 + l1 * 2 ^ 64 + l2 * 2 ^ 128)
  | _ => false
  end.

(** The rows of [t] from the row [i] on *)
Local Fixpoint rows_okb (Pi : Z) (t : list (list Z)) (i : Z) : bool :=
  match t with
  | [] => true
  | r :: t => row_okb Pi i r && rows_okb Pi t (i + 1)
  end.

Local Lemma rows_okb_nth :
  forall Pi t i0 k, rows_okb Pi t i0 = true -> (k < length t)%nat ->
  row_okb Pi (i0 + Z.of_nat k) (nth k t []) = true.
Proof.
intros Pi t; induction t as [|r t IH]; intros i0 k H Hk; [cbn [length] in Hk; lia|].
cbn [rows_okb] in H. apply andb_prop in H as [H1 H2].
destruct k as [|k]; cbn [nth].
- replace (i0 + Z.of_nat 0)%Z with i0 by lia. exact H1.
- replace (i0 + Z.of_nat (S k))%Z with ((i0 + 1) + Z.of_nat k)%Z by lia.
  apply IH; [exact H2 | cbn [length] in Hk; lia].
Qed.

(** The check of all 65 rows, in one [vm_compute], which computes π once *)
Local Lemma acc_rows_ok :
  rows_okb (Limbs.val DyadicConsts.PI) ModelAccAtanTable.ACC_ATAN 0 = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma acc_rows_length : length ModelAccAtanTable.ACC_ATAN = 65%nat.
Proof. vm_compute. reflexivity. Qed.

(** Each row [i] of [ACC_ATAN] is floor(atan(i/64) 2^190). *)
Lemma acc_atan_table_floor :
  forall i, (0 <= i <= 64)%Z ->
  exists l0 l1 l2, nth (Z.to_nat i) ModelAccAtanTable.ACC_ATAN [] = [l0; l1; l2] /\
  IZR (l0 + l1 * 2 ^ 64 + l2 * 2 ^ 128) <= atan (IZR i / 64) * bpow radix2 190 <
  IZR (l0 + l1 * 2 ^ 64 + l2 * 2 ^ 128) + 1.
Proof.
intros i Hi.
pose proof (rows_okb_nth _ _ 0 (Z.to_nat i) acc_rows_ok
              ltac:(rewrite acc_rows_length; lia)) as H.
rewrite Z.add_0_l, Z2Nat.id in H by lia.
revert H. generalize PI_bounds. generalize (Limbs.val DyadicConsts.PI). intros Pi HPi H.
destruct (nth (Z.to_nat i) ModelAccAtanTable.ACC_ATAN []) as [|l0 [|l1 [|l2 [|l3 r]]]];
  try discriminate H.
exists l0, l1, l2. split; [reflexivity |].
exact (atan_floor_okb_sound Pi i _ HPi H).
Qed.

(** [ACC_PIO2] is floor(π/2 2^190). *)
Lemma acc_pio2_table_floor :
  exists p0 p1 p2, ModelAccAtanTable.ACC_PIO2 = [p0; p1; p2] /\
  IZR (p0 + p1 * 2 ^ 64 + p2 * 2 ^ 128) <= PI / 2 * bpow radix2 190 <
  IZR (p0 + p1 * 2 ^ 64 + p2 * 2 ^ 128) + 1.
Proof.
unfold ModelAccAtanTable.ACC_PIO2.
eexists _, _, _. split; [reflexivity |].
apply pio2_floor_sound. vm_compute. reflexivity.
Qed.
