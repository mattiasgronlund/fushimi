(** The polynomial of the accurate stage of atan ([DyadicAtan.acc_q] of
    [src/dyadic/atan/acc.rs], its Horner steps in [u64]s
    [DyadicAtan.acc_q67_loop] with their products [DyadicAtan.mul64_dn] and
    [DyadicAtan.mul64_up], and its Horner loop [DyadicAtan.acc_q_loop]),
    and the small case [DyadicAtan.atan_small] that runs it, with its
    shift of pairs [DyadicAtan.shr_pair].

    For [u >= 0] with [v = u^2] in [[vl, vh]] at 2^-127 and [vh <= 2^113 +
    2^94], so that [v <= 2^-14 (1 + 2^-19)], the steps of [acc_q] for [k]
    from 8 down to 1 bound [S_1(v) = Σ_{1 <= k <= 8} (-v)^(k - 1) / (2k +
    1)], in Horner's form [at_horner_from 0 7 v (1 / 17)], at 2^-127
    ([acc_q_correct]): each step takes [1 / (2k + 1)] rounded down and [v
    t] rounded up for the lower bound and down for the upper ([Wide.mul_up]
    and [Wide.mul_dn], [AccPowArith.v], which [mul_127] and [mul_scaled]
    bound). Those for [k] from 8 down to 5 take [u64]s ([acc_q67_step] and
    [acc_q67_inv]): [t] at 2^-67 from [ACC_C67] ([acc_c67_bounds]) and [w =
    v] at 2^-77, [wl] and [wh] rounded outward from [vl] and [vh]
    ([acc_q_w]), where [wh <= 2^63 + 2^44] and every bound stays in [[2^62,
    2^64)] ([T_ok]), so that [w t] shifted right by 77 is below 2^64 and
    [as u64] keeps it; [mul64_dn] and [mul64_up] of [u64]s are
    [Wide.mul_dn] and [Wide.mul_up] ([mul64_dn_eq] and [mul64_up_eq]). The
    step for [k = 4] shifts [w t] at 2^-144 right by 17 to 2^-127
    ([acc_q_join]), and those for [k] from 3 down to 1, the loop
    [acc_q_loop] ([acc_q_step] and [acc_q_inv]), take [ACC_C k] and
    [u128]s, every bound staying in [[2^122, 2^127 + 1]] ([S_ok]), so that
    no [u128] operation overflows. With 9 terms, the remainder of the
    series ([AtanSeries.atan_tail_bounds]) is [T u^19] with [T] in [[0,
    1/19]], so that [atan u / u] is [1 - v S_1(v) - T v^9], with [T v^9] at
    most 2^-130 ([acc_rem]). The last step of [acc_q], [k = 0], takes its
    coefficient 1 exactly: [2^127 - floor(vl sl / 2^127)] bounds [atan u /
    u] above at 2^-127, and [2^127 - ceil(vh sh / 2^127) - 1] below, where
    the 1 at 2^-127 covers the remainder ([acc_q_last]). So [atan u] lies
    in [[sl, sh] u] at 2^-127 for the [(sl, sh)] of [acc_q], with [sl] in
    [[2^122 - 1, 2^127]] and [sh] in [[2^122, 2^127 + 1]] ([acc_q_atan]).
    The proofs follow [log_q_step] and [log_q_inv] of [AccPowLn.v].

    For a pair [p] ([pv] and [pair_ok] of [AccAtanArith.v]) and [s >= 0],
    [shr_pair p s up] is [pv p / 2^s] rounded down, or up where [up]
    ([shr_pair_val], and as bounds [shr_pair_dn] and [shr_pair_up]): its
    quotient rounded down, plus 1 where [up] and bits are dropped, which is
    at most [pv p], so that its [add_pair] of 0 or 1 stays below 2^256
    ([add_pair_bit], the one case of [add_pair] it needs).

    For [u] in [[ql, qh] 2^e], [atan_small ql qh e] bounds [atan u] by the
    pairs [lo] and [hi] at 2^-190, with [hi < 2^184]
    ([atan_small_correct]): [vl] and [vh] bound [u^2] at 2^-127, as
    [(ql 2^e)^2] is [ql^2] at 2^-127 shifted right by [-2e - 127]
    ([AccPowArith.shr_dn_correct] and [shr_up_correct]); [vh <= V_MAX] is
    checked; [acc_q_atan] then puts [atan u] in [[ql sl, qh sh]] at
    2^(e - 127), and [shr_pair] by [-63 - e >= 0] takes that to 2^-190. *)

From Stdlib Require Import ZArith Reals Lra Lia.
From Flocq Require Import Core.Core.
From Fushimi Require Import Model AtanSeries AccPowArith AccAtanArith.
From Fushimi Require Limbs.

Open Scope R_scope.

(** ** Helpers *)

Local Lemma pow2_R : forall s, (0 <= s)%Z -> IZR (2 ^ s) = bpow radix2 s.
Proof.
intros s Hs. change (2 ^ s)%Z with (Zpower radix2 s). apply IZR_Zpower. exact Hs.
Qed.

Local Lemma ceil_div_ge : forall n d, (0 < d)%Z -> (n <= d * ((n + d - 1) / d))%Z.
Proof.
intros n d Hd.
pose proof (Z.div_mod (n + d - 1) d ltac:(lia)).
pose proof (Z.mod_pos_bound (n + d - 1) d Hd). lia.
Qed.

Local Lemma bpow_pow : forall e n, bpow radix2 e ^ n = bpow radix2 (e * Z.of_nat n).
Proof.
intros e n. induction n as [| n IH].
- replace (e * Z.of_nat 0)%Z with 0%Z by lia. reflexivity.
- cbn [pow]. rewrite IH, <- bpow_plus. f_equal. lia.
Qed.

(** [X 2^p <= Y 2^q], checked on integers at the scale [2^E] (as in
    [FastAtanTables.v]) *)
Local Lemma cmp_scaled :
  forall X Y p q E, (E <= p)%Z -> (E <= q)%Z -> (2 ^ (p - E) * X <= 2 ^ (q - E) * Y)%Z ->
  IZR X * bpow radix2 p <= IZR Y * bpow radix2 q.
Proof.
intros X Y p q E Hp Hq H.
apply IZR_le in H. rewrite !mult_IZR, !pow2_R in H by lia.
apply (Rmult_le_compat_r (bpow radix2 E)) in H; [|apply bpow_ge_0].
replace (bpow radix2 (p - E) * IZR X * bpow radix2 E)
  with (IZR X * (bpow radix2 (p - E) * bpow radix2 E)) in H by ring.
replace (bpow radix2 (q - E) * IZR Y * bpow radix2 E)
  with (IZR Y * (bpow radix2 (q - E) * bpow radix2 E)) in H by ring.
rewrite <- !bpow_plus in H.
replace (p - E + E)%Z with p in H by ring. replace (q - E + E)%Z with q in H by ring.
exact H.
Qed.

(** ** Horner's scheme for atan *)

(** Horner's scheme in [v = u^2] for [atan u / u], with the exact
    coefficients [1 / (2k + 1)], from [t] down [n] steps:
    [at_horner n v (1 / (2n + 1))] is [Σ_{k <= n} (-v)^k / (2k + 1)]. *)
Fixpoint at_horner (n : nat) (v t : R) : R :=
  match n with
  | O => t
  | S k => at_horner k v (1 / IZR (2 * Z.of_nat k + 1) - v * t)
  end.

(** [at_horner] is affine in [t]. *)
Lemma at_horner_shift :
  forall n v t d, at_horner n v (t + d) = at_horner n v t + (- v) ^ n * d.
Proof.
induction n as [| k IH]; intros v t d; cbn [at_horner pow].
- ring.
- replace (1 / IZR (2 * Z.of_nat k + 1) - v * (t + d))
    with (1 / IZR (2 * Z.of_nat k + 1) - v * t + - v * d) by ring.
  rewrite IH. ring.
Qed.

(** From the scaled remainder [T] after [n] terms, Horner's scheme gives
    [atan u] ([AtanSeries.atan_horner] at each step). *)
Lemma at_horner_atan :
  forall n u T, T * u ^ (2 * n + 1) = (-1) ^ n * (atan u - atan_sum n u) ->
  u * at_horner n (u * u) T = atan u.
Proof.
induction n as [| k IH]; intros u T H.
- cbn [at_horner]. cbn [atan_sum Nat.mul Nat.add pow] in H. lra.
- cbn [at_horner]. apply IH. exact (atan_horner k u T H).
Qed.

(** Horner's scheme from [t] down [n] steps that stop before [k = 0],
    with the exact coefficients [1 / (2k + 1)] for [k] from [m + n] down to
    [m + 1]: [at_horner_from 0 7 v (1 / 17)] is [S_1(v) = Σ_{1 <= k <= 8}
    (-v)^(k - 1) / (2k + 1)], and [at_horner 8 v (1 / 17)] is
    [1 - v S_1(v)] ([at_horner_last]). *)
Fixpoint at_horner_from (m n : nat) (v t : R) : R :=
  match n with
  | O => t
  | S k => at_horner_from m k v (1 / IZR (2 * Z.of_nat (m + n) + 1) - v * t)
  end.

(** The last step of [at_horner], [k = 0], has the coefficient 1. *)
Lemma at_horner_last :
  forall n v t, at_horner (S n) v t = 1 - v * at_horner_from 0 n v t.
Proof.
induction n as [| n IH]; intros v t.
- cbn [at_horner at_horner_from]. change (2 * Z.of_nat 0 + 1)%Z with 1%Z. field.
- change (at_horner (S (S n)) v t)
    with (at_horner (S n) v (1 / IZR (2 * Z.of_nat (S n) + 1) - v * t)).
  rewrite IH. reflexivity.
Qed.

(** ** The loop *)

(** The range of every bound of the loop *)
Definition S_ok (s : Z) : Prop := (2 ^ 122 <= s <= 2 ^ 127 + 1)%Z.

(** [ACC_C k] is [1 / (2k + 1)] rounded down at 2^-127. *)
Lemma acc_c_bounds :
  forall k, IZR (DyadicAtan.ACC_C k) * bpow radix2 (-127) <= 1 / IZR (2 * Z.of_nat k + 1) <=
    IZR (DyadicAtan.ACC_C k + 1) * bpow radix2 (-127).
Proof.
intros k. unfold DyadicAtan.ACC_C.
set (d := (2 * Z.of_nat k + 1)%Z).
assert (Hd : (0 < d)%Z) by lia.
pose proof (Z.mul_div_le (2 ^ 127) d Hd) as H1.
pose proof (Z.mul_succ_div_gt (2 ^ 127) d Hd) as H2. unfold Z.succ in H2.
apply IZR_le in H1. apply IZR_lt in H2. rewrite mult_IZR, pow2_R in H1, H2 by lia.
set (c := (2 ^ 127 / d)%Z) in *.
assert (HB : 0 < bpow radix2 127) by apply bpow_gt_0.
assert (HD0 : 0 < IZR d) by (apply IZR_lt; exact Hd).
change (bpow radix2 (-127)) with (/ bpow radix2 127).
split.
- apply Rmult_le_reg_r with (IZR d * bpow radix2 127); [apply Rmult_lt_0_compat; lra |].
  replace (IZR c * / bpow radix2 127 * (IZR d * bpow radix2 127)) with (IZR d * IZR c)
    by (field; lra).
  replace (1 / IZR d * (IZR d * bpow radix2 127)) with (bpow radix2 127) by (field; lra). lra.
- apply Rmult_le_reg_r with (IZR d * bpow radix2 127); [apply Rmult_lt_0_compat; lra |].
  replace (IZR (c + 1) * / bpow radix2 127 * (IZR d * bpow radix2 127)) with (IZR d * IZR (c + 1))
    by (field; lra).
  replace (1 / IZR d * (IZR d * bpow radix2 127)) with (bpow radix2 127) by (field; lra). lra.
Qed.

Lemma acc_c_range :
  forall k, (k <= 8)%nat -> (2 ^ 122 + 2 ^ 121 <= DyadicAtan.ACC_C k <= 2 ^ 127)%Z.
Proof.
intros k Hk.
do 9 (destruct k as [| k]; [split; apply Z.leb_le; vm_compute; reflexivity |]).
lia.
Qed.

(** [mul_dn] and [mul_up] at 127 of [a <= 2^113 + 2^94] and a [b] of
    [S_ok]. *)
Lemma mul_127 :
  forall a b, (0 <= a <= 2 ^ 113 + 2 ^ 94)%Z -> S_ok b ->
  (0 <= Wide.mul_dn a b 127 <= 2 ^ 113 + 2 ^ 94 + 1)%Z /\
  (0 <= Wide.mul_up a b 127 <= 2 ^ 113 + 2 ^ 94 + 1)%Z /\
  IZR (Wide.mul_dn a b 127) * bpow radix2 127 <= IZR a * IZR b <=
    IZR (Wide.mul_up a b 127) * bpow radix2 127.
Proof.
intros a b Ha Hb. unfold S_ok in Hb.
assert (Hab : (0 <= a * b <= (2 ^ 113 + 2 ^ 94) * (2 ^ 127 + 1))%Z).
{ split; [apply Z.mul_nonneg_nonneg; lia |].
  apply Z.mul_le_mono_nonneg; lia. }
assert (Hlt : (a * b < 2 ^ (128 + 127))%Z).
{ eapply Z.le_lt_trans; [apply Hab |]. apply Z.ltb_lt. vm_compute. reflexivity. }
assert (H128 : (2 ^ 127 + 1 < 2 ^ 128)%Z) by (apply Z.ltb_lt; vm_compute; reflexivity).
assert (H113 : (2 ^ 113 + 2 ^ 94 < 2 ^ 128)%Z) by (apply Z.ltb_lt; vm_compute; reflexivity).
rewrite (mul_dn_correct a b 127) by lia.
rewrite (mul_up_correct a b 127) by lia.
assert (HU : (((2 ^ 113 + 2 ^ 94) * (2 ^ 127 + 1) + 2 ^ 127 - 1) / 2 ^ 127 <=
              2 ^ 113 + 2 ^ 94 + 1)%Z)
  by (apply Z.leb_le; vm_compute; reflexivity).
assert (H127 : (0 < 2 ^ 127)%Z) by lia.
split; [split |].
- apply Z.div_pos; lia.
- eapply Z.le_trans; [| exact HU]. apply Z.div_le_mono; lia.
- split; [split |].
  + apply Z.div_pos; lia.
  + eapply Z.le_trans; [| exact HU]. apply Z.div_le_mono; lia.
  + rewrite <- (pow2_R 127) by lia. rewrite <- !mult_IZR.
    split; apply IZR_le.
    * rewrite (Z.mul_comm _ (2 ^ 127)). apply Z.mul_div_le. exact H127.
    * rewrite (Z.mul_comm _ (2 ^ 127)). apply ceil_div_ge. exact H127.
Qed.

(** One step of the loop: [t] between [sl] and [sh] at 2^-127 gives
    [1 / (2k + 1) - v t] between the new bounds. *)
Lemma acc_q_step :
  forall k vl vh sl sh v t, (k <= 8)%nat -> (0 <= vl)%Z -> (vh <= 2 ^ 113 + 2 ^ 94)%Z ->
  IZR vl * bpow radix2 (-127) <= v <= IZR vh * bpow radix2 (-127) ->
  S_ok sl -> S_ok sh -> IZR sl * bpow radix2 (-127) <= t <= IZR sh * bpow radix2 (-127) ->
  let c := DyadicAtan.ACC_C k in
  let l := (c - Wide.mul_up vh sh 127)%Z in
  let h := (c + 1 - Wide.mul_dn vl sl 127)%Z in
  S_ok l /\ S_ok h /\
  IZR l * bpow radix2 (-127) <= 1 / IZR (2 * Z.of_nat k + 1) - v * t <= IZR h * bpow radix2 (-127).
Proof.
intros k vl vh sl sh v t Hk Hvl Hvh [Hv1 Hv2] Hsl Hsh [Ht1 Ht2]. cbv zeta.
assert (HB : 0 < bpow radix2 (-127)) by apply bpow_gt_0.
assert (Hvlh : (vl <= vh)%Z).
{ apply le_IZR. apply Rmult_le_reg_r with (bpow radix2 (-127)); [exact HB | lra]. }
pose proof (acc_c_range k Hk) as Hc.
pose proof (acc_c_bounds k) as HcR. rewrite plus_IZR in HcR.
destruct (mul_127 vl sl ltac:(lia) Hsl) as (Hdl & _ & HRl).
destruct (mul_127 vh sh ltac:(lia) Hsh) as (_ & Huh & HRh).
set (c := DyadicAtan.ACC_C k) in *.
set (dl := Wide.mul_dn vl sl 127) in *. set (uh := Wide.mul_up vh sh 127) in *.
unfold S_ok in Hsl, Hsh.
set (B := bpow radix2 (-127)) in *.
assert (HE : bpow radix2 127 * (B * B) = B) by (unfold B; rewrite <- !bpow_plus; reflexivity).
assert (HBB : 0 <= B * B) by (apply Rmult_le_pos; lra).
assert (Hvl0 : 0 <= IZR vl * B) by (apply Rmult_le_pos; [apply IZR_le; lia | lra]).
assert (Hsl0 : 0 <= IZR sl * B) by (apply Rmult_le_pos; [apply IZR_le; lia | lra]).
(* [v t] is between [vl sl] and [vh sh] at 2^-254, so between [dl] and
   [uh] at 2^-127. *)
assert (Hlo : IZR dl * B <= v * t).
{ assert (H2 : IZR vl * B * (IZR sl * B) <= v * t) by (apply Rmult_le_compat; lra).
  assert (H3 : IZR dl * bpow radix2 127 * (B * B) <= IZR vl * IZR sl * (B * B))
    by (apply Rmult_le_compat_r; lra).
  rewrite Rmult_assoc, HE in H3.
  replace (IZR vl * B * (IZR sl * B)) with (IZR vl * IZR sl * (B * B)) in H2 by ring.
  lra. }
assert (Hhi : v * t <= IZR uh * B).
{ assert (H2 : v * t <= IZR vh * B * (IZR sh * B)) by (apply Rmult_le_compat; lra).
  assert (H3 : IZR vh * IZR sh * (B * B) <= IZR uh * bpow radix2 127 * (B * B))
    by (apply Rmult_le_compat_r; lra).
  rewrite (Rmult_assoc (IZR uh)), HE in H3.
  replace (IZR vh * B * (IZR sh * B)) with (IZR vh * IZR sh * (B * B)) in H2 by ring.
  lra. }
assert (HK : (2 ^ 122 + 2 ^ 113 + 2 ^ 94 + 1 <= 2 ^ 122 + 2 ^ 121)%Z)
  by (apply Z.leb_le; vm_compute; reflexivity).
split; [unfold S_ok; lia |]. split; [unfold S_ok; lia |].
rewrite minus_IZR, !plus_IZR, minus_IZR. lra.
Qed.

Lemma acc_q_inv :
  forall n vl vh sl sh v t, (n <= 8)%nat -> (0 <= vl)%Z -> (vh <= 2 ^ 113 + 2 ^ 94)%Z ->
  IZR vl * bpow radix2 (-127) <= v <= IZR vh * bpow radix2 (-127) ->
  S_ok sl -> S_ok sh -> IZR sl * bpow radix2 (-127) <= t <= IZR sh * bpow radix2 (-127) ->
  let '(l, h) := DyadicAtan.acc_q_loop n vl vh sl sh in
  S_ok l /\ S_ok h /\
  IZR l * bpow radix2 (-127) <= at_horner_from 0 n v t <= IZR h * bpow radix2 (-127).
Proof.
induction n as [| k IH]; intros vl vh sl sh v t Hn Hvl Hvh Hv Hsl Hsh Ht.
- cbn [DyadicAtan.acc_q_loop at_horner_from]. auto.
- cbn [DyadicAtan.acc_q_loop at_horner_from].
  pose proof (acc_q_step (S k) vl vh sl sh v t ltac:(lia) Hvl Hvh Hv Hsl Hsh Ht) as H.
  cbv zeta in H. destruct H as (Hl & Hh & Hq).
  exact (IH vl vh _ _ v _ ltac:(lia) Hvl Hvh Hv Hl Hh Hq).
Qed.

(** ** The steps in [u64]s *)

(** The range of every bound of the steps in [u64]s, at 2^-67 *)
Definition T_ok (t : Z) : Prop := (2 ^ 62 <= t < 2 ^ 64)%Z.

(** [ACC_C67 j] is [1 / (2(5 + j) + 1)] rounded down at 2^-67. *)
Lemma acc_c67_bounds :
  forall j, IZR (DyadicAtan.ACC_C67 j) * bpow radix2 (-67) <= 1 / IZR (2 * Z.of_nat j + 11) <=
    IZR (DyadicAtan.ACC_C67 j + 1) * bpow radix2 (-67).
Proof.
intros j. unfold DyadicAtan.ACC_C67.
set (d := (2 * Z.of_nat j + 11)%Z).
assert (Hd : (11 <= d)%Z) by lia.
assert (H64 : (0 <= 2 ^ 67 / d < 2 ^ 64)%Z).
{ split; [apply Z.div_pos; lia |].
  apply Z.le_lt_trans with (2 ^ 67 / 11)%Z.
  - apply Z.div_le_compat_l; lia.
  - apply Z.ltb_lt. vm_compute. reflexivity. }
rewrite Z.mod_small by exact H64.
pose proof (Z.mul_div_le (2 ^ 67) d ltac:(lia)) as H1.
pose proof (Z.mul_succ_div_gt (2 ^ 67) d ltac:(lia)) as H2. unfold Z.succ in H2.
apply IZR_le in H1. apply IZR_lt in H2. rewrite mult_IZR, pow2_R in H1, H2 by lia.
set (c := (2 ^ 67 / d)%Z) in *.
assert (HB : 0 < bpow radix2 67) by apply bpow_gt_0.
assert (HD0 : 0 < IZR d) by (apply IZR_lt; lia).
change (bpow radix2 (-67)) with (/ bpow radix2 67).
split.
- apply Rmult_le_reg_r with (IZR d * bpow radix2 67); [apply Rmult_lt_0_compat; lra |].
  replace (IZR c * / bpow radix2 67 * (IZR d * bpow radix2 67)) with (IZR d * IZR c)
    by (field; lra).
  replace (1 / IZR d * (IZR d * bpow radix2 67)) with (bpow radix2 67) by (field; lra). lra.
- apply Rmult_le_reg_r with (IZR d * bpow radix2 67); [apply Rmult_lt_0_compat; lra |].
  replace (IZR (c + 1) * / bpow radix2 67 * (IZR d * bpow radix2 67)) with (IZR d * IZR (c + 1))
    by (field; lra).
  replace (1 / IZR d * (IZR d * bpow radix2 67)) with (bpow radix2 67) by (field; lra). lra.
Qed.

Lemma acc_c67_range :
  forall j, (j <= 3)%nat -> (2 ^ 62 + 2 ^ 61 <= DyadicAtan.ACC_C67 j <= 2 ^ 64 - 2)%Z.
Proof.
intros j Hj.
do 4 (destruct j as [| j]; [split; apply Z.leb_le; vm_compute; reflexivity |]).
lia.
Qed.

(** [mul_dn] and [mul_up] at [s] of [a <= A] and [b <= M] with [A M <
    2^(128 + s)]. *)
Lemma mul_scaled :
  forall a b s A M, (0 <= a <= A)%Z -> (0 <= b <= M)%Z -> (0 < s < 128)%Z ->
  (A < 2 ^ 128)%Z -> (M < 2 ^ 128)%Z -> (A * M < 2 ^ (128 + s))%Z ->
  (0 <= Wide.mul_dn a b s <= (A * M + 2 ^ s - 1) / 2 ^ s)%Z /\
  (0 <= Wide.mul_up a b s <= (A * M + 2 ^ s - 1) / 2 ^ s)%Z /\
  IZR (Wide.mul_dn a b s) * bpow radix2 s <= IZR a * IZR b <=
    IZR (Wide.mul_up a b s) * bpow radix2 s.
Proof.
intros a b s A M Ha Hb Hs HA HM HAM.
assert (Hab : (0 <= a * b <= A * M)%Z).
{ split; [apply Z.mul_nonneg_nonneg; lia |].
  apply Z.mul_le_mono_nonneg; lia. }
assert (P : (0 < 2 ^ s)%Z) by (apply Z.pow_pos_nonneg; lia).
rewrite (mul_dn_correct a b s) by lia.
rewrite (mul_up_correct a b s) by lia.
split; [split |].
- apply Z.div_pos; lia.
- apply Z.div_le_mono; lia.
- split; [split |].
  + apply Z.div_pos; lia.
  + apply Z.div_le_mono; lia.
  + rewrite <- (pow2_R s) by lia. rewrite <- !mult_IZR.
    split; apply IZR_le.
    * rewrite (Z.mul_comm _ (2 ^ s)). apply Z.mul_div_le. exact P.
    * rewrite (Z.mul_comm _ (2 ^ s)). apply ceil_div_ge. exact P.
Qed.

(** [mul64_dn] and [mul64_up] of [u64]s are [Wide.mul_dn] and
    [Wide.mul_up] of the same values: [a b] is below 2^128, so that both
    are [a b / 2^s] rounded down and up. *)
Lemma mul64_dn_eq :
  forall a b s, (0 <= a < 2 ^ 64)%Z -> (0 <= b < 2 ^ 64)%Z -> (0 < s < 128)%Z ->
  DyadicAtan.mul64_dn a b s = Wide.mul_dn a b s.
Proof.
intros a b s Ha Hb Hs. unfold DyadicAtan.mul64_dn.
assert (H64 : (2 ^ 64 < 2 ^ 128)%Z) by (apply Z.ltb_lt; vm_compute; reflexivity).
assert (Hab : (0 <= a * b < 2 ^ 128)%Z).
{ split; [apply Z.mul_nonneg_nonneg; lia |].
  apply Z.lt_le_trans with (2 ^ 64 * 2 ^ 64)%Z; [apply Z.mul_lt_mono_nonneg; lia |].
  apply Z.le_refl. }
assert (Hs' : (2 ^ 128 <= 2 ^ (128 + s))%Z) by (apply Z.pow_le_mono_r; lia).
rewrite mul_dn_correct by lia.
apply Z.shiftr_div_pow2. lia.
Qed.

Lemma mul64_up_eq :
  forall a b s, (0 <= a < 2 ^ 64)%Z -> (0 <= b < 2 ^ 64)%Z -> (0 < s < 128)%Z ->
  DyadicAtan.mul64_up a b s = Wide.mul_up a b s.
Proof.
intros a b s Ha Hb Hs. unfold DyadicAtan.mul64_up. cbv zeta.
assert (H64 : (2 ^ 64 < 2 ^ 128)%Z) by (apply Z.ltb_lt; vm_compute; reflexivity).
assert (Hab : (0 <= a * b < 2 ^ 128)%Z).
{ split; [apply Z.mul_nonneg_nonneg; lia |].
  apply Z.lt_le_trans with (2 ^ 64 * 2 ^ 64)%Z; [apply Z.mul_lt_mono_nonneg; lia |].
  apply Z.le_refl. }
assert (Hs' : (2 ^ 128 <= 2 ^ (128 + s))%Z) by (apply Z.pow_le_mono_r; lia).
rewrite mul_up_correct by lia.
assert (P : (0 < 2 ^ s)%Z) by (apply Z.pow_pos_nonneg; lia).
assert (L : Z.land (a * b) (2 ^ s - 1) = ((a * b) mod 2 ^ s)%Z).
{ rewrite Z.sub_1_r, <- Z.ones_equiv. apply Z.land_ones. lia. }
rewrite L, Z.shiftr_div_pow2 by lia.
pose proof (Z.div_mod (a * b) (2 ^ s) ltac:(lia)) as E.
pose proof (Z.mod_pos_bound (a * b) (2 ^ s) P) as R.
set (q := (a * b / 2 ^ s)%Z) in *. set (r := ((a * b) mod 2 ^ s)%Z) in *. clearbody q r.
(* The quotient rounded up is [q], plus 1 unless the remainder is 0. *)
destruct (Z.eqb_spec r 0) as [R0 | R0]; cbv iota.
- apply Z.div_unique with (r := (2 ^ s - 1)%Z); lia.
- apply Z.div_unique with (r := (r - 1)%Z); lia.
Qed.

(** One step in [u64]s: [t] between [tl] and [th] at 2^-67 and [v]
    between [wl] and [wh] at 2^-77 give [1 / (2(5 + j) + 1) - v t] between
    the new bounds at 2^-67, whose products [w t] at 2^-144 shifted right
    by 77 stay below 2^64, so that [as u64] keeps them. *)
Lemma acc_q67_step :
  forall j wl wh tl th v t, (j <= 3)%nat -> (0 <= wl)%Z -> (wh <= 2 ^ 63 + 2 ^ 44)%Z ->
  IZR wl * bpow radix2 (-77) <= v <= IZR wh * bpow radix2 (-77) ->
  T_ok tl -> T_ok th -> IZR tl * bpow radix2 (-67) <= t <= IZR th * bpow radix2 (-67) ->
  let c := DyadicAtan.ACC_C67 j in
  let l := (c - DyadicAtan.mul64_up wh th 77 mod 2 ^ 64)%Z in
  let h := (c + 1 - DyadicAtan.mul64_dn wl tl 77 mod 2 ^ 64)%Z in
  T_ok l /\ T_ok h /\
  IZR l * bpow radix2 (-67) <= 1 / IZR (2 * Z.of_nat j + 11) - v * t <=
    IZR h * bpow radix2 (-67).
Proof.
intros j wl wh tl th v t Hj Hwl Hwh [Hv1 Hv2] Htl Hth [Ht1 Ht2]. cbv zeta.
assert (HB7 : 0 < bpow radix2 (-77)) by apply bpow_gt_0.
assert (HB : 0 < bpow radix2 (-67)) by apply bpow_gt_0.
assert (Hwlh : (wl <= wh)%Z).
{ apply le_IZR. apply Rmult_le_reg_r with (bpow radix2 (-77)); [exact HB7 | lra]. }
pose proof (acc_c67_range j Hj) as Hc.
pose proof (acc_c67_bounds j) as HcR.
set (q := 1 / IZR (2 * Z.of_nat j + 11)) in *. rewrite plus_IZR in HcR.
unfold T_ok in Htl, Hth.
assert (HW : (2 ^ 63 + 2 ^ 44 < 2 ^ 64)%Z) by (apply Z.ltb_lt; vm_compute; reflexivity).
rewrite (mul64_dn_eq wl tl 77), (mul64_up_eq wh th 77) by lia.
assert (HA : (2 ^ 63 + 2 ^ 44 < 2 ^ 128)%Z) by (apply Z.ltb_lt; vm_compute; reflexivity).
assert (HM : (2 ^ 64 - 1 < 2 ^ 128)%Z) by (apply Z.ltb_lt; vm_compute; reflexivity).
assert (HAM : ((2 ^ 63 + 2 ^ 44) * (2 ^ 64 - 1) < 2 ^ (128 + 77))%Z)
  by (apply Z.ltb_lt; vm_compute; reflexivity).
assert (HK : (((2 ^ 63 + 2 ^ 44) * (2 ^ 64 - 1) + 2 ^ 77 - 1) / 2 ^ 77 <= 2 ^ 50 + 2 ^ 32)%Z)
  by (apply Z.leb_le; vm_compute; reflexivity).
destruct (mul_scaled wl tl 77 (2 ^ 63 + 2 ^ 44) (2 ^ 64 - 1)
  ltac:(lia) ltac:(lia) ltac:(lia) HA HM HAM) as (Hdl & _ & HRl).
destruct (mul_scaled wh th 77 (2 ^ 63 + 2 ^ 44) (2 ^ 64 - 1)
  ltac:(lia) ltac:(lia) ltac:(lia) HA HM HAM) as (_ & Huh & HRh).
set (c := DyadicAtan.ACC_C67 j) in *.
set (dl := Wide.mul_dn wl tl 77) in *. set (uh := Wide.mul_up wh th 77) in *.
rewrite (Z.mod_small dl), (Z.mod_small uh) by lia.
set (B := bpow radix2 (-67)) in *. set (B7 := bpow radix2 (-77)) in *.
assert (HE : bpow radix2 77 * (B7 * B) = B)
  by (unfold B, B7; rewrite <- !bpow_plus; reflexivity).
assert (HBB : 0 <= B7 * B) by (apply Rmult_le_pos; lra).
assert (Hwl0 : 0 <= IZR wl * B7) by (apply Rmult_le_pos; [apply IZR_le; lia | lra]).
assert (Htl0 : 0 <= IZR tl * B) by (apply Rmult_le_pos; [apply IZR_le; lia | lra]).
(* [v t] is between [wl tl] and [wh th] at 2^-144, so between [dl] and
   [uh] at 2^-67. *)
assert (Hlo : IZR dl * B <= v * t).
{ assert (H2 : IZR wl * B7 * (IZR tl * B) <= v * t) by (apply Rmult_le_compat; lra).
  assert (H3 : IZR dl * bpow radix2 77 * (B7 * B) <= IZR wl * IZR tl * (B7 * B))
    by (apply Rmult_le_compat_r; lra).
  rewrite Rmult_assoc, HE in H3.
  replace (IZR wl * B7 * (IZR tl * B)) with (IZR wl * IZR tl * (B7 * B)) in H2 by ring.
  lra. }
assert (Hhi : v * t <= IZR uh * B).
{ assert (H2 : v * t <= IZR wh * B7 * (IZR th * B)) by (apply Rmult_le_compat; lra).
  assert (H3 : IZR wh * IZR th * (B7 * B) <= IZR uh * bpow radix2 77 * (B7 * B))
    by (apply Rmult_le_compat_r; lra).
  rewrite (Rmult_assoc (IZR uh)), HE in H3.
  replace (IZR wh * B7 * (IZR th * B)) with (IZR wh * IZR th * (B7 * B)) in H2 by ring.
  lra. }
assert (HK2 : (2 ^ 62 + 2 ^ 50 + 2 ^ 32 <= 2 ^ 62 + 2 ^ 61)%Z)
  by (apply Z.leb_le; vm_compute; reflexivity).
split; [unfold T_ok; lia |]. split; [unfold T_ok; lia |].
rewrite !minus_IZR, plus_IZR. lra.
Qed.

(** The steps in [u64]s from [t] down [n] steps, for [k] from [4 + n]
    down to 5 *)
Lemma acc_q67_inv :
  forall n wl wh tl th v t, (n <= 4)%nat -> (0 <= wl)%Z -> (wh <= 2 ^ 63 + 2 ^ 44)%Z ->
  IZR wl * bpow radix2 (-77) <= v <= IZR wh * bpow radix2 (-77) ->
  T_ok tl -> T_ok th -> IZR tl * bpow radix2 (-67) <= t <= IZR th * bpow radix2 (-67) ->
  let '(l, h) := DyadicAtan.acc_q67_loop n wl wh tl th in
  T_ok l /\ T_ok h /\
  IZR l * bpow radix2 (-67) <= at_horner_from 4 n v t <= IZR h * bpow radix2 (-67).
Proof.
induction n as [| j IH]; intros wl wh tl th v t Hn Hwl Hwh Hv Htl Hth Ht.
- cbn [DyadicAtan.acc_q67_loop at_horner_from]. auto.
- cbn [DyadicAtan.acc_q67_loop at_horner_from].
  pose proof (acc_q67_step j wl wh tl th v t ltac:(lia) Hwl Hwh Hv Htl Hth Ht) as H.
  cbv zeta in H. destruct H as (Hl & Hh & Hq).
  replace (2 * Z.of_nat (4 + S j) + 1)%Z with (2 * Z.of_nat j + 11)%Z by lia.
  exact (IH wl wh _ _ v _ ltac:(lia) Hwl Hwh Hv Hl Hh Hq).
Qed.

(** [w = v] at 2^-77: the [wl] and [wh] of [acc_q], [vl] rounded down
    and [vh] up, bound [v] there. *)
Lemma acc_q_w :
  forall vl vh v, (0 <= vl)%Z -> (vh <= 2 ^ 113 + 2 ^ 94)%Z ->
  IZR vl * bpow radix2 (-127) <= v <= IZR vh * bpow radix2 (-127) ->
  let wl := (Z.shiftr vl 50 mod 2 ^ 64)%Z in
  let wh := (Z.shiftr (vh + 2 ^ 50 - 1) 50 mod 2 ^ 64)%Z in
  (0 <= wl)%Z /\ (wh <= 2 ^ 63 + 2 ^ 44)%Z /\
  IZR wl * bpow radix2 (-77) <= v <= IZR wh * bpow radix2 (-77).
Proof.
intros vl vh v Hvl Hvh [Hv1 Hv2]. cbv zeta.
assert (HB : 0 < bpow radix2 (-127)) by apply bpow_gt_0.
assert (Hvlh : (vl <= vh)%Z).
{ apply le_IZR. apply Rmult_le_reg_r with (bpow radix2 (-127)); [exact HB | lra]. }
rewrite !Z.shiftr_div_pow2 by lia.
assert (P : (0 < 2 ^ 50)%Z) by lia.
assert (HK : ((2 ^ 113 + 2 ^ 94 + 2 ^ 50 - 1) / 2 ^ 50 = 2 ^ 63 + 2 ^ 44)%Z)
  by (vm_compute; reflexivity).
assert (HK2 : (2 ^ 63 + 2 ^ 44 < 2 ^ 64)%Z) by (apply Z.ltb_lt; vm_compute; reflexivity).
assert (Hl : (0 <= vl / 2 ^ 50 <= 2 ^ 63 + 2 ^ 44)%Z).
{ split; [apply Z.div_pos; lia |]. rewrite <- HK. apply Z.div_le_mono; lia. }
assert (Hh : (0 <= (vh + 2 ^ 50 - 1) / 2 ^ 50 <= 2 ^ 63 + 2 ^ 44)%Z).
{ split; [apply Z.div_pos; lia |]. rewrite <- HK. apply Z.div_le_mono; lia. }
rewrite !Z.mod_small by lia.
split; [lia |]. split; [lia |].
assert (H77 : bpow radix2 (-77) = bpow radix2 50 * bpow radix2 (-127))
  by (rewrite <- bpow_plus; reflexivity).
rewrite H77. split.
- apply Rle_trans with (IZR vl * bpow radix2 (-127)); [| exact Hv1].
  rewrite <- Rmult_assoc. apply Rmult_le_compat_r; [lra |].
  rewrite <- (pow2_R 50) by lia. rewrite <- mult_IZR. apply IZR_le.
  rewrite Z.mul_comm. apply Z.mul_div_le. exact P.
- apply Rle_trans with (IZR vh * bpow radix2 (-127)); [exact Hv2 |].
  rewrite <- Rmult_assoc. apply Rmult_le_compat_r; [lra |].
  rewrite <- (pow2_R 50) by lia. rewrite <- mult_IZR. apply IZR_le.
  rewrite Z.mul_comm. apply ceil_div_ge. exact P.
Qed.

(** The step for [k = 4], from [t] between [tl] and [th] at 2^-67 and
    [v] between [wl] and [wh] at 2^-77: [w t] at 2^-144 shifted right by
    17 to 2^-127. *)
Lemma acc_q_join :
  forall wl wh tl th v t, (0 <= wl)%Z -> (wh <= 2 ^ 63 + 2 ^ 44)%Z ->
  IZR wl * bpow radix2 (-77) <= v <= IZR wh * bpow radix2 (-77) ->
  T_ok tl -> T_ok th -> IZR tl * bpow radix2 (-67) <= t <= IZR th * bpow radix2 (-67) ->
  let l := (DyadicAtan.ACC_C 4 - DyadicAtan.mul64_up wh th 17)%Z in
  let h := (DyadicAtan.ACC_C 4 + 1 - DyadicAtan.mul64_dn wl tl 17)%Z in
  S_ok l /\ S_ok h /\
  IZR l * bpow radix2 (-127) <= 1 / 9 - v * t <= IZR h * bpow radix2 (-127).
Proof.
intros wl wh tl th v t Hwl Hwh [Hv1 Hv2] Htl Hth [Ht1 Ht2]. cbv zeta.
assert (HB7 : 0 < bpow radix2 (-77)) by apply bpow_gt_0.
assert (HB : 0 < bpow radix2 (-67)) by apply bpow_gt_0.
assert (Hwlh : (wl <= wh)%Z).
{ apply le_IZR. apply Rmult_le_reg_r with (bpow radix2 (-77)); [exact HB7 | lra]. }
pose proof (acc_c_range 4 ltac:(lia)) as Hc.
pose proof (acc_c_bounds 4) as HcR. change (2 * Z.of_nat 4 + 1)%Z with 9%Z in HcR.
rewrite plus_IZR in HcR.
unfold T_ok in Htl, Hth.
assert (HW : (2 ^ 63 + 2 ^ 44 < 2 ^ 64)%Z) by (apply Z.ltb_lt; vm_compute; reflexivity).
rewrite (mul64_dn_eq wl tl 17), (mul64_up_eq wh th 17) by lia.
assert (HA : (2 ^ 63 + 2 ^ 44 < 2 ^ 128)%Z) by (apply Z.ltb_lt; vm_compute; reflexivity).
assert (HM : (2 ^ 64 - 1 < 2 ^ 128)%Z) by (apply Z.ltb_lt; vm_compute; reflexivity).
assert (HAM : ((2 ^ 63 + 2 ^ 44) * (2 ^ 64 - 1) < 2 ^ (128 + 17))%Z)
  by (apply Z.ltb_lt; vm_compute; reflexivity).
assert (HK : (((2 ^ 63 + 2 ^ 44) * (2 ^ 64 - 1) + 2 ^ 17 - 1) / 2 ^ 17 <= 2 ^ 110 + 2 ^ 92)%Z)
  by (apply Z.leb_le; vm_compute; reflexivity).
destruct (mul_scaled wl tl 17 (2 ^ 63 + 2 ^ 44) (2 ^ 64 - 1)
  ltac:(lia) ltac:(lia) ltac:(lia) HA HM HAM) as (Hdl & _ & HRl).
destruct (mul_scaled wh th 17 (2 ^ 63 + 2 ^ 44) (2 ^ 64 - 1)
  ltac:(lia) ltac:(lia) ltac:(lia) HA HM HAM) as (_ & Huh & HRh).
set (c := DyadicAtan.ACC_C 4) in *.
set (dl := Wide.mul_dn wl tl 17) in *. set (uh := Wide.mul_up wh th 17) in *.
set (B := bpow radix2 (-67)) in *. set (B7 := bpow radix2 (-77)) in *.
set (B1 := bpow radix2 (-127)) in *.
assert (HE : bpow radix2 17 * (B7 * B) = B1)
  by (unfold B, B7, B1; rewrite <- !bpow_plus; reflexivity).
assert (HBB : 0 <= B7 * B) by (apply Rmult_le_pos; lra).
assert (Hwl0 : 0 <= IZR wl * B7) by (apply Rmult_le_pos; [apply IZR_le; lia | lra]).
assert (Htl0 : 0 <= IZR tl * B) by (apply Rmult_le_pos; [apply IZR_le; lia | lra]).
(* [v t] is between [wl tl] and [wh th] at 2^-144, so between [dl] and
   [uh] at 2^-127. *)
assert (Hlo : IZR dl * B1 <= v * t).
{ assert (H2 : IZR wl * B7 * (IZR tl * B) <= v * t) by (apply Rmult_le_compat; lra).
  assert (H3 : IZR dl * bpow radix2 17 * (B7 * B) <= IZR wl * IZR tl * (B7 * B))
    by (apply Rmult_le_compat_r; lra).
  rewrite Rmult_assoc, HE in H3.
  replace (IZR wl * B7 * (IZR tl * B)) with (IZR wl * IZR tl * (B7 * B)) in H2 by ring.
  lra. }
assert (Hhi : v * t <= IZR uh * B1).
{ assert (H2 : v * t <= IZR wh * B7 * (IZR th * B)) by (apply Rmult_le_compat; lra).
  assert (H3 : IZR wh * IZR th * (B7 * B) <= IZR uh * bpow radix2 17 * (B7 * B))
    by (apply Rmult_le_compat_r; lra).
  rewrite (Rmult_assoc (IZR uh)), HE in H3.
  replace (IZR wh * B7 * (IZR th * B)) with (IZR wh * IZR th * (B7 * B)) in H2 by ring.
  lra. }
assert (HK2 : (2 ^ 122 + 2 ^ 110 + 2 ^ 92 <= 2 ^ 122 + 2 ^ 121)%Z)
  by (apply Z.leb_le; vm_compute; reflexivity).
split; [unfold S_ok; lia |]. split; [unfold S_ok; lia |].
rewrite !minus_IZR, plus_IZR. lra.
Qed.

(** ** The remainder *)

(** [v^9 / 19 <= 2^-130] for [0 <= v <= (2^113 + 2^94) 2^-127]. *)
Lemma acc_rem :
  forall v, 0 <= v -> v <= IZR (2 ^ 113 + 2 ^ 94) * bpow radix2 (-127) ->
  v ^ 9 * (1 / 19) <= bpow radix2 (-130).
Proof.
intros v H0 H1.
assert (H9 : v ^ 9 <= (IZR (2 ^ 113 + 2 ^ 94) * bpow radix2 (-127)) ^ 9)
  by (apply pow_incr; lra).
rewrite Rpow_mult_distr, bpow_pow, pow_IZR in H9.
assert (HK : IZR ((2 ^ 113 + 2 ^ 94) ^ Z.of_nat 9) * bpow radix2 (-127 * Z.of_nat 9) <=
             IZR 19 * bpow radix2 (-130)).
{ apply (cmp_scaled _ _ _ _ (-1143)); [lia | lia |].
  apply Z.leb_le. vm_compute. reflexivity. }
lra.
Qed.

(** ** The last step *)

(** The last step, [k = 0], from bounds [sl] and [sh] on [S_1(v)] at
    2^-127: its coefficient [ACC_C 0] is 1 exactly, and the remainder
    [T v^9 <= 2^-130] is below the 1 at 2^-127 that the lower bound takes
    off. *)
Lemma acc_q_last :
  forall vl vh sl sh v, (0 <= vl)%Z -> (vh <= 2 ^ 113 + 2 ^ 94)%Z ->
  IZR vl * bpow radix2 (-127) <= v <= IZR vh * bpow radix2 (-127) ->
  S_ok sl -> S_ok sh ->
  IZR sl * bpow radix2 (-127) <= at_horner_from 0 7 v (1 / 17) <=
    IZR sh * bpow radix2 (-127) ->
  let l := (DyadicAtan.ACC_C 0 - Wide.mul_up vh sh 127 - 1)%Z in
  let h := (DyadicAtan.ACC_C 0 - Wide.mul_dn vl sl 127)%Z in
  (2 ^ 122 - 1 <= l <= 2 ^ 127)%Z /\ (2 ^ 122 <= h <= 2 ^ 127 + 1)%Z /\
  (forall u, 0 <= u -> u * u = v ->
   IZR l * bpow radix2 (-127) * u <= atan u <= IZR h * bpow radix2 (-127) * u).
Proof.
intros vl vh sl sh v Hvl Hvh [Hv1 Hv2] Hsl Hsh [Ht1 Ht2]. cbv zeta.
set (B := bpow radix2 (-127)) in *.
assert (HB : 0 < B) by apply bpow_gt_0.
assert (Hvlh : (vl <= vh)%Z).
{ apply le_IZR. apply Rmult_le_reg_r with B; [exact HB | lra]. }
destruct (mul_127 vl sl ltac:(lia) Hsl) as (Hdl & _ & HRl).
destruct (mul_127 vh sh ltac:(lia) Hsh) as (_ & Huh & HRh).
change (DyadicAtan.ACC_C 0) with (2 ^ 127 / 1)%Z. rewrite Z.div_1_r.
set (dl := Wide.mul_dn vl sl 127) in *. set (uh := Wide.mul_up vh sh 127) in *.
unfold S_ok in Hsl, Hsh.
assert (HK1 : (2 ^ 122 - 1 <= 2 ^ 127 - (2 ^ 113 + 2 ^ 94 + 1) - 1)%Z)
  by (apply Z.leb_le; vm_compute; reflexivity).
assert (HK2 : (2 ^ 122 <= 2 ^ 127 - (2 ^ 113 + 2 ^ 94 + 1))%Z)
  by (apply Z.leb_le; vm_compute; reflexivity).
split; [lia |]. split; [lia |].
intros u Hu Huv. subst v.
assert (HBB : 0 <= B * B) by (apply Rmult_le_pos; lra).
assert (E1 : bpow radix2 127 * B = 1) by (unfold B; rewrite <- bpow_plus; reflexivity).
assert (E2 : bpow radix2 127 * (B * B) = B) by (unfold B; rewrite <- !bpow_plus; reflexivity).
assert (E3 : bpow radix2 (-130) <= B) by (unfold B; apply bpow_le; lia).
(* [atan u = u (1 - u^2 S_1 - (u^2)^9 T)] with [T] in [[0, 1/19]]. *)
destruct (atan_tail_bounds 9 u) as [T [[T0 T1] HT]].
replace (INR (2 * 9 + 1)) with 19 in T1 by (cbn; ring).
pose proof (at_horner_atan 9 u T HT) as HA.
change (at_horner 9 (u * u) T)
  with (at_horner 8 (u * u) (1 / IZR (2 * Z.of_nat 8 + 1) - u * u * T)) in HA.
change (2 * Z.of_nat 8 + 1)%Z with 17%Z in HA.
replace (1 / 17 - u * u * T) with (1 / 17 + - (u * u * T)) in HA by ring.
rewrite at_horner_shift in HA.
replace ((- (u * u)) ^ 8 * - (u * u * T)) with (- ((u * u) ^ 9 * T)) in HA by ring.
rewrite at_horner_last in HA.
set (S1 := at_horner_from 0 7 (u * u) (1 / 17)) in *.
set (R := (u * u) ^ 9 * T) in *.
assert (HuB : 0 <= u * u) by (apply Rmult_le_pos; exact Hu).
assert (Hvl0 : 0 <= IZR vl * B) by (apply Rmult_le_pos; [apply IZR_le; lia | lra]).
assert (Hsl0 : 0 <= IZR sl * B) by (apply Rmult_le_pos; [apply IZR_le; lia | lra]).
(* [u^2 S_1] is between [vl sl] and [vh sh] at 2^-254, so between [dl]
   and [uh] at 2^-127. *)
assert (Hlo : IZR dl * B <= u * u * S1).
{ assert (H2 : IZR vl * B * (IZR sl * B) <= u * u * S1) by (apply Rmult_le_compat; lra).
  assert (H3 : IZR dl * bpow radix2 127 * (B * B) <= IZR vl * IZR sl * (B * B))
    by (apply Rmult_le_compat_r; lra).
  rewrite Rmult_assoc, E2 in H3.
  replace (IZR vl * B * (IZR sl * B)) with (IZR vl * IZR sl * (B * B)) in H2 by ring.
  lra. }
assert (Hhi : u * u * S1 <= IZR uh * B).
{ assert (H2 : u * u * S1 <= IZR vh * B * (IZR sh * B)) by (apply Rmult_le_compat; lra).
  assert (H3 : IZR vh * IZR sh * (B * B) <= IZR uh * bpow radix2 127 * (B * B))
    by (apply Rmult_le_compat_r; lra).
  rewrite (Rmult_assoc (IZR uh)), E2 in H3.
  replace (IZR vh * B * (IZR sh * B)) with (IZR vh * IZR sh * (B * B)) in H2 by ring.
  lra. }
(* the remainder *)
assert (Hp : 0 <= (u * u) ^ 9) by (apply pow_le; exact HuB).
assert (HR0 : 0 <= R) by (apply Rmult_le_pos; assumption).
assert (HR1 : R <= bpow radix2 (-130)).
{ assert (Hu2 : u * u <= IZR (2 ^ 113 + 2 ^ 94) * B).
  { apply Rle_trans with (IZR vh * B); [exact Hv2 |].
    apply Rmult_le_compat_r; [lra | apply IZR_le; exact Hvh]. }
  pose proof (acc_rem (u * u) HuB Hu2) as H.
  assert (R <= (u * u) ^ 9 * (1 / 19)) by (apply Rmult_le_compat_l; assumption).
  lra. }
rewrite !minus_IZR, (pow2_R 127) by lia.
replace ((bpow radix2 127 - IZR uh - 1) * B * u)
  with (u * (bpow radix2 127 * B - IZR uh * B - B)) by ring.
replace ((bpow radix2 127 - IZR dl) * B * u) with (u * (bpow radix2 127 * B - IZR dl * B))
  by ring.
rewrite E1.
split; rewrite <- HA; apply Rmult_le_compat_l; lra.
Qed.

(** ** The polynomial of [acc_q] *)

(** The steps of [acc_q] for [k] from 7 down to 5 in [u64]s from
    [ACC_C67 3], the step for [k = 4] and the loop for [k] from 3 down to
    1 bound [S_1(v)] at 2^-127, each bound staying in [S_ok]. *)
Lemma acc_q_correct :
  forall vl vh v, (0 <= vl)%Z -> (vh <= 2 ^ 113 + 2 ^ 94)%Z ->
  IZR vl * bpow radix2 (-127) <= v <= IZR vh * bpow radix2 (-127) ->
  let wl := (Z.shiftr vl 50 mod 2 ^ 64)%Z in
  let wh := (Z.shiftr (vh + 2 ^ 50 - 1) 50 mod 2 ^ 64)%Z in
  let '(tl, th) :=
    DyadicAtan.acc_q67_loop 3 wl wh (DyadicAtan.ACC_C67 3) (DyadicAtan.ACC_C67 3 + 1) in
  let '(sl, sh) :=
    DyadicAtan.acc_q_loop 3 vl vh (DyadicAtan.ACC_C 4 - DyadicAtan.mul64_up wh th 17)
      (DyadicAtan.ACC_C 4 + 1 - DyadicAtan.mul64_dn wl tl 17) in
  (2 ^ 122 <= sl <= 2 ^ 127 + 1)%Z /\ (2 ^ 122 <= sh <= 2 ^ 127 + 1)%Z /\
  IZR sl * bpow radix2 (-127) <= at_horner_from 0 7 v (1 / 17) <= IZR sh * bpow radix2 (-127).
Proof.
intros vl vh v Hvl Hvh Hv wl wh.
pose proof (acc_q_w vl vh v Hvl Hvh Hv) as HW. cbv zeta in HW.
destruct HW as (Hwl & Hwh & Hwv).
assert (H3l : T_ok (DyadicAtan.ACC_C67 3))
  by (unfold T_ok; split; [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity).
assert (H3h : T_ok (DyadicAtan.ACC_C67 3 + 1))
  by (unfold T_ok; split; [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity).
pose proof (acc_c67_bounds 3) as HcR.
change (2 * Z.of_nat 3 + 11)%Z with 17%Z in HcR.
pose proof (acc_q67_inv 3 wl wh _ _ v (1 / 17) ltac:(lia) Hwl Hwh Hwv H3l H3h HcR) as HT.
destruct (DyadicAtan.acc_q67_loop 3 wl wh (DyadicAtan.ACC_C67 3) (DyadicAtan.ACC_C67 3 + 1))
  as (tl, th).
destruct HT as (Htl & Hth & Ht).
pose proof (acc_q_join wl wh tl th v _ Hwl Hwh Hwv Htl Hth Ht) as HJ. cbv zeta in HJ.
destruct HJ as (Hsl & Hsh & Hs).
pose proof (acc_q_inv 3 vl vh _ _ v _ ltac:(lia) Hvl Hvh Hv Hsl Hsh Hs) as HI.
destruct (DyadicAtan.acc_q_loop 3 vl vh (DyadicAtan.ACC_C 4 - DyadicAtan.mul64_up wh th 17)
  (DyadicAtan.ACC_C 4 + 1 - DyadicAtan.mul64_dn wl tl 17)) as (sl, sh).
destruct HI as (Hl & Hh & Hq). unfold S_ok in Hl, Hh.
split; [lia |]. split; [lia | exact Hq].
Qed.

(** [acc_q vl vh] runs the steps of [acc_q_correct] and then the last
    step ([acc_q_last]): [atan u] for [u >= 0] and [u^2 = v] is in
    [[sl, sh] u] at 2^-127, where [sl] and [sh] are [u128]s. *)
Lemma acc_q_atan :
  forall vl vh v, (0 <= vl)%Z -> (vh <= 2 ^ 113 + 2 ^ 94)%Z ->
  IZR vl * bpow radix2 (-127) <= v <= IZR vh * bpow radix2 (-127) ->
  let '(sl, sh) := DyadicAtan.acc_q vl vh in
  (2 ^ 122 - 1 <= sl <= 2 ^ 127)%Z /\ (2 ^ 122 <= sh <= 2 ^ 127 + 1)%Z /\
  (forall u, 0 <= u -> u * u = v ->
   IZR sl * bpow radix2 (-127) * u <= atan u <= IZR sh * bpow radix2 (-127) * u).
Proof.
intros vl vh v Hvl Hvh Hv. unfold DyadicAtan.acc_q.
pose proof (acc_q_correct vl vh v Hvl Hvh Hv) as H. cbv zeta in H |- *.
destruct (DyadicAtan.acc_q67_loop 3 _ _ (DyadicAtan.ACC_C67 3) (DyadicAtan.ACC_C67 3 + 1))
  as (tl, th).
destruct (DyadicAtan.acc_q_loop 3 vl vh _ _) as (sl, sh).
destruct H as (H1 & H2 & H3).
pose proof (acc_q_last vl vh sl sh v Hvl Hvh Hv H1 H2 H3) as HL. cbv zeta in HL.
exact HL.
Qed.

(** ** Pairs *)

Section Pairs.

Local Open Scope Z_scope.

(** A pair is below 2^256. *)
Local Lemma pv_range : forall p, pair_ok p -> 0 <= pv p < 2 ^ 256.
Proof.
intros [h l] [Hh Hl]. unfold pv. cbn [fst snd] in *.
change (2 ^ 256) with (2 ^ 128 * 2 ^ 128). nia.
Qed.

(** [add_pair q (0, c)] for [c] of 0 or 1 adds [c] to [pv q] where the
    sum is below 2^256. *)
Local Lemma add_pair_bit :
  forall q c, pair_ok q -> 0 <= c <= 1 -> pv q + c < 2 ^ 256 ->
  pair_ok (DyadicAtan.add_pair q (0, c)) /\ pv (DyadicAtan.add_pair q (0, c)) = pv q + c.
Proof.
intros [h l] c Hq Hc Hs.
cbv beta zeta iota delta [DyadicAtan.add_pair pv pair_ok fst snd] in *.
destruct Hq as [Hh Hl].
change (2 ^ 256) with (2 ^ 128 * 2 ^ 128) in Hs.
assert (P : 0 < 2 ^ 128) by lia.
destruct (Z.leb_spec (2 ^ 128) (l + c)) as [C | C].
- assert (E : l + c = 2 ^ 128) by lia. rewrite E, Z_mod_same_full.
  split; [split; [nia | lia] | lia].
- rewrite Z.mod_small by lia. split; [split; lia | lia].
Qed.

(** The last step of [shr_pair]: [add_pair] of 1 to the quotient [q]
    rounded down where [up] and bits are dropped ([d]). *)
Local Lemma shr_pair_from :
  forall p s up q d, pair_ok p -> 0 <= s -> pair_ok q -> pv q = pv p / 2 ^ s ->
  d = negb (pv p mod 2 ^ s =? 0) ->
  pair_ok (DyadicAtan.add_pair q (0, if up && d then 1 else 0)) /\
  pv (DyadicAtan.add_pair q (0, if up && d then 1 else 0)) =
    pv p / 2 ^ s + (if up && negb (pv p mod 2 ^ s =? 0) then 1 else 0).
Proof.
intros p s up q d Hp Hs Hq Eq Ed. subst d. rewrite <- Eq.
pose proof (pv_range p Hp) as HN.
assert (HD : 0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
pose proof (Z.div_mod (pv p) (2 ^ s) ltac:(lia)) as E.
pose proof (Z.mod_pos_bound (pv p) (2 ^ s) HD) as R.
assert (Q0 : 0 <= pv p / 2 ^ s) by (apply Z.div_pos; lia).
apply add_pair_bit; [exact Hq | destruct (up && negb (pv p mod 2 ^ s =? 0)); lia |].
rewrite Eq. set (D := 2 ^ s) in *. set (Q := pv p / D) in *. set (M := pv p mod D) in *.
destruct up; cbn [andb]; [| nia].
destruct (Z.eqb_spec M 0); cbn [negb]; nia.
Qed.

(** [shr_pair p s up] is [pv p / 2^s] rounded down, or up where [up], for
    [s >= 0]. *)
Lemma shr_pair_val :
  forall p s up, pair_ok p -> 0 <= s ->
  pair_ok (DyadicAtan.shr_pair p s up) /\
  pv (DyadicAtan.shr_pair p s up) =
    pv p / 2 ^ s + (if up && negb (pv p mod 2 ^ s =? 0) then 1 else 0).
Proof.
intros [hi lo] s up Hp Hs.
assert (Hp' := Hp). destruct Hp' as [Hh Hl]. cbn [fst snd] in Hh, Hl.
assert (HN : pv (hi, lo) = hi * 2 ^ 128 + lo) by reflexivity.
pose proof (pv_range _ Hp) as HR.
assert (P128 : 0 < 2 ^ 128) by lia.
unfold DyadicAtan.shr_pair. cbv beta iota.
destruct (Z.leb_spec 256 s) as [S1 | S1]; cbv beta iota.
{ (* The quotient is 0. *)
  assert (P : 2 ^ 256 <= 2 ^ s) by (apply Z.pow_le_mono_r; lia).
  apply shr_pair_from; [exact Hp | exact Hs | unfold pair_ok; cbn [fst snd]; lia | |].
  - rewrite Z.div_small by lia. reflexivity.
  - rewrite Z.mod_small by lia. f_equal.
    destruct (Z.eqb_spec (Z.lor hi lo) 0) as [L | L], (Z.eqb_spec (pv (hi, lo)) 0) as [M | M];
      try reflexivity; exfalso.
    + apply Z.lor_eq_0_iff in L as [-> ->]. apply M. reflexivity.
    + apply L. assert (hi = 0) by nia. assert (lo = 0) by nia. subst. reflexivity. }
destruct (Z.leb_spec 128 s) as [S2 | S2]; cbv beta iota.
{ (* The quotient is [hi / 2^(s - 128)]. *)
  assert (P : 2 ^ s = 2 ^ 128 * 2 ^ (s - 128))
    by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (Pt : 0 < 2 ^ (s - 128)) by (apply Z.pow_pos_nonneg; lia).
  assert (D1 : pv (hi, lo) / 2 ^ 128 = hi).
  { rewrite HN, Z.div_add_l, Z.div_small by lia. ring. }
  assert (D2 : pv (hi, lo) mod 2 ^ 128 = lo).
  { rewrite HN, Z.add_comm, Z.mod_add, Z.mod_small by lia. reflexivity. }
  rewrite Z.shiftr_div_pow2, Z.shiftl_1_l by lia.
  apply shr_pair_from; [exact Hp | exact Hs | | |].
  - unfold pair_ok; cbn [fst snd]. split; [lia |]. split; [apply Z.div_pos; lia |].
    apply Z.div_lt_upper_bound; nia.
  - unfold pv at 1; cbn [fst snd]. rewrite P, <- Z.div_div, D1 by lia. ring.
  - rewrite P, Z.rem_mul_r, D1, D2 by lia.
    rewrite Z.sub_1_r, <- Z.ones_equiv, Z.land_ones by lia.
    pose proof (Z.mod_pos_bound hi (2 ^ (s - 128)) Pt).
    destruct (Z.eqb_spec lo 0), (Z.eqb_spec (hi mod 2 ^ (s - 128)) 0),
      (Z.eqb_spec (lo + 2 ^ 128 * (hi mod 2 ^ (s - 128))) 0); cbn [negb orb];
      try reflexivity; exfalso; nia. }
destruct (Z.ltb_spec 0 s) as [S3 | S3]; cbv beta iota.
{ (* The quotient is [hi / 2^s] above and [hi mod 2^s] and [lo / 2^s] below. *)
  assert (P : 2 ^ 128 = 2 ^ s * 2 ^ (128 - s))
    by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (PA : 0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
  assert (PB : 0 < 2 ^ (128 - s)) by (apply Z.pow_pos_nonneg; lia).
  assert (E1 : (hi * 2 ^ (128 - s)) mod 2 ^ 128 = hi mod 2 ^ s * 2 ^ (128 - s))
    by (rewrite P; apply Z.mul_mod_distr_r; lia).
  assert (L1 : 0 <= lo / 2 ^ s < 2 ^ (128 - s)).
  { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  pose proof (Z.mod_pos_bound hi (2 ^ s) PA) as M1.
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2, Z.shiftr_div_pow2, E1, Limbs.lor_low,
    Z.shiftl_1_l by lia.
  apply shr_pair_from; [exact Hp | exact Hs | | |].
  - unfold pair_ok; cbn [fst snd].
    split; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia | nia | nia].
  - unfold pv at 1; cbn [fst snd]. rewrite HN.
    replace (hi * 2 ^ 128 + lo) with (hi * 2 ^ (128 - s) * 2 ^ s + lo) by (rewrite P; ring).
    rewrite Z.div_add_l by lia.
    replace (hi * 2 ^ (128 - s)) with ((2 ^ s * (hi / 2 ^ s) + hi mod 2 ^ s) * 2 ^ (128 - s))
      by (f_equal; symmetry; apply Z.div_mod; lia).
    rewrite P. ring.
  - rewrite Z.sub_1_r, <- Z.ones_equiv, Z.land_ones by lia. f_equal. f_equal.
    rewrite HN.
    replace (hi * 2 ^ 128 + lo) with (lo + hi * 2 ^ (128 - s) * 2 ^ s) by (rewrite P; ring).
    rewrite Z.mod_add by lia. reflexivity. }
(* [s = 0]: nothing is dropped. *)
assert (S0 : s = 0) by lia. subst s.
apply shr_pair_from; [exact Hp | lia | exact Hp | |].
- rewrite Z.pow_0_r, Z.div_1_r. reflexivity.
- rewrite Z.pow_0_r, Z.mod_1_r. reflexivity.
Qed.

(** [shr_pair p s false] is [pv p / 2^s] rounded down, for [s >= 0]. *)
Lemma shr_pair_dn :
  forall p s, pair_ok p -> (0 <= s)%Z ->
  pair_ok (DyadicAtan.shr_pair p s false) /\
  (pv (DyadicAtan.shr_pair p s false) * 2 ^ s <= pv p)%Z /\
  (pv p < (pv (DyadicAtan.shr_pair p s false) + 1) * 2 ^ s)%Z.
Proof.
intros p s Hp Hs. destruct (shr_pair_val p s false Hp Hs) as [H1 H2]. cbn [andb] in H2.
split; [exact H1 |]. rewrite H2.
assert (HD : 0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
pose proof (Z.div_mod (pv p) (2 ^ s) ltac:(lia)) as E.
pose proof (Z.mod_pos_bound (pv p) (2 ^ s) HD) as R.
set (D := 2 ^ s) in *. set (Q := pv p / D) in *. set (M := pv p mod D) in *.
split; nia.
Qed.

(** [shr_pair p s true] is [pv p / 2^s] rounded up, for [s >= 0]. *)
Lemma shr_pair_up :
  forall p s, pair_ok p -> (0 <= s)%Z ->
  pair_ok (DyadicAtan.shr_pair p s true) /\
  (pv p <= pv (DyadicAtan.shr_pair p s true) * 2 ^ s)%Z /\
  ((pv (DyadicAtan.shr_pair p s true) - 1) * 2 ^ s < pv p)%Z.
Proof.
intros p s Hp Hs. destruct (shr_pair_val p s true Hp Hs) as [H1 H2]. cbn [andb] in H2.
split; [exact H1 |]. rewrite H2.
assert (HD : 0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
pose proof (Z.div_mod (pv p) (2 ^ s) ltac:(lia)) as E.
pose proof (Z.mod_pos_bound (pv p) (2 ^ s) HD) as R.
set (D := 2 ^ s) in *. set (Q := pv p / D) in *. set (M := pv p mod D) in *.
destruct (Z.eqb_spec M 0); cbn [negb]; split; nia.
Qed.

(** [mul_wide a b] is the pair of [a b]. *)
Local Lemma mul_wide_pv :
  forall a b, 0 <= a < 2 ^ 128 -> 0 <= b < 2 ^ 128 ->
  pair_ok (Wide.mul_wide a b) /\ pv (Wide.mul_wide a b) = a * b.
Proof.
intros a b Ha Hb. rewrite mul_wide_correct by assumption.
unfold pair_ok, pv. cbn [fst snd].
assert (P : 0 < 2 ^ 128) by lia.
pose proof (Z.div_mod (a * b) (2 ^ 128) ltac:(lia)) as E.
pose proof (Z.mod_pos_bound (a * b) (2 ^ 128) P) as R.
split; [split; [split |] |].
- apply Z.div_pos; nia.
- apply Z.div_lt_upper_bound; nia.
- exact R.
- lia.
Qed.

(** [checked_u w z] is [z] where it is [Some]. *)
Local Lemma checked_u_some : forall w z q, checked_u w z = Some q -> q = z /\ 0 <= z.
Proof.
intros w z q. unfold checked_u.
destruct (Z.leb_spec 0 z) as [Z0 | Z0], (z <? 2 ^ w); cbn [andb]; intros H;
  try discriminate H.
injection H as <-. split; [reflexivity | exact Z0].
Qed.

End Pairs.

(** ** [atan_small] *)

(** [a 2^s <= b] on integers, for [s >= 0], scaled by [2^e]. *)
Local Lemma z_scale_le :
  forall a b s e, (0 <= s)%Z -> (a * 2 ^ s <= b)%Z ->
  IZR a * bpow radix2 (s + e) <= IZR b * bpow radix2 e.
Proof.
intros a b s e Hs H. rewrite bpow_plus, <- Rmult_assoc, <- (pow2_R s Hs), <- mult_IZR.
apply Rmult_le_compat_r; [apply bpow_ge_0 | apply IZR_le; exact H].
Qed.

Local Lemma z_scale_ge :
  forall a b s e, (0 <= s)%Z -> (b <= a * 2 ^ s)%Z ->
  IZR b * bpow radix2 e <= IZR a * bpow radix2 (s + e).
Proof.
intros a b s e Hs H. rewrite bpow_plus, <- Rmult_assoc, <- (pow2_R s Hs), <- mult_IZR.
apply Rmult_le_compat_r; [apply bpow_ge_0 | apply IZR_le; exact H].
Qed.

(** [Some x = Some y] gives [x = y] with [x] as it is, as [some_eq] of
    [AccPowArith.v]. *)
Local Lemma some_inj : forall (A : Type) (x y : A), Some x = Some y -> x = y.
Proof. intros A x y H. injection H. intros E. exact E. Qed.

(** For [u] in [[ql, qh] 2^e], [atan_small ql qh e] bounds [atan u] at
    2^-190: [v = u^2] lies in [[vl, vh]] at 2^-127, as [(ql 2^e)^2] is
    [ql^2] at 2^-127 shifted right by [s = -2e - 127]; [acc_q_atan] puts
    [atan u] in [[sl, sh] u] at 2^-127, so in [[ql sl, qh sh]] at
    2^(e - 127), which the shift by [s' = -63 - e] takes to 2^-190. As
    [(qh 2^e)^2 <= vh 2^-127 <= V_MAX 2^-127 < 2^-13], [qh 2^e] is below
    [3 2^-8], and with [sh <= 2^127 + 1], the upper bound is below 2^184. *)
Lemma atan_small_correct :
  forall ql qh e lo hi u, (0 <= ql < 2 ^ 128)%Z -> (0 <= qh < 2 ^ 128)%Z ->
  IZR ql * bpow radix2 e <= u <= IZR qh * bpow radix2 e ->
  DyadicAtan.atan_small ql qh e = Some (lo, hi) ->
  pair_ok lo /\ pair_ok hi /\ (pv hi < 2 ^ 184)%Z /\
  IZR (pv lo) * bpow radix2 (-190) <= atan u <= IZR (pv hi) * bpow radix2 (-190).
Proof.
intros ql qh e lo hi u Hql Hqh [Hu1 Hu2] H.
unfold DyadicAtan.atan_small in H. cbv zeta in H.
rewrite (mul_wide_correct ql ql Hql Hql), (mul_wide_correct qh qh Hqh Hqh) in H.
destruct (mul_wide_pv ql ql Hql Hql) as [[Al Bl] Wl].
destruct (mul_wide_pv qh qh Hqh Hqh) as [[Ah Bh] Wh].
rewrite (mul_wide_correct ql ql Hql Hql) in Al, Bl, Wl.
rewrite (mul_wide_correct qh qh Hqh Hqh) in Ah, Bh, Wh.
unfold pv in Wl, Wh. cbn [fst snd] in Al, Bl, Wl, Ah, Bh, Wh.
(* [v] in [[vl, vh]] at 2^-127 *)
match type of H with context [Wide.shr_dn ?p ?s] =>
  destruct (Wide.shr_dn p s) as [vl |] eqn:Evl; [| discriminate H] end.
match type of H with context [Wide.shr_up ?p ?s] =>
  destruct (Wide.shr_up p s) as [vh |] eqn:Evh; [| discriminate H] end.
destruct (shr_dn_correct _ _ _ _ Al Bl Evl) as [Hvl0 Hvl].
destruct (shr_up_correct _ _ _ _ Ah Bh Evh) as [_ Hvh].
rewrite Wl in Hvl. rewrite Wh in Hvh.
destruct (Z.ltb_spec DyadicAtan.V_MAX vh) as [V | V]; [discriminate H |].
assert (Hl0 : 0 <= IZR ql * bpow radix2 e)
  by (apply Rmult_le_pos; [apply IZR_le; lia | apply bpow_ge_0]).
assert (Hu0 : 0 <= u) by lra.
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
(* [atan u] in [[sl, sh] u] at 2^-127 *)
pose proof (acc_q_atan vl vh (u * u) Hvl0 Hvh1 (conj Hv1 Hv2)) as HQ.
destruct (DyadicAtan.acc_q vl vh) as (sl, sh).
destruct HQ as (Hsl & Hsh & HA).
destruct (HA u Hu0 eq_refl) as [HA1 HA2]. clear HA.
(* the shift to 2^-190 *)
destruct (checked_u 32 (-63 - e)) as [s' |] eqn:Es; [| discriminate H].
apply checked_u_some in Es. destruct Es as [Es Hs'].
apply some_inj, pair_equal_spec in H. destruct H as [<- <-].
assert (Hsl' : (0 <= sl < 2 ^ 128)%Z) by lia.
assert (Hsh' : (0 <= sh < 2 ^ 128)%Z) by lia.
destruct (mul_wide_pv ql sl Hql Hsl') as [Pl Wsl].
destruct (mul_wide_pv qh sh Hqh Hsh') as [Ph Wsh].
destruct (shr_pair_dn _ s' Pl ltac:(lia)) as (Ok1 & Dn1 & _).
destruct (shr_pair_up _ s' Ph ltac:(lia)) as (Ok2 & Up1 & Up2).
rewrite Wsl in Dn1. rewrite Wsh in Up1, Up2.
set (L := DyadicAtan.shr_pair (Wide.mul_wide ql sl) s' false) in *.
set (R := DyadicAtan.shr_pair (Wide.mul_wide qh sh) s' true) in *.
assert (HB : 0 <= bpow radix2 (-127)) by apply bpow_ge_0.
split; [exact Ok1 |]. split; [exact Ok2 |]. split; [| split].
- (* [qh <= 3 2^(s' + 55)], as [2 qh^2 <= vh 2^(2 s')], and so
     [(pv R - 1) 2^s' < qh sh <= 3 2^55 (2^127 + 1) 2^s']. *)
  assert (P : (0 < 2 ^ s')%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hq2 : (2 * (qh * qh) <= vh * (2 ^ s' * 2 ^ s'))%Z).
  { apply le_IZR. rewrite <- Z.pow_add_r by lia.
    rewrite (mult_IZR 2), (mult_IZR vh), (pow2_R (s' + s')) by lia.
    replace (s' + s')%Z with (1 + (-2 * e - 127))%Z by lia.
    rewrite bpow_plus. change (bpow radix2 1) with 2. lra. }
  assert (Hq : (qh <= 3 * 2 ^ 55 * 2 ^ s')%Z) by nia.
  assert (Hqs : (qh * sh <= 3 * 2 ^ 55 * (2 ^ 127 + 1) * 2 ^ s')%Z) by nia.
  assert (Hr : (pv R - 1 < 3 * 2 ^ 55 * (2 ^ 127 + 1))%Z) by nia.
  lia.
- (* the lower bound *)
  replace (-190)%Z with (s' + (e + -127))%Z by lia.
  eapply Rle_trans; [apply (z_scale_le (pv L) (ql * sl) s' (e + -127)); [lia | exact Dn1] |].
  rewrite mult_IZR, bpow_plus.
  replace (IZR ql * IZR sl * (bpow radix2 e * bpow radix2 (-127)))
    with ((IZR ql * bpow radix2 e) * (IZR sl * bpow radix2 (-127))) by ring.
  assert (0 <= IZR sl * bpow radix2 (-127))
    by (apply Rmult_le_pos; [apply IZR_le; lia | exact HB]).
  apply Rle_trans with (u * (IZR sl * bpow radix2 (-127))); [| lra].
  apply Rmult_le_compat_r; lra.
- (* the upper bound *)
  replace (-190)%Z with (s' + (e + -127))%Z by lia.
  eapply Rle_trans; [| apply (z_scale_ge (pv R) (qh * sh) s' (e + -127)); [lia | exact Up1]].
  rewrite mult_IZR, bpow_plus.
  replace (IZR qh * IZR sh * (bpow radix2 e * bpow radix2 (-127)))
    with ((IZR qh * bpow radix2 e) * (IZR sh * bpow radix2 (-127))) by ring.
  assert (0 <= IZR sh * bpow radix2 (-127))
    by (apply Rmult_le_pos; [apply IZR_le; lia | exact HB]).
  apply Rle_trans with (u * (IZR sh * bpow radix2 (-127))); [lra |].
  apply Rmult_le_compat_r; lra.
Qed.
