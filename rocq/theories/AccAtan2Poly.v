(** The polynomial of the accurate stage of atan2 ([DyadicAtan.wide_q] of
    [src/dyadic/atan/acc_atan2.rs], with its Horner loops
    [DyadicAtan.wide_q_high_loop] on [u128]s and [DyadicAtan.wide_q_loop]
    on pairs), and the small case [DyadicAtan.wide_small] that runs it, as
    [AccAtanPoly.v] for the stage of atan.
    For [u >= 0] with [v = u^2] in [[vl, vh]] at 2^-256 and [vh <= 2^242 +
    2^223] ([WIDE_VMAX]), so that [v <= 2^-14 (1 + 2^-19)], 8 steps in
    [u128]s and 4 in pairs bound [S_12(v) = Σ_{k <= 12} (-v)^k / (2k + 1)],
    in Horner's form [at_horner 12 v (1 / 25)], at 2^-255.
    The first 8, for k from 11 down to 4, bound the inner sum [at_high 8 v
    (1 / 25)] at 2^-131 from [HIGH_C 8] and [HIGH_C 8 + 1]
    ([wide_q_high_correct]), with [v] between the high halves of [vl] and
    of [vh], plus 1, at 2^-128, so that [v t] at 2^-131 is the high half of
    one [mul_wide], as it is for the upper bound and plus 1 for the lower
    ([AccAtanArith.mul_wide_pair]). Every bound stays in [[2^126, 2^128 -
    2^124 + 1]] ([H_ok]), so that no [u128] overflows, and becomes a pair
    at 2^-255 exactly. The last 4, for k from 3 down to 0, go on from there
    ([at_horner_high]): each step takes [1 / (2k + 1)] rounded down from
    [WIDE_C k] ([wide_c_bounds]) and [v t] rounded up for the lower bound
    and down for the upper ([AccAtan2Arith.mul_hi_correct]), and every
    bound stays in [[2^250, 2^255 + 1]] ([S_ok]), so that no pair operation
    of the loop overflows. With 13 terms, the remainder of the series
    ([AtanSeries.atan_tail_bounds]) is [T u^27] with [T] in [[0, 1/27]], at
    most [2^-186 u] = [2^69 u] at 2^-255, so that [atan u] lies in [[sl -
    2^69, sh] u] at 2^-255 ([wide_q_correct]), and so in [[sl, sh] u] for
    the [(sl, sh)] of [wide_q], which takes the 2^69 off ([wide_q_atan]).
    For [u] in [[ql, qh] 2^e] with [qh <= ql + 2^29 < 2^256], [wide_small
    ql qh e] bounds [atan u] by the pairs [lo] and [hi] at 2^-190, with
    [hi <= 2^183 + 2^165] ([wide_small_correct]): [vl] and [vh = vl +
    2^30 + 1] bound [u^2] at 2^-256, as [(ql 2^e)^2] is [ql^2 / 2^256] at
    2^-256 shifted right by [-2e - 512] ([sqr_hi] and
    [AccAtanPoly.shr_pair_dn]), so that [ql^2 < (vl + 1) 2^(-2e - 256)],
    and [qh^2 <= (ql + 2^29)^2 = ql^2 + 2^30 (ql + 2^28) <= ql^2 + 2^30
    2^256]; [vh <= WIDE_VMAX] is checked; [wide_q_atan] then puts [atan u]
    in [[ql sl, qh sh]] at 2^(e - 255), and [shr_pair] by [-191 - e >= 0]
    of the products over 2^256 takes that to 2^-190. With s' = -191 - e,
    (hi - 1) 2^(s' + 256) < qh sh and qh^2 <= vh 2^(256 - 2e - 512), so
    (hi - 1)^2 2^386 < vh sh^2 <= (2^242 + 2^223) (2^255 + 1)^2, below
    (2^183 + 2^164)^2 2^386. [Assumptions.v] prints the lemmas of this
    file that [rocq/README.md] names. *)

From Stdlib Require Import ZArith Reals Lra Lia.
From Flocq Require Import Core.Core.
From Fushimi Require Import Model AtanSeries AccPowArith AccAtanArith AccAtanPoly AccAtan2Arith.

Open Scope R_scope.

(** ** Helpers *)

Local Lemma pow2_R : forall s, (0 <= s)%Z -> IZR (2 ^ s) = bpow radix2 s.
Proof.
intros s Hs. change (2 ^ s)%Z with (Zpower radix2 s). apply IZR_Zpower. exact Hs.
Qed.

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

Local Lemma pv_nonneg : forall p, pair_ok p -> (0 <= pv p)%Z.
Proof. intros [h l] [Hh Hl]. unfold pv. cbn [fst snd] in *. nia. Qed.

Local Lemma pv_low : forall c, pv (0%Z, c) = c.
Proof. intros c. unfold pv. cbn [fst snd]. ring. Qed.

Local Lemma pair_ok_low : forall c, (0 <= c < 2 ^ 128)%Z -> pair_ok (0%Z, c).
Proof. intros c Hc. unfold pair_ok. cbn [fst snd]. lia. Qed.

(** [X 2^s <= Y], for [s >= 0], scaled by [2^e] *)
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

(** ** The coefficients *)

(** The range of every bound of the loop on pairs, at 2^-255 *)
Definition S_ok (s : Z) : Prop := (2 ^ 250 <= s <= 2 ^ 255 + 1)%Z.

(** [WIDE_C k] is the pair of 2^255 / (2k + 1) rounded down. *)
Lemma wide_c_pair :
  forall k, pair_ok (DyadicAtan.WIDE_C k) /\
  pv (DyadicAtan.WIDE_C k) = (2 ^ 255 / (2 * Z.of_nat k + 1))%Z.
Proof.
intros k. unfold DyadicAtan.WIDE_C, pair_ok, pv. cbn [fst snd].
set (d := (2 * Z.of_nat k + 1)%Z).
assert (Hd : (0 < d)%Z) by lia.
set (c := (2 ^ 255 / d)%Z).
assert (Hc : (0 <= c <= 2 ^ 255)%Z).
{ split; [apply Z.div_pos; lia |]. apply Z.div_le_upper_bound; [exact Hd | lia]. }
pose proof (Z.div_mod c (2 ^ 128) ltac:(lia)) as E.
pose proof (Z.mod_pos_bound c (2 ^ 128) ltac:(lia)) as R.
split; [split; split | lia].
- apply Z.div_pos; lia.
- apply Z.div_lt_upper_bound; lia.
- lia.
- lia.
Qed.

(** [WIDE_C k] is [1 / (2k + 1)] rounded down at 2^-255. *)
Lemma wide_c_bounds :
  forall k,
  IZR (pv (DyadicAtan.WIDE_C k)) * bpow radix2 (-255) <= 1 / IZR (2 * Z.of_nat k + 1) <=
    IZR (pv (DyadicAtan.WIDE_C k) + 1) * bpow radix2 (-255).
Proof.
intros k. rewrite (proj2 (wide_c_pair k)).
set (d := (2 * Z.of_nat k + 1)%Z).
assert (Hd : (0 < d)%Z) by lia.
pose proof (Z.mul_div_le (2 ^ 255) d Hd) as H1.
pose proof (Z.mul_succ_div_gt (2 ^ 255) d Hd) as H2. unfold Z.succ in H2.
apply IZR_le in H1. apply IZR_lt in H2. rewrite mult_IZR, pow2_R in H1, H2 by lia.
set (c := (2 ^ 255 / d)%Z) in *.
assert (HB : 0 < bpow radix2 255) by apply bpow_gt_0.
assert (HD0 : 0 < IZR d) by (apply IZR_lt; exact Hd).
change (bpow radix2 (-255)) with (/ bpow radix2 255).
split.
- apply Rmult_le_reg_r with (IZR d * bpow radix2 255); [apply Rmult_lt_0_compat; lra |].
  replace (IZR c * / bpow radix2 255 * (IZR d * bpow radix2 255)) with (IZR d * IZR c)
    by (field; lra).
  replace (1 / IZR d * (IZR d * bpow radix2 255)) with (bpow radix2 255) by (field; lra). lra.
- apply Rmult_le_reg_r with (IZR d * bpow radix2 255); [apply Rmult_lt_0_compat; lra |].
  replace (IZR (c + 1) * / bpow radix2 255 * (IZR d * bpow radix2 255)) with (IZR d * IZR (c + 1))
    by (field; lra).
  replace (1 / IZR d * (IZR d * bpow radix2 255)) with (bpow radix2 255) by (field; lra). lra.
Qed.

Lemma wide_c_range :
  forall k, (k <= 12)%nat -> (2 ^ 250 + 2 ^ 248 <= pv (DyadicAtan.WIDE_C k) <= 2 ^ 255)%Z.
Proof.
intros k Hk. rewrite (proj2 (wide_c_pair k)).
do 13 (destruct k as [| k]; [split; apply Z.leb_le; vm_compute; reflexivity |]).
lia.
Qed.

(** [mul_hi] of [a <= 2^242 + 2^223] and a [b] of [S_ok], rounded down
    and up, over 2^256 *)
Local Lemma mul_256 :
  forall a b, pair_ok a -> pair_ok b -> (pv a <= 2 ^ 242 + 2 ^ 223)%Z -> S_ok (pv b) ->
  pair_ok (DyadicAtan.mul_hi a b false) /\ pair_ok (DyadicAtan.mul_hi a b true) /\
  (pv (DyadicAtan.mul_hi a b false) <= 2 ^ 241 + 2 ^ 223)%Z /\
  (pv (DyadicAtan.mul_hi a b true) <= 2 ^ 241 + 2 ^ 223)%Z /\
  IZR (pv (DyadicAtan.mul_hi a b false)) * bpow radix2 256 <= IZR (pv a) * IZR (pv b) <=
    IZR (pv (DyadicAtan.mul_hi a b true)) * bpow radix2 256.
Proof.
intros a b Ha Hb Hva Hvb. unfold S_ok in Hvb.
pose proof (pv_nonneg a Ha) as Na.
destruct (mul_hi_dn a b Ha Hb) as [Pd Dd].
destruct (mul_hi_up a b Ha Hb) as (Pu & Uu1 & Uu2).
set (d := pv (DyadicAtan.mul_hi a b false)) in *.
set (u := pv (DyadicAtan.mul_hi a b true)) in *.
assert (Hab : (pv a * pv b <= (2 ^ 242 + 2 ^ 223) * (2 ^ 255 + 1))%Z)
  by (apply Z.mul_le_mono_nonneg; lia).
assert (K : ((2 ^ 242 + 2 ^ 223) * (2 ^ 255 + 1) < (2 ^ 241 + 2 ^ 223) * 2 ^ 256)%Z)
  by (apply Z.ltb_lt; vm_compute; reflexivity).
pose proof (pv_nonneg _ Pd) as Nd.
split; [exact Pd |]. split; [exact Pu |].
split; [lia |]. split; [lia |].
rewrite <- (pow2_R 256) by lia. rewrite <- !mult_IZR. split; apply IZR_le; lia.
Qed.

(** ** The loop on pairs *)

(** One step of the loop: [t] between [sl] and [sh] at 2^-255 and [v]
    between [vl] and [vh] at 2^-256 give [1 / (2k + 1) - v t] between the
    new bounds. *)
Lemma wide_q_step :
  forall k vl vh sl sh v t, (k <= 12)%nat ->
  pair_ok vl -> pair_ok vh -> (pv vh <= 2 ^ 242 + 2 ^ 223)%Z ->
  IZR (pv vl) * bpow radix2 (-256) <= v <= IZR (pv vh) * bpow radix2 (-256) ->
  pair_ok sl -> pair_ok sh -> S_ok (pv sl) -> S_ok (pv sh) ->
  IZR (pv sl) * bpow radix2 (-255) <= t <= IZR (pv sh) * bpow radix2 (-255) ->
  let c := DyadicAtan.WIDE_C k in
  let l := DyadicAtan.sub_pair c (DyadicAtan.mul_hi vh sh true) in
  let h := DyadicAtan.sub_pair (DyadicAtan.add_pair c (0%Z, 1%Z)) (DyadicAtan.mul_hi vl sl false) in
  pair_ok l /\ pair_ok h /\ S_ok (pv l) /\ S_ok (pv h) /\
  IZR (pv l) * bpow radix2 (-255) <= 1 / IZR (2 * Z.of_nat k + 1) - v * t <=
    IZR (pv h) * bpow radix2 (-255).
Proof.
intros k vl vh sl sh v t Hk Pvl Pvh Hvh [Hv1 Hv2] Psl Psh Hsl Hsh [Ht1 Ht2]. cbv zeta.
assert (HB : 0 < bpow radix2 (-256)) by apply bpow_gt_0.
assert (Hvlh : (pv vl <= pv vh)%Z).
{ apply le_IZR. apply Rmult_le_reg_r with (bpow radix2 (-256)); [exact HB | lra]. }
pose proof (wide_c_range k Hk) as Hc.
pose proof (wide_c_bounds k) as HcR. rewrite plus_IZR in HcR.
destruct (wide_c_pair k) as [Pc _].
destruct (mul_256 vl sl Pvl Psl ltac:(lia) Hsl) as (Pdl & _ & Bdl & _ & HRl & _).
destruct (mul_256 vh sh Pvh Psh Hvh Hsh) as (_ & Puh & _ & Buh & _ & HRh).
set (c := DyadicAtan.WIDE_C k) in *.
set (dl := DyadicAtan.mul_hi vl sl false) in *.
set (uh := DyadicAtan.mul_hi vh sh true) in *.
pose proof (pv_nonneg _ Pdl) as Ndl. pose proof (pv_nonneg _ Puh) as Nuh.
pose proof (pv_nonneg _ Pvl) as Nvl.
unfold S_ok in Hsl, Hsh.
(* [c + 1] and the two differences *)
destruct (add_pair_correct c (0%Z, 1%Z) Pc (pair_ok_low 1 ltac:(lia)) ltac:(rewrite pv_low; lia))
  as [Pc1 Vc1].
rewrite pv_low in Vc1.
destruct (sub_pair_correct c uh Pc Puh ltac:(lia)) as [Pl Vl].
destruct (sub_pair_correct _ dl Pc1 Pdl ltac:(lia)) as [Ph Vh].
split; [exact Pl |]. split; [exact Ph |].
rewrite Vl, Vh, Vc1.
assert (HK : (2 ^ 250 <= 2 ^ 250 + 2 ^ 248 - (2 ^ 241 + 2 ^ 223))%Z)
  by (apply Z.leb_le; vm_compute; reflexivity).
split; [unfold S_ok; lia |]. split; [unfold S_ok; lia |].
(* [v t] is between [vl sl] and [vh sh] at 2^-511, so between [dl] and
   [uh] at 2^-255. *)
set (B := bpow radix2 (-255)) in *.
set (V := bpow radix2 (-256)) in *.
assert (HE : bpow radix2 256 * (V * B) = B) by (unfold V, B; rewrite <- !bpow_plus; reflexivity).
assert (HVB : 0 <= V * B) by (apply Rmult_le_pos; unfold V, B; apply bpow_ge_0).
assert (HB' : 0 < B) by apply bpow_gt_0.
assert (Hvl0 : 0 <= IZR (pv vl) * V) by (apply Rmult_le_pos; [apply IZR_le; lia | lra]).
assert (Hsl0 : 0 <= IZR (pv sl) * B) by (apply Rmult_le_pos; [apply IZR_le; lia | lra]).
assert (Hlo : IZR (pv dl) * B <= v * t).
{ assert (H2 : IZR (pv vl) * V * (IZR (pv sl) * B) <= v * t) by (apply Rmult_le_compat; lra).
  assert (H3 : IZR (pv dl) * bpow radix2 256 * (V * B) <= IZR (pv vl) * IZR (pv sl) * (V * B))
    by (apply Rmult_le_compat_r; lra).
  rewrite Rmult_assoc, HE in H3.
  replace (IZR (pv vl) * V * (IZR (pv sl) * B)) with (IZR (pv vl) * IZR (pv sl) * (V * B))
    in H2 by ring.
  lra. }
assert (Hhi : v * t <= IZR (pv uh) * B).
{ assert (H2 : v * t <= IZR (pv vh) * V * (IZR (pv sh) * B)) by (apply Rmult_le_compat; lra).
  assert (H3 : IZR (pv vh) * IZR (pv sh) * (V * B) <= IZR (pv uh) * bpow radix2 256 * (V * B))
    by (apply Rmult_le_compat_r; lra).
  rewrite (Rmult_assoc (IZR (pv uh))), HE in H3.
  replace (IZR (pv vh) * V * (IZR (pv sh) * B)) with (IZR (pv vh) * IZR (pv sh) * (V * B))
    in H2 by ring.
  lra. }
rewrite !minus_IZR, plus_IZR. lra.
Qed.

Lemma wide_q_inv :
  forall n vl vh sl sh v t, (n <= 13)%nat ->
  pair_ok vl -> pair_ok vh -> (pv vh <= 2 ^ 242 + 2 ^ 223)%Z ->
  IZR (pv vl) * bpow radix2 (-256) <= v <= IZR (pv vh) * bpow radix2 (-256) ->
  pair_ok sl -> pair_ok sh -> S_ok (pv sl) -> S_ok (pv sh) ->
  IZR (pv sl) * bpow radix2 (-255) <= t <= IZR (pv sh) * bpow radix2 (-255) ->
  let '(l, h) := DyadicAtan.wide_q_loop n vl vh sl sh in
  pair_ok l /\ pair_ok h /\ S_ok (pv l) /\ S_ok (pv h) /\
  IZR (pv l) * bpow radix2 (-255) <= at_horner n v t <= IZR (pv h) * bpow radix2 (-255).
Proof.
induction n as [| k IH]; intros vl vh sl sh v t Hn Pvl Pvh Hvh Hv Psl Psh Hsl Hsh Ht.
- cbn [DyadicAtan.wide_q_loop at_horner]. auto.
- cbn [DyadicAtan.wide_q_loop at_horner].
  pose proof (wide_q_step k vl vh sl sh v t ltac:(lia) Pvl Pvh Hvh Hv Psl Psh Hsl Hsh Ht) as H.
  cbv zeta in H. destruct H as (Pl & Ph & Hl & Hh & Hq).
  exact (IH vl vh _ _ v _ ltac:(lia) Pvl Pvh Hvh Hv Pl Ph Hl Hh Hq).
Qed.

(** ** The first 8 steps, on [u128]s *)

(** Horner's scheme from [t] down to k = 4: [at_high 8 v (1 / 25)] is
    [Σ_{4 <= k <= 12} (-v)^(k - 4) / (2k + 1)]. *)
Fixpoint at_high (n : nat) (v t : R) : R :=
  match n with
  | O => t
  | S j => at_high j v (1 / IZR (2 * Z.of_nat j + 9) - v * t)
  end.

(** [at_high] is all but the last 4 steps of [at_horner]. *)
Lemma at_horner_high :
  forall n v t, at_horner (n + 4) v t = at_horner 4 v (at_high n v t).
Proof.
induction n as [| j IH]; intros v t; [reflexivity |].
cbn [Nat.add at_high]. rewrite <- IH.
change (at_horner (S (j + 4)) v t)
  with (at_horner (j + 4) v (1 / IZR (2 * Z.of_nat (j + 4) + 1) - v * t)).
replace (2 * Z.of_nat (j + 4) + 1)%Z with (2 * Z.of_nat j + 9)%Z by lia. reflexivity.
Qed.

(** The range of every bound of the loop on [u128]s, at 2^-131 *)
Definition H_ok (s : Z) : Prop := (2 ^ 126 <= s <= 2 ^ 128 - 2 ^ 124 + 1)%Z.

(** [HIGH_C j] is [1 / (2j + 9)] rounded down at 2^-131. *)
Lemma high_c_bounds :
  forall j, IZR (DyadicAtan.HIGH_C j) * bpow radix2 (-131) <= 1 / IZR (2 * Z.of_nat j + 9) <=
    IZR (DyadicAtan.HIGH_C j + 1) * bpow radix2 (-131).
Proof.
intros j. unfold DyadicAtan.HIGH_C.
set (d := (2 * Z.of_nat j + 9)%Z).
assert (Hd : (0 < d)%Z) by lia.
pose proof (Z.mul_div_le (2 ^ 131) d Hd) as H1.
pose proof (Z.mul_succ_div_gt (2 ^ 131) d Hd) as H2. unfold Z.succ in H2.
apply IZR_le in H1. apply IZR_lt in H2. rewrite mult_IZR, pow2_R in H1, H2 by lia.
set (c := (2 ^ 131 / d)%Z) in *.
assert (HB : 0 < bpow radix2 131) by apply bpow_gt_0.
assert (HD0 : 0 < IZR d) by (apply IZR_lt; exact Hd).
change (bpow radix2 (-131)) with (/ bpow radix2 131).
split.
- apply Rmult_le_reg_r with (IZR d * bpow radix2 131); [apply Rmult_lt_0_compat; lra |].
  replace (IZR c * / bpow radix2 131 * (IZR d * bpow radix2 131)) with (IZR d * IZR c)
    by (field; lra).
  replace (1 / IZR d * (IZR d * bpow radix2 131)) with (bpow radix2 131) by (field; lra). lra.
- apply Rmult_le_reg_r with (IZR d * bpow radix2 131); [apply Rmult_lt_0_compat; lra |].
  replace (IZR (c + 1) * / bpow radix2 131 * (IZR d * bpow radix2 131)) with (IZR d * IZR (c + 1))
    by (field; lra).
  replace (1 / IZR d * (IZR d * bpow radix2 131)) with (bpow radix2 131) by (field; lra). lra.
Qed.

Lemma high_c_range :
  forall j, (j <= 8)%nat -> (2 ^ 126 + 2 ^ 124 <= DyadicAtan.HIGH_C j <= 2 ^ 128 - 2 ^ 124)%Z.
Proof.
intros j Hj.
do 9 (destruct j as [| j]; [split; apply Z.leb_le; vm_compute; reflexivity |]).
lia.
Qed.

(** The high half of [mul_wide a b], for a [b] of [H_ok]: [a b / 2^128]
    rounded down, which is at most [a]. *)
Local Lemma mul_high :
  forall a b, (0 <= a <= 2 ^ 114 + 2 ^ 95 + 1)%Z -> H_ok b ->
  (0 <= fst (Wide.mul_wide a b) <= a)%Z /\
  IZR (fst (Wide.mul_wide a b)) * bpow radix2 128 <= IZR a * IZR b <=
    IZR (fst (Wide.mul_wide a b) + 1) * bpow radix2 128.
Proof.
intros a b Ha Hb. unfold H_ok in Hb.
assert (Ra : (0 <= a < 2 ^ 128)%Z) by lia. assert (Rb : (0 <= b < 2 ^ 128)%Z) by lia.
destruct (mul_wide_pair a b Ra Rb) as [[Hh Hl] V]. unfold pv in V.
set (h := fst (Wide.mul_wide a b)) in *. set (l := snd (Wide.mul_wide a b)) in *.
clearbody h l.
assert (Hab : (a * b <= a * 2 ^ 128)%Z) by (apply Z.mul_le_mono_nonneg_l; lia).
split; [lia |].
rewrite <- (pow2_R 128) by lia. rewrite <- !mult_IZR. split; apply IZR_le; lia.
Qed.

(** One step of the loop: [t] between [sl] and [sh] at 2^-131 and [v]
    between [vl] and [vh] at 2^-128 give [1 / (2j + 9) - v t] between the
    new bounds. *)
Lemma wide_q_high_step :
  forall j vl vh sl sh v t, (j <= 8)%nat -> (0 <= vl)%Z -> (vh <= 2 ^ 114 + 2 ^ 95 + 1)%Z ->
  IZR vl * bpow radix2 (-128) <= v <= IZR vh * bpow radix2 (-128) ->
  H_ok sl -> H_ok sh -> IZR sl * bpow radix2 (-131) <= t <= IZR sh * bpow radix2 (-131) ->
  let c := DyadicAtan.HIGH_C j in
  let l := (c - fst (Wide.mul_wide vh sh) - 1)%Z in
  let h := (c + 1 - fst (Wide.mul_wide vl sl))%Z in
  H_ok l /\ H_ok h /\
  IZR l * bpow radix2 (-131) <= 1 / IZR (2 * Z.of_nat j + 9) - v * t <= IZR h * bpow radix2 (-131).
Proof.
intros j vl vh sl sh v t Hj Hvl Hvh [Hv1 Hv2] Hsl Hsh [Ht1 Ht2]. cbv zeta.
assert (HV : 0 < bpow radix2 (-128)) by apply bpow_gt_0.
assert (Hvlh : (vl <= vh)%Z).
{ apply le_IZR. apply Rmult_le_reg_r with (bpow radix2 (-128)); [exact HV | lra]. }
pose proof (high_c_range j Hj) as Hc.
pose proof (high_c_bounds j) as HcR. rewrite plus_IZR in HcR.
destruct (mul_high vl sl ltac:(lia) Hsl) as (Hdl & HRl & _).
destruct (mul_high vh sh ltac:(lia) Hsh) as (Hdh & _ & HRh).
set (c := DyadicAtan.HIGH_C j) in *.
set (dl := fst (Wide.mul_wide vl sl)) in *. set (dh := fst (Wide.mul_wide vh sh)) in *.
unfold H_ok in Hsl, Hsh.
assert (HK : (2 ^ 126 + (2 ^ 114 + 2 ^ 95 + 1) + 1 <= 2 ^ 126 + 2 ^ 124)%Z)
  by (apply Z.leb_le; vm_compute; reflexivity).
split; [unfold H_ok; lia |]. split; [unfold H_ok; lia |].
(* [v t] is between [vl sl] and [vh sh] at 2^-259, so between [dl] and
   [dh + 1] at 2^-131. *)
set (B := bpow radix2 (-131)) in *.
set (V := bpow radix2 (-128)) in *.
assert (HE : bpow radix2 128 * (V * B) = B) by (unfold V, B; rewrite <- !bpow_plus; reflexivity).
assert (HB : 0 < B) by apply bpow_gt_0.
assert (HVB : 0 <= V * B) by (apply Rmult_le_pos; lra).
assert (Hvl0 : 0 <= IZR vl * V) by (apply Rmult_le_pos; [apply IZR_le; lia | lra]).
assert (Hsl0 : 0 <= IZR sl * B) by (apply Rmult_le_pos; [apply IZR_le; lia | lra]).
assert (Hlo : IZR dl * B <= v * t).
{ assert (H2 : IZR vl * V * (IZR sl * B) <= v * t) by (apply Rmult_le_compat; lra).
  assert (H3 : IZR dl * bpow radix2 128 * (V * B) <= IZR vl * IZR sl * (V * B))
    by (apply Rmult_le_compat_r; lra).
  rewrite Rmult_assoc, HE in H3.
  replace (IZR vl * V * (IZR sl * B)) with (IZR vl * IZR sl * (V * B)) in H2 by ring.
  lra. }
assert (Hhi : v * t <= IZR (dh + 1) * B).
{ assert (H2 : v * t <= IZR vh * V * (IZR sh * B)) by (apply Rmult_le_compat; lra).
  assert (H3 : IZR vh * IZR sh * (V * B) <= IZR (dh + 1) * bpow radix2 128 * (V * B))
    by (apply Rmult_le_compat_r; lra).
  rewrite (Rmult_assoc (IZR (dh + 1))), HE in H3.
  replace (IZR vh * V * (IZR sh * B)) with (IZR vh * IZR sh * (V * B)) in H2 by ring.
  lra. }
rewrite plus_IZR in Hhi. rewrite !minus_IZR, plus_IZR. lra.
Qed.

Lemma wide_q_high_inv :
  forall n vl vh sl sh v t, (n <= 9)%nat -> (0 <= vl)%Z -> (vh <= 2 ^ 114 + 2 ^ 95 + 1)%Z ->
  IZR vl * bpow radix2 (-128) <= v <= IZR vh * bpow radix2 (-128) ->
  H_ok sl -> H_ok sh -> IZR sl * bpow radix2 (-131) <= t <= IZR sh * bpow radix2 (-131) ->
  let '(l, h) := DyadicAtan.wide_q_high_loop n vl vh sl sh in
  H_ok l /\ H_ok h /\
  IZR l * bpow radix2 (-131) <= at_high n v t <= IZR h * bpow radix2 (-131).
Proof.
induction n as [| j IH]; intros vl vh sl sh v t Hn Hvl Hvh Hv Hsl Hsh Ht.
- cbn [DyadicAtan.wide_q_high_loop at_high]. auto.
- cbn [DyadicAtan.wide_q_high_loop at_high].
  pose proof (wide_q_high_step j vl vh sl sh v t ltac:(lia) Hvl Hvh Hv Hsl Hsh Ht) as H.
  cbv zeta in H. destruct H as (Hl & Hh & Hq).
  exact (IH vl vh _ _ v _ ltac:(lia) Hvl Hvh Hv Hl Hh Hq).
Qed.

(** The pair [(s >> 4, s << 124)] is [s 2^124], so [s] at 2^-131 is that
    pair at 2^-255. *)
Local Lemma high_pair :
  forall s, H_ok s ->
  let p := (Z.shiftr s 4, (Z.shiftl s 124 mod 2 ^ 128)%Z) in
  pair_ok p /\ S_ok (pv p) /\ IZR (pv p) * bpow radix2 (-255) = IZR s * bpow radix2 (-131).
Proof.
intros s Hs p. unfold H_ok in Hs.
assert (F : pair_ok p /\ pv p = (s * 2 ^ 124)%Z).
{ unfold p, pair_ok, pv. cbn [fst snd].
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  assert (M : (s * 2 ^ 124 mod 2 ^ 128 = s mod 2 ^ 4 * 2 ^ 124)%Z).
  { replace (2 ^ 128)%Z with (2 ^ 4 * 2 ^ 124)%Z by reflexivity. apply Z.mul_mod_distr_r; lia. }
  rewrite M.
  pose proof (Z.div_mod s (2 ^ 4) ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound s (2 ^ 4) ltac:(lia)) as R.
  set (q := (s / 2 ^ 4)%Z) in *. set (r := (s mod 2 ^ 4)%Z) in *. clearbody q r.
  repeat split; lia. }
destruct F as [P V]. split; [exact P |]. rewrite V. split; [unfold S_ok; lia |].
rewrite mult_IZR, pow2_R, Rmult_assoc, <- bpow_plus by lia. reflexivity.
Qed.

(** The 8 steps from [HIGH_C 8] and [HIGH_C 8 + 1] on [u128]s, for [v] in
    [[vl, vh]] at 2^-128, give pairs in [S_ok] that bound the part of
    [S_12(v)] from k = 4 up, divided by [v^4], at 2^-255. *)
Lemma wide_q_high_correct :
  forall vl vh v, (0 <= vl)%Z -> (vh <= 2 ^ 114 + 2 ^ 95 + 1)%Z ->
  IZR vl * bpow radix2 (-128) <= v <= IZR vh * bpow radix2 (-128) ->
  let '(l, h) := DyadicAtan.wide_q_high vl vh in
  pair_ok l /\ pair_ok h /\ S_ok (pv l) /\ S_ok (pv h) /\
  IZR (pv l) * bpow radix2 (-255) <= at_high 8 v (1 / 25) <= IZR (pv h) * bpow radix2 (-255).
Proof.
intros vl vh v Hvl Hvh Hv. unfold DyadicAtan.wide_q_high.
pose proof (high_c_range 8 ltac:(lia)) as Hc.
pose proof (high_c_bounds 8) as HcR.
change (2 * Z.of_nat 8 + 9)%Z with 25%Z in HcR.
assert (H8l : H_ok (DyadicAtan.HIGH_C 8)) by (unfold H_ok; lia).
assert (H8h : H_ok (DyadicAtan.HIGH_C 8 + 1)) by (unfold H_ok; lia).
pose proof (wide_q_high_inv 8 vl vh _ _ v (1 / 25) ltac:(lia) Hvl Hvh Hv H8l H8h HcR) as HI.
destruct (DyadicAtan.wide_q_high_loop 8 vl vh (DyadicAtan.HIGH_C 8) (DyadicAtan.HIGH_C 8 + 1))
  as (sl, sh).
destruct HI as (Hl & Hh & Hq).
destruct (high_pair sl Hl) as (Pl & Sl & El). destruct (high_pair sh Hh) as (Ph & Sh & Eh).
split; [exact Pl |]. split; [exact Ph |]. split; [exact Sl |]. split; [exact Sh |].
rewrite El, Eh. exact Hq.
Qed.

(** ** The remainder *)

(** [v^13 / 27 <= 2^-186] for [0 <= v <= (2^242 + 2^223) 2^-256]. *)
Lemma wide_rem :
  forall v, 0 <= v -> v <= IZR (2 ^ 242 + 2 ^ 223) * bpow radix2 (-256) ->
  v ^ 13 * (1 / 27) <= bpow radix2 (-186).
Proof.
intros v H0 H1.
assert (H13 : v ^ 13 <= (IZR (2 ^ 242 + 2 ^ 223) * bpow radix2 (-256)) ^ 13)
  by (apply pow_incr; lra).
rewrite Rpow_mult_distr, AccAtanPoly.bpow_pow, pow_IZR in H13.
assert (HK : IZR ((2 ^ 242 + 2 ^ 223) ^ Z.of_nat 13) * bpow radix2 (-256 * Z.of_nat 13) <=
             IZR 27 * bpow radix2 (-186)).
{ apply (AccAtanPoly.cmp_scaled _ _ _ _ (-3328)); [lia | lia |].
  apply Z.leb_le. vm_compute. reflexivity. }
lra.
Qed.

(** ** The loop of [wide_q] *)

(** The 8 steps of [wide_q_high] and the 4 on pairs bound [S_12(v)] at
    2^-255, each pair staying in [S_ok], and with the remainder, [atan u]
    for [u >= 0] and [u^2 = v] is in [[sl - 2^69, sh] u] at 2^-255. *)
Lemma wide_q_correct :
  forall vl vh v, pair_ok vl -> pair_ok vh -> (pv vh <= 2 ^ 242 + 2 ^ 223)%Z ->
  IZR (pv vl) * bpow radix2 (-256) <= v <= IZR (pv vh) * bpow radix2 (-256) ->
  let '(hl, hh) := DyadicAtan.wide_q_high (fst vl) (fst vh + 1) in
  let '(sl, sh) := DyadicAtan.wide_q_loop 4 vl vh hl hh in
  pair_ok sl /\ pair_ok sh /\
  (2 ^ 250 <= pv sl <= 2 ^ 255 + 1)%Z /\ (2 ^ 250 <= pv sh <= 2 ^ 255 + 1)%Z /\
  IZR (pv sl) * bpow radix2 (-255) <= at_horner 12 v (1 / 25) <=
    IZR (pv sh) * bpow radix2 (-255) /\
  (forall u, 0 <= u -> u * u = v ->
   IZR (pv sl - 2 ^ 69) * bpow radix2 (-255) * u <= atan u <=
     IZR (pv sh) * bpow radix2 (-255) * u).
Proof.
intros vl vh v Pvl Pvh Hvh Hv.
(* [v] between the high halves of [vl] and of [vh], plus 1, at 2^-128 *)
assert (H0 : (0 <= fst vl)%Z) by (destruct Pvl; lia).
assert (H1 : (fst vh + 1 <= 2 ^ 114 + 2 ^ 95 + 1)%Z) by (destruct Pvh; unfold pv in Hvh; lia).
assert (HvH : IZR (fst vl) * bpow radix2 (-128) <= v <= IZR (fst vh + 1) * bpow radix2 (-128)).
{ assert (E1 : (fst vl * 2 ^ 128 <= pv vl)%Z) by (destruct Pvl; unfold pv; lia).
  assert (E2 : (pv vh <= (fst vh + 1) * 2 ^ 128)%Z) by (destruct Pvh; unfold pv; lia).
  pose proof (z_scale_le _ _ 128 (-256) ltac:(lia) E1) as F1.
  pose proof (z_scale_ge _ _ 128 (-256) ltac:(lia) E2) as F2.
  change (128 + -256)%Z with (-128)%Z in F1, F2. lra. }
pose proof (wide_q_high_correct (fst vl) (fst vh + 1) v H0 H1 HvH) as HH.
destruct (DyadicAtan.wide_q_high (fst vl) (fst vh + 1)) as (hl, hh).
destruct HH as (Phl & Phh & Shl & Shh & HhR).
pose proof (wide_q_inv 4 vl vh hl hh v _ ltac:(lia) Pvl Pvh Hvh Hv Phl Phh Shl Shh HhR) as HI.
rewrite <- (at_horner_high 8) in HI. change (8 + 4)%nat with 12%nat in HI.
destruct (DyadicAtan.wide_q_loop 4 vl vh hl hh) as (sl, sh).
destruct HI as (Pl & Ph & Hl & Hh & Hq). unfold S_ok in Hl, Hh.
split; [exact Pl |]. split; [exact Ph |]. split; [lia |]. split; [lia |]. split; [exact Hq |].
intros u Hu Huv. subst v.
set (B := bpow radix2 (-255)) in *.
assert (HB : 0 < B) by apply bpow_gt_0.
(* [atan u = u (S_12 - (u^2)^13 T)] with [T] in [[0, 1/27]]. *)
destruct (atan_tail_bounds 13 u) as [T [[T0 T1] HT]].
replace (INR (2 * 13 + 1)) with 27 in T1 by (cbn; ring).
pose proof (at_horner_atan 13 u T HT) as HA.
change (at_horner 13 (u * u) T)
  with (at_horner 12 (u * u) (1 / IZR (2 * Z.of_nat 12 + 1) - u * u * T)) in HA.
change (2 * Z.of_nat 12 + 1)%Z with 25%Z in HA.
replace (1 / 25 - u * u * T) with (1 / 25 + - (u * u * T)) in HA by ring.
rewrite at_horner_shift in HA.
replace ((- (u * u)) ^ 12 * - (u * u * T)) with (- ((u * u) ^ 13 * T)) in HA by ring.
set (S12 := at_horner 12 (u * u) (1 / 25)) in *.
set (R := (u * u) ^ 13 * T) in *.
destruct Hv as [Hv1 Hv2].
assert (Hp : 0 <= (u * u) ^ 13) by (apply pow_le; apply Rmult_le_pos; exact Hu).
assert (HR0 : 0 <= R) by (apply Rmult_le_pos; assumption).
assert (HE : IZR (2 ^ 69) * B = bpow radix2 (-186)).
{ unfold B. rewrite pow2_R by lia. rewrite <- bpow_plus. reflexivity. }
assert (HR1 : R <= IZR (2 ^ 69) * B).
{ assert (Hvh' : IZR (pv vh) * bpow radix2 (-256) <=
                 IZR (2 ^ 242 + 2 ^ 223) * bpow radix2 (-256))
    by (apply Rmult_le_compat_r; [apply bpow_ge_0 | apply IZR_le; exact Hvh]).
  assert (Hu2 : u * u <= IZR (2 ^ 242 + 2 ^ 223) * bpow radix2 (-256)) by lra.
  pose proof (wide_rem (u * u) ltac:(apply Rmult_le_pos; exact Hu) Hu2) as H.
  assert (R <= (u * u) ^ 13 * (1 / 27)) by (apply Rmult_le_compat_l; assumption).
  lra. }
assert (L1 : u * (IZR (pv sl) * B) <= u * S12) by (apply Rmult_le_compat_l; lra).
assert (L2 : u * S12 <= u * (IZR (pv sh) * B)) by (apply Rmult_le_compat_l; lra).
assert (L3 : 0 <= u * R <= u * (IZR (2 ^ 69) * B))
  by (split; [apply Rmult_le_pos | apply Rmult_le_compat_l]; lra).
rewrite minus_IZR. split; lra.
Qed.

(** [wide_q vl vh] runs the loop of [wide_q_correct] and takes the
    remainder off its lower bound: [atan u] for [u >= 0] and [u^2 = v] is
    in [[sl, sh] u] at 2^-255. *)
Lemma wide_q_atan :
  forall vl vh v, pair_ok vl -> pair_ok vh -> (pv vh <= 2 ^ 242 + 2 ^ 223)%Z ->
  IZR (pv vl) * bpow radix2 (-256) <= v <= IZR (pv vh) * bpow radix2 (-256) ->
  let '(sl, sh) := DyadicAtan.wide_q vl vh in
  pair_ok sl /\ pair_ok sh /\
  (0 <= pv sl <= 2 ^ 255 + 1)%Z /\ (0 <= pv sh <= 2 ^ 255 + 1)%Z /\
  (forall u, 0 <= u -> u * u = v ->
   IZR (pv sl) * bpow radix2 (-255) * u <= atan u <= IZR (pv sh) * bpow radix2 (-255) * u).
Proof.
intros vl vh v Pvl Pvh Hvh Hv. unfold DyadicAtan.wide_q.
pose proof (wide_q_correct vl vh v Pvl Pvh Hvh Hv) as H.
destruct (DyadicAtan.wide_q_high (fst vl) (fst vh + 1)) as (hl, hh).
destruct (DyadicAtan.wide_q_loop 4 vl vh hl hh) as (sl, sh).
destruct H as (Pl & Ph & Hl & Hh & _ & HA).
destruct (sub_pair_correct sl (0%Z, (2 ^ 69)%Z) Pl (pair_ok_low (2 ^ 69)%Z ltac:(lia))
            ltac:(rewrite pv_low; lia)) as [P V].
rewrite pv_low in V.
split; [exact P |]. split; [exact Ph |]. rewrite V. split; [lia |]. split; [lia |]. exact HA.
Qed.

(** ** [wide_small] *)

(** For [u] in [[ql, qh] 2^e] with [qh] at most 2^29 above [ql], and [ql +
    2^29] below 2^256, as [wide_quot] gives them
    ([AccAtan2Arith.wide_quot_correct]), [wide_small ql qh e] bounds [atan
    u] at 2^-190, below 2^183 + 2^165. *)
Lemma wide_small_correct :
  forall ql qh e lo hi u, pair_ok ql -> pair_ok qh -> (pv qh <= pv ql + 2 ^ 29 < 2 ^ 256)%Z ->
  IZR (pv ql) * bpow radix2 e <= u <= IZR (pv qh) * bpow radix2 e ->
  DyadicAtan.wide_small ql qh e = Some (lo, hi) ->
  pair_ok lo /\ pair_ok hi /\ (pv hi <= 2 ^ 183 + 2 ^ 165)%Z /\
  IZR (pv lo) * bpow radix2 (-190) <= atan u <= IZR (pv hi) * bpow radix2 (-190).
Proof.
intros ql qh e lo hi u Pql Pqh Dqh [Hu1 Hu2] H.
unfold DyadicAtan.wide_small in H.
destruct (checked_u 32 (-2 * e - 512)) as [s |] eqn:Es; [| discriminate H].
cbv beta iota zeta in H.
apply checked_u_range in Es. destruct Es as [Es Hs]. subst s.
set (s := (-2 * e - 512)%Z) in *.
(* [v] in [[vl, vh]] at 2^-256 *)
destruct (sqr_hi_correct ql Pql) as [Pml Vml].
assert (Dml : (pv (DyadicAtan.sqr_hi ql) * 2 ^ 256 <= pv ql * pv ql)%Z).
{ rewrite Vml. pose proof (Z.mul_div_le (pv ql * pv ql) (2 ^ 256) ltac:(lia)). lia. }
assert (Uml : (pv ql * pv ql < (pv (DyadicAtan.sqr_hi ql) + 1) * 2 ^ 256)%Z).
{ rewrite Vml. pose proof (Z.mul_succ_div_gt (pv ql * pv ql) (2 ^ 256) ltac:(lia)). lia. }
clear Vml.
destruct (shr_pair_dn _ s Pml ltac:(lia)) as (Pvl & Dvl & Uvl).
set (vl := DyadicAtan.shr_pair (DyadicAtan.sqr_hi ql) s false) in *.
set (ml := DyadicAtan.sqr_hi ql) in *.
pose proof (pv_nonneg ql Pql) as Nql. pose proof (pv_nonneg qh Pqh) as Nqh.
pose proof (pv_nonneg _ Pvl) as Nvl.
assert (Ns : (0 < 2 ^ s)%Z) by (apply Z.pow_pos_nonneg; lia).
(* [vl <= 2^256 - 2^30 - 2], as [ql <= 2^256 - 2^29 - 1], so that [vl + 2^30 + 1] is a pair *)
assert (Bvl : (pv vl + (4 * DyadicAtan.QUOT_ERR + 1) < 2 ^ 256)%Z).
{ assert (E1 : (pv vl * 1 <= pv vl * 2 ^ s)%Z) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (E2 : (pv vl * 2 ^ 256 <= pv ml * 2 ^ 256)%Z) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (E3 : (pv ql * pv ql <= (2 ^ 256 - 2 ^ 29 - 1) * (2 ^ 256 - 2 ^ 29 - 1))%Z)
    by (apply Z.mul_le_mono_nonneg; lia).
  unfold DyadicAtan.QUOT_ERR. lia. }
destruct (add_pair_correct vl (0%Z, (4 * DyadicAtan.QUOT_ERR + 1)%Z) Pvl
            (pair_ok_low (4 * DyadicAtan.QUOT_ERR + 1) ltac:(unfold DyadicAtan.QUOT_ERR; lia))
            ltac:(rewrite pv_low; exact Bvl)) as [Pvh Vvh].
rewrite pv_low in Vvh.
set (vh := DyadicAtan.add_pair vl (0%Z, (4 * DyadicAtan.QUOT_ERR + 1)%Z)) in *.
assert (OV : pair_ok DyadicAtan.WIDE_VMAX)
  by (unfold pair_ok, DyadicAtan.WIDE_VMAX; cbn [fst snd]; lia).
rewrite (pair_lt_correct _ _ OV Pvh) in H.
destruct (Z.ltb_spec (pv DyadicAtan.WIDE_VMAX) (pv vh)) as [V | V];
  [cbv beta iota in H; discriminate H |].
cbv beta iota in H.
assert (Hvh : (pv vh <= 2 ^ 242 + 2 ^ 223)%Z)
  by (change (pv DyadicAtan.WIDE_VMAX) with ((2 ^ 114 + 2 ^ 95) * 2 ^ 128 + 0)%Z in V; lia).
assert (Hl0 : 0 <= IZR (pv ql) * bpow radix2 e)
  by (apply Rmult_le_pos; [apply IZR_le; lia | apply bpow_ge_0]).
assert (Hu0 : 0 <= u) by lra.
(* [vl 2^(s + 256) <= ql^2] and [qh^2 <= vh 2^(s + 256)] *)
assert (Hdl : (pv vl * 2 ^ (s + 256) <= pv ql * pv ql)%Z).
{ rewrite Z.pow_add_r, Z.mul_assoc by lia.
  apply Z.le_trans with (pv ml * 2 ^ 256)%Z; [apply Z.mul_le_mono_nonneg_r; lia | exact Dml]. }
(* [ql^2 < (vl + 1) 2^(s + 256)], and [qh^2 <= (ql + 2^29)^2 = ql^2 + 2^30 (ql + 2^28)] *)
assert (Huh : (pv qh * pv qh <= pv vh * 2 ^ (s + 256))%Z).
{ rewrite Vvh, Z.pow_add_r by lia. unfold DyadicAtan.QUOT_ERR.
  assert (E0 : (pv qh * pv qh <= (pv ql + 2 ^ 29) * (pv ql + 2 ^ 29))%Z)
    by (apply Z.mul_le_mono_nonneg; lia).
  assert (E1 : ((pv ml + 1) * 2 ^ 256 <= (pv vl + 1) * 2 ^ s * 2 ^ 256)%Z)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (E2 : (1 * 2 ^ 256 <= 2 ^ s * 2 ^ 256)%Z) by (apply Z.mul_le_mono_nonneg_r; lia).
  replace ((pv ql + 2 ^ 29) * (pv ql + 2 ^ 29))%Z
    with (pv ql * pv ql + 2 ^ 30 * (pv ql + 2 ^ 28))%Z in E0 by ring.
  replace ((pv vl + (4 * 2 ^ 28 + 1)) * (2 ^ s * 2 ^ 256))%Z
    with ((pv vl + 1) * 2 ^ s * 2 ^ 256 + 2 ^ 30 * (2 ^ s * 2 ^ 256))%Z by ring.
  lia. }
assert (Hee : 0 <= bpow radix2 e * bpow radix2 e) by (apply Rmult_le_pos; apply bpow_ge_0).
assert (Hb : bpow radix2 (-256) = bpow radix2 (s + 256) * (bpow radix2 e * bpow radix2 e)).
{ rewrite <- !bpow_plus. f_equal. unfold s. lia. }
assert (Hv1 : IZR (pv vl) * bpow radix2 (-256) <= u * u).
{ rewrite Hb, <- Rmult_assoc, <- (pow2_R (s + 256)) by lia. rewrite <- mult_IZR.
  apply Rle_trans with (IZR (pv ql * pv ql) * (bpow radix2 e * bpow radix2 e)).
  - apply Rmult_le_compat_r; [exact Hee | apply IZR_le; exact Hdl].
  - rewrite mult_IZR.
    replace (IZR (pv ql) * IZR (pv ql) * (bpow radix2 e * bpow radix2 e))
      with ((IZR (pv ql) * bpow radix2 e) * (IZR (pv ql) * bpow radix2 e)) by ring.
    apply Rmult_le_compat; lra. }
assert (Hv2 : u * u <= IZR (pv vh) * bpow radix2 (-256)).
{ rewrite Hb, <- Rmult_assoc, <- (pow2_R (s + 256)) by lia. rewrite <- mult_IZR.
  apply Rle_trans with (IZR (pv qh * pv qh) * (bpow radix2 e * bpow radix2 e)).
  - rewrite mult_IZR.
    replace (IZR (pv qh) * IZR (pv qh) * (bpow radix2 e * bpow radix2 e))
      with ((IZR (pv qh) * bpow radix2 e) * (IZR (pv qh) * bpow radix2 e)) by ring.
    apply Rmult_le_compat; lra.
  - apply Rmult_le_compat_r; [exact Hee | apply IZR_le; exact Huh]. }
(* [atan u] in [[sl, sh] u] at 2^-255 *)
pose proof (wide_q_atan vl vh (u * u) Pvl Pvh Hvh (conj Hv1 Hv2)) as HQ.
destruct (DyadicAtan.wide_q vl vh) as (sl, sh).
cbv beta iota in H. destruct HQ as (Psl & Psh & Hsl & Hsh & HA).
destruct (HA u Hu0 eq_refl) as [HA1 HA2]. clear HA.
(* the shift to 2^-190 *)
destruct (checked_u 32 (-191 - e)) as [s' |] eqn:Es'; [| discriminate H].
apply checked_u_range in Es'. destruct Es' as [Es' Hs'].
cbv beta iota in H. apply some_eq, pair_equal_spec in H. destruct H as [<- <-].
destruct (mul_hi_dn ql sl Pql Psl) as [Pal Dal].
destruct (mul_hi_up qh sh Pqh Psh) as (Pah & Uah1 & Uah2).
destruct (shr_pair_dn _ s' Pal ltac:(lia)) as (Ok1 & Dn1 & _).
destruct (shr_pair_up _ s' Pah ltac:(lia)) as (Ok2 & Up1 & Up2).
set (L := DyadicAtan.shr_pair (DyadicAtan.mul_hi ql sl false) s' false) in *.
set (R := DyadicAtan.shr_pair (DyadicAtan.mul_hi qh sh true) s' true) in *.
set (al := DyadicAtan.mul_hi ql sl false) in *.
set (ah := DyadicAtan.mul_hi qh sh true) in *.
assert (Ns' : (0 < 2 ^ s')%Z) by (apply Z.pow_pos_nonneg; lia).
assert (DL : (pv L * 2 ^ (s' + 256) <= pv ql * pv sl)%Z).
{ rewrite Z.pow_add_r, Z.mul_assoc by lia.
  apply Z.le_trans with (pv al * 2 ^ 256)%Z; [apply Z.mul_le_mono_nonneg_r; lia | exact Dal]. }
assert (UR : (pv qh * pv sh <= pv R * 2 ^ (s' + 256))%Z).
{ rewrite Z.pow_add_r, Z.mul_assoc by lia.
  apply Z.le_trans with (pv ah * 2 ^ 256)%Z; [exact Uah1 | apply Z.mul_le_mono_nonneg_r; lia]. }
assert (HB : 0 <= bpow radix2 (-255)) by apply bpow_ge_0.
split; [exact Ok1 |]. split; [exact Ok2 |]. split; [| split].
- (* [(pv R - 1)^2 2^386 < vh sh^2] *)
  destruct (Z.le_gt_cases (pv R) 1) as [R1 | R1]; [lia |].
  assert (S0 : ((pv R - 1) * 2 ^ (s' + 256) < pv qh * pv sh)%Z).
  { rewrite Z.pow_add_r by lia.
    assert (((pv R - 1) * 2 ^ s' <= pv ah - 1)%Z) by lia.
    assert (((pv R - 1) * 2 ^ s' * 2 ^ 256 <= (pv ah - 1) * 2 ^ 256)%Z)
      by (apply Z.mul_le_mono_nonneg_r; lia).
    lia. }
  assert (P1 : (0 < 2 ^ (s' + 256))%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (S1 : ((pv R - 1) * 2 ^ (s' + 256) * ((pv R - 1) * 2 ^ (s' + 256)) <
                pv qh * pv sh * (pv qh * pv sh))%Z).
  { apply Z.mul_lt_mono_nonneg;
      [apply Z.mul_nonneg_nonneg; lia | exact S0 | apply Z.mul_nonneg_nonneg; lia | exact S0]. }
  assert (S2 : (pv qh * pv qh * (pv sh * pv sh) <= pv vh * 2 ^ (s + 256) * (pv sh * pv sh))%Z).
  { apply Z.mul_le_mono_nonneg_r; [apply Z.mul_nonneg_nonneg; lia | exact Huh]. }
  (* [2 (s' + 256) = (s + 256) + 386] *)
  assert (Es2 : (2 ^ (s' + 256) * 2 ^ (s' + 256) = 2 ^ (s + 256) * 2 ^ 386)%Z).
  { rewrite <- !Z.pow_add_r by lia. f_equal. unfold s. lia. }
  assert (P2 : (0 < 2 ^ (s + 256))%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (S3 : ((pv R - 1) * (pv R - 1) * 2 ^ 386 < pv vh * (pv sh * pv sh))%Z).
  { apply (Z.mul_lt_mono_pos_r (2 ^ (s + 256))); [exact P2 |].
    assert (Eq : ((pv R - 1) * (pv R - 1) * 2 ^ 386 * 2 ^ (s + 256) =
                  (pv R - 1) * 2 ^ (s' + 256) * ((pv R - 1) * 2 ^ (s' + 256)))%Z).
    { transitivity ((pv R - 1) * (pv R - 1) * (2 ^ (s' + 256) * 2 ^ (s' + 256)))%Z;
        [rewrite Es2; ring | ring]. }
    rewrite Eq.
    replace (pv vh * (pv sh * pv sh) * 2 ^ (s + 256))%Z
      with (pv vh * 2 ^ (s + 256) * (pv sh * pv sh))%Z by ring.
    replace (pv qh * pv sh * (pv qh * pv sh))%Z with (pv qh * pv qh * (pv sh * pv sh))%Z
      in S1 by ring.
    lia. }
  assert (S4 : (pv vh * (pv sh * pv sh) <= (2 ^ 242 + 2 ^ 223) * ((2 ^ 255 + 1) * (2 ^ 255 + 1)))%Z).
  { apply Z.mul_le_mono_nonneg; [apply pv_nonneg; exact Pvh | exact Hvh
      | apply Z.mul_nonneg_nonneg; lia |].
    apply Z.mul_le_mono_nonneg; lia. }
  assert (K : ((2 ^ 242 + 2 ^ 223) * ((2 ^ 255 + 1) * (2 ^ 255 + 1)) <=
               (2 ^ 183 + 2 ^ 164) * (2 ^ 183 + 2 ^ 164) * 2 ^ 386)%Z).
  { apply Z.leb_le. vm_compute. reflexivity. }
  destruct (Z.lt_ge_cases (pv R - 1) (2 ^ 183 + 2 ^ 164)) as [C | C]; [lia | exfalso].
  assert (C2 : ((2 ^ 183 + 2 ^ 164) * (2 ^ 183 + 2 ^ 164) <= (pv R - 1) * (pv R - 1))%Z)
    by (apply Z.mul_le_mono_nonneg; lia).
  assert (C3 : ((2 ^ 183 + 2 ^ 164) * (2 ^ 183 + 2 ^ 164) * 2 ^ 386 <=
                (pv R - 1) * (pv R - 1) * 2 ^ 386)%Z)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  lia.
- (* the lower bound *)
  replace (-190)%Z with ((s' + 256) + (e + -255))%Z by lia.
  eapply Rle_trans;
    [apply (z_scale_le (pv L) (pv ql * pv sl) (s' + 256) (e + -255)); [lia | exact DL] |].
  rewrite mult_IZR, bpow_plus.
  replace (IZR (pv ql) * IZR (pv sl) * (bpow radix2 e * bpow radix2 (-255)))
    with ((IZR (pv ql) * bpow radix2 e) * (IZR (pv sl) * bpow radix2 (-255))) by ring.
  assert (0 <= IZR (pv sl) * bpow radix2 (-255))
    by (apply Rmult_le_pos; [apply IZR_le; lia | exact HB]).
  apply Rle_trans with (u * (IZR (pv sl) * bpow radix2 (-255))); [| lra].
  apply Rmult_le_compat_r; lra.
- (* the upper bound *)
  replace (-190)%Z with ((s' + 256) + (e + -255))%Z by lia.
  eapply Rle_trans;
    [| apply (z_scale_ge (pv R) (pv qh * pv sh) (s' + 256) (e + -255)); [lia | exact UR]].
  rewrite mult_IZR, bpow_plus.
  replace (IZR (pv qh) * IZR (pv sh) * (bpow radix2 e * bpow radix2 (-255)))
    with ((IZR (pv qh) * bpow radix2 e) * (IZR (pv sh) * bpow radix2 (-255))) by ring.
  assert (0 <= IZR (pv sh) * bpow radix2 (-255))
    by (apply Rmult_le_pos; [apply IZR_le; lia | exact HB]).
  apply Rle_trans with (u * (IZR (pv sh) * bpow radix2 (-255))); [lra |].
  apply Rmult_le_compat_r; lra.
Qed.
