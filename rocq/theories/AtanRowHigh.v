(** * The rows 3 to 128 of stage 0 of atan2

    [atan_row_at_high]: the error of the pair for these rows. The
    coefficients are not literals, as they are in [AtanRowLow.v], but
    variables in ranges, which one check of the table proves for all rows
    ([rows_rng_true]). Gappa bounds the round-off once for the rows 3 to 16
    ([row_mid_gappa]) and once for the rows 17 to 128 ([row_high_gappa]).
    [AtanRowLow.atan_row_at_err] gives the error from that, and
    [row_budget] makes it relative to atan.

    The bounds of a group are absolute, so its error relative to atan is
    largest where [i / 128 + h] is least, in its first row: at most 0.73 of
    [AtanRowSpec.row_err] in the rows 3 to 16, and 0.69 in the rows 17 to
    128. *)

From Stdlib Require Import ZArith Reals Lra Lia List Bool.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Gappa Require Import Gappa_tactic.
From Fushimi Require Import Model TwoSum FastExpTables FastAtanIdent AtanRowSpec AtanRowTaylor
  AtanRowLow.

Import ListNotations.

(* As in [FastAsinPolyGappa.v]: coq-gappa names paths that Rocq 9 renamed,
   and the build turns that warning into an error. *)
Set Warnings "-deprecated-dirpath-Coq".

Open Scope R_scope.

(** Powers of 2 as numerals, for [lra]. *)
Local Ltac num := cbn [bpow radix_val radix2 Z.opp] in *.

(** ** The ranges of the coefficients *)

(** [(lo, hi, e)] is the range from [lo 2^e] to [hi 2^e]. *)
Local Definition in_rng (r : Z * Z * Z) (x : R) : Prop :=
  let '(lo, hi, e) := r in IZR lo * bpow radix2 e <= x <= IZR hi * bpow radix2 e.

(** The ranges of [k(0)] to [k(10)] in the rows 3 to 16, and 17 to 128 *)
Local Definition mid_rng : list (Z * Z * Z) :=
  [(23, 128, -10); (-1, 1, -57); (1008, 1024, -10); (-1, 1, -54); (-125, -23, -10);
   (-341, -310, -10); (23, 119, -10); (160, 204, -10); (-111, -23, -10); (-145, -89, -10);
   (23, 101, -10)]%Z.

Local Definition high_rng : list (Z * Z * Z) :=
  [(135, 805, -10); (-1, 1, -54); (512, 1007, -10); (-1, 1, -54); (-333, -131, -10);
   (-307, 86, -10); (0, 200, -10); (-87, 155, -10); (-143, 31, -10); (-83, 78, -10);
   (-36, 112, -10)]%Z.

(** The coefficients [k] are in the ranges [g]. *)
Local Definition row_rng (g : list (Z * Z * Z)) (k : nat -> R) : Prop :=
  forall j, (j <= 10)%nat -> in_rng (nth j g (0, 0, 0)%Z) (k j).

Local Definition rng_okb (r : Z * Z * Z) (x : f64) : bool :=
  let '(lo, hi, e) := r in
  match fix_of 160 x with
  | Some K => ((-160 <=? e) && (lo * 2 ^ (e + 160) <=? K) && (K <=? hi * 2 ^ (e + 160)))%Z
  | None => false
  end.

(** The [n] rows from the row [i] on are in the ranges [g]. *)
Local Definition rows_rng_okb (g : list (Z * Z * Z)) (i n : nat) : bool :=
  forallb (fun i => forallb (fun j =>
    rng_okb (nth j g (0, 0, 0)%Z) (DyadicAtan.atan_row_coef (Z.of_nat i) j)) (seq 0 11)) (seq i n).

(** The check of all rows ([vm_compute], at [Qed] only) *)
Local Lemma rows_rng_true : rows_rng_okb mid_rng 3 14 && rows_rng_okb high_rng 17 112 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Local Lemma rng_correct :
  forall r x, rng_okb r x = true -> is_finite x = true /\ in_rng r (B2R x).
Proof.
intros [[lo hi] e] x H. unfold rng_okb in H.
destruct (fix_of 160 x) as [K|] eqn:EK; [|discriminate H].
apply fix_of_correct in EK as [F ->]. split; [exact F |].
rewrite !andb_true_iff in H. destruct H as [[He H1] H2].
apply Z.leb_le in He. apply Z.leb_le, IZR_le in H1. apply Z.leb_le, IZR_le in H2.
rewrite mult_IZR in H1, H2. change 2%Z with (radix_val radix2) in H1, H2.
rewrite IZR_Zpower in H1, H2 by lia.
assert (E : bpow radix2 e = bpow radix2 (e + 160) * bpow radix2 (- (160)))
  by (rewrite <- bpow_plus; f_equal; ring).
pose proof (bpow_ge_0 radix2 (- (160))) as P.
unfold in_rng. rewrite E, <- !Rmult_assoc. split; apply Rmult_le_compat_r; assumption.
Qed.

Local Lemma rows_rng_correct :
  forall g i n, rows_rng_okb g i n = true ->
  forall l, (Z.of_nat i <= l < Z.of_nat i + Z.of_nat n)%Z ->
  (forall j, (j <= 10)%nat -> is_finite (DyadicAtan.atan_row_coef l j) = true) /\
  row_rng g (row_k l).
Proof.
intros g i n H l Hl. unfold rows_rng_okb in H. rewrite forallb_forall in H.
specialize (H (Z.to_nat l) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in H by lia.
rewrite forallb_forall in H.
split; intros j Hj; apply (rng_correct (nth j g (0, 0, 0)%Z)), H, in_seq; lia.
Qed.

(** [rngs H] turns [H : row_rng g k], for a literal [g], into the range of
    each coefficient. *)
Local Ltac rngs H :=
  let r j := let K := fresh "K" in
    pose proof (H j ltac:(lia)) as K; cbn [nth in_rng mid_rng high_rng] in K in
  r 0%nat; r 1%nat; r 2%nat; r 3%nat; r 4%nat; r 5%nat; r 6%nat; r 7%nat; r 8%nat; r 9%nat;
  r 10%nat; clear H.

(** What [AtanRowLow.atan_row_at_err] asks of the coefficients *)
Local Lemma row_rng_coef :
  forall i g, g = mid_rng \/ g = high_rng ->
  (forall j, (j <= 10)%nat -> is_finite (DyadicAtan.atan_row_coef i j) = true) ->
  row_rng g (row_k i) -> row_coef_ok i /\ Rabs (row_k i 3) <= bpow radix2 (-53).
Proof.
intros i g Hg HF HR.
assert (B : (forall j, (j <= 10)%nat -> Rabs (row_k i j) <= 1) /\ / 2 <= row_k i 2 /\
  Rabs (row_k i 3) <= bpow radix2 (-53)).
{ destruct Hg as [-> | ->]; rngs HR; num;
    (split; [| split; [lra | apply Rabs_le; lra]]);
    intros j Hj; (do 11 (destruct j as [|j]; [apply Rabs_le; lra |])); lia. }
destruct B as (B1 & B2 & B3).
split; [split | exact B3].
- intros j Hj. split; [exact (HF j Hj) | exact (B1 j Hj)].
- apply Rle_trans with (1 := B2), Rle_abs.
Qed.

(** ** The round-off *)

(** What Gappa reads: the steps of a row, their exact twin, and the
    coefficients as variables. *)
Local Ltac row_gappa k H :=
  rngs H; unfold row_low_rn, row_tail_rn, row_low, row_tail;
  generalize dependent (k 0%nat); generalize dependent (k 1%nat);
  generalize dependent (k 2%nat); generalize dependent (k 3%nat);
  generalize dependent (k 4%nat); generalize dependent (k 5%nat);
  generalize dependent (k 6%nat); generalize dependent (k 7%nat);
  generalize dependent (k 8%nat); generalize dependent (k 9%nat);
  generalize dependent (k 10%nat); intros; gappa.

(** The rows 3 to 16: 2^-69.996. *)
Local Lemma row_mid_gappa :
  forall k h ql e e1, row_rng mid_rng k ->
  Rabs h <= bpow radix2 (-8) -> Rabs ql <= 17 * bpow radix2 (-59) ->
  Rabs e <= bpow radix2 (-56) -> Rabs e1 <= bpow radix2 (-62) ->
  Rabs (RN (e + RN (k 1%nat + row_low_rn k e1 h ql)) -
        (e + (k 1%nat + row_low k e1 h ql))) <= 1027 * bpow radix2 (-80).
Proof. intros k h ql e e1 HR H Hq He He1. row_gappa k HR. Qed.

Local Lemma row_mid_size :
  forall k h ql e e1, row_rng mid_rng k ->
  Rabs h <= bpow radix2 (-8) -> Rabs ql <= 17 * bpow radix2 (-59) ->
  Rabs e <= bpow radix2 (-56) -> Rabs e1 <= bpow radix2 (-62) ->
  Rabs (RN (e + RN (k 1%nat + row_low_rn k e1 h ql))) <= bpow radix2 (-16).
Proof. intros k h ql e e1 HR H Hq He He1. row_gappa k HR. Qed.

(** The rows 17 to 128: 2^-67.999. *)
Local Lemma row_high_gappa :
  forall k h ql e e1, row_rng high_rng k ->
  Rabs h <= bpow radix2 (-8) -> Rabs ql <= 129 * bpow radix2 (-59) ->
  Rabs e <= bpow radix2 (-54) -> Rabs e1 <= bpow radix2 (-62) ->
  Rabs (RN (e + RN (k 1%nat + row_low_rn k e1 h ql)) -
        (e + (k 1%nat + row_low k e1 h ql))) <= 1025 * bpow radix2 (-78).
Proof. intros k h ql e e1 HR H Hq He He1. row_gappa k HR. Qed.

Local Lemma row_high_size :
  forall k h ql e e1, row_rng high_rng k ->
  Rabs h <= bpow radix2 (-8) -> Rabs ql <= 129 * bpow radix2 (-59) ->
  Rabs e <= bpow radix2 (-54) -> Rabs e1 <= bpow radix2 (-62) ->
  Rabs (RN (e + RN (k 1%nat + row_low_rn k e1 h ql))) <= bpow radix2 (-16).
Proof. intros k h ql e e1 HR H Hq He He1. row_gappa k HR. Qed.

(** The first product and the first sum *)
Local Lemma row_mid_sum :
  forall k h, row_rng mid_rng k -> Rabs h <= bpow radix2 (-8) ->
  Rabs (row_p1 k h) <= bpow radix2 (-8) /\ Rabs (row_e1 k h) <= bpow radix2 (-62) /\
  Rabs (row_e k h) <= bpow radix2 (-56) /\ bpow radix2 (-16) <= row_s k h.
Proof.
intros k h HR H. unfold row_e, row_s, row_e1, row_p1. repeat split; row_gappa k HR.
Qed.

Local Lemma row_high_sum :
  forall k h, row_rng high_rng k -> Rabs h <= bpow radix2 (-8) ->
  Rabs (row_p1 k h) <= bpow radix2 (-8) /\ Rabs (row_e1 k h) <= bpow radix2 (-62) /\
  Rabs (row_e k h) <= bpow radix2 (-54) /\ bpow radix2 (-16) <= row_s k h.
Proof.
intros k h HR H. unfold row_e, row_s, row_e1, row_p1. repeat split; row_gappa k HR.
Qed.

(** ** The error relative to atan *)

(** The error of [atan_row_at_err] for a round-off [B], where [atan z >= a z]:
    what is left to show is linear in [z]. *)
Local Lemma row_budget :
  forall c h ql k3 B a z, z = c + h -> 0 <= c -> Rabs h <= / 256 -> 0 <= z ->
  Rabs ql <= (1 + bpow radix2 (-50)) * bpow radix2 (-52) * z -> Rabs k3 <= bpow radix2 (-53) ->
  a <= 1 - z ^ 2 / 3 ->
  B + (bpow radix2 (-103) + bpow radix2 (-53) * ((z + / 256) * / 65536 + bpow radix2 (-24))
       + 7 / 45 * bpow radix2 (-72)
       + (1 + bpow radix2 (-50)) * bpow radix2 (-52) * z *
         (129 * bpow radix2 (-23) + bpow radix2 (-53)))
    <= (row_err - bpow radix2 (-90)) * (a * z) ->
  B + (bpow radix2 (-103) + bpow radix2 (-53) * (Rabs c * h ^ 2 + Rabs h ^ 3)
       + 7 / 45 * Rabs h ^ 9 + Rabs ql * (129 * bpow radix2 (-23) + Rabs k3))
    <= (row_err - bpow radix2 (-90)) * atan z.
Proof.
intros c h ql k3 B a z Ez Hc Hh Hz Hq H3 Ha HB.
pose proof (Rabs_le_inv _ _ Hh) as Ih.
rewrite <- (pow2_abs h), (Rabs_pos_eq c) by exact Hc.
set (H := Rabs h) in *. assert (H0 : 0 <= H) by apply Rabs_pos.
assert (P2 : H ^ 2 <= / 65536)
  by (replace (/ 65536) with ((/ 256) ^ 2) by field; apply pow_incr; lra).
assert (P3 : H ^ 3 <= bpow radix2 (-24))
  by (replace (bpow radix2 (-24)) with ((/ 256) ^ 3) by (num; lra); apply pow_incr; lra).
assert (P9 : H ^ 9 <= bpow radix2 (-72))
  by (replace (bpow radix2 (-72)) with ((/ 256) ^ 9) by (num; lra); apply pow_incr; lra).
assert (T1 : c * H ^ 2 <= (z + / 256) * / 65536)
  by (apply Rmult_le_compat; [exact Hc | apply pow_le; exact H0 | lra | exact P2]).
assert (T4 : Rabs ql * (129 * bpow radix2 (-23) + Rabs k3) <=
  (1 + bpow radix2 (-50)) * bpow radix2 (-52) * z * (129 * bpow radix2 (-23) + bpow radix2 (-53))).
{ apply Rmult_le_compat; [apply Rabs_pos | | exact Hq | lra].
  pose proof (Rabs_pos k3). pose proof (bpow_ge_0 radix2 (-23)). lra. }
assert (T : bpow radix2 (-53) * (c * H ^ 2 + H ^ 3) <=
  bpow radix2 (-53) * ((z + / 256) * / 65536 + bpow radix2 (-24)))
  by (apply Rmult_le_compat_l; [apply bpow_ge_0 | lra]).
(* [atan z >= z - z^3 / 3 >= a z]. *)
assert (A : a * z <= atan z).
{ pose proof (atan_cubic z Hz) as [_ A].
  apply (Rmult_le_compat_r z _ _ Hz) in Ha.
  replace ((1 - z ^ 2 / 3) * z) with (z - z ^ 3 / 3) in Ha by field. lra. }
apply Rle_trans with ((row_err - bpow radix2 (-90)) * (a * z)); [lra |].
apply Rmult_le_compat_l; [unfold row_err; num; lra | exact A].
Qed.

(** ** The rows of a group *)

(** The rows with coefficients in the ranges [g], if [z = i / 128 + h] is
    in [[z0, z1]]: [Q] bounds [ql], [E] bounds [e], and [B] the round-off. *)
Local Lemma row_group :
  forall g z0 z1 Q E B a, g = mid_rng \/ g = high_rng ->
  0 <= z0 -> z1 <= 257 / 256 -> (1 + bpow radix2 (-50)) * bpow radix2 (-52) * z1 <= Q ->
  (forall k h, row_rng g k -> Rabs h <= bpow radix2 (-8) ->
    Rabs (row_p1 k h) <= bpow radix2 (-8) /\ Rabs (row_e1 k h) <= bpow radix2 (-62) /\
    Rabs (row_e k h) <= E /\ bpow radix2 (-16) <= row_s k h) ->
  (forall k h ql e e1, row_rng g k -> Rabs h <= bpow radix2 (-8) -> Rabs ql <= Q ->
    Rabs e <= E -> Rabs e1 <= bpow radix2 (-62) ->
    Rabs (RN (e + RN (k 1%nat + row_low_rn k e1 h ql))) <= bpow radix2 (-16)) ->
  (forall k h ql e e1, row_rng g k -> Rabs h <= bpow radix2 (-8) -> Rabs ql <= Q ->
    Rabs e <= E -> Rabs e1 <= bpow radix2 (-62) ->
    Rabs (RN (e + RN (k 1%nat + row_low_rn k e1 h ql)) - (e + (k 1%nat + row_low k e1 h ql)))
      <= B) ->
  a <= 1 - z1 ^ 2 / 3 ->
  (forall z, z0 <= z <= z1 ->
    B + (bpow radix2 (-103) + bpow radix2 (-53) * ((z + / 256) * / 65536 + bpow radix2 (-24))
         + 7 / 45 * bpow radix2 (-72)
         + (1 + bpow radix2 (-50)) * bpow radix2 (-52) * z *
           (129 * bpow radix2 (-23) + bpow radix2 (-53)))
      <= (row_err - bpow radix2 (-90)) * (a * z)) ->
  forall fma i h ql rh rl, i <> 0%Z -> 0 <= IZR i / 128 ->
  z0 + / 256 <= IZR i / 128 <= z1 - / 256 ->
  (forall j, (j <= 10)%nat -> is_finite (DyadicAtan.atan_row_coef i j) = true) ->
  row_rng g (row_k i) -> row_table_ok i ->
  row_pre i h ql -> atan_row_at fma i h ql = (rh, rl) -> row_post i h ql rh rl.
Proof.
intros g z0 z1 Q E B a Hg Z0 Z1 HQ Sum Size Err Ha Bud
  fma i h ql rh rl Hi Hc Iz HF HR HT (Fh & Fq & Hh & _ & P1 & Hq) Ex.
destruct (row_rng_coef i g Hg HF HR) as (HK & H3).
pose proof (Rabs_le_inv _ _ Hh) as Ih.
assert (Hz : z0 <= IZR i / 128 + B2R h <= z1) by lra.
assert (Hh' : Rabs (B2R h) <= bpow radix2 (-8)) by (num; lra).
assert (Hq' : Rabs (B2R ql) <= Q).
{ apply Rle_trans with (1 := Hq), Rle_trans with (2 := HQ).
  apply Rmult_le_compat_l; [num; lra | apply Hz]. }
assert (Hq2 : Rabs (B2R ql) <= bpow radix2 (-51)).
{ apply Rle_trans with (1 := Hq).
  apply Rle_trans with ((1 + bpow radix2 (-50)) * bpow radix2 (-52) * (257 / 256));
    [apply Rmult_le_compat_l; [num; lra | lra] | num; lra]. }
destruct (Sum _ _ HR Hh') as (S1 & S2 & S3 & S4).
(* [|p1| <= 2^-8 <= k(0)] and [|v| <= 2^-16 <= s]. *)
assert (K0 : bpow radix2 (-8) <= row_k i 0)
  by (destruct Hg as [-> | ->]; pose proof (HR 0%nat ltac:(lia)) as K;
      cbn [nth in_rng mid_rng high_rng] in K; num; lra).
assert (R1 : Rabs (row_p1 (row_k i) (B2R h)) <= Rabs (row_k i 0))
  by (apply Rle_trans with (1 := S1), Rle_trans with (1 := K0), Rle_abs).
assert (R2 : Rabs (row_v (row_k i) (B2R h) (B2R ql)) <= Rabs (row_s (row_k i) (B2R h)))
  by (apply Rle_trans with (1 := Size _ _ _ _ _ HR Hh' Hq' S3 S2);
      apply Rle_trans with (1 := S4), Rle_abs).
destruct (atan_row_at_err fma i h ql rh rl B HT HK Fh Fq Hh Hq2 (P1 Hi) (or_introl R1)
  (or_introl R2) (Err _ _ _ _ _ HR Hh' Hq' S3 S2) Ex) as (F1 & F2 & E1 & HE).
split; [exact F1 | split; [exact F2 | split; [exact E1 |]]].
apply Rle_trans with (1 := HE).
apply row_budget with (a := a);
  [reflexivity | exact Hc | exact Hh | lra | exact Hq | exact H3 | | exact (Bud _ Hz)].
apply Rle_trans with (1 := Ha).
assert ((IZR i / 128 + B2R h) ^ 2 <= z1 ^ 2) by (apply pow_incr; lra). lra.
Qed.

(** ** The rows 3 to 128 *)

Lemma atan_row_at_high :
  forall fma i h ql rh rl, (3 <= i <= 128)%Z -> row_table_ok i ->
  row_pre i h ql -> atan_row_at fma i h ql = (rh, rl) -> row_post i h ql rh rl.
Proof.
intros fma i h ql rh rl Hi HT HP Ex.
destruct (andb_prop _ _ rows_rng_true) as [Mid High].
destruct (Z_le_gt_dec i 16) as [H|H].
- (* 3 to 16: [z] is from 5/256 to 33/256. *)
  destruct (rows_rng_correct _ _ _ Mid i ltac:(lia)) as [HF HR].
  assert (I : 3 <= IZR i <= 16) by (split; apply IZR_le; lia).
  refine (row_group mid_rng (5 / 256) (33 / 256) _ _ _ (99 / 100) (or_introl eq_refl) _ _ _
    row_mid_sum row_mid_size row_mid_gappa _ _ fma i h ql rh rl _ _ _ HF HR HT HP Ex);
    [lra | lra | num; lra | lra | | lia | lra | lra].
  intros z Hz. unfold row_err. num. lra.
- (* 17 to 128: [z] is from 33/256 to 257/256. *)
  destruct (rows_rng_correct _ _ _ High i ltac:(lia)) as [HF HR].
  assert (I : 17 <= IZR i <= 128) by (split; apply IZR_le; lia).
  refine (row_group high_rng (33 / 256) (257 / 256) _ _ _ (65 / 100) (or_intror eq_refl) _ _ _
    row_high_sum row_high_size row_high_gappa _ _ fma i h ql rh rl _ _ _ HF HR HT HP Ex);
    [lra | lra | num; lra | lra | | lia | lra | lra].
  intros z Hz. unfold row_err. num. lra.
Qed.
