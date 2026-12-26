(** * The table of stage 0 of atan2

    [atan_row_table_ok]: each row of [DyadicAtan.ATAN_ROW_TABLE] is as close
    to what it stands for as [AtanRowSpec.row_table_ok] says.

    One [vm_compute] on integers checks all 129 rows ([rows_okb_true]). An
    entry of the table is an integer times [2^-160] ([FastExpTables.fix_of]).
    With [c = i / 128] and [D = 128^2 + i^2], the Taylor coefficient
    [row_b c n] is [B 128^(n+2) / D^(n+1)] for an integer [B] that the
    recurrence of [row_b2] gives ([row_B], [row_b_int]), so each comparison
    is one of integers.

    For [k0 + k1] the check carries bounds of [2^160 atan(i / 128)] from
    row to row: atan((i + 1) / 128) - atan(i / 128) is atan(128 / (128^2 + i
    (i + 1))) ([atan_step]), whose argument is at most 1/128, so that 8 and 9
    terms of the series bound it within [2^-123]
    ([FastAtanTables.az_atan_bounds]). *)

From Stdlib Require Import ZArith Reals Lra Lia List Bool.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model FastExpTables FastAtanTables AtanRowSpec.

Import ListNotations.

Open Scope R_scope.

Local Lemma art_pow2 : forall e, (0 <= e)%Z -> IZR (2 ^ e) = bpow radix2 e.
Proof. intros e He. rewrite <- IZR_Zpower by exact He. reflexivity. Qed.

(** ** The Taylor coefficients in integers *)

(** [128^2 (1 + (i / 128)^2)] *)
Local Definition row_D (i : Z) : Z := (16384 + i * i)%Z.

(** The numerators of the coefficients [n] and [n + 1] *)
Local Fixpoint row_B2 (i : Z) (n : nat) : Z * Z :=
  match n with
  | O => (1, - (2 * i))%Z
  | S n => let '(a, b) := row_B2 i n in (b, - (2 * i * b + row_D i * a))%Z
  end.

Local Definition row_B (i : Z) (n : nat) : Z := fst (row_B2 i n).

Local Lemma row_D_pos : forall i, 0 < IZR (row_D i).
Proof. intros i. apply IZR_lt. unfold row_D. nia. Qed.

Local Lemma row_b2_int :
  forall i n,
  row_b2 (IZR i / 128) n =
  (IZR (fst (row_B2 i n)) * 128 ^ (n + 2) / IZR (row_D i) ^ (n + 1),
   IZR (snd (row_B2 i n)) * 128 ^ (n + 3) / IZR (row_D i) ^ (n + 2)).
Proof.
intros i n. pose proof (row_D_pos i) as HD.
assert (E : 1 + IZR i / 128 * (IZR i / 128) = IZR (row_D i) / 16384).
{ unfold row_D. rewrite plus_IZR, mult_IZR. field. }
induction n as [|n IH].
- cbn [row_b2 row_B2 fst snd]. rewrite E, opp_IZR, mult_IZR.
  f_equal; cbn [Nat.add pow]; field; lra.
- cbn [row_b2 row_B2]. rewrite IH. destruct (row_B2 i n) as [a b]. cbn [fst snd].
  rewrite E, opp_IZR, plus_IZR, !mult_IZR.
  assert (HP : IZR (row_D i) ^ n <> 0) by (apply pow_nonzero; lra).
  f_equal; cbn [Nat.add]; rewrite ?Nat.add_succ_r, ?Nat.add_0_r; cbn [pow]; field; split; lra.
Qed.

Local Lemma row_b_int :
  forall i n,
  row_b (IZR i / 128) n = IZR (row_B i n) * 128 ^ (n + 2) / IZR (row_D i) ^ (n + 1).
Proof. intros i n. unfold row_b. rewrite row_b2_int. reflexivity. Qed.

(** ** The check of a row *)

(** [k(j)] of the row [i] times [2^160] *)
Local Definition row_fix (i : Z) (j : nat) : option Z :=
  fix_of 160 (DyadicAtan.atan_row_coef i j).

(** [K 2^-160] is within [2^-53 E / q 2^-160] of [X / q]. *)
Local Definition near_okb (K X q E : Z) : bool :=
  (2 ^ 53 * Z.abs (K * q - 2 ^ 160 * X) <=? E)%Z.

(** The entry [n + 3], for [row_b c n / (n + 1)] *)
Local Definition col_okb (i : Z) (n : nat) : bool :=
  let X := (row_B i n * 128 ^ Z.of_nat (n + 2))%Z in
  match row_fix i (n + 3) with
  | Some K =>
      near_okb K X (row_D i ^ Z.of_nat (n + 1) * Z.of_nat (n + 1)) (2 ^ 160 * Z.abs X)
  | None => false
  end.

(** The row [i], for [lo <= 2^160 atan (i / 128) <= hi] *)
Local Definition row_okb (i lo hi : Z) : bool :=
  match row_fix i 0, row_fix i 1, row_fix i 2, row_fix i 3 with
  | Some k0, Some k1, Some k2, Some k3 =>
      (hi - 2 ^ 56 <=? k0 + k1)%Z && (k0 + k1 <=? lo + 2 ^ 56)%Z &&
      near_okb (k2 + k3) 16384 (row_D i) (2 ^ 109 * row_D i) &&
      forallb (col_okb i) (seq 1 7) &&
      (5 * (128 ^ 8 * (Z.abs (2 * i * row_B i 7 + row_D i * row_B i 6) +
                       Z.abs (128 * row_B i 7))) <=? 7 * row_D i ^ 8)%Z
  | _, _, _, _ => false
  end.

Local Lemma row_fix_correct :
  forall i j K, row_fix i j = Some K ->
  is_finite (DyadicAtan.atan_row_coef i j) = true /\ row_k i j = IZR K * bpow radix2 (-160).
Proof. intros i j K H. exact (fix_of_correct 160 _ K H). Qed.

Local Lemma near_correct :
  forall K X q E, 0 < IZR q -> near_okb K X q E = true ->
  Rabs (IZR K * bpow radix2 (-160) - IZR X / IZR q)
    <= bpow radix2 (-53) * (IZR E * bpow radix2 (-160) / IZR q).
Proof.
intros K X q E Hq H. unfold near_okb in H. apply Z.leb_le, IZR_le in H.
rewrite mult_IZR, abs_IZR, minus_IZR, !mult_IZR, !art_pow2 in H by lia.
assert (H160 : bpow radix2 160 * bpow radix2 (-160) = 1) by (rewrite <- bpow_plus; reflexivity).
assert (H53 : bpow radix2 53 * bpow radix2 (-53) = 1) by (rewrite <- bpow_plus; reflexivity).
pose proof (bpow_gt_0 radix2 (-160)) as P160. pose proof (bpow_gt_0 radix2 (-53)) as P53.
set (p := bpow radix2 (-160)) in *. set (r := bpow radix2 (-53)) in *.
set (Y := IZR K * IZR q - bpow radix2 160 * IZR X) in *.
assert (Hw : 0 < p / IZR q) by (apply Rdiv_lt_0_compat; assumption).
replace (IZR K * p - IZR X / IZR q) with (Y * (p / IZR q)).
2:{ unfold Y. replace (IZR X / IZR q) with (bpow radix2 160 * p * (IZR X / IZR q))
      by (rewrite H160; ring). field. lra. }
rewrite Rabs_mult, (Rabs_pos_eq (p / IZR q)) by lra.
replace (r * (IZR E * p / IZR q)) with (r * IZR E * (p / IZR q)) by (field; lra).
apply Rmult_le_compat_r; [lra|].
apply (Rmult_le_compat_l r) in H; [|lra].
replace (r * (bpow radix2 53 * Rabs Y)) with (bpow radix2 53 * r * Rabs Y) in H by ring.
rewrite H53, Rmult_1_l in H. exact H.
Qed.

Local Lemma col_correct :
  forall i n, col_okb i n = true ->
  is_finite (DyadicAtan.atan_row_coef i (n + 3)) = true /\
  Rabs (row_k i (n + 3) - row_b (IZR i / 128) n / INR (n + 1))
    <= bpow radix2 (-53) * Rabs (row_b (IZR i / 128) n / INR (n + 1)).
Proof.
intros i n H. unfold col_okb in H. cbv zeta in H.
destruct (row_fix i (n + 3)) as [K|] eqn:EK; [|discriminate H].
apply row_fix_correct in EK as [HF ->]. split; [exact HF|].
pose proof (row_D_pos i) as HD.
assert (HP : 0 < IZR (row_D i) ^ (n + 1)) by (apply pow_lt; exact HD).
assert (HN : 0 < INR (n + 1)) by (apply lt_0_INR; lia).
set (X := (row_B i n * 128 ^ Z.of_nat (n + 2))%Z) in H.
assert (Eq : IZR (row_D i ^ Z.of_nat (n + 1) * Z.of_nat (n + 1)) =
             IZR (row_D i) ^ (n + 1) * INR (n + 1))
  by (rewrite mult_IZR, <- pow_IZR, <- INR_IZR_INZ; reflexivity).
assert (Hq : 0 < IZR (row_D i) ^ (n + 1) * INR (n + 1)) by (apply Rmult_lt_0_compat; assumption).
assert (Eb : row_b (IZR i / 128) n / INR (n + 1) =
             IZR X / (IZR (row_D i) ^ (n + 1) * INR (n + 1))).
{ rewrite row_b_int. unfold X. rewrite mult_IZR, <- pow_IZR. field. split; lra. }
apply near_correct in H; [|rewrite Eq; exact Hq].
rewrite Eq in H. rewrite Eb.
unfold Rdiv at 2. rewrite Rabs_mult, (Rabs_pos_eq (/ _))
  by (apply Rlt_le, Rinv_0_lt_compat; exact Hq).
replace (IZR (2 ^ 160 * Z.abs X) * bpow radix2 (-160)) with (Rabs (IZR X)) in H; [exact H|].
rewrite mult_IZR, abs_IZR, art_pow2 by lia.
replace (bpow radix2 160 * Rabs (IZR X) * bpow radix2 (-160))
  with (bpow radix2 160 * bpow radix2 (-160) * Rabs (IZR X)) by ring.
rewrite <- bpow_plus. change (bpow radix2 (160 + -160)) with 1. ring.
Qed.

Local Lemma row_correct :
  forall i lo hi, row_okb i lo hi = true ->
  IZR lo * bpow radix2 (-160) <= atan (IZR i / 128) <= IZR hi * bpow radix2 (-160) ->
  row_table_ok i.
Proof.
intros i lo hi H [L U]. unfold row_okb in H.
destruct (row_fix i 0) as [k0|] eqn:E0; [|discriminate H].
destruct (row_fix i 1) as [k1|] eqn:E1; [|discriminate H].
destruct (row_fix i 2) as [k2|] eqn:E2; [|discriminate H].
destruct (row_fix i 3) as [k3|] eqn:E3; [|discriminate H].
apply row_fix_correct in E0 as [F0 R0]. apply row_fix_correct in E1 as [F1 R1].
apply row_fix_correct in E2 as [F2 R2]. apply row_fix_correct in E3 as [F3 R3].
rewrite !andb_true_iff in H. destruct H as [[[[H1 H2] H3] H4] H5].
rewrite forallb_forall in H4.
assert (HC : forall n, (1 <= n <= 7)%nat -> col_okb i n = true)
  by (intros n Hn; apply H4, in_seq; lia).
pose proof (row_D_pos i) as HD.
unfold row_table_ok. cbv zeta.
split; [|split; [|split; [|split]]].
- (* finite *)
  intros j Hj.
  destruct j as [|[|[|[|j]]]]; [exact F0 | exact F1 | exact F2 | exact F3 |].
  replace (S (S (S (S j)))) with (S j + 3)%nat by lia.
  apply col_correct, HC. lia.
- (* [k0 + k1] *)
  apply Z.leb_le, IZR_le in H1. apply Z.leb_le, IZR_le in H2.
  rewrite minus_IZR, plus_IZR, art_pow2 in H1 by lia.
  rewrite !plus_IZR, art_pow2 in H2 by lia.
  assert (E : bpow radix2 (-104) = bpow radix2 56 * bpow radix2 (-160))
    by (rewrite <- bpow_plus; reflexivity).
  pose proof (bpow_ge_0 radix2 (-160)) as HP.
  apply (Rmult_le_compat_r _ _ _ HP) in H1. apply (Rmult_le_compat_r _ _ _ HP) in H2.
  rewrite R0, R1, E. apply Rabs_le. split; lra.
- (* [k2 + k3] *)
  apply near_correct in H3; [|exact HD].
  rewrite plus_IZR in H3.
  rewrite R2, R3, row_b_int. cbn [Nat.add pow row_B row_B2 fst].
  replace (1 * (128 * (128 * 1)) / (IZR (row_D i) * 1)) with (16384 / IZR (row_D i))
    by (field; lra).
  replace (IZR k2 * bpow radix2 (-160) + IZR k3 * bpow radix2 (-160))
    with ((IZR k2 + IZR k3) * bpow radix2 (-160)) by ring.
  eapply Rle_trans; [exact H3|]. apply Req_le.
  rewrite mult_IZR, art_pow2 by lia.
  replace (bpow radix2 (-104)) with (bpow radix2 (-53) * (bpow radix2 109 * bpow radix2 (-160)))
    by (rewrite <- !bpow_plus; reflexivity).
  field. lra.
- (* the other columns *)
  intros n Hn. apply col_correct, HC. exact Hn.
- (* the remainder *)
  apply Z.leb_le, IZR_le in H5.
  rewrite !mult_IZR, plus_IZR, !abs_IZR in H5.
  change 8%Z with (Z.of_nat 8) in H5. rewrite <- !pow_IZR in H5.
  assert (HP : 0 < IZR (row_D i) ^ 8) by (apply pow_lt; exact HD).
  set (w := 128 ^ 8 / IZR (row_D i) ^ 8).
  assert (Hw : 0 < w) by (apply Rdiv_lt_0_compat; [apply pow_lt; lra | exact HP]).
  replace (2 * (IZR i / 128) * row_b (IZR i / 128) 7 + row_b (IZR i / 128) 6)
    with (IZR (2 * i * row_B i 7 + row_D i * row_B i 6) * w).
  2:{ rewrite !row_b_int, plus_IZR, !mult_IZR. unfold w. cbn [Nat.add]. field. lra. }
  replace (row_b (IZR i / 128) 7) with (IZR (128 * row_B i 7) * w).
  2:{ rewrite row_b_int, mult_IZR. unfold w. cbn [Nat.add]. field. lra. }
  rewrite !Rabs_mult, (Rabs_pos_eq w) by lra.
  apply (Rmult_le_reg_r (IZR (row_D i) ^ 8)); [exact HP|].
  set (s := Rabs (IZR (2 * i * row_B i 7 + row_D i * row_B i 6))) in *.
  set (t := Rabs (IZR (128 * row_B i 7))) in *.
  replace ((s * w + t * w) * IZR (row_D i) ^ 8) with (128 ^ 8 * (s + t))
    by (unfold w; field; lra).
  lra.
Qed.

(** ** From row to row *)

Local Lemma atan_step :
  forall i, (0 <= i)%Z ->
  atan (IZR (i + 1) / 128) = atan (IZR i / 128) + atan (IZR 128 / IZR (16384 + i * (i + 1))).
Proof.
intros i Hi. assert (HI : 0 <= IZR i) by (apply IZR_le; exact Hi).
rewrite !plus_IZR, mult_IZR, plus_IZR.
assert (Hp : 0 <= IZR i * (IZR i + 1)) by (apply Rmult_le_pos; lra).
replace (128 / (16384 + IZR i * (IZR i + 1)))
  with (atan_sub ((IZR i + 1) / 128) (IZR i / 128)) by (unfold atan_sub; field; lra).
apply atan_sub_correct; [|  | apply atan_bound].
- replace ((IZR i + 1) / 128 * (IZR i / 128)) with (IZR i * (IZR i + 1) / 16384) by field. lra.
- assert (L : atan (IZR i / 128) < atan ((IZR i + 1) / 128)) by (apply atan_increasing; lra).
  assert (Z : 0 <= atan (IZR i / 128)).
  { rewrite <- atan_0. destruct (Req_dec (IZR i) 0) as [->|Hn].
    - unfold Rdiv. rewrite Rmult_0_l. lra.
    - apply Rlt_le, atan_increasing. lra. }
  pose proof (atan_bound ((IZR i + 1) / 128)). pose proof PI_RGT_0. lra.
Qed.

(** [m] rows from the row [i] on, for [lo <= 2^160 atan (i / 128) <= hi] *)
Local Fixpoint rows_okb (m : nat) (i lo hi : Z) : bool :=
  match m with
  | O => true
  | S m =>
      row_okb i lo hi &&
      rows_okb m (i + 1)
        (lo + FastAtanTables.az_sum false 160 128 (16384 + i * (i + 1)) 8)
        (hi + FastAtanTables.az_sum true 160 128 (16384 + i * (i + 1)) 9)
  end.

Local Lemma rows_correct :
  forall m i lo hi, (0 <= i)%Z -> rows_okb m i lo hi = true ->
  IZR lo * bpow radix2 (-160) <= atan (IZR i / 128) <= IZR hi * bpow radix2 (-160) ->
  forall j, (i <= j < i + Z.of_nat m)%Z -> row_table_ok j.
Proof.
induction m as [|m IH]; intros i lo hi Hi H HA j Hj; [lia|].
cbn [rows_okb] in H. apply andb_prop in H as [H1 H2].
destruct (Z.eq_dec j i) as [->|Hn]; [exact (row_correct i lo hi H1 HA)|].
refine (IH (i + 1)%Z _ _ ltac:(lia) H2 _ j ltac:(lia)).
pose proof (FastAtanTables.az_atan_bounds 160 4 128 (16384 + i * (i + 1))
              ltac:(lia) ltac:(lia) ltac:(nia)) as HS.
change (2 * 4)%nat with 8%nat in HS. change (Z.opp 160) with (-160)%Z in HS.
rewrite (atan_step i Hi).
set (A := atan (IZR 128 / _)) in *. rewrite !plus_IZR, !Rmult_plus_distr_r. lra.
Qed.

(** The check of all rows ([vm_compute], at [Qed] only) *)
Local Lemma rows_okb_true : rows_okb 129 0 0 0 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem atan_row_table_ok : forall i, (0 <= i <= 128)%Z -> row_table_ok i.
Proof.
intros i Hi.
apply (rows_correct 129 0 0 0 ltac:(lia) rows_okb_true); [|lia].
replace (0 / 128) with 0 by field. rewrite atan_0, Rmult_0_l. lra.
Qed.
