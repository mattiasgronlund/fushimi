(** * The pair of stage 0 of atan2

    [atan_row_correct]: the pair of [DyadicAtan.atan_row] is within
    [AtanRowSpec.row_err], relative, of [atan (n / d)]. The parts
    [atan_row_at_low] and [atan_row_at_high] bound it against [atan (q +
    ql)], and leave the part [2^-90] of [row_err] for the error of [q + ql],
    which is at most [2^-102 q] ([row_quot_correct]). [atan_row_fma]: the
    pair is the same with and without an FMA. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model TwoSum FastRound FastAtanCore FastAtanIdent AtanRowSpec
  AtanRowTable AtanRowLow AtanRowHigh AtanRowQuot.
From Fushimi Require TwoProduct FastExpReduce.

Open Scope R_scope.

(** ** The error *)

(** [row_post] of the index and the [h] that [atan_row] takes for the
    quotient [q + ql] of [row_quot]. *)
Lemma atan_row_post :
  forall fma n d q ql rh rl, row_args n d ->
  DyadicAtan.row_quot fma n d = (q, ql) -> DyadicAtan.atan_row fma q ql = (rh, rl) ->
  row_post (row_i q) (row_h q) ql rh rl /\ IZR (row_i q) / 128 + B2R (row_h q) = B2R q.
Proof.
intros fma n d q ql rh rl A Q R.
destruct (row_quot_correct _ _ _ _ _ A Q) as (Fq & Fl & Bq & Bl & _).
destruct (row_index q Fq Bq) as (Ii & Fh & Hh & Bh & H0 & H1).
assert (S : IZR (row_i q) / 128 + B2R (row_h q) = B2R q) by (rewrite Hh; ring).
split; [|exact S].
assert (P : row_pre (row_i q) (row_h q) ql).
{ unfold row_pre. rewrite S. repeat split; assumption. }
rewrite atan_row_split in R.
destruct (Z_le_gt_dec (row_i q) 2) as [L|G].
- exact (atan_row_at_low fma _ _ _ _ _ (conj (proj1 Ii) L) (atan_row_table_ok _ Ii) P R).
- assert (L : (3 <= row_i q)%Z) by lia.
  exact (atan_row_at_high fma _ _ _ _ _ (conj L (proj2 Ii)) (atan_row_table_ok _ Ii) P R).
Qed.

(** [|atan (q + ql) - atan t| <= 2^-102 q] and [atan q <= atan t + 2^-51 q]
    for [t = n / d], and [q <= 2 atan q]. *)
Theorem atan_row_correct :
  forall fma n d q ql rh rl, row_args n d ->
  DyadicAtan.row_quot fma n d = (q, ql) -> DyadicAtan.atan_row fma q ql = (rh, rl) ->
  is_finite rh = true /\ is_finite rl = true /\ B2R rh = RN (B2R rh + B2R rl) /\
  Rabs (B2R rh + B2R rl - atan (B2R n / B2R d)) <= row_err * atan (B2R n / B2R d).
Proof.
intros fma n d q ql rh rl A Q R.
destruct (row_quot_correct _ _ _ _ _ A Q) as (_ & _ & Bq & Bl & Eq).
destruct (atan_row_post _ _ _ _ _ _ _ A Q R) as ((Fh & Fl & Hn & E) & S).
split; [exact Fh|]. split; [exact Fl|]. split; [exact Hn|]. clear Hn.
rewrite S in E. clear S.
pose proof (bpow_gt_0 radix2 (-28)) as P28.
pose proof (atan_lower (B2R q) ltac:(lra)) as L.
pose proof (atan_lipschitz (B2R q + B2R ql) (B2R n / B2R d)) as L1.
pose proof (atan_lipschitz (B2R q) (B2R n / B2R d)) as L2.
assert (Eq' : Rabs (B2R q - B2R n / B2R d) <= bpow radix2 (-51) * B2R q).
{ replace (B2R q - B2R n / B2R d) with (B2R q + B2R ql - B2R n / B2R d + - B2R ql) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp.
  apply Rle_trans with (1 := Rplus_le_compat _ _ _ _ Eq Bl).
  rewrite <- Rmult_plus_distr_r. apply Rmult_le_compat_r; [lra|].
  cbn [bpow radix_val radix2]. lra. }
pose proof (Rle_trans _ _ _ L1 Eq) as M1. pose proof (Rle_trans _ _ _ L2 Eq') as M2.
unfold row_err in *.
set (T := atan (B2R n / B2R d)) in *. set (U := atan (B2R q)) in *.
set (W := atan (B2R q + B2R ql)) in *. set (r := B2R rh + B2R rl) in *.
set (z := B2R q) in *. clearbody T U W r z.
clear - L P28 Bq E M1 M2.
apply Rabs_le_inv in E, M1, M2. apply Rabs_le.
cbn [bpow radix_val radix2] in *. split; lra.
Qed.

(** ** With and without an FMA *)

(** What [atan_row_fma] needs of the table: the third coefficient of each row
    is in [[1/2, 1]], and the error of its product by either zero is [+0],
    with and without an FMA. For a zero [h], [FastRound.two_prod_err_fma_eq]
    does not hold in general. *)
Local Definition fma_okb (i : Z) : bool :=
  let k := DyadicAtan.atan_row_coef i 2 in
  let e fma s := B2SF (Generic.two_prod_err fma (B754_zero s) k (mul (B754_zero s) k)) in
  let ok fma s := match e fma s with SpecFloat.S754_zero false => true | _ => false end in
  is_finite k && ge k half && ge DyadicExp.one k
  && ok true true && ok true false && ok false true && ok false false.

Local Lemma fma_okb_true :
  forallb (fun i => fma_okb (Z.of_nat i)) (seq 0 129) = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma zero_of_B2SF :
  forall e : f64,
  match B2SF e with SpecFloat.S754_zero false => true | _ => false end = true ->
  e = B754_zero false.
Proof. intros [[|]|s| |s m x Hb]; cbn; intros H; try discriminate H. reflexivity. Qed.

(** The error of [h k(2)] is the same with and without an FMA. *)
Local Lemma row_err_fma :
  forall i h, (0 <= i <= 128)%Z -> is_finite h = true -> Rabs (B2R h) <= / 256 ->
  B2R h = 0 \/ bpow radix2 (-60) <= Rabs (B2R h) ->
  let k := DyadicAtan.atan_row_coef i 2 in
  Generic.two_prod_err true h k (mul h k) = Generic.two_prod_err false h k (mul h k).
Proof.
intros i h Hi Fh Hh H0. cbv zeta.
assert (Ok : fma_okb i = true).
{ pose proof (proj1 (forallb_forall _ _) fma_okb_true (Z.to_nat i)) as C.
  cbv beta in C. rewrite Z2Nat.id in C by lia. apply C, in_seq. lia. }
unfold fma_okb in Ok. set (k := DyadicAtan.atan_row_coef i 2) in *. clearbody k.
cbv beta zeta in Ok.
repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end.
destruct H0 as [H0 | Hl].
- destruct h as [s|s| |s m e Hb]; try discriminate Fh.
  + destruct s; repeat match goal with H : match B2SF _ with _ => _ end = true |- _ =>
      apply zero_of_B2SF in H end; congruence.
  + exfalso. unfold B2R in H0. apply eq_0_F2R in H0. destruct s; discriminate H0.
- assert (F05 : is_finite half = true) by reflexivity.
  assert (F1 : is_finite DyadicExp.one = true) by reflexivity.
  assert (E05 : B2R half = / 2) by (cbv [half B2R F2R Fnum Fexp SpecFloat.cond_Zopp]; cbn; lra).
  assert (E1 : B2R DyadicExp.one = 1) by (cbv [B2R F2R Fnum Fexp SpecFloat.cond_Zopp]; cbn; lra).
  assert (Fk : is_finite k = true) by assumption.
  assert (K1 : / 2 <= B2R k) by (rewrite <- E05; apply ge_true; assumption).
  assert (K2 : B2R k <= 1) by (rewrite <- E1; apply ge_true; assumption).
  assert (Ak : Rabs (B2R k) = B2R k) by (apply Rabs_pos_eq; lra).
  assert (U : Rabs (B2R h * B2R k) <= bpow radix2 0).
  { rewrite Rabs_mult, Ak. replace (bpow radix2 0) with (1 * 1) by (cbn; lra).
    apply Rmult_le_compat; [apply Rabs_pos | lra ..]. }
  assert (V : bpow radix2 (-61) <= Rabs (B2R h * B2R k)).
  { rewrite Rabs_mult, Ak. replace (bpow radix2 (-61)) with (bpow radix2 (-60) * / 2)
      by (cbn [bpow radix_val radix2]; lra).
    apply Rmult_le_compat; [apply bpow_ge_0 | lra | exact Hl | exact K1]. }
  destruct (TwoProduct.mul_below_max h k Fh Fk) as (Fp & Ep & _).
  { apply FastExpReduce.le_MAX. apply Rle_trans with (1 := U). cbn; lra. }
  assert (Up : Rabs (B2R (mul h k)) < bpow radix2 1).
  { apply Rle_lt_trans with (bpow radix2 0); [|apply bpow_lt; lia].
    rewrite Ep. apply abs_round_le_generic; [typeclasses eauto .. | | exact U].
    apply generic_format_bpow. unfold FLT_exp. lia. }
  assert (Lp : bpow radix2 (-61) <= Rabs (B2R (mul h k))).
  { rewrite Ep. apply abs_round_ge_generic; [typeclasses eauto .. | | exact V].
    apply generic_format_bpow. unfold FLT_exp. lia. }
  assert (B1 : bpow radix2 1 = 2) by reflexivity.
  pose proof (exponent_ge _ _ Fp Lp) as X1.
  pose proof (exponent_lt _ 1 Fp ltac:(lia) Up) as X2.
  pose proof (exponent_lt h 1 Fh ltac:(lia) ltac:(rewrite B1; lra)) as X3.
  pose proof (exponent_lt k 1 Fk ltac:(lia) ltac:(rewrite B1, Ak; lra)) as X4.
  apply (two_prod_err_fma_eq h k Fh Fk); apply FastAtanCore.two_prod_is_exact_of; lia.
Qed.

(** [atan_row] returns the same with and without an FMA. *)
Lemma atan_row_fma :
  forall q ql, is_finite q = true -> bpow radix2 (-28) <= B2R q <= 1 ->
  DyadicAtan.atan_row true q ql = DyadicAtan.atan_row false q ql.
Proof.
intros q ql Fq Bq. rewrite !atan_row_split.
destruct (row_index q Fq Bq) as (Ii & Fh & _ & Bh & H0 & H1).
assert (Hz : B2R (row_h q) = 0 \/ bpow radix2 (-60) <= Rabs (B2R (row_h q))).
{ destruct (Z.eq_dec (row_i q) 0) as [Z|Z]; [right | exact (H1 Z)].
  apply Rle_trans with (2 := Rle_abs _). apply Rle_trans with (2 := H0 Z).
  apply bpow_le. lia. }
unfold atan_row_at. cbv zeta.
rewrite (row_err_fma (row_i q) (row_h q) Ii Fh Bh Hz). reflexivity.
Qed.
