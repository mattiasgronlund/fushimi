(** * What the parts of stage 0 of atan2 state

    The terms that the files [AtanRow*.v] share: the error [row_err] of the
    pair, the pairs [(n, d)] that the stage takes, what the table's rows
    are close to, and [DyadicAtan.atan_row] split into its index and the
    rest, so that the error of a row is proved for an index and an [h]. *)

From Stdlib Require Import ZArith Reals.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model TwoSum.

Open Scope R_scope.

(** The bound on the relative error of the pair for [atan (n / d)]. *)
Definition row_err : R := 21 / 16 * bpow radix2 (-64).

(** What the proofs ask of [n = min(|y|, |x|)] and [d = max(|y|, |x|)]:
    more than [DyadicAtan.row_range] lets through. *)
Definition row_args (n d : f64) : Prop :=
  is_finite n = true /\ is_finite d = true /\
  bpow radix2 (-328) < B2R n /\ B2R d < bpow radix2 328 /\
  B2R n <= B2R d /\ B2R d < bpow radix2 27 * B2R n.

(** ** The Taylor coefficients *)

(** The coefficients [n] and [n + 1] of the series of [1 / (1 + (c + h)^2)]
    in [h]. *)
Fixpoint row_b2 (c : R) (n : nat) : R * R :=
  match n with
  | O => (/ (1 + c * c), - (2 * c * / (1 + c * c)) / (1 + c * c))
  | S n => let '(a, b) := row_b2 c n in (b, - (2 * c * b + a) / (1 + c * c))
  end.

(** The coefficient [n], so that [row_b c n / (n + 1)] is the coefficient of
    [h^(n + 1)] in the series of [atan (c + h)]. *)
Definition row_b (c : R) (n : nat) : R := fst (row_b2 c n).

(** ** The rows of the table *)

(** [k(j)] of the row [i], as a real. *)
Definition row_k (i : Z) (j : nat) : R := B2R (DyadicAtan.atan_row_coef i j).

(** What the row [i] is close to, for [c = i / 128]. The last part bounds
    the remainder of the series. *)
Definition row_table_ok (i : Z) : Prop :=
  let c := IZR i / 128 in
  (forall j, (j <= 10)%nat -> is_finite (DyadicAtan.atan_row_coef i j) = true) /\
  Rabs (row_k i 0 + row_k i 1 - atan c) <= bpow radix2 (-104) /\
  Rabs (row_k i 2 + row_k i 3 - row_b c 0) <= bpow radix2 (-104) /\
  (forall n, (1 <= n <= 7)%nat ->
    Rabs (row_k i (n + 3) - row_b c n / INR (n + 1))
      <= bpow radix2 (-53) * Rabs (row_b c n / INR (n + 1))) /\
  Rabs (2 * c * row_b c 7 + row_b c 6) + Rabs (row_b c 7) <= 7 / 5.

(** ** [DyadicAtan.atan_row] in two parts *)

(** The index [i] and [h = q - i / 128] of [atan_row]. *)
Definition row_i (q : f64) : Z :=
  DyadicExp.low_i32 (to_bits
    (add (mul q (from_bits 0x4060000000000000)) DyadicExp.shifter)).

Definition row_h (q : f64) : f64 :=
  let ks := add (mul q (from_bits 0x4060000000000000)) DyadicExp.shifter in
  sub q (mul (sub ks DyadicExp.shifter) (from_bits 0x3f80000000000000)).

(** [atan_row] after its index. *)
Definition atan_row_at (fma : bool) (i : Z) (h ql : f64) : f64 * f64 :=
  let k := DyadicAtan.atan_row_coef i in
  let p1 := mul h (k 2%nat) in
  let e1 := Generic.two_prod_err fma h (k 2%nat) p1 in
  let h2 := mul h h in
  let tail :=
    add (add (k 4%nat) (mul h (k 5%nat)))
      (mul h2 (add (add (k 6%nat) (mul h (k 7%nat)))
        (mul h2 (add (add (k 8%nat) (mul h (k 9%nat))) (mul h2 (k 10%nat)))))) in
  let low :=
    add (add e1 (add (mul h (k 3%nat)) (mul ql (k 2%nat))))
      (mul h (add (mul h tail) (mul (k 4%nat) (add ql ql)))) in
  let '(s, e) := Fast.fast_two_sum (k 0%nat) p1 in
  Fast.fast_two_sum s (add e (add (k 1%nat) low)).

Lemma atan_row_split :
  forall fma q ql, DyadicAtan.atan_row fma q ql = atan_row_at fma (row_i q) (row_h q) ql.
Proof. reflexivity. Qed.

(** What [atan_row_at] is proved for. Where [i] is not 0, [q] and [i / 128]
    are multiples of [2^-60], and then so is [h]. *)
Definition row_pre (i : Z) (h ql : f64) : Prop :=
  is_finite h = true /\ is_finite ql = true /\
  Rabs (B2R h) <= / 256 /\
  (i = 0%Z -> bpow radix2 (-28) <= B2R h) /\
  (i <> 0%Z -> B2R h = 0 \/ bpow radix2 (-60) <= Rabs (B2R h)) /\
  Rabs (B2R ql) <= (1 + bpow radix2 (-50)) * bpow radix2 (-52) * (IZR i / 128 + B2R h).

(** What is proved of its result, for [atan (i / 128 + h + ql)]. The error
    of [q + ql] for [n / d] takes the part [2^-90]. *)
Definition row_post (i : Z) (h ql rh rl : f64) : Prop :=
  is_finite rh = true /\ is_finite rl = true /\ B2R rh = RN (B2R rh + B2R rl) /\
  Rabs (B2R rh + B2R rl - atan (IZR i / 128 + B2R h + B2R ql))
    <= (row_err - bpow radix2 (-90)) * atan (IZR i / 128 + B2R h).
