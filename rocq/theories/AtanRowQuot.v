(** * The quotient and the range of stage 0 of atan2

    What [DyadicAtan.row_range] lets through ([row_range_args]), the error
    of the quotient of [DyadicAtan.row_quot] ([row_quot_correct]), which is
    the same with and without an FMA ([row_quot_fma]), and the index and
    the [h] of [DyadicAtan.atan_row] ([row_index]).

    The quotient [q = RN(n RN(1 / d))] has two roundings, so [n - q d] may
    need 54 bits. The remainder that [row_quot] computes is then only
    [RN(n - q d)], and [ql] has three rounding errors, together below
    [2^-103.4 q]. *)

From Stdlib Require Import ZArith Reals Lra Lia QArith Qreals.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN Mult_error Relative Sterbenz.
From Fushimi Require Import Model Encoding TwoSum TwoProduct FastRound FastAtanCore AtanRowSpec.
From Fushimi Require FastExpErr FastExpReduce ConstTight.

Open Scope R_scope.

(** ** Helpers *)

(** [lit w H] adds [H : B2R w = n * / d] for the literal [w], as in
    [FastExpReduce.v]. *)
Local Ltac lit w H :=
  let q := eval vm_compute in (ConstTight.B2Q w) in
  assert (H : B2R w = Q2R q)
    by (rewrite ConstTight.B2Q_correct; f_equal; vm_compute; reflexivity);
  unfold Q2R in H; cbn [Qnum Qden] in H.

Local Lemma le_MAX_330 : forall z, Rabs z <= bpow radix2 330 -> Rabs z <= MAX.
Proof.
intros z Hz. apply Rle_trans with (1 := Hz).
apply Rle_trans with (bpow radix2 1023); [apply bpow_le; lia|].
assert (bpow radix2 971 <= bpow radix2 1023) by (apply bpow_le; lia).
change 1024%Z with (1023 + 1)%Z. rewrite bpow_plus. change (bpow radix2 1) with 2. lra.
Qed.

Local Lemma div_e :
  forall x y, is_finite x = true -> is_finite y = true -> B2R y <> 0 ->
  Rabs (B2R x / B2R y) <= MAX ->
  is_finite (div x y) = true /\ B2R (div x y) = RN (B2R x / B2R y).
Proof.
intros x y Fx Fy Hy H.
destruct (RN_below_max _ H) as (Hlt & _).
generalize (@Bdiv_correct 53 1024 _ _ mode_NE x y Hy).
rewrite Rlt_bool_true by exact Hlt.
intros (HR & HF & _).
change (Bdiv mode_NE x y) with (div x y) in HR, HF.
rewrite Fx in HF. split; [exact HF | exact HR].
Qed.

(** ** The range test *)

(** Bits less than [k 2^52] above those of a normal float are a factor
    below [2^k], as the bits are linear in the value within a binade. *)
Lemma magnitude_ratio :
  forall a b k, (2 ^ 52 <= a)%Z -> (2 ^ 52 <= b)%Z -> (a < b + k * 2 ^ 52)%Z ->
  magnitude a < bpow radix2 k * magnitude b.
Proof.
intros a b k Ha Hb H.
assert (Ha0 : (0 <= a)%Z) by lia. assert (Hb0 : (0 <= b)%Z) by lia.
destruct (split_52 a Ha0) as (Ea & _ & Ma).
destruct (split_52 b Hb0) as (Eb & _ & Mb).
assert (Pa : (1 <= a / 2 ^ 52)%Z) by (apply Z.div_le_lower_bound; lia).
assert (Pb : (1 <= b / 2 ^ 52)%Z) by (apply Z.div_le_lower_bound; lia).
destruct (Z.eq_dec (a / 2 ^ 52) (b / 2 ^ 52 + k)) as [E|E].
- unfold magnitude, mant, expo.
  rewrite (proj2 (Z.eqb_neq (a / 2 ^ 52) 0)) by lia.
  rewrite (proj2 (Z.eqb_neq (b / 2 ^ 52) 0)) by lia.
  rewrite !Z.max_l by lia.
  unfold F2R. cbn [Fnum Fexp].
  replace (a / 2 ^ 52 - 1075)%Z with (k + (b / 2 ^ 52 - 1075))%Z by lia.
  rewrite bpow_plus.
  replace (bpow radix2 k * (IZR (b mod 2 ^ 52 + 2 ^ 52) * bpow radix2 (b / 2 ^ 52 - 1075)))
    with (IZR (b mod 2 ^ 52 + 2 ^ 52) * (bpow radix2 k * bpow radix2 (b / 2 ^ 52 - 1075)))
    by ring.
  apply Rmult_lt_compat_r.
  { apply Rmult_lt_0_compat; apply bpow_gt_0. }
  apply IZR_lt. rewrite E in Ea. lia.
- assert (L : (a / 2 ^ 52 <= b / 2 ^ 52 + k - 1)%Z) by lia.
  destruct (magnitude_bounds a Ha0) as ((_ & U) & _).
  destruct (magnitude_bounds b Hb0) as (_ & V).
  specialize (V ltac:(lia)).
  apply Rlt_le_trans with (1 := U).
  apply Rle_trans with (bpow radix2 k * bpow radix2 (b / 2 ^ 52 - 1023)).
  + rewrite <- bpow_plus. apply bpow_le. lia.
  + apply Rmult_le_compat_l; [apply bpow_ge_0 | exact V].
Qed.

(** What the integer operations of [row_range] test. *)
Lemma row_range_bits :
  forall a b, DyadicAtan.row_range a b = true ->
  (767 * 2 ^ 52 <= to_bits a < 1279 * 2 ^ 52)%Z /\
  (767 * 2 ^ 52 <= to_bits b < 1279 * 2 ^ 52)%Z /\
  (Z.abs (to_bits a - to_bits b) < 27 * 2 ^ 52)%Z.
Proof.
intros a b H.
assert (Ra : (0 <= to_bits a < 2 ^ 64)%Z)
  by apply (Bits.bits_of_binary_float_range 52 11 eq_refl eq_refl).
assert (Rb : (0 <= to_bits b < 2 ^ 64)%Z)
  by apply (Bits.bits_of_binary_float_range 52 11 eq_refl eq_refl).
unfold DyadicAtan.row_range in H. cbv zeta in H.
set (ba := to_bits a) in *. set (bb := to_bits b) in *. clearbody ba bb.
apply andb_prop in H as [H1 H2].
apply Z.eqb_eq in H1. apply Z.ltb_lt in H2.
rewrite Z.shiftr_lor in H1. apply Z.lor_eq_0_iff in H1 as [Ha Hb].
rewrite Z.shiftr_div_pow2 in Ha, Hb by lia.
assert (La : (767 * 2 ^ 52 <= ba < 1279 * 2 ^ 52)%Z)
  by (clear H2 Hb; Z.div_mod_to_equations; lia).
assert (Lb : (767 * 2 ^ 52 <= bb < 1279 * 2 ^ 52)%Z)
  by (clear H2 Ha La; Z.div_mod_to_equations; lia).
split; [exact La|]. split; [exact Lb|].
clear Ha Hb. Z.div_mod_to_equations; lia.
Qed.

(** A float with such bits is positive and normal. *)
Lemma bits_value :
  forall x, (767 * 2 ^ 52 <= to_bits x < 1279 * 2 ^ 52)%Z ->
  is_finite x = true /\ B2R x = magnitude (to_bits x) /\
  bpow radix2 (-256) <= B2R x < bpow radix2 257.
Proof.
intros x Hx.
destruct (from_bits_finite false (to_bits x) ltac:(lia)) as (F & _ & V).
change (sign_bit false + to_bits x)%Z with (to_bits x) in F, V.
cbv iota in V. rewrite from_to_bits in F, V.
split; [exact F|]. split; [exact V|]. rewrite V.
destruct (magnitude_bounds (to_bits x) ltac:(lia)) as ((_ & U) & L).
assert (E : (767 <= to_bits x / 2 ^ 52 < 1279)%Z).
{ split; [apply Z.div_le_lower_bound | apply Z.div_lt_upper_bound]; lia. }
specialize (L ltac:(lia)).
split.
- apply Rle_trans with (2 := L). apply bpow_le. lia.
- apply Rlt_le_trans with (1 := U). apply bpow_le. lia.
Qed.

Local Lemma row_args_bits :
  forall n d, (767 * 2 ^ 52 <= to_bits n < 1279 * 2 ^ 52)%Z ->
  (767 * 2 ^ 52 <= to_bits d < 1279 * 2 ^ 52)%Z ->
  (to_bits d < to_bits n + 27 * 2 ^ 52)%Z -> B2R n <= B2R d -> row_args n d.
Proof.
intros n d Hn Hd H L.
destruct (bits_value n Hn) as (Fn & Vn & Bn).
destruct (bits_value d Hd) as (Fd & Vd & Bd).
unfold row_args.
split; [exact Fn|]. split; [exact Fd|].
split; [apply Rlt_le_trans with (2 := proj1 Bn); apply bpow_lt; lia|].
split; [apply Rlt_trans with (1 := proj2 Bd); apply bpow_lt; lia|].
split; [exact L|].
rewrite Vn, Vd. apply magnitude_ratio; lia.
Qed.

(** [DyadicAtan.row_range] rejects a NaN, an infinity, a zero and a
    subnormal, and what it lets through is in the range of the proofs. *)
Lemma row_range_args :
  forall y x, DyadicAtan.row_range (fabs y) (fabs x) = true ->
  is_finite y = true /\ is_finite x = true /\ B2R y <> 0 /\ B2R x <> 0 /\
  forall n d, (if gt (fabs y) (fabs x) then (fabs x, fabs y) else (fabs y, fabs x)) = (n, d) ->
  row_args n d.
Proof.
intros y x H.
destruct (row_range_bits _ _ H) as (Hy & Hx & Hyx).
destruct (bits_value _ Hy) as (Fy & _ & By & _).
destruct (bits_value _ Hx) as (Fx & _ & Bx & _).
pose proof (bpow_gt_0 radix2 (-256)) as P.
split; [unfold fabs in Fy; rewrite is_finite_Babs in Fy; exact Fy|].
split; [unfold fabs in Fx; rewrite is_finite_Babs in Fx; exact Fx|].
split.
{ intros Z. unfold fabs in By. rewrite B2R_Babs, Z, Rabs_R0 in By. lra. }
split.
{ intros Z. unfold fabs in Bx. rewrite B2R_Babs, Z, Rabs_R0 in Bx. lra. }
intros n d E.
destruct (gt (fabs y) (fabs x)) eqn:G.
- apply pair_equal_spec in E as [<- <-].
  apply gt_true in G; [|exact Fy | exact Fx].
  apply row_args_bits; [exact Hx | exact Hy | lia | lra].
- apply pair_equal_spec in E as [<- <-].
  apply gt_false in G; [|exact Fy | exact Fx].
  apply row_args_bits; [exact Hy | exact Hx | lia | exact G].
Qed.

(** ** The quotient *)

(** Rounding a normal value to nearest moves it by at most [2^-53] of it. *)
Local Lemma rn_rel :
  forall x, bpow radix2 (-1022) <= x -> Rabs (RN x - x) <= bpow radix2 (-53) * x.
Proof.
intros x Hx.
assert (Hx' : bpow radix2 (-1022) <= Rabs x) by (apply Rle_trans with (1 := Hx), Rle_abs).
assert (H : Rabs (RN x - x) <= / 2 * bpow radix2 (- 53 + 1) * Rabs x)
  by exact (relative_error_N_FLT radix2 (-1074) 53 eq_refl (fun z => negb (Z.even z)) x Hx').
change (- 53 + 1)%Z with (-52)%Z in H.
assert (E : / 2 * bpow radix2 (-52) = bpow radix2 (-53))
  by (cbn [bpow radix_val radix2]; lra).
rewrite E, (Rabs_pos_eq x) in H by (pose proof (bpow_gt_0 radix2 (-1022)); lra).
exact H.
Qed.

(** [1 + 2^-53] is halfway between 1 and the next float, and rounds to the
    even 1. *)
Local Lemma RN_le_1 : forall x, x <= 1 + bpow radix2 (-53) -> RN x <= 1.
Proof.
intros x Hx.
set (w := from_bits 0x3ca0000000000000).
assert (F1 : is_finite DyadicExp.one = true) by reflexivity.
assert (Fw : is_finite w = true) by reflexivity.
lit DyadicExp.one H1. lit w Hw.
assert (B : bpow radix2 (-53) = / 9007199254740992) by reflexivity.
destruct (FastExpErr.add_e DyadicExp.one w F1 Fw ltac:(rewrite H1, Hw; apply Rabs_le; lra))
  as (Fa & E & _).
assert (A : Model.eq (add DyadicExp.one w) DyadicExp.one = true) by (vm_compute; reflexivity).
unfold Model.eq in A. rewrite Beqb_correct in A by assumption.
destruct (Req_bool_spec (B2R (add DyadicExp.one w)) (B2R DyadicExp.one)) as [A1|A1];
  [|discriminate].
rewrite A1 in E.
apply Rle_trans with (RN (B2R DyadicExp.one + B2R w)).
- apply round_le; [typeclasses eauto .. |]. rewrite H1, Hw. lra.
- rewrite <- E, H1. lra.
Qed.

(** The reciprocal [v] and the quotient [q], with [n = r d] and
    [w = d v]. *)
Lemma row_quot_q :
  forall n d, row_args n d ->
  let v := div DyadicExp.one d in
  let q := mul n v in
  let r := B2R n / B2R d in
  let w := B2R d * B2R v in
  0 < B2R d /\ / B2R d < bpow radix2 328 /\ bpow radix2 (-27) < r <= 1 /\
  is_finite v = true /\ is_finite q = true /\
  0 < B2R v < bpow radix2 329 /\
  Rabs (w - 1) <= bpow radix2 (-53) /\ Rabs (w - 1) <= bpow radix2 (-53) * w /\
  bpow radix2 (-28) <= B2R q <= 1 /\
  Rabs (r * w - B2R q) <= bpow radix2 (-53) * B2R q.
Proof.
intros n d (Fn & Fd & Hn & Hd & Hnd & Hr). cbv zeta.
set (N := B2R n) in *. set (D := B2R d) in *.
pose proof (bpow_gt_0 radix2 (-328)) as P328.
assert (PD : 0 < D) by lra.
assert (B27 : bpow radix2 27 = 134217728 /\ bpow radix2 (-27) = / 134217728 /\
              bpow radix2 (-28) = / 268435456 /\ bpow radix2 (-53) = / 9007199254740992)
  by (repeat split; reflexivity).
destruct B27 as (B27 & B27' & B28 & B53).
assert (ID : / D < bpow radix2 328).
{ change 328%Z with (- (-328))%Z. rewrite bpow_opp.
  apply Rinv_lt_contravar; [apply Rmult_lt_0_compat|]; lra. }
assert (IL : bpow radix2 (-328) < / D).
{ change (-328)%Z with (- (328))%Z. rewrite bpow_opp.
  apply Rinv_lt_contravar; [apply Rmult_lt_0_compat|]; lra. }
set (r := N / D).
assert (EN : N = r * D) by (unfold r; field; lra).
assert (Hr' : bpow radix2 (-27) < r <= 1).
{ rewrite B27 in Hr. rewrite B27'. rewrite EN in Hr, Hnd. split; nra. }
split; [exact PD|]. split; [exact ID|]. split; [exact Hr'|].
assert (F1 : is_finite DyadicExp.one = true) by reflexivity.
lit DyadicExp.one H1.
assert (E1 : B2R DyadicExp.one / D = / D) by (rewrite H1; field; lra).
assert (L330 : bpow radix2 328 < bpow radix2 330) by (apply bpow_lt; lia).
destruct (div_e DyadicExp.one d F1 Fd) as (Fv & Ev).
{ fold D. lra. }
{ fold D. rewrite E1. apply le_MAX_330. rewrite Rabs_pos_eq by lra. lra. }
fold D in Ev. rewrite E1 in Ev.
set (v := div DyadicExp.one d) in *. set (V := B2R v) in *.
assert (N328 : bpow radix2 (-1022) < bpow radix2 (-328)) by (apply bpow_lt; lia).
pose proof (rn_rel (/ D) ltac:(lra)) as Rv. rewrite <- Ev in Rv.
assert (PV : 0 < V).
{ apply Rlt_le_trans with (1 := P328). rewrite Ev.
  apply round_ge_generic; [typeclasses eauto .. | | lra].
  apply generic_format_bpow. unfold FLT_exp. lia. }
assert (PV2 : V < bpow radix2 329).
{ apply Rle_lt_trans with (bpow radix2 328); [|apply bpow_lt; lia]. rewrite Ev.
  apply round_le_generic; [typeclasses eauto .. | | lra].
  apply generic_format_bpow. unfold FLT_exp. lia. }
assert (PVn : bpow radix2 (-1022) <= Rabs V).
{ apply Rle_trans with (bpow radix2 (-328)); [lra|].
  rewrite Rabs_pos_eq by lra. rewrite Ev.
  apply round_ge_generic; [typeclasses eauto .. | | lra].
  apply generic_format_bpow. unfold FLT_exp. lia. }
pose proof (low_rel (/ D) v Ev PVn) as Rv2. fold V in Rv2.
rewrite (Rabs_pos_eq V) in Rv2 by lra.
set (w := D * V).
assert (Ew : w - 1 = D * (V - / D)) by (unfold w; field; lra).
assert (W1 : Rabs (w - 1) <= bpow radix2 (-53)).
{ rewrite Ew, Rabs_mult, (Rabs_pos_eq D) by lra.
  replace (bpow radix2 (-53)) with (D * (bpow radix2 (-53) * / D)) by (field; lra).
  apply Rmult_le_compat_l; [lra | exact Rv]. }
assert (W2 : Rabs (w - 1) <= bpow radix2 (-53) * w).
{ rewrite Ew, Rabs_mult, (Rabs_pos_eq D) by lra.
  replace (bpow radix2 (-53) * w) with (D * (bpow radix2 (-53) * V)) by (unfold w; ring).
  apply Rmult_le_compat_l; [lra|]. rewrite Rabs_minus_sym. exact Rv2. }
split; [exact Fv|].
assert (ENV : N * V = r * w) by (rewrite EN; unfold w; ring).
pose proof (Rabs_le_inv _ _ W1) as W1'. rewrite B53 in W1'.
assert (Brw : bpow radix2 (-28) <= r * w <= 1 + bpow radix2 (-53)).
{ rewrite B28, B53. rewrite B27' in Hr'. split; nra. }
destruct (mul_below_max n v Fn Fv) as (Fq & Eq & _).
{ fold N V. apply le_MAX_330. rewrite ENV.
  apply Rle_trans with (bpow radix2 1); [|apply bpow_le; lia].
  change (bpow radix2 1) with 2. rewrite B28, B53 in Brw. rewrite Rabs_pos_eq; lra. }
fold N V in Eq. rewrite ENV in Eq.
split; [exact Fq|]. split; [split; [exact PV | exact PV2]|].
split; [exact W1|]. split; [exact W2|].
assert (Bq : bpow radix2 (-28) <= B2R (mul n v) <= 1).
{ rewrite Eq. split.
  - apply round_ge_generic; [typeclasses eauto .. | | exact (proj1 Brw)].
    apply generic_format_bpow. unfold FLT_exp. lia.
  - apply RN_le_1. exact (proj2 Brw). }
split; [exact Bq|].
pose proof (bpow_gt_0 radix2 (-28)) as P28.
pose proof (low_rel (r * w) (mul n v) Eq) as Rq.
rewrite (Rabs_pos_eq (B2R (mul n v))) in Rq by lra.
apply Rq. apply Rle_trans with (2 := proj1 Bq). apply bpow_le. lia.
Qed.

(** The product [q d] is in the range where [two_prod_err] is exact. *)
Lemma row_quot_exact :
  forall fma n d, row_args n d ->
  let q := mul n (div DyadicExp.one d) in
  Generic.two_prod_is_exact fma q d (mul q d) = true.
Proof.
intros fma n d H.
pose proof (row_quot_q n d H) as S. cbv zeta in S |- *.
destruct S as (PD & _ & _ & _ & Fq & _ & _ & _ & Bq & _).
destruct H as (_ & Fd & Hn & Hd & Hnd & _).
set (q := mul n (div DyadicExp.one d)) in *.
pose proof (bpow_gt_0 radix2 (-28)) as P28.
pose proof (bpow_gt_0 radix2 (-328)) as P328.
assert (HP : bpow radix2 (-356) <= B2R q * B2R d <= bpow radix2 328).
{ split.
  - change (-356)%Z with (-28 + -328)%Z. rewrite bpow_plus.
    apply Rmult_le_compat; lra.
  - rewrite <- (Rmult_1_l (bpow radix2 328)). apply Rmult_le_compat; lra. }
pose proof (bpow_gt_0 radix2 (-356)) as P356.
destruct (mul_below_max q d Fq Fd) as (Fp & Ep & _).
{ apply le_MAX_330. rewrite Rabs_pos_eq by lra.
  apply Rle_trans with (1 := proj2 HP). apply bpow_le. lia. }
assert (BP : bpow radix2 (-356) <= B2R (mul q d) <= bpow radix2 328).
{ rewrite Ep. split.
  - apply round_ge_generic; [typeclasses eauto .. | | exact (proj1 HP)].
    apply generic_format_bpow. unfold FLT_exp. lia.
  - apply round_le_generic; [typeclasses eauto .. | | exact (proj2 HP)].
    apply generic_format_bpow. unfold FLT_exp. lia. }
apply two_prod_is_exact_of.
- split.
  + apply Z.le_trans with (-356)%Z; [lia|].
    apply exponent_ge; [exact Fp|]. rewrite Rabs_pos_eq by lra. exact (proj1 BP).
  + cut (Generic.exponent (mul q d) < 329)%Z; [lia|].
    apply exponent_lt; [exact Fp | lia |]. rewrite Rabs_pos_eq by lra.
    apply Rle_lt_trans with (1 := proj2 BP). apply bpow_lt. lia.
- cut (Generic.exponent q < 1)%Z; [lia|].
  apply exponent_lt; [exact Fq | lia |]. rewrite Rabs_pos_eq by lra.
  change (bpow radix2 1) with 2. lra.
- cut (Generic.exponent d < 328)%Z; [lia|].
  apply exponent_lt; [exact Fd | lia |]. rewrite Rabs_pos_eq by lra. lra.
Qed.

(** The error analysis, with the remainders divided by [d]: [r - q] is
    the exact one, for [r = n / d], and [rho] the rounded one; [w = d v],
    [L = ql] and [u = 2^-53]. *)
Local Lemma quot_rem :
  forall q r w u,
  u = / 9007199254740992 -> 0 <= q -> Rabs (w - 1) <= u * w -> 0 < r ->
  Rabs (r * w - q) <= u * q ->
  Rabs (r - q) <= (2 * u + u * u) * q.
Proof.
intros q r w u Hu Q0 W2 Hr H1.
assert (Hu0 : 0 < u) by (rewrite Hu; lra).
(* [|r - r w| <= u r w <= u (1 + u) q]. *)
assert (A1 : Rabs (r - r * w) <= u * (r * w)).
{ replace (r - r * w) with (r * - (w - 1)) by ring.
  rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq r) by lra.
  replace (u * (r * w)) with (r * (u * w)) by ring.
  apply Rmult_le_compat_l; [lra | exact W2]. }
assert (A2 : r * w <= (1 + u) * q) by (apply Rabs_le_inv in H1; lra).
assert (A3 : u * (r * w) <= u * ((1 + u) * q)) by (apply Rmult_le_compat_l; lra).
replace (r - q) with ((r - r * w) + (r * w - q)) by ring.
apply Rle_trans with (1 := Rabs_triang _ _). lra.
Qed.

Local Lemma quot_low :
  forall q r w rho L u t,
  u = / 9007199254740992 -> 0 <= t -> t * 1000000000000000000000000000000000000000000 <= q ->
  Rabs (w - 1) <= u -> Rabs (r - q) <= (2 * u + u * u) * q ->
  Rabs (rho - (r - q)) <= u * Rabs (r - q) + t ->
  Rabs (rho * w) <= 4 * u * q /\
  (Rabs (L - rho * w) <= u * Rabs (rho * w) + t ->
   Rabs L <= (1 + 8 * u) * (2 * u) * q /\
   Rabs (q + L - r) <= 16 * u * u * q).
Proof.
intros q r w rho L u t Hu Ht Hq W1 X H2.
set (Y := Rabs (r - q)) in *.
assert (Y0 : 0 <= Y) by apply Rabs_pos.
(* [|rho| <= (1 + u) Y + t]. *)
assert (C1 : Rabs rho <= (1 + u) * Y + t).
{ replace rho with ((rho - (r - q)) + (r - q)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). fold Y. lra. }
assert (C2 : Rabs (rho * w - rho) <= u * Rabs rho).
{ replace (rho * w - rho) with ((w - 1) * rho) by ring. rewrite Rabs_mult.
  apply Rmult_le_compat_r; [apply Rabs_pos | exact W1]. }
assert (C3 : Rabs (rho * w) <= (1 + u) * Rabs rho).
{ replace (rho * w) with ((rho * w - rho) + rho) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). lra. }
split; [rewrite Hu in *; lra|].
intros H3.
assert (Z : Rabs (L - (r - q)) <= 4 * u * Y + 4 * t).
{ replace (L - (r - q)) with ((L - rho * w) + ((rho * w - rho) + (rho - (r - q)))) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _).
  pose proof (Rabs_triang (rho * w - rho) (rho - (r - q))) as T.
  rewrite Hu in *. lra. }
split.
- replace L with ((L - (r - q)) + (r - q)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). fold Y.
  rewrite Hu in *. lra.
- replace (q + L - r) with (L - (r - q)) by ring.
  apply Rle_trans with (1 := Z).
  rewrite Hu in *. lra.
Qed.

(** The quotient and its error, within [2^-102] of [n / d]. *)
Theorem row_quot_correct :
  forall fma n d q ql, row_args n d ->
  DyadicAtan.row_quot fma n d = (q, ql) ->
  is_finite q = true /\ is_finite ql = true /\ bpow radix2 (-28) <= B2R q <= 1 /\
  Rabs (B2R ql) <= (1 + bpow radix2 (-50)) * bpow radix2 (-52) * B2R q /\
  Rabs (B2R q + B2R ql - B2R n / B2R d) <= bpow radix2 (-102) * B2R q.
Proof.
intros fma n d q ql HA E.
unfold DyadicAtan.row_quot in E. cbv zeta in E.
apply pair_equal_spec in E as [Eq Eql].
pose proof (row_quot_q n d HA) as S. cbv zeta in S.
pose proof (row_quot_exact fma n d HA) as T. cbv zeta in T.
rewrite Eq in S, T, Eql. clear Eq.
set (v := div DyadicExp.one d) in *.
destruct S as (PD & ID & Hr & Fv & Fq & BV & W1 & W2 & Bq & Rq).
destruct HA as (Fn & Fd & Hn & Hd & Hnd & _).
destruct (two_prod_err_correct fma q d Fq Fd T) as (Fp & Ep & _ & Fe & Ee).
set (p := mul q d) in *. set (pe := Generic.two_prod_err fma q d p) in *.
clearbody v p pe. clear T.
assert (B : bpow radix2 (-53) = / 9007199254740992 /\ bpow radix2 (-28) = / 268435456 /\
            bpow radix2 (-27) = / 134217728)
  by (repeat split; reflexivity).
destruct B as (B53 & B28 & B27).
set (N := B2R n) in *. set (D := B2R d) in *. set (Q := B2R q) in *. set (V := B2R v) in *.
set (r := N / D) in *.
assert (EN : N = r * D) by (unfold r; field; lra).
pose proof (quot_rem Q r (D * V) (bpow radix2 (-53)) B53 ltac:(lra) W2 ltac:(lra) Rq) as X.
pose proof (bpow_gt_0 radix2 (-328)) as P328.
(* [p] is within [2^-53] of [q d]. *)
assert (Rp : Rabs (B2R p - Q * D) <= bpow radix2 (-53) * (Q * D)).
{ rewrite Ep. apply rn_rel.
  apply Rle_trans with (bpow radix2 (-28 + -328)); [apply bpow_le; lia|].
  rewrite bpow_plus. apply Rmult_le_compat; lra. }
set (p' := B2R p / D).
assert (EP : B2R p = p' * D) by (unfold p'; field; lra).
assert (Rp' : Rabs (p' - Q) <= bpow radix2 (-53) * Q).
{ replace (p' - Q) with ((B2R p - Q * D) * / D) by (unfold p'; field; lra).
  rewrite Rabs_mult, (Rabs_pos_eq (/ D)) by (apply Rlt_le, Rinv_0_lt_compat; exact PD).
  replace (bpow radix2 (-53) * Q) with (bpow radix2 (-53) * (Q * D) * / D) by (field; lra).
  apply Rmult_le_compat_r; [apply Rlt_le, Rinv_0_lt_compat; exact PD | exact Rp]. }
pose proof (Rabs_le_inv _ _ X) as Xi. pose proof (Rabs_le_inv _ _ Rp') as Pi.
(* [n - p] is exact (Sterbenz). *)
assert (Hpr : p' / 2 <= r <= 2 * p') by (rewrite B53 in Xi, Pi; lra).
assert (Gd : generic_format radix2 fexp64 (N - B2R p)).
{ apply sterbenz; [typeclasses eauto .. | apply generic_format_B2R | apply generic_format_B2R |].
  rewrite EN, EP. split.
  - replace (p' * D / 2) with (p' / 2 * D) by field. apply Rmult_le_compat_r; lra.
  - rewrite <- Rmult_assoc. apply Rmult_le_compat_r; lra. }
assert (D328 : forall z, Rabs z <= 4 -> Rabs (z * D) <= MAX).
{ intros z Hz. apply le_MAX_330. rewrite Rabs_mult, (Rabs_pos_eq D) by lra.
  change 330%Z with (2 + 328)%Z. rewrite bpow_plus. change (bpow radix2 2) with 4.
  apply Rmult_le_compat; [apply Rabs_pos | lra .. ]. }
destruct (sub_below_max n p Fn Fp) as (Fs & Es & _).
{ fold N. rewrite EN, EP, <- Rmult_minus_distr_r. apply D328, Rabs_le.
  rewrite B53 in Xi, Pi. lra. }
fold N in Es. rewrite (round_generic _ _ _ _ Gd) in Es.
(* So [(n - p) - pe] is [RN(n - q d)]. *)
assert (Er : B2R (sub n p) - B2R pe = (r - Q) * D) by (rewrite Es, Ee, EN; ring).
destruct (sub_below_max (sub n p) pe Fs Fe) as (Fr & ER & _).
{ rewrite Er. apply D328, Rabs_le. rewrite B53 in Xi. lra. }
rewrite Er in ER.
set (m := sub (sub n p) pe) in *. clearbody m.
set (rho := B2R m * / D).
assert (Rm : Rabs (rho - (r - Q)) <=
             bpow radix2 (-53) * Rabs (r - Q) + bpow radix2 (-747)).
{ pose proof (FastExpErr.rn_err ((r - Q) * D)) as H. rewrite <- ER in H.
  rewrite Rabs_mult, (Rabs_pos_eq D) in H by lra.
  assert (PI : 0 < / D) by (apply Rinv_0_lt_compat; exact PD).
  replace (rho - (r - Q)) with ((B2R m - (r - Q) * D) * / D) by (unfold rho; field; lra).
  rewrite Rabs_mult, (Rabs_pos_eq (/ D)) by lra.
  apply Rle_trans with
    ((bpow radix2 (-53) * (Rabs (r - Q) * D) + bpow radix2 (-1075)) * / D).
  { apply Rmult_le_compat_r; lra. }
  replace ((bpow radix2 (-53) * (Rabs (r - Q) * D) + bpow radix2 (-1075)) * / D)
    with (bpow radix2 (-53) * Rabs (r - Q) + bpow radix2 (-1075) * / D) by (field; lra).
  apply Rplus_le_compat_l.
  change (-747)%Z with (-1075 + 328)%Z. rewrite (bpow_plus radix2 (-1075) 328).
  apply Rmult_le_compat_l; [apply bpow_ge_0 | lra]. }
assert (T0 : 0 <= bpow radix2 (-747)) by apply bpow_ge_0.
assert (TQ : bpow radix2 (-747) * 1000000000000000000000000000000000000000000 <= Q).
{ apply Rle_trans with (bpow radix2 (-747) * bpow radix2 140).
  - apply Rmult_le_compat_l; [exact T0|]. cbn [bpow radix_val radix2]. lra.
  - rewrite <- bpow_plus. apply Rle_trans with (2 := proj1 Bq). apply bpow_le. lia. }
destruct (quot_low Q r (D * V) rho (B2R ql) (bpow radix2 (-53)) (bpow radix2 (-747))
            B53 T0 TQ W1 X Rm) as (Brw & K).
assert (Erw : rho * (D * V) = B2R m * V) by (unfold rho; field; lra).
rewrite Erw in Brw, K.
destruct (mul_below_max m v Fr Fv) as (Fl & El & _).
{ fold V. apply le_MAX_330. apply Rle_trans with (1 := Brw).
  apply Rle_trans with (bpow radix2 1); [|apply bpow_le; lia].
  change (bpow radix2 1) with 2. rewrite B53. lra. }
fold V in El. rewrite Eql in Fl, El.
destruct K as (K1 & K2).
{ rewrite El. apply Rle_trans with (1 := FastExpErr.rn_err _).
  apply Rplus_le_compat_l. apply bpow_le. lia. }
split; [exact Fq|]. split; [exact Fl|]. split; [exact Bq|].
assert (BB : 1 + bpow radix2 (-50) = 1 + 8 * bpow radix2 (-53) /\
             bpow radix2 (-52) = 2 * bpow radix2 (-53) /\
             bpow radix2 (-102) = 16 * bpow radix2 (-53) * bpow radix2 (-53))
  by (cbn [bpow radix_val radix2]; lra).
destruct BB as (B1 & B2 & B3). rewrite B1, B2, B3.
split; [exact K1 | exact K2].
Qed.

(** [row_quot] returns the same with and without an FMA. *)
Lemma row_quot_fma :
  forall n d, row_args n d -> DyadicAtan.row_quot true n d = DyadicAtan.row_quot false n d.
Proof.
intros n d H.
pose proof (row_quot_q n d H) as S. cbv zeta in S.
destruct S as (_ & _ & _ & _ & Fq & _).
unfold DyadicAtan.row_quot. cbv zeta.
rewrite (two_prod_err_fma_eq _ d Fq (proj1 (proj2 H)) (row_quot_exact true n d H)
           (row_quot_exact false n d H)).
reflexivity.
Qed.

(** ** The index and [h] *)

(** The index [i] is the integer nearest [128 q], and [h = q - i / 128] is
    exact. For [i <> 0], [q >= 1 / 256], so [q] and [i / 128] are multiples
    of [2^-60]. *)
Lemma row_index :
  forall q, is_finite q = true -> bpow radix2 (-28) <= B2R q <= 1 ->
  (0 <= row_i q <= 128)%Z /\ is_finite (row_h q) = true /\
  B2R (row_h q) = B2R q - IZR (row_i q) / 128 /\ Rabs (B2R (row_h q)) <= / 256 /\
  (row_i q = 0%Z -> bpow radix2 (-28) <= B2R (row_h q)) /\
  (row_i q <> 0%Z -> B2R (row_h q) = 0 \/ bpow radix2 (-60) <= Rabs (B2R (row_h q))).
Proof.
intros q Fq Hq. unfold row_i, row_h. cbv zeta.
assert (F128 : is_finite (from_bits 0x4060000000000000) = true) by reflexivity.
assert (FS : is_finite DyadicExp.shifter = true) by reflexivity.
assert (Fi : is_finite (from_bits 0x3f80000000000000) = true) by reflexivity.
lit (from_bits 0x4060000000000000) H128q.
lit DyadicExp.shifter HS.
lit (from_bits 0x3f80000000000000) Hiq.
assert (H128 : B2R (from_bits 0x4060000000000000) = 128) by (rewrite H128q; lra).
assert (Hi : B2R (from_bits 0x3f80000000000000) = / 128) by (rewrite Hiq; lra).
clear H128q Hiq.
set (W := from_bits 0x4060000000000000) in *.
set (S := DyadicExp.shifter) in *.
set (I := from_bits 0x3f80000000000000) in *.
assert (B : bpow radix2 52 = 4503599627370496 /\ bpow radix2 53 = 9007199254740992 /\
            bpow radix2 (-28) = / 268435456 /\ bpow radix2 7 = 128 /\
            bpow radix2 (-7) = / 128)
  by (repeat split; reflexivity).
destruct B as (B52 & B53 & B28 & B7 & B7').
rewrite B28 in Hq |- *.
(* [128 q] is exact. *)
destruct (mul_below_max q W Fq F128) as (FM & HM & _).
{ apply FastExpReduce.le_MAX, Rabs_le. rewrite H128. lra. }
assert (G7 : generic_format radix2 fexp64 (128 * B2R q)).
{ replace (128 * B2R q) with (B2R q * bpow radix2 7) by (rewrite B7; ring).
  apply mult_bpow_pos_exact_FLT; [apply generic_format_B2R | lia]. }
assert (EM : B2R (mul q W) = 128 * B2R q).
{ rewrite HM, H128, (Rmult_comm (B2R q)).
  apply round_generic; [typeclasses eauto | exact G7]. }
set (M := mul q W) in *.
(* [128 q + SHIFTER] is in [[2^52, 2^53)], so it rounds to an integer [m]. *)
destruct (add_below_max M S FM FS) as (FU & HU & _).
{ apply FastExpReduce.le_MAX, Rabs_le. rewrite EM, HS. lra. }
set (U := add M S) in *.
assert (Hv : bpow radix2 52 <= B2R M + B2R S < bpow radix2 53)
  by (rewrite EM, HS, B52, B53; lra).
rewrite (FastExpReduce.RN_int _ Hv) in HU.
pose proof (Znearest_half (fun x => negb (Z.even x)) (B2R M + B2R S)) as Hm.
set (m := Znearest (fun x => negb (Z.even x)) (B2R M + B2R S)) in *.
apply Rabs_le_inv in Hm.
set (n := (m - 6755399441055744)%Z).
assert (Hn : IZR n = B2R U - B2R S) by (unfold n; rewrite minus_IZR, HU, HS; lra).
assert (Hnr : - / 2 <= 128 * B2R q - IZR n <= / 2) by (rewrite Hn, HU, <- EM; lra).
assert (Hn0 : (0 <= n)%Z) by (cut (-1 < n)%Z; [lia|]; apply lt_IZR; lra).
assert (Hn128 : (n <= 128)%Z) by (cut (n < 129)%Z; [lia|]; apply lt_IZR; lra).
assert (Hnb : 0 <= IZR n <= 128) by (split; apply IZR_le; lia).
(* [ks - SHIFTER] is [n] exactly. *)
destruct (sub_below_max U S FU FS) as (Fk & Hk & _).
{ apply FastExpReduce.le_MAX, Rabs_le. rewrite <- Hn. lra. }
assert (Ek : B2R (sub U S) = IZR n).
{ rewrite Hk, <- Hn. apply round_generic; [typeclasses eauto|].
  apply FastExpReduce.format_int. lia. }
rewrite (FastExpReduce.shifter_bits U n Fk Ek ltac:(lia)).
set (k := sub U S) in *. clearbody k.
(* [c = n / 128] exactly. *)
assert (Gc : generic_format radix2 fexp64 (IZR n / 128)).
{ replace (IZR n / 128) with (IZR n * bpow radix2 (-7)) by (rewrite B7'; lra).
  apply FastExpReduce.format_mult; lia. }
destruct (mul_below_max k I Fk Fi) as (Fc & Hc & _).
{ apply FastExpReduce.le_MAX, Rabs_le. rewrite Ek, Hi. lra. }
assert (Ec : B2R (mul k I) = IZR n / 128).
{ rewrite Hc, Ek, Hi. change (IZR n * / 128) with (IZR n / 128).
  apply round_generic; [typeclasses eauto | exact Gc]. }
set (c := mul k I) in *. clearbody c.
(* [q - c] is exact: [c = 0], or Sterbenz as [n >= 1]. *)
assert (Gh : generic_format radix2 fexp64 (B2R q - IZR n / 128)).
{ destruct (Z.eq_dec n 0) as [Z|Z].
  - rewrite Z. replace (B2R q - 0 / 128) with (B2R q) by lra. apply generic_format_B2R.
  - assert (1 <= IZR n) by (apply IZR_le; lia).
    apply sterbenz; [typeclasses eauto .. | apply generic_format_B2R | exact Gc |]. lra. }
destruct (sub_below_max q c Fq Fc) as (Fh & Hh & _).
{ apply FastExpReduce.le_MAX, Rabs_le. rewrite Ec. lra. }
rewrite Ec, round_generic in Hh by (typeclasses eauto || exact Gh).
rewrite Hh.
split; [lia|]. split; [exact Fh|]. split; [reflexivity|].
split; [apply Rabs_le; lra|].
split.
{ intros Z. rewrite Z. lra. }
intros Z.
assert (N1 : 1 <= IZR n) by (apply IZR_le; lia).
(* [q >= 2^-8] is a multiple of [2^-60]. *)
assert (B8 : bpow radix2 (-8) = / 256) by reflexivity.
assert (Hce : (-60 <= cexp radix2 fexp64 (B2R q))%Z).
{ assert (Mg : (-7 <= mag radix2 (B2R q))%Z).
  { apply mag_ge_bpow. change (-7 - 1)%Z with (-8)%Z. rewrite B8, Rabs_pos_eq; lra. }
  unfold cexp, FLT_exp. lia. }
destruct (FastExpReduce.format_mult_inv (B2R q) (-60) (generic_format_B2R _ _ q) Hce)
  as (a & Ha).
assert (Hz : B2R q - IZR n / 128 = IZR (a - n * 2 ^ 53) * bpow radix2 (-60)).
{ rewrite minus_IZR, mult_IZR, Rmult_minus_distr_r, <- Ha, Rmult_assoc.
  replace (IZR (2 ^ 53) * bpow radix2 (-60)) with (/ 128)
    by (cbn [bpow radix_val radix2]; lra).
  reflexivity. }
rewrite Hz.
destruct (Z.eq_dec (a - n * 2 ^ 53) 0) as [Z0|Z0].
- left. rewrite Z0. ring.
- right. rewrite Rabs_mult, (Rabs_pos_eq (bpow radix2 (-60))) by apply bpow_ge_0.
  rewrite <- (Rmult_1_l (bpow radix2 (-60))) at 1.
  apply Rmult_le_compat_r; [apply bpow_ge_0|].
  rewrite <- abs_IZR. apply IZR_le. lia.
Qed.
