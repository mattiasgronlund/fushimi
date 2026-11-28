(** * The table index of the fast path of atan

    [fast_atan_core] and [fast_atan1] of [DyadicAtan] in [Model.v] read
    [ATAN_TABLE] at the index [i], [ks.to_bits() as i32 as i64] in the
    Rust, with [nth], which [Model.v] does not let fail: a negative [i],
    or one of at least 65, would make the Rust's [ATAN_TABLE[i as usize]]
    panic, and the model would read row 0 or its default. For an argument
    [th] in [[2^-61, 129/128]] ([core_arg]), [i] lies in
    [[0, length ATAN_TABLE)] ([fast_atan_index], from
    [FastAtanCore.core_kf] and [FastAtanCore.core_bits]). The arguments
    that [fast_atan_pos] and [fast_atan_pos1] pass, for [t] in
    [[2^-27, 2^54)] ([fast_atan_pos_arg]), that [fast_atan2_pos] and
    [fast_atan2_pos1] pass where they call the core, for [a > 0] and
    [b > 0] ([fast_atan2_pos_arg]), and that [fast_asin_atan] passes, for
    [t] in [[2^-27, 1)] ([fast_asin_atan_arg]), satisfy [core_arg], with
    and without an FMA. The ranges of the hypotheses are those of the
    arguments that the drivers pass after their rules
    ([FastAtan.fast_atan_dir_range] and [FastAsin.fast_asin_range], for
    example) and, for asin and acos, after the rules of their fast paths,
    but the theorems below do not state that. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Encoding Elementary TwoSum DyDriver FastAtanTables
  FastAtanCore FastAtanAsm FastAtanQuot FastAtan1Quot FastAsinQuot.
From Fushimi Require DyExp FastLogReduce FastAtan.

Open Scope R_scope.

(** The arguments of [fast_atan_core] and [fast_atan1] for which their
    proofs hold. *)
Definition core_arg (th : f64) : Prop :=
  is_finite th = true /\ bpow radix2 (-61) <= B2R th <= 129 / 128.

Theorem fast_atan_index :
  forall th, core_arg th ->
  (0 <= DyadicExp.low_i32 (to_bits (add (mul th (from_bits 0x4050000000000000)) DyadicExp.shifter))
     < Z.of_nat (length DyadicAtan.ATAN_TABLE))%Z.
Proof.
intros th H. unfold core_arg in H. destruct H as (Fth & Hth).
(* The index is [to_i64 kf], in [[0, 64]]. *)
rewrite (core_bits th Fth Hth).
pose proof (core_kf th Fth Hth) as K. cbv zeta in K. destruct K as (_ & _ & Hi & _).
assert (L : length DyadicAtan.ATAN_TABLE = 65%nat) by (vm_compute; reflexivity).
rewrite L. change (Z.of_nat 65) with 65%Z. lia.
Qed.

(** [fast_atan_pos] and [fast_atan_pos1]: [t] itself for [t <= 1], and
    [1 / t] by [Fast.dd_div] or [fast_recip] above. *)
Theorem fast_atan_pos_arg :
  forall fma t,
  is_finite t = true -> bpow radix2 (-27) <= B2R t < bpow radix2 54 ->
  (le t DyadicExp.one = true -> core_arg t) /\
  (forall m k qh ql,
   le t DyadicExp.one = false -> DyadicAtan.split t = (m, k) ->
   Fast.dd_div fma DyadicExp.one zero m zero = (qh, ql) ->
   core_arg (mul qh (DyadicExp.two_pow (- k)))) /\
  (forall qh ql,
   le t DyadicExp.one = false -> DyadicAtan.fast_recip fma t = (qh, ql) -> core_arg qh).
Proof.
intros fma t Ft Ht. unfold core_arg.
destruct FastLogReduce.one_R as (F1 & E1).
split; [|split].
- (* [t <= 1]: [2^-61 <= 2^-27 <= t]. *)
  intros Le. split; [exact Ft|].
  assert (Ht1 : B2R t <= 1).
  { rewrite <- E1. exact (FastRound.ge_true DyadicExp.one t F1 Ft Le). }
  split; [|lra]. apply Rle_trans with (2 := proj1 Ht). apply bpow_le. lia.
- (* [t > 1] by [dd_div]: [big_input]. *)
  intros m k qh ql Le Es Ed.
  assert (Ht1 : 1 < B2R t).
  { rewrite <- E1. exact (FastRound.ge_false DyadicExp.one t F1 Ft Le). }
  destruct (big_input fma t m k qh ql Ft (conj Ht1 (proj2 Ht)) Es Ed) as (_ & _ & S).
  cbv zeta in S. destruct S as (Fth & _ & Hth & _).
  split; [exact Fth | exact Hth].
- (* [t > 1] by [fast_recip]: [2^-61 <= 2^-54 <= qh <= 1]. *)
  intros qh ql Le Er.
  assert (Ht1 : 1 < B2R t).
  { rewrite <- E1. exact (FastRound.ge_false DyadicExp.one t F1 Ft Le). }
  destruct (fast_recip_correct fma t qh ql Ft (conj Ht1 (proj2 Ht)) Er) as (Fq & _ & Hq & _).
  split; [exact Fq|].
  assert (B : bpow radix2 (-61) <= bpow radix2 (-54)) by (apply bpow_le; lia).
  lra.
Qed.

(** [fast_atan2_pos] and [fast_atan2_pos1] where [en - ed >= -60]: the
    quotient of the smaller by the larger of [a] and [b], by [Fast.dd_div]
    or [fast_quot] of their significands, scaled by [2^(en - ed)]. *)
Theorem fast_atan2_pos_arg :
  forall fma a b n d mn en md ed qh ql,
  is_finite a = true -> is_finite b = true -> 0 < B2R a -> 0 < B2R b ->
  (if gt a b then (b, a) else (a, b)) = (n, d) ->
  DyadicAtan.split n = (mn, en) -> DyadicAtan.split d = (md, ed) -> (-60 <= en - ed)%Z ->
  (Fast.dd_div fma mn zero md zero = (qh, ql) \/ DyadicAtan.fast_quot fma mn md = (qh, ql)) ->
  core_arg (mul qh (DyadicExp.two_pow (en - ed))).
Proof.
intros fma a b n d mn en md ed qh ql Fa Fb Ha Hb End Esn Esd Le Eq. unfold core_arg.
destruct (FastAtan.atan2_nd a b false n d Fa Fb Ha Hb End) as (Fn & Fd & Hnd & _).
destruct (FastAtan.atan2_split n d mn en md ed Fn Fd Hnd Esn Esd)
  as (Fmn & Fmd & Hmn & Hmd & Q & Hj & Hq01).
(* Either quotient is within [2^-98] of [mn / md] ([fast_quot] within
   [2^-105]). *)
assert (Hqf : is_finite qh = true /\ is_finite ql = true /\
  Rabs (B2R qh + B2R ql - B2R mn / B2R md) <= bpow radix2 (-98) * (B2R mn / B2R md) /\
  / 2 <= B2R qh < 2 /\ Rabs (B2R ql) <= bpow radix2 (-53) * B2R qh).
{ destruct Eq as [Ed | Ef].
  - destruct (quot_facts fma mn md qh ql Fmn Fmd Hmn Hmd Ed)
      as (Fqh & Fql & _ & Hq & Hqh & Hql & _).
    exact (conj Fqh (conj Fql (conj Hq (conj Hqh Hql)))).
  - destruct (fast_quot_correct fma mn md qh ql Fmn Fmd Hmn Hmd Ef)
      as (Fqh & Fql & _ & Hq & Hqh & Hql & Hr).
    split; [exact Fqh|]. split; [exact Fql|]. split; [|exact (conj Hqh Hql)].
    apply Rle_trans with (1 := Hq).
    apply Rmult_le_compat_r; [lra | apply bpow_le; lia]. }
destruct Hqf as (Fqh & Fql & Hq & Hqh & Hql).
(* The core's input at [n / d = mn / md 2^(en - ed) <= 1]. *)
pose proof (scaled_input qh ql _ (en - ed) Fqh Fql Hq Hqh Hql (conj Le Hj)
  ltac:(rewrite <- Q; lra)) as S.
cbv zeta in S. destruct S as (Fth & _ & Hth & _).
split; [exact Fth | exact Hth].
Qed.

(** [fast_asin_atan]: [t / √(1 - t^2)] or its inverse. *)
Theorem fast_asin_atan_arg :
  forall fma t rh rl qh ql,
  is_finite t = true -> bpow radix2 (-27) <= B2R t < 1 ->
  DyadicAtan.fast_sqrt1m fma t = (rh, rl) ->
  (if le t DyadicAtan.asin_s then Fast.dd_div fma t zero rh rl
   else Fast.dd_div fma rh rl t zero) = (qh, ql) ->
  core_arg qh.
Proof.
intros fma t rh rl qh ql Ft Ht Es Ed. unfold core_arg.
destruct (asin_quot fma t rh rl qh ql Ft Ht Es Ed) as (Fq & _ & Hq & _).
split; [exact Fq | exact Hq].
Qed.
