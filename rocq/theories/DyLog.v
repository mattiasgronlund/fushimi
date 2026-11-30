(** * ln, log2 and log10 in the dyadic kernel

    [ln_dir], [log2_dir] and [log10_dir] of [DyadicLog] in [Model.v]
    compute [ln], [Rlog2] and [Rlog10] of a finite [x > 0] in the
    direction [up]: by the rule for the exact powers of 10 of
    [DyLogRules.v] where it applies, and otherwise by the driver, with the
    enclosures of [ev_ln_correct] and the others. [ln_dir_post] and the
    others prove this for any driver [z] and property [post] that holds of
    every correct rounding ([rounds_post]) and that [z] gives
    ([driver_post]). So with [ziv_strict] the kernel rounds correctly where
    it returns ([ln_dir_correct] and the others, by [ziv_strict_correct]
    of [DyDriver.v]), the Rust returns the same value there
    ([ln_dir_strict] and the others), and wherever the Rust returns, its
    result is at or above the exact value if [up], and at or below it
    otherwise ([ln_dir_side] and the others, by [ziv_side]). [log2 x] is
    [e + (ln x - e ln 2) / ln 2] with [e] and the enclosure of [reduce],
    and [log10 x] is [ln x / ln 10], with the enclosures of ln 2 and ln 10
    of [DyConst.v]. That a rounding test passes by the cap is not
    proved. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal DyRound DyConv DyOps DyDriver
  DyGrow DyConst DyExpCore DyExpRules DyExp ExpReal DyLogRules DyLogCore FastLog.
From Fushimi Require Encoding Decompose FastLogFin.

Open Scope Z_scope.

(** ** Helpers *)

(** The enclosure [[h, h] + l] of ln 2 or ln 10, from the split of
    [DyConst.v]. *)
Lemma split_sum :
  forall n h l c r,
  level_ok n -> dy_ok n h -> - 2 ^ 13 <= Dyadic.dy_exp h <= 2 ^ 13 ->
  encl_ok n l -> encl_le (2 ^ 14) l -> encl_has l (r - Dyadic.dy_R h) ->
  Dyadic.encl_add n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} l = Some c ->
  encl_ok n c /\ encl_le (2 ^ 15) c /\ encl_has c r.
Proof.
intros n h l c r Hn Hh Heh Hl HEl Hhl Ec.
destruct (hh_correct n h (2 ^ 13) Hh Heh) as (Ohh & Lhh & Hhh).
destruct (add_step n _ l c _ _ Hn Ohh Hl Lhh HEl ltac:(lia) ltac:(lia) Ec) as (Oc & Lc & Hc).
split; [exact Oc|].
split; [apply (encl_le_mono (Z.max (2 ^ 13) (2 ^ 14) + 2 ^ 13)); [lia | exact Lc]|].
specialize (Hc _ _ Hhh Hhl).
replace (Dyadic.dy_R h + (r - Dyadic.dy_R h))%R with r in Hc by ring. exact Hc.
Qed.

(** [from_f64] of [x] is a dyadic number of value [B2R x], with a small
    exponent. *)
Lemma from_f64_small :
  forall n x d,
  level_ok n -> Dyadic.from_f64 n x = Some d ->
  dy_ok n d /\ exp_small d /\ Dyadic.dy_R d = B2R x.
Proof.
intros n x d Hn Ed.
destruct (from_f64_step n x d Hn Ed) as (Od & He & Vd & _).
split; [exact Od|]. split; [unfold exp_small; lia | exact Vd].
Qed.

(** ** The [Eval]s *)

Lemma ev_ln_correct :
  forall x n a,
  level_ok n -> DyadicLog.ev_ln x n = Some a -> encl_ok n a /\ encl_has a (ln (B2R x)).
Proof.
intros x n a Hn H. unfold DyadicLog.ev_ln in H.
destruct (Dyadic.from_f64 n x) as [d|] eqn:Ed; [|discriminate H].
destruct (from_f64_small n x d Hn Ed) as (Od & Sd & Vd).
destruct (ln_dy_correct n d a Hn Od Sd H) as (_ & Oa & _ & Ha).
rewrite Vd in Ha. split; assumption.
Qed.

Lemma ev_log2_correct :
  forall x n a,
  level_ok n -> DyadicLog.ev_log2 x n = Some a -> encl_ok n a /\ encl_has a (Rlog2 (B2R x)).
Proof.
intros x n a Hn H. unfold DyadicLog.ev_log2 in H.
destruct (Dyadic.from_f64 n x) as [d|] eqn:Ed; [|discriminate H].
destruct (DyadicLog.reduce n d) as [[[e b] less]|] eqn:Er; [|discriminate H].
destruct (DyadicConsts.ln2 n) as [[h l]|] eqn:El; [|discriminate H].
destruct (Dyadic.encl_add n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} l) as [c|] eqn:Ec;
  [|discriminate H].
destruct (Dyadic.encl_div n b c) as [r|] eqn:Erd; [|discriminate H].
destruct (Dyadic.encl_point n DyadicExp.one) as [p1|] eqn:Ep; [|discriminate H].
destruct (DyadicExp.mul_int n p1 e) as [k|] eqn:Ek; [|discriminate H].
destruct (from_f64_small n x d Hn Ed) as (Od & Sd & Vd).
destruct (reduce_correct n d e b less Hn Od Sd Er) as (Hpos & He & Ob & Lb & Hb).
destruct (ln2_correct n h l Hn El) as (Hh & Heh & Hl & HEl & Hhl).
destruct (split_sum n h l c (ln 2) Hn Hh Heh Hl HEl Hhl Ec) as (Oc & Lc & Hc).
destruct (div_step n b c r _ _ Hn Ob Oc Lb Lc ltac:(lia) ltac:(lia) Erd) as (Or & Lr & Hr).
specialize (Hr _ _ Hb Hc).
destruct (point_has n DyadicExp.one p1 Hn Ep) as (Op & Lp & Hp).
rewrite (proj2 one_B2R) in Hp.
destruct (mul_int_step n p1 e k _ Hn Op Lp ltac:(lia) He Ek) as (Ok & Lk & Hk).
specialize (Hk _ Hp).
rewrite Vd in Hr.
pose proof ln_2_pos as L2.
(* [log2 x = e + (ln x - e ln 2) / ln 2], with the sign of the second
   term outside the division. *)
destruct less.
- destruct (neg_step n r _ Hn Or Lr) as (On & Ln & Hn').
  specialize (Hn' _ Hr).
  destruct (add_step n k _ a _ _ Hn Ok On Lk Ln ltac:(lia) ltac:(lia) H) as (Oa & _ & Ha).
  split; [exact Oa|].
  replace (Rlog2 (B2R x))
    with (1 * IZR e + - ((IZR e * ln 2 - ln (B2R x)) / ln 2))%R; [exact (Ha _ _ Hk Hn')|].
  unfold Rlog2, Rlog. field. lra.
- destruct (add_step n k r a _ _ Hn Ok Or Lk Lr ltac:(lia) ltac:(lia) H) as (Oa & _ & Ha).
  split; [exact Oa|].
  replace (Rlog2 (B2R x))
    with (1 * IZR e + (ln (B2R x) - IZR e * ln 2) / ln 2)%R; [exact (Ha _ _ Hk Hr)|].
  unfold Rlog2, Rlog. field. lra.
Qed.

Lemma ev_log10_correct :
  forall x n a,
  level_ok n -> DyadicLog.ev_log10 x n = Some a -> encl_ok n a /\ encl_has a (Rlog10 (B2R x)).
Proof.
intros x n a Hn H. unfold DyadicLog.ev_log10 in H.
destruct (DyadicConsts.ln10 n) as [[h l]|] eqn:El; [|discriminate H].
destruct (Dyadic.from_f64 n x) as [d|] eqn:Ed; [|discriminate H].
destruct (DyadicLog.ln_dy n d) as [y|] eqn:Ey; [|discriminate H].
destruct (Dyadic.encl_add n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} l) as [c|] eqn:Ec;
  [|discriminate H].
destruct (from_f64_small n x d Hn Ed) as (Od & Sd & Vd).
destruct (ln_dy_correct n d y Hn Od Sd Ey) as (_ & Oy & Ly & Hy).
destruct (ln10_correct n h l Hn El) as (Hh & Heh & Hl & HEl & Hhl).
destruct (split_sum n h l c (ln 10) Hn Hh Heh Hl HEl Hhl Ec) as (Oc & Lc & Hc).
destruct (div_step n y c a _ _ Hn Oy Oc Ly Lc ltac:(lia) ltac:(lia) H) as (Oa & _ & Ha).
split; [exact Oa|].
rewrite Vd in Hy. exact (Ha _ _ Hy Hc).
Qed.

(** [log2 (2^k) = k]. *)
Lemma Rlog2_bpow : forall k, Rlog2 (bpow radix2 k) = IZR k.
Proof.
intros k. unfold Rlog2, Rlog. rewrite bpow_exp2, ln_exp.
pose proof ln_2_pos. field. lra.
Qed.

(** A [c > 0] with [c & (c - 1) = 0], the test of [is_power_of_two], is
    [2^t] for [t = trailing_zeros 64 c]. *)
Lemma land_pred_pow2 :
  forall c, 0 < c -> Z.land c (c - 1) = 0 ->
  0 <= trailing_zeros 64 c /\ c = 2 ^ trailing_zeros 64 c.
Proof.
intros c Hc Hl.
assert (Hct : exists t, 0 <= t /\ c = 2 ^ t).
{ exists (Z.log2 c). split; [apply Z.log2_nonneg|].
  destruct (Z.log2_spec c Hc) as (Hlo & Hhi).
  destruct (Z.eq_dec c (2 ^ Z.log2 c)) as [E|E]; [exact E|exfalso].
  (* Otherwise [2^t < c < 2^(t+1)] for [t = log2 c], so [2^t <= c - 1]
     and bit [t] is set in both [c] and [c - 1]. [lia] does not prove the
     bounds with the powers of two in place, so they are generalized. *)
  assert (Hp : 0 < 2 ^ Z.log2 c) by (apply Z.pow_pos_nonneg; [lia|apply Z.log2_nonneg]).
  assert (Hc1 : 2 ^ Z.log2 c <= c - 1 < 2 ^ Z.succ (Z.log2 c) /\ 0 < c - 1).
  { revert Hlo Hhi E Hp. generalize (2 ^ Z.log2 c) (2 ^ Z.succ (Z.log2 c)). intros p q. lia. }
  assert (Hl1 : Z.log2 (c - 1) = Z.log2 c)
    by (apply Z.log2_unique; [apply Z.log2_nonneg|exact (proj1 Hc1)]).
  assert (H1 : Z.testbit c (Z.log2 c) = true) by (apply Z.bit_log2; exact Hc).
  assert (H2 : Z.testbit (c - 1) (Z.log2 c) = true)
    by (rewrite <- Hl1; apply Z.bit_log2; exact (proj2 Hc1)).
  pose proof (Z.land_spec c (c - 1) (Z.log2 c)) as H3.
  rewrite Hl, H1, H2, Z.testbit_0_l in H3. discriminate H3. }
destruct Hct as (t & Ht & ->).
(* [2^t & -2^t = 2^t]: [-2^t] is [!(2^t - 1)], whose bits from [t] up
   are set. *)
assert (Hland : Z.land (2 ^ t) (- 2 ^ t) = 2 ^ t).
{ apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_opp, <- Z.ones_equiv, Z.testbit_ones, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec t n); destruct (Z.leb_spec 0 n); destruct (Z.ltb_spec n t); cbn;
    try reflexivity; exfalso; lia. }
assert (Htz : trailing_zeros 64 (2 ^ t) = t).
{ unfold trailing_zeros.
  assert (Hp : 0 < 2 ^ t) by (apply Z.pow_pos_nonneg; lia).
  destruct (Z.eqb_spec (2 ^ t) 0) as [E|_]; [lia|].
  rewrite Hland. apply Z.log2_pow2, Ht. }
rewrite Htz. split; [exact Ht|reflexivity].
Qed.

(** ** The directed functions *)

(** Where [log2_pow2] returns at a finite [x > 0], it returns the [f64]
    [log2 x], which is [zero] where it is 0. *)
Lemma log2_pow2_spec :
  forall x v, is_finite x = true -> (0 < B2R x)%R -> DyadicLog.log2_pow2 x = Some v ->
  is_finite v = true /\ B2R v = Rlog2 (B2R x) /\ (B2R v <> 0%R \/ v = zero).
Proof.
intros x v Fx Hx H.
destruct (Encoding.to_bits_finite x Fx) as (c & Hc & Hb).
destruct (Encoding.from_bits_finite (Bsign x) c Hc) as (_ & _ & Hxc).
rewrite <- Hb, Encoding.from_to_bits in Hxc.
(* The sign bit is clear, as [x > 0]. *)
assert (Hs : Bsign x = false).
{ destruct (Encoding.magnitude_bounds c (proj1 Hc)) as ((Hm0 & _) & _).
  destruct (Bsign x); [|reflexivity]. exfalso. lra. }
rewrite Hs in Hb, Hxc.
(* Each branch returns [k as f64] where [x = 2^k]. *)
assert (Hv : forall k, Z.abs k < 2 ^ 53 -> DyadicLog.of_i64 k = v -> B2R x = bpow radix2 k ->
  is_finite v = true /\ B2R v = Rlog2 (B2R x) /\ (B2R v <> 0%R \/ v = zero)).
{ intros k Hk <- Ek. destruct (FastLogFin.fl_of_i64 k Hk) as (Fk & Vk).
  split; [exact Fk|]. rewrite Vk, Ek, Rlog2_bpow. split; [reflexivity|].
  destruct (Z.eq_dec k 0) as [->|Ek0]; [right; reflexivity|left; apply not_0_IZR, Ek0]. }
unfold DyadicLog.log2_pow2 in H. rewrite Hb, Decompose.frac_finite in H by exact Hc.
rewrite Z.shiftr_div_pow2 in H by lia.
change (Encoding.sign_bit false) with 0 in H. rewrite Z.add_0_l in H.
cbv zeta in H.
destruct (Z.eqb_spec (c mod 2^52) 0) as [F0|F0].
- (* A normal [x]: a stored significand of 0 makes [x = 2^(E - 1023)] for
     the biased exponent [E], which is not 0 as [x <> 0]. *)
  injection H as H.
  assert (HE : 1 <= c / 2^52 <= 2046).
  { destruct (Z.eq_dec (c / 2^52) 0) as [E|E]; [|Encoding.zlia].
    exfalso. assert (c = 0) as -> by Encoding.zlia.
    rewrite Encoding.magnitude_0 in Hxc. lra. }
  apply (Hv (c / 2^52 - 1023)); [lia|exact H|].
  rewrite Hxc. unfold Encoding.magnitude, Encoding.mant, Encoding.expo, F2R. cbn [Fnum Fexp].
  destruct (Z.eqb_spec (c / 2^52) 0) as [E|_]; [lia|].
  rewrite F0, Z.add_0_l, Z.max_l by lia.
  change (IZR (2^52)) with (bpow radix2 52). rewrite <- bpow_plus. f_equal. lia.
- (* A subnormal [x = c 2^-1074] (the [b == f] test: the biased exponent
     is 0) with [c = 2^t] a power of two. *)
  destruct ((c =? c mod 2^52) && (Z.land (c mod 2^52) (c mod 2^52 - 1) =? 0)) eqn:T;
    [|discriminate H].
  (* [injection] computes [2^52] in [H]: fold it back. *)
  injection H as H.
  apply andb_prop in T as (T1 & T2). apply Z.eqb_eq in T1, T2.
  change (Z.pow_pos 2 52) with (2 ^ 52) in H.
  rewrite <- T1 in H, T2, F0.
  assert (Hc0 : 0 < c) by lia.
  assert (Hc52 : c < 2 ^ 52) by (rewrite T1; exact (proj2 (Z.mod_pos_bound c (2 ^ 52) eq_refl))).
  destruct (land_pred_pow2 c Hc0 T2) as (Ht & Hct).
  set (t := trailing_zeros 64 c) in H, Ht, Hct. clearbody t.
  assert (Ht52 : t < 2 ^ 52).
  { apply (Z.lt_trans _ c); [|exact Hc52]. rewrite Hct.
    apply Z.pow_gt_lin_r; [reflexivity|exact Ht]. }
  assert (Hk : Z.abs (t - 1074) < 2 ^ 53) by (clear - Ht Ht52; lia).
  apply (Hv (t - 1074) Hk H).
  rewrite Hxc. unfold Encoding.magnitude, Encoding.mant, Encoding.expo, F2R. cbn [Fnum Fexp].
  rewrite (Z.div_small c (2 ^ 52)) by (split; [exact (proj1 Hc)|exact Hc52]).
  change (0 =? 0) with true. cbv iota. change (Z.max 0 1 - 1075) with (-1074).
  rewrite <- T1, Hct.
  replace (IZR (2 ^ t)) with (bpow radix2 t) by (symmetry; apply (IZR_Zpower radix2 t Ht)).
  rewrite <- bpow_plus. f_equal; ring.
Qed.

Lemma ln_dir_post :
  forall z post, rounds_post post -> driver_post z post ->
  forall x up v,
  is_finite x = true -> log_dom (B2R x) -> DyadicLog.ln_dir_with z x up = Some v ->
  post up (ln (B2R x)) v.
Proof.
intros z post Hp Hz x up v Fx Dx H. unfold DyadicLog.ln_dir_with, DyadicLog.ln_dir_slow in H.
rewrite (log_rules_finite_pos x Fx Dx) in H.
destruct (DyadicLog.fast_ln_dir false x up) eqn:F; cbv iota in H.
{ injection H as <-. apply Hp. exact (fast_ln_dir_correct false x up _ Fx Dx F). }
destruct (Model.eq x DyadicExp.one) eqn:E1.
{ (* ln 1 = 0, which [zero] is. *)
  injection H as <-. apply Hp. unfold rounds. apply rnd_exact; [reflexivity|].
  rewrite (eq_one_R x Fx E1), ln_1. reflexivity. }
eapply (Hz (DyadicLog.ev_ln x) up _); [|exact H].
intros n a Hn Ha. exact (ev_ln_correct x n a Hn Ha).
Qed.

Theorem ln_dir_correct :
  forall x up v,
  is_finite x = true -> log_dom (B2R x) -> DyadicLog.ln_dir_with ziv_strict x up = Some v ->
  mpfr_round f64_format (if up then RNDU else RNDD) (ln (B2R x)) (with_val v).
Proof. exact (ln_dir_post ziv_strict rounds (fun _ _ _ H => H) ziv_strict_correct). Qed.

Theorem ln_dir_side :
  forall x up v,
  is_finite x = true -> log_dom (B2R x) -> DyadicLog.ln_dir x up = Some v ->
  f64_side up (ln (B2R x)) v.
Proof. exact (ln_dir_post Dyadic.ziv f64_side rounds_side ziv_side). Qed.

Theorem ln_dir_strict :
  forall x up v,
  DyadicLog.ln_dir_with ziv_strict x up = Some v -> DyadicLog.ln_dir x up = Some v.
Proof.
intros x up v. unfold DyadicLog.ln_dir, DyadicLog.ln_dir_with, DyadicLog.ln_dir_slow.
destruct (DyadicLog.log_rules x); [exact (fun h => h)|].
destruct (DyadicLog.fast_ln_dir false x up); [exact (fun h => h)|].
destruct (Model.eq x DyadicExp.one); [exact (fun h => h)|apply ziv_strict_ziv].
Qed.

Lemma log2_dir_post :
  forall z post, rounds_post post -> driver_post z post ->
  forall x up v,
  is_finite x = true -> log_dom (B2R x) -> DyadicLog.log2_dir_with z x up = Some v ->
  post up (Rlog2 (B2R x)) v.
Proof.
intros z post Hp Hz x up v Fx Dx H. unfold DyadicLog.log2_dir_with, DyadicLog.log2_dir_slow in H.
rewrite (log_rules_finite_pos x Fx Dx) in H.
destruct (DyadicLog.fast_log2_dir false x up) eqn:F; cbv iota in H.
{ injection H as <-. apply Hp. exact (fast_log2_dir_correct false x up _ Fx Dx F). }
destruct (DyadicLog.log2_pow2 x) as [k|] eqn:P; cbv iota in H.
{ (* [log2_pow2] returns the exact [log2 x]. *)
  injection H as <-. apply Hp. unfold rounds.
  destruct (log2_pow2_spec x k Fx Dx P) as (Fk & Ek & _).
  exact (rnd_exact k _ _ Fk Ek). }
eapply (Hz (DyadicLog.ev_log2 x) up _); [|exact H].
intros n a Hn Ha. exact (ev_log2_correct x n a Hn Ha).
Qed.

Theorem log2_dir_correct :
  forall x up v,
  is_finite x = true -> log_dom (B2R x) -> DyadicLog.log2_dir_with ziv_strict x up = Some v ->
  mpfr_round f64_format (if up then RNDU else RNDD) (Rlog2 (B2R x)) (with_val v).
Proof. exact (log2_dir_post ziv_strict rounds (fun _ _ _ H => H) ziv_strict_correct). Qed.

Theorem log2_dir_side :
  forall x up v,
  is_finite x = true -> log_dom (B2R x) -> DyadicLog.log2_dir x up = Some v ->
  f64_side up (Rlog2 (B2R x)) v.
Proof. exact (log2_dir_post Dyadic.ziv f64_side rounds_side ziv_side). Qed.

Theorem log2_dir_strict :
  forall x up v,
  DyadicLog.log2_dir_with ziv_strict x up = Some v -> DyadicLog.log2_dir x up = Some v.
Proof.
intros x up v. unfold DyadicLog.log2_dir, DyadicLog.log2_dir_with, DyadicLog.log2_dir_slow.
destruct (DyadicLog.log_rules x); [exact (fun h => h)|].
destruct (DyadicLog.fast_log2_dir false x up); [exact (fun h => h)|].
destruct (DyadicLog.log2_pow2 x); [exact (fun h => h)|apply ziv_strict_ziv].
Qed.

Lemma log10_dir_post :
  forall z post, rounds_post post -> driver_post z post ->
  forall x up v,
  is_finite x = true -> log_dom (B2R x) -> DyadicLog.log10_dir_with z x up = Some v ->
  post up (Rlog10 (B2R x)) v.
Proof.
intros z post Hp Hz x up v Fx Dx H. unfold DyadicLog.log10_dir_with in H.
rewrite (log_rules_finite_pos x Fx Dx) in H.
destruct (DyadicLog.fast_log10_dir false x up) eqn:F; cbv iota in H.
{ injection H as <-. apply Hp. exact (fast_log10_dir_correct false x up _ Fx Dx F). }
destruct (List.find (fun k => eq (DyadicExp.pow10 (Z.of_nat k)) x) (List.seq 0 23))
  as [k|] eqn:Ef.
- injection H as <-. apply Hp. exact (log10_pow10_rule x up k Fx Ef).
- apply (Hz (DyadicLog.ev_log10 x) up 2%nat); [|exact H].
  intros n a Hn Ha. exact (ev_log10_correct x n a Hn Ha).
Qed.

Theorem log10_dir_correct :
  forall x up v,
  is_finite x = true -> log_dom (B2R x) -> DyadicLog.log10_dir_with ziv_strict x up = Some v ->
  mpfr_round f64_format (if up then RNDU else RNDD) (Rlog10 (B2R x)) (with_val v).
Proof. exact (log10_dir_post ziv_strict rounds (fun _ _ _ H => H) ziv_strict_correct). Qed.

Theorem log10_dir_side :
  forall x up v,
  is_finite x = true -> log_dom (B2R x) -> DyadicLog.log10_dir x up = Some v ->
  f64_side up (Rlog10 (B2R x)) v.
Proof. exact (log10_dir_post Dyadic.ziv f64_side rounds_side ziv_side). Qed.

Theorem log10_dir_strict :
  forall x up v,
  DyadicLog.log10_dir_with ziv_strict x up = Some v -> DyadicLog.log10_dir x up = Some v.
Proof.
intros x up v. unfold DyadicLog.log10_dir, DyadicLog.log10_dir_with.
destruct (DyadicLog.log_rules x); [exact (fun h => h)|].
destruct (DyadicLog.fast_log10_dir false x up); [exact (fun h => h)|].
destruct (List.find (fun k => eq (DyadicExp.pow10 (Z.of_nat k)) x) (List.seq 0 23));
  [exact (fun h => h)|apply ziv_strict_ziv].
Qed.
