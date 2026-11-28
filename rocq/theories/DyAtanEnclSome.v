(** * atan of the dyadic kernel returns on enclosures

    [series], [atan_series] and [atan_encl] of [DyadicAtan] in [Model.v]
    return ([series_some], [atan_series_some] and [atan_encl_some]) under
    the hypotheses of [series_correct], [atan_series_correct] and
    [atan_encl_correct] of [DyAtanCore.v], and, for [atan_encl], the sign
    [false] of the lower bound that its [assert!] tests. The proofs follow
    those of [DyAtanCore.v], with the lemmas of [DyNoPanic.v] in place of
    each case where an operation returns [None]: each divisor's lower
    bound is above 0, and the square root's operand has an upper bound of
    at least 0. [terms_div_pos]: the divisor [e] of [terms], which
    [Model.v] divides by with [Z.div] rather than the [u64] division of
    the Rust, is above 0 where [terms] divides by it. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal AtanhSeries DyRound DyConv DyOps
  DyDriver DyGrow DyConst DyExpCore DyExp DyExpRules DyLogRules DyLogCore DyLogHyp AtanSeries
  AtanIdent DyConstPi DyAtanCore DyNoPanic.

Open Scope Z_scope.

(** [terms] divides by [e] only where [hi] of [z] is not 0 and its
    exponent is below [-64 n]. *)
Lemma terms_div_pos :
  forall n z,
  Dyadic.is_zero n (Dyadic.en_hi z) = false ->
  (- (64 * Z.of_nat n) <=? Dyadic.dy_exp (Dyadic.en_hi z)) = false ->
  0 < - (64 * Z.of_nat n) - Dyadic.dy_exp (Dyadic.en_hi z).
Proof.
intros n z _ H. apply Z.leb_gt in H. lia.
Qed.

(** A valid enclosure holds its lower bound. *)
Local Lemma lo_has : forall n a, encl_ok n a -> encl_has a (lo_R a).
Proof. intros n a (_ & _ & H). unfold encl_has, lo_R. lra. Qed.

(** ** The loop of [series], as [ac_series_loop_correct] *)

Lemma series_loop_some :
  forall n one_e z Ez,
  level_ok n -> encl_ok n one_e -> encl_le (2 ^ 13) one_e ->
  encl_ok n z -> encl_le Ez z -> 0 <= Ez <= 2 ^ 40 ->
  forall i t Et,
  encl_ok n t -> encl_le Et t -> 0 <= Et -> Et + Z.of_nat i * (Ez + 2 ^ 15) <= 2 ^ 59 ->
  exists t',
  DyadicAtan.series_loop n one_e z i t = Some t' /\ encl_ok n t' /\
  encl_le (Et + Z.of_nat i * (Ez + 2 ^ 15)) t'.
Proof.
intros n one_e z Ez Hn Ho HoE Hz HzE HEz i.
induction i as [|k IH]; intros t Et Ht HtE HEt0 HEt.
- exists t. cbn [DyadicAtan.series_loop]. split; [reflexivity|]. split; [exact Ht|].
  rewrite Z.mul_0_l, Z.add_0_r. exact HtE.
- cbn [DyadicAtan.series_loop].
  rewrite Nat2Z.inj_succ in HEt.
  assert (HEt' : Et <= 2 ^ 59) by nia.
  (* [k < 2^44], as each of the [k + 1] steps adds at least [2^15]. *)
  assert (Hk : 0 < 2 * Z.of_nat k + 1 < 2 ^ 64) by nia.
  assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
  destruct (div_u64_some n one_e (2 * Z.of_nat k + 1) (2 ^ 13) Hn Ho HoE HE13 Hk)
    as (q & Eq & Hq & HqE & _).
  assert (HE1 : 0 <= Ez <= 2 ^ 60) by lia.
  assert (HE2 : 0 <= Et <= 2 ^ 60) by lia.
  destruct (mul_some n z t Ez Et Hn Hz Ht HzE HtE HE1 HE2) as (p & Ep & Hp & HpE & _).
  assert (HE3 : 0 <= 2 ^ 13 + 2 ^ 13 <= 2 ^ 60) by lia.
  assert (HE4 : 0 <= Ez + Et + 2 ^ 13 <= 2 ^ 60) by lia.
  destruct (sub_some n q p _ _ Hn Hq Hp HqE HpE HE3 HE4) as (t1 & Et1 & Ht1 & Ht1E & _).
  rewrite Eq; cbv beta iota. rewrite Ep; cbv beta iota. rewrite Et1; cbv beta iota.
  assert (Ht1E' : encl_le (Et + (Ez + 2 ^ 15)) t1).
  { apply (encl_le_mono (Z.max (2 ^ 13 + 2 ^ 13) (Ez + Et + 2 ^ 13) + 2 ^ 13));
      [lia | exact Ht1E]. }
  assert (HEt1 : 0 <= Et + (Ez + 2 ^ 15)) by lia.
  assert (HEt2 : Et + (Ez + 2 ^ 15) + Z.of_nat k * (Ez + 2 ^ 15) <= 2 ^ 59) by nia.
  destruct (IH t1 (Et + (Ez + 2 ^ 15)) Ht1 Ht1E' HEt1 HEt2) as (t' & A & B & C).
  exists t'. split; [exact A|]. split; [exact B|].
  apply (encl_le_mono (Et + (Ez + 2 ^ 15) + Z.of_nat k * (Ez + 2 ^ 15))); [| exact C].
  rewrite Nat2Z.inj_succ. nia.
Qed.

(** ** [series], [atan_series] and [atan_encl] *)

(** As [series_correct]: the start [[0, 1/(2 terms + 1)]] is a valid
    enclosure with exponents of at most [2^14], and the loop and the
    product by [v] stay below [2^59]. *)
Lemma series_some :
  forall n v E,
  level_ok n -> encl_ok n v -> encl_le E v -> 0 <= E <= 2 ^ 34 ->
  exists c, DyadicAtan.series n v = Some c.
Proof.
intros n v E Hn Hv HvE HE. unfold DyadicAtan.series.
assert (F1 : is_finite DyadicExp.one = true) by (vm_compute; reflexivity).
destruct (point_some n _ Hn F1) as (one_e & E1 & Ho & HoE & _).
destruct (point_has n _ _ Hn E1) as (_ & _ & Ho1). rewrite dexp_one_R in Ho1.
assert (HE1 : 0 <= E <= 2 ^ 60) by lia.
destruct (mul_some n v v E E Hn Hv Hv HvE HvE HE1 HE1) as (z & Ez & Hz & HzE & _).
destruct (from_f64_some n _ Hn F1) as (one_d & Eo & Od & Ld & _).
rewrite E1; cbv beta iota. rewrite Ez; cbv beta iota. rewrite Eo; cbv beta iota.
set (K := DyadicAtan.terms n z).
assert (Hk : 0 <= K <= 898) by exact (ac_terms n z Hn).
clearbody K.
(* The upper bound [hi] of the start is [1 / (2 terms + 1)] rounded up:
   the upper bound of [encl_div_u64] of the point 1. *)
assert (Sd : exp_small one_d) by (unfold exp_small; lia).
assert (Hk64 : 0 < 2 * K + 1 < 2 ^ 64) by lia.
destruct (div_u64_correct n one_d _ true Hn Od Sd Hk64) as (hi & Ehi & _ & _).
destruct (div_u64_correct n one_d _ false Hn Od Sd Hk64) as (lo & Elo & _ & _).
rewrite Ehi; cbv beta iota.
assert (Eoe : one_e = {| Dyadic.en_lo := one_d; Dyadic.en_hi := one_d |}).
{ unfold Dyadic.encl_point in E1. rewrite Eo in E1. injection E1 as <-. reflexivity. }
assert (Eq0 : Dyadic.encl_div_u64 n one_e (2 * K + 1) =
              Some {| Dyadic.en_lo := lo; Dyadic.en_hi := hi |}).
{ rewrite Eoe. unfold Dyadic.encl_div_u64. cbn [Dyadic.en_lo Dyadic.en_hi].
  rewrite Elo, Ehi. reflexivity. }
assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
destruct (div_u64_step n one_e _ _ (2 ^ 13) Hn Ho HoE HE13 Hk64 Eq0) as (Oq & Lq & Vq).
pose proof (Vq _ Ho1) as Vq1. unfold encl_has in Vq1; cbn [Dyadic.en_lo Dyadic.en_hi] in Vq1.
destruct Oq as (_ & Ohi & _). cbn [Dyadic.en_lo Dyadic.en_hi] in Ohi.
destruct Lq as (_ & Lhi). cbn [Dyadic.en_lo Dyadic.en_hi] in Lhi.
destruct (dy_zero_ok n) as (Oz & Vz & _).
assert (Hkp : (0 < IZR (2 * K + 1))%R) by (apply IZR_lt; lia).
assert (Hkq : (0 < 1 / IZR (2 * K + 1))%R) by (apply Rdiv_lt_0_compat; [lra | exact Hkp]).
set (t0 := {| Dyadic.en_lo := Dyadic.dy_zero n; Dyadic.en_hi := hi |}).
assert (Ht0 : encl_ok n t0).
{ unfold encl_ok, t0; cbn [Dyadic.en_lo Dyadic.en_hi].
  split; [exact Oz|]. split; [exact Ohi|]. rewrite Vz. lra. }
assert (Ht0E : encl_le (2 ^ 14) t0).
{ unfold encl_le, t0; cbn [Dyadic.en_lo Dyadic.en_hi Dyadic.dy_zero Dyadic.dy_exp]. lia. }
assert (HEz : 0 <= E + E + 2 ^ 13 <= 2 ^ 40) by lia.
assert (HE0 : 0 <= (2 ^ 14 : Z)) by lia.
assert (HEb : 2 ^ 14 + Z.of_nat (Z.to_nat K) * (E + E + 2 ^ 13 + 2 ^ 15) <= 2 ^ 59).
{ rewrite Z2Nat.id by lia. nia. }
destruct (series_loop_some n one_e z _ Hn Ho HoE Hz HzE HEz _ t0 _ Ht0 Ht0E HE0 HEb)
  as (t & Et & Ht & HtE).
rewrite Et; cbv beta iota.
rewrite Z2Nat.id in HtE by lia.
assert (HE7 : 0 <= 2 ^ 14 + K * (E + E + 2 ^ 13 + 2 ^ 15) <= 2 ^ 60) by nia.
destruct (mul_some n v t _ _ Hn Hv Ht HvE HtE HE1 HE7) as (c & Ec & _).
exists c. exact Ec.
Qed.

(** As [atan_series_correct]. Above [2^-3], [1 + u^2] holds [1 + lo^2]
    for the lower bound [lo] of [u], so its upper bound is at least 0;
    the lower bound of [d = 1 + √(1 + u^2)] is [1 + lo] of the square
    root, which is at least 0, rounded down, so at least 1. *)
Lemma atan_series_some :
  forall n u E,
  level_ok n -> encl_ok n u -> encl_le E u -> 0 <= E <= 2 ^ 32 ->
  exists c, DyadicAtan.atan_series n u = Some c.
Proof.
intros n u E Hn Hu HuE HE. unfold DyadicAtan.atan_series.
assert (Fh : is_finite DyadicAtan.no_halve = true) by (vm_compute; reflexivity).
destruct (from_f64_some n _ Hn Fh) as (h & Eh & _).
rewrite Eh; cbv beta iota.
destruct (negb (DyadicExp.dy_gt n (Dyadic.en_hi u) h)) eqn:B; cbv beta iota.
{ (* [u <= 2^-3]: the series at [u] *)
  apply (series_some n u E Hn Hu HuE). lia. }
assert (F1 : is_finite DyadicExp.one = true) by (vm_compute; reflexivity).
destruct (point_some n _ Hn F1) as (one_e & E1 & Ho & HoE & Hol & _).
destruct (point_has n _ _ Hn E1) as (_ & _ & Ho1). rewrite dexp_one_R in Ho1.
assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
assert (HE1 : 0 <= E <= 2 ^ 60) by lia.
(* [1 + u^2], its square root, [d = 1 + √(1 + u^2)] and [v = u / d]. *)
destruct (mul_some n u u E E Hn Hu Hu HuE HuE HE1 HE1) as (u2 & Eu2 & Hu2 & Hu2E & _ & _ & Hu2v).
assert (HE2 : 0 <= E + E + 2 ^ 13 <= 2 ^ 60) by lia.
destruct (add_some n one_e u2 _ _ Hn Ho Hu2 HoE Hu2E HE13 HE2)
  as (c2 & Ec2 & Hc2 & Hc2E & _ & _ & Hc2v).
pose proof (Hc2v _ _ Ho1 (Hu2v _ _ (lo_has n u Hu) (lo_has n u Hu))) as Hc2h.
assert (Hc2E' : encl_le (2 * E + 2 ^ 14) c2).
{ apply (encl_le_mono (Z.max (2 ^ 13) (E + E + 2 ^ 13) + 2 ^ 13)); [lia | exact Hc2E]. }
assert (HE3 : 0 <= 2 * E + 2 ^ 14 <= 2 ^ 60) by lia.
assert (Huu : (0 <= lo_R u * lo_R u)%R) by nra.
assert (Hc2p : (0 <= hi_R c2)%R) by (unfold hi_R; unfold encl_has in Hc2h; lra).
destruct (sqrt_some n c2 _ Hn Hc2 Hc2E' HE3 Hc2p) as (sq & Esq & Hsq & HsqE & Hsql & _).
assert (HE4 : 0 <= 2 * E + 2 ^ 14 + 2 ^ 13 <= 2 ^ 60) by lia.
destruct (add_some n one_e sq _ _ Hn Ho Hsq HoE HsqE HE13 HE4) as (d & Ed & Hd & HdE & Hdl & _).
assert (Hsq0 : (0 <= lo_R sq)%R).
{ rewrite Hsql. apply np_rd_nonneg; [exact Hn | apply sqrt_pos]. }
assert (Hd1 : (1 <= lo_R d)%R).
{ rewrite Hdl. apply np_rd_ge1; [exact Hn |]. rewrite Hol, dexp_one_R. lra. }
assert (HdE' : encl_le (2 * E + 2 ^ 15) d).
{ apply (encl_le_mono (Z.max (2 ^ 13) (2 * E + 2 ^ 14 + 2 ^ 13) + 2 ^ 13)); [lia | exact HdE]. }
assert (HE5 : 0 <= 2 * E + 2 ^ 15 <= 2 ^ 60) by lia.
assert (Hdp : (0 < lo_R d \/ hi_R d < 0)%R) by (left; lra).
destruct (div_some n u d _ _ Hn Hu Hd HuE HdE' HE1 HE5 Hdp) as (v & Ev & Hv & HvE & _).
assert (HvE' : encl_le (3 * E + 2 ^ 16) v).
{ apply (encl_le_mono (E + (2 * E + 2 ^ 15) + 2 ^ 13)); [lia | exact HvE]. }
assert (HE6 : 0 <= 3 * E + 2 ^ 16 <= 2 ^ 34) by lia.
destruct (series_some n v _ Hn Hv HvE' HE6) as (s & Es).
destruct (series_correct n v s _ (lo_R v) Hn Hv HvE' HE6 (lo_has n v Hv) Es) as (Hs & HsE & _).
(* The doubling. *)
assert (HE7 : 0 <= 2 ^ 49 <= 2 ^ 60) by lia.
assert (Hk1 : - 2 ^ 20 <= 1 <= 2 ^ 20) by lia.
destruct (shl_some n s 1 _ Hn Hs HsE HE7 Hk1) as (c & Ec & _).
rewrite E1; cbv beta iota. rewrite Eu2; cbv beta iota. rewrite Ec2; cbv beta iota.
rewrite Esq; cbv beta iota. rewrite Ed; cbv beta iota. rewrite Ev; cbv beta iota.
rewrite Es; cbv beta iota.
exists c. exact Ec.
Qed.

(** As [atan_encl_correct]. The lower bound of [w] has the sign [false],
    so it is at least 0 ([dy_R_nonneg]): the divisors [1 + w] and
    [w + 1] have lower bounds of at least 1, and in the last branch the
    lower bound of [w] is above [t2 > 0]. *)
Lemma atan_encl_some :
  forall n w E,
  level_ok n -> encl_ok n w -> encl_le E w -> 0 <= E <= 2 ^ 30 ->
  Dyadic.dy_neg (Dyadic.en_lo w) = false ->
  exists c, DyadicAtan.atan_encl n w = Some c.
Proof.
intros n w E Hn Hw HwE HE Ng. unfold DyadicAtan.atan_encl. rewrite Ng; cbv beta iota.
assert (F1 : is_finite DyadicExp.one = true) by (vm_compute; reflexivity).
destruct (point_some n _ Hn F1) as (one_e & E1 & Ho & HoE & Hol & _).
assert (Ft1 : is_finite DyadicAtan.t1 = true) by (vm_compute; reflexivity).
destruct (from_f64_some n _ Hn Ft1) as (t1_d & Et1 & _).
rewrite E1; cbv beta iota. rewrite Et1; cbv beta iota.
pose proof Hw as (Olo & _ & _).
assert (Hw0 : (0 <= lo_R w)%R) by exact (dy_R_nonneg _ (proj1 Olo) Ng).
assert (HE1 : 0 <= E <= 2 ^ 60) by lia.
assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
assert (HE15 : 0 <= 2 ^ 15 <= 2 ^ 60) by lia.
assert (HE50 : 0 <= 2 ^ 50 <= 2 ^ 60) by lia.
assert (HE3 : 0 <= 2 ^ 32 <= 2 ^ 32) by lia.
destruct (negb (DyadicExp.dy_gt n (Dyadic.en_hi w) t1_d)) eqn:B1; cbv beta iota.
{ (* [w <= t1]: the series at [w] *)
  apply (atan_series_some n w E Hn Hw HwE). lia. }
destruct (DyadicExp.dy_lt n (Dyadic.en_hi w) (Dyadic.en_hi one_e)) eqn:B2; cbv beta iota.
{ (* [w < 1]: [π/4 - atan((1 - w)/(1 + w))] *)
  destruct (sub_some n one_e w _ _ Hn Ho Hw HoE HwE HE13 HE1) as (a & Ea & Ha & HaE & _).
  destruct (add_some n one_e w _ _ Hn Ho Hw HoE HwE HE13 HE1) as (b & Eb & Hb & HbE & Hbl & _).
  assert (Hbp : (0 < lo_R b \/ hi_R b < 0)%R).
  { left. assert (H1 : (1 <= lo_R b)%R); [| lra].
    rewrite Hbl. apply np_rd_ge1; [exact Hn |]. rewrite Hol, dexp_one_R. lra. }
  assert (HE2 : 0 <= Z.max (2 ^ 13) E + 2 ^ 13 <= 2 ^ 60) by lia.
  destruct (div_some n a b _ _ Hn Ha Hb HaE HbE HE2 HE2 Hbp) as (u & Eu & Hu & HuE & _).
  assert (HuE' : encl_le (2 ^ 32) u).
  { apply (encl_le_mono (Z.max (2 ^ 13) E + 2 ^ 13 + (Z.max (2 ^ 13) E + 2 ^ 13) + 2 ^ 13));
      [lia | exact HuE]. }
  destruct (atan_series_some n u _ Hn Hu HuE' HE3) as (s & Es).
  destruct (atan_series_correct n u s _ (lo_R u) Hn Hu HuE' HE3 (lo_has n u Hu) Es)
    as (Hs & HsE & _).
  destruct (pi_some n Hn) as (p & Ep & Hp & HpE & _).
  assert (Hk : - 2 ^ 20 <= -2 <= 2 ^ 20) by lia.
  destruct (shl_some n p (-2) _ Hn Hp HpE HE15 Hk) as (p4 & Ep4 & Hp4 & Hp4E & _).
  assert (HE4 : 0 <= 2 ^ 15 + Z.abs (-2) <= 2 ^ 60) by lia.
  destruct (sub_some n p4 s _ _ Hn Hp4 Hs Hp4E HsE HE4 HE50) as (c & Ec & _).
  rewrite Ea; cbv beta iota. rewrite Eb; cbv beta iota. rewrite Eu; cbv beta iota.
  rewrite Ep; cbv beta iota. rewrite Ep4; cbv beta iota. rewrite Es; cbv beta iota.
  exists c. exact Ec. }
assert (Ft2 : is_finite DyadicAtan.t2 = true) by (vm_compute; reflexivity).
destruct (from_f64_some n _ Hn Ft2) as (t2_d & Et2 & Ot2 & _ & Vt2).
rewrite Et2; cbv beta iota.
destruct (negb (DyadicExp.dy_gt n (Dyadic.en_lo w) t2_d)) eqn:B3; cbv beta iota.
{ (* [1 <= w <= t2]: [π/4 + atan((w - 1)/(w + 1))] *)
  destruct (sub_some n w one_e _ _ Hn Hw Ho HwE HoE HE1 HE13) as (a & Ea & Ha & HaE & _).
  destruct (add_some n w one_e _ _ Hn Hw Ho HwE HoE HE1 HE13) as (b & Eb & Hb & HbE & Hbl & _).
  assert (Hbp : (0 < lo_R b \/ hi_R b < 0)%R).
  { left. assert (H1 : (1 <= lo_R b)%R); [| lra].
    rewrite Hbl. apply np_rd_ge1; [exact Hn |]. rewrite Hol, dexp_one_R. lra. }
  assert (HE2 : 0 <= Z.max E (2 ^ 13) + 2 ^ 13 <= 2 ^ 60) by lia.
  destruct (div_some n a b _ _ Hn Ha Hb HaE HbE HE2 HE2 Hbp) as (u & Eu & Hu & HuE & _).
  assert (HuE' : encl_le (2 ^ 32) u).
  { apply (encl_le_mono (Z.max E (2 ^ 13) + 2 ^ 13 + (Z.max E (2 ^ 13) + 2 ^ 13) + 2 ^ 13));
      [lia | exact HuE]. }
  destruct (atan_series_some n u _ Hn Hu HuE' HE3) as (s & Es).
  destruct (atan_series_correct n u s _ (lo_R u) Hn Hu HuE' HE3 (lo_has n u Hu) Es)
    as (Hs & HsE & _).
  destruct (pi_some n Hn) as (p & Ep & Hp & HpE & _).
  assert (Hk : - 2 ^ 20 <= -2 <= 2 ^ 20) by lia.
  destruct (shl_some n p (-2) _ Hn Hp HpE HE15 Hk) as (p4 & Ep4 & Hp4 & Hp4E & _).
  assert (HE4 : 0 <= 2 ^ 15 + Z.abs (-2) <= 2 ^ 60) by lia.
  destruct (add_some n p4 s _ _ Hn Hp4 Hs Hp4E HsE HE4 HE50) as (c & Ec & _).
  rewrite Ea; cbv beta iota. rewrite Eb; cbv beta iota. rewrite Eu; cbv beta iota.
  rewrite Ep; cbv beta iota. rewrite Ep4; cbv beta iota. rewrite Es; cbv beta iota.
  exists c. exact Ec. }
(* [w > t2 > 0]: [π/2 - atan(1/w)] *)
assert (B3' : DyadicExp.dy_gt n (Dyadic.en_lo w) t2_d = true).
{ destruct (DyadicExp.dy_gt n (Dyadic.en_lo w) t2_d); [reflexivity | discriminate B3]. }
rewrite ac_t2_R in Vt2.
pose proof (ac_gt n _ _ Hn Olo Ot2 B3') as Hlo. rewrite Vt2 in Hlo.
assert (Hwp : (0 < lo_R w \/ hi_R w < 0)%R) by (left; unfold lo_R; lra).
destruct (pi_some n Hn) as (p & Ep & Hp & HpE & _).
assert (Hk : - 2 ^ 20 <= -1 <= 2 ^ 20) by lia.
destruct (shl_some n p (-1) _ Hn Hp HpE HE15 Hk) as (p2 & Ep2 & Hp2 & Hp2E & _).
destruct (div_some n one_e w _ _ Hn Ho Hw HoE HwE HE13 HE1 Hwp) as (u & Eu & Hu & HuE & _).
assert (HuE' : encl_le (2 ^ 32) u).
{ apply (encl_le_mono (2 ^ 13 + E + 2 ^ 13)); [lia | exact HuE]. }
destruct (atan_series_some n u _ Hn Hu HuE' HE3) as (s & Es).
destruct (atan_series_correct n u s _ (lo_R u) Hn Hu HuE' HE3 (lo_has n u Hu) Es)
  as (Hs & HsE & _).
assert (HE4 : 0 <= 2 ^ 15 + Z.abs (-1) <= 2 ^ 60) by lia.
destruct (sub_some n p2 s _ _ Hn Hp2 Hs Hp2E HsE HE4 HE50) as (c & Ec & _).
rewrite Ep; cbv beta iota. rewrite Ep2; cbv beta iota. rewrite Eu; cbv beta iota.
rewrite Es; cbv beta iota.
exists c. exact Ec.
Qed.
