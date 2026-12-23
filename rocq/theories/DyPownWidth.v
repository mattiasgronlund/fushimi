(** * The width of the enclosure of [x^k] in the dyadic kernel

    [ev_pown x k] of [DyadicPow] in [Model.v] encloses [x^k] of a finite
    [x > 0] and an [i32] [k <> 0] by binary powering of the point [x]
    ([powi]), and the quotient of 1 by it for [k < 0] ([ev_pown_correct]
    of [DyPown.v]). Each product or quotient of positive enclosures
    rounds its lower bound down and its upper bound up by at most [eps n]
    relative, so the bounds of [x^|k|] are within the factors [(1 -
    eps n)^(|k| - 1)] and [(1 + eps n)^(|k| - 1)] of it, and those of
    [1/x^|k|] within one more. So the enclosure at level [n] is at most
    [|k| 2^(3 - dprec n)] wide relative to [x^k] ([ev_pown_width]): the
    bound grows with [|k|], which is at most [2^31]. This bounds the
    model's enclosures; it says nothing of which level passes a rounding
    test. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary DyRound DyConv DyOps DyDriver DyGrow
  DyExpRules DyExp DyPowArith DyPowRules DyPown DyWidth DyWidthMore.

Open Scope Z_scope.

(** ** Real helpers *)

Lemma pnw_eps_lt1 : forall n, level_ok n -> (eps n < 1)%R.
Proof.
intros n Hn. apply Rle_lt_trans with (1 := eps_le n Hn).
change 1%R with (bpow radix2 0). apply bpow_lt. lia.
Qed.

(** A [z] with [0 < y <= z (1 - e)] and [e < 1] is positive. *)
Lemma pnw_pos :
  forall y z e, (0 < y)%R -> (e < 1)%R -> (y <= z * (1 - e))%R -> (0 < z)%R.
Proof.
intros y z e Hy He Hz.
destruct (Rle_or_lt z 0) as [L | L]; [| exact L].
assert (z * (1 - e) <= 0 * (1 - e))%R by (apply Rmult_le_compat_r; lra).
lra.
Qed.

(** [(1 - e)^j >= 1 - j e] (Bernoulli). *)
Lemma pnw_pow_lo :
  forall e j, (0 <= e <= 1)%R -> (1 - INR j * e <= (1 - e) ^ j)%R.
Proof.
intros e j He. induction j as [| j IH].
- cbn [pow INR]. lra.
- rewrite S_INR. cbn [pow].
  assert (H : ((1 - e) * (1 - INR j * e) <= (1 - e) * (1 - e) ^ j)%R)
    by (apply Rmult_le_compat_l; lra).
  pose proof (pos_INR j).
  assert (0 <= INR j * e * e)%R by (apply Rmult_le_pos; [apply Rmult_le_pos |]; lra).
  lra.
Qed.

(** [(1 + e)^j <= 1 + 2 j e] for [j e <= 1/2]: a step adds [e + 2 j e^2 <=
    2 e]. *)
Lemma pnw_pow_hi :
  forall e j, (0 <= e)%R -> (INR j * e <= 1 / 2)%R -> ((1 + e) ^ j <= 1 + 2 * INR j * e)%R.
Proof.
intros e j He. induction j as [| j IH]; intros Hj.
- cbn [pow INR]. lra.
- rewrite S_INR in Hj |- *. cbn [pow].
  pose proof (pos_INR j).
  assert (Hj' : (INR j * e <= 1 / 2)%R) by lra.
  specialize (IH Hj').
  assert (Hs : ((1 + e) * (1 + e) ^ j <= (1 + e) * (1 + 2 * INR j * e))%R)
    by (apply Rmult_le_compat_l; lra).
  assert (2 * (INR j * e) * e <= 1 * e)%R by (apply Rmult_le_compat_r; lra).
  lra.
Qed.

(** [|k| eps n <= 2^31 2^-63 <= 1/4]. *)
Lemma pnw_m_small :
  forall n p, level_ok n -> Zpos p <= 2 ^ 31 ->
  (1 <= INR (Pos.to_nat p))%R /\ (INR (Pos.to_nat p) * eps n <= / 4)%R.
Proof.
intros n p Hn Hp.
rewrite INR_IZR_INZ, positive_nat_Z.
split; [apply IZR_le; lia |].
apply Rle_trans with (IZR (2 ^ 31) * bpow radix2 (-63))%R.
- apply Rmult_le_compat.
  + apply IZR_le. lia.
  + apply Rlt_le, eps_pos.
  + apply IZR_le. exact Hp.
  + apply eps_le. exact Hn.
- change (IZR (2 ^ 31)) with (bpow radix2 31). rewrite <- bpow_plus.
  apply Rle_trans with (bpow radix2 (-2)); [apply bpow_le; lia |].
  change (bpow radix2 (-2)) with (/ 4)%R. apply Rle_refl.
Qed.

(** The bounds [X^m (1 - e)^m <= lo (1 - e)] and [hi (1 + e) <= X^m (1 +
    e)^m] of [pnw_powi], with [t = m e <= 1/4]: [(1 - e)^m >= 1 - t] and
    [(1 + e)^m <= 1 + 2 t]. *)
Lemma pnw_bounds :
  forall X m e lc hc,
  (0 < X)%R -> (0 < e)%R -> (1 <= INR m)%R -> (INR m * e <= / 4)%R ->
  ((X * (1 - e)) ^ m <= lc * (1 - e))%R -> (hc * (1 + e) <= (X * (1 + e)) ^ m)%R ->
  (X ^ m * (1 - INR m * e) <= lc * (1 - e))%R /\
  (hc * (1 + e) <= X ^ m * (1 + 2 * (INR m * e)))%R /\
  (e <= INR m * e)%R /\ (0 < lc)%R.
Proof.
intros X m e lc hc HX He Hm Ht Hl Hh.
assert (Het : (e <= INR m * e)%R).
{ assert (0 <= (INR m - 1) * e)%R by (apply Rmult_le_pos; lra). lra. }
assert (HP : (0 < X ^ m)%R) by (apply pow_lt; exact HX).
assert (HA : (1 - INR m * e <= (1 - e) ^ m)%R) by (apply pnw_pow_lo; lra).
assert (HB : ((1 + e) ^ m <= 1 + 2 * (INR m * e))%R).
{ replace (2 * (INR m * e))%R with (2 * INR m * e)%R by ring. apply pnw_pow_hi; lra. }
assert (Pl : (0 < (X * (1 - e)) ^ m)%R) by (apply pow_lt; apply Rmult_lt_0_compat; lra).
rewrite Rpow_mult_distr in Hl, Hh.
split; [| split; [| split]].
- apply Rle_trans with (2 := Hl). apply Rmult_le_compat_l; lra.
- apply Rle_trans with (1 := Hh). apply Rmult_le_compat_l; lra.
- exact Het.
- rewrite Rpow_mult_distr in Pl. apply (pnw_pos _ _ e Pl); lra.
Qed.

(** The width of the enclosure of [x^m]: [lo >= lo (1 - e) >= X^m (1 -
    t)] and [hi <= hi (1 + e) <= X^m (1 + 2 t)], so [hi - lo <= 3 t X^m]. *)
Lemma pnw_wid_pos :
  forall P e t lc hc,
  (0 < P)%R -> (0 <= e)%R -> (e <= t <= / 4)%R ->
  (P * (1 - t) <= lc * (1 - e))%R -> (hc * (1 + e) <= P * (1 + 2 * t))%R -> (lc <= hc)%R ->
  (hc - lc <= P * (4 * t))%R.
Proof.
intros P e t lc hc HP He Ht Hl Hh Hlh.
assert (Pt : (0 < P * (1 - t))%R) by (apply Rmult_lt_0_compat; lra).
assert (Plc : (0 < lc)%R) by (apply (pnw_pos _ _ e Pt); lra).
assert (0 <= lc * e)%R by (apply Rmult_le_pos; lra).
assert (0 <= hc * e)%R by (apply Rmult_le_pos; lra).
assert (0 <= P * t)%R by (apply Rmult_le_pos; lra).
lra.
Qed.

(** The width of the enclosure of [1 / x^m]: [hi <= (1 + e) / lo] and [lo
    >= (1 - e) / hi], so with [u = X^m hi] and [v = X^m lo], [u (1 - t) <=
    1 - e^2 <= v (1 + 2 t)], and [u - v <= 3 t / ((1 - t) (1 + 2 t)) <= 3 t]
    as [(1 - t) (1 + 2 t) >= 1] for [t <= 1/2]. *)
Lemma pnw_wid_neg :
  forall P e t lc hc la ha,
  (0 < P)%R -> (0 <= e)%R -> (e <= t <= / 4)%R ->
  (P * (1 - t) <= lc * (1 - e))%R -> (hc * (1 + e) <= P * (1 + 2 * t))%R -> (lc <= hc)%R ->
  (1 / hc * (1 - e) <= la)%R -> (ha <= 1 / lc * (1 + e))%R -> (la <= ha)%R ->
  (ha - la <= / P * (4 * t))%R.
Proof.
intros P e t lc hc la ha HP He Ht Hl Hh Hlh Hla Hha Hlah.
assert (Pt : (0 < P * (1 - t))%R) by (apply Rmult_lt_0_compat; lra).
assert (Plc : (0 < lc)%R) by (apply (pnw_pos _ _ e Pt); lra).
assert (Phc : (0 < hc)%R) by lra.
assert (Pla : (0 < la)%R).
{ apply Rlt_le_trans with (2 := Hla). apply Rmult_lt_0_compat; [| lra].
  unfold Rdiv. rewrite Rmult_1_l. apply Rinv_0_lt_compat. exact Phc. }
assert (A1 : (ha * lc <= 1 + e)%R).
{ apply Rle_trans with (1 / lc * (1 + e) * lc)%R; [apply Rmult_le_compat_r; lra |].
  right. field. apply Rgt_not_eq. exact Plc. }
assert (A2 : (1 - e <= la * hc)%R).
{ apply Rle_trans with (1 / hc * (1 - e) * hc)%R; [| apply Rmult_le_compat_r; lra].
  right. field. apply Rgt_not_eq. exact Phc. }
assert (U : (P * ha * (1 - t) <= (1 + e) * (1 - e))%R).
{ apply Rle_trans with (ha * (lc * (1 - e)))%R.
  - replace (P * ha * (1 - t))%R with (ha * (P * (1 - t)))%R by ring.
    apply Rmult_le_compat_l; lra.
  - replace (ha * (lc * (1 - e)))%R with (ha * lc * (1 - e))%R by ring.
    apply Rmult_le_compat_r; lra. }
assert (V : ((1 - e) * (1 + e) <= P * la * (1 + 2 * t))%R).
{ apply Rle_trans with (la * (hc * (1 + e)))%R.
  - replace (la * (hc * (1 + e)))%R with (la * hc * (1 + e))%R by ring.
    apply Rmult_le_compat_r; lra.
  - replace (P * la * (1 + 2 * t))%R with (la * (P * (1 + 2 * t)))%R by ring.
    apply Rmult_le_compat_l; lra. }
assert (K1 : (P * ha * (1 - t) * (1 + 2 * t) <= (1 + e) * (1 - e) * (1 + 2 * t))%R)
  by (apply Rmult_le_compat_r; lra).
assert (K2 : ((1 - e) * (1 + e) * (1 - t) <= P * la * (1 + 2 * t) * (1 - t))%R)
  by (apply Rmult_le_compat_r; lra).
assert (W : (P * ha - P * la <= 4 * t)%R).
{ destruct (Rle_or_lt (P * ha - P * la) 0) as [N | N]; [lra |].
  assert (0 <= t * (1 - 2 * t))%R by (apply Rmult_le_pos; lra).
  assert (G : ((P * ha - P * la) * 1 <= (P * ha - P * la) * ((1 - t) * (1 + 2 * t)))%R)
    by (apply Rmult_le_compat_l; lra).
  assert (0 <= t * (e * e))%R by (apply Rmult_le_pos; [lra | apply Rmult_le_pos; lra]).
  lra. }
replace (ha - la)%R with (/ P * (P * ha - P * la))%R
  by (field; apply Rgt_not_eq; exact HP).
apply Rmult_le_compat_l; [apply Rlt_le, Rinv_0_lt_compat; exact HP | exact W].
Qed.

(** ** Products and quotients of positive enclosures *)

(** The corners of [Dyadic.encl_mul] of [x] in [a] and [y] in [b] lie in
    [[lo a lo b, hi a hi b]], and each rounding moves them by at most
    [eps n] relative ([dround_err]). *)
Lemma pnw_mul_pos :
  forall n a b c,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  (0 <= lo_R a)%R -> (0 <= lo_R b)%R -> Dyadic.encl_mul n a b = Some c ->
  (lo_R a * lo_R b * (1 - eps n) <= lo_R c)%R /\ (hi_R c <= hi_R a * hi_R b * (1 + eps n))%R.
Proof.
intros n a b c Hn Ha Hb Sa Sb Pa Pb E.
destruct (encl_mul_correct n a b Hn Ha Hb Sa Sb) as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
pose proof (encl_lo_le_hi n a Ha) as Hla. pose proof (encl_lo_le_hi n b Hb) as Hlb.
destruct (corners_of Rmult _ _ _ _ Hla Hlb _ (or_introl eq_refl))
  as (x2 & y2 & Hx2 & Hy2 & Em).
destruct (corners_of Rmult _ _ _ _ Hla Hlb _ (or_intror eq_refl))
  as (x1 & y1 & Hx1 & Hy1 & EM).
rewrite Em in Vlo. rewrite EM in Vhi.
pose proof (eps_pos n) as He0. pose proof (pnw_eps_lt1 n Hn) as He1.
pose proof (Rabs_le_inv _ _ (dround_err n false (x2 * y2) Hn)) as D2.
pose proof (Rabs_le_inv _ _ (dround_err n true (x1 * y1) Hn)) as D1.
rewrite <- Vlo in D2. rewrite <- Vhi in D1.
assert (M2 : (lo_R a * lo_R b <= x2 * y2)%R) by (apply Rmult_le_compat; lra).
assert (M1 : (x1 * y1 <= hi_R a * hi_R b)%R) by (apply Rmult_le_compat; lra).
rewrite Rabs_pos_eq in D2 by (apply Rmult_le_pos; lra).
rewrite Rabs_pos_eq in D1 by (apply Rmult_le_pos; lra).
split.
- assert (lo_R a * lo_R b * (1 - eps n) <= x2 * y2 * (1 - eps n))%R
    by (apply Rmult_le_compat_r; lra).
  lra.
- assert (x1 * y1 * (1 + eps n) <= hi_R a * hi_R b * (1 + eps n))%R
    by (apply Rmult_le_compat_r; lra).
  lra.
Qed.

(** As [pnw_mul_pos], with the corners [x / y] in [[lo a / hi b, hi a / lo
    b]] for [0 <= lo a] and [0 < lo b]. *)
Lemma pnw_div_pos :
  forall n a b c,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  (0 <= lo_R a)%R -> (0 < lo_R b)%R -> Dyadic.encl_div n a b = Some c ->
  (lo_R a / hi_R b * (1 - eps n) <= lo_R c)%R /\ (hi_R c <= hi_R a / lo_R b * (1 + eps n))%R.
Proof.
intros n a b c Hn Ha Hb Sa Sb Pa Pb E.
destruct (encl_div_correct n a b Hn Ha Hb Sa Sb (or_introl Pb))
  as (c' & E' & _ & Vlo & Vhi & _).
rewrite E in E'. injection E' as <-.
pose proof (encl_lo_le_hi n a Ha) as Hla. pose proof (encl_lo_le_hi n b Hb) as Hlb.
destruct (corners_of Rdiv _ _ _ _ Hla Hlb _ (or_introl eq_refl))
  as (x2 & y2 & Hx2 & Hy2 & Em).
destruct (corners_of Rdiv _ _ _ _ Hla Hlb _ (or_intror eq_refl))
  as (x1 & y1 & Hx1 & Hy1 & EM).
rewrite Em in Vlo. rewrite EM in Vhi.
pose proof (eps_pos n) as He0. pose proof (pnw_eps_lt1 n Hn) as He1.
pose proof (Rabs_le_inv _ _ (dround_err n false (x2 / y2) Hn)) as D2.
pose proof (Rabs_le_inv _ _ (dround_err n true (x1 / y1) Hn)) as D1.
rewrite <- Vlo in D2. rewrite <- Vhi in D1.
assert (M2 : (lo_R a / hi_R b <= x2 / y2)%R).
{ unfold Rdiv. apply Rmult_le_compat; [lra | apply Rlt_le, Rinv_0_lt_compat; lra | lra |].
  apply Rinv_le_contravar; lra. }
assert (M1 : (x1 / y1 <= hi_R a / lo_R b)%R).
{ unfold Rdiv. apply Rmult_le_compat; [lra | apply Rlt_le, Rinv_0_lt_compat; lra | lra |].
  apply Rinv_le_contravar; lra. }
rewrite Rabs_pos_eq in D2
  by (unfold Rdiv; apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]).
rewrite Rabs_pos_eq in D1
  by (unfold Rdiv; apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]).
split.
- assert (lo_R a / hi_R b * (1 - eps n) <= x2 / y2 * (1 - eps n))%R
    by (apply Rmult_le_compat_r; lra).
  lra.
- assert (x1 / y1 * (1 + eps n) <= hi_R a / lo_R b * (1 + eps n))%R
    by (apply Rmult_le_compat_r; lra).
  lra.
Qed.

(** ** Binary powering

    Along [powi] of [a] in [[lA, uA]], with [lA > 0], the bounds of [a^m]
    stay in [[lA^m (1 - e)^(m - 1), uA^m (1 + e)^(m - 1)]], stated here
    multiplied by [1 - e] and [1 + e]: a square of [[l, u]] lies in [[l^2
    (1 - e), u^2 (1 + e)]] and a product adds one more factor
    ([pnw_mul_pos]). *)
Lemma pnw_powi :
  forall p n a E lA uA c,
  level_ok n -> encl_ok n a -> encl_le E a -> 0 <= E -> Zpos p * (E + 2 ^ 13) <= 2 ^ 60 ->
  (0 < lA)%R -> (lA <= lo_R a)%R -> (hi_R a <= uA)%R ->
  DyadicPow.powi n a p = Some c ->
  ((lA * (1 - eps n)) ^ Pos.to_nat p <= lo_R c * (1 - eps n))%R /\
  (hi_R c * (1 + eps n) <= (uA * (1 + eps n)) ^ Pos.to_nat p)%R.
Proof.
induction p as [q IH | q IH |]; intros n a E lA uA c Hn Ha La HE Hp HlA Hl Hu Ec;
  pose proof (eps_pos n) as He0; pose proof (pnw_eps_lt1 n Hn) as He1;
  pose proof (encl_lo_le_hi n a Ha) as Hla.
- (* [x (x^2)^q] *)
  rewrite Pos2Z.inj_xI in Hp.
  pose proof (Pos2Z.is_pos q) as Hq.
  assert (HE1 : 0 <= E <= 2 ^ 60) by nia.
  destruct (pown_mul n a a E E Hn Ha Ha La La HE1 HE1) as (x2 & E2 & Ok2 & L2 & _ & _).
  assert (HE2 : 0 <= E + E + 2 ^ 13) by lia.
  assert (Hp2 : Zpos q * (E + E + 2 ^ 13 + 2 ^ 13) <= 2 ^ 60) by nia.
  destruct (powi_spec q n x2 (E + E + 2 ^ 13) Hn Ok2 L2 HE2 Hp2) as (r & Er & Okr & Lr & _ & _).
  cbn [DyadicPow.powi] in Ec. rewrite E2 in Ec. cbv beta iota in Ec.
  rewrite Er in Ec. cbv beta iota in Ec.
  assert (Sa : encl_small a) by (apply (encl_le_small E); [lia | exact La]).
  assert (Sr : encl_small r).
  { apply (encl_le_small (Zpos q * (E + E + 2 ^ 13 + 2 ^ 13) - 2 ^ 13)); [lia | exact Lr]. }
  assert (Pa : (0 <= lo_R a)%R) by lra.
  destruct (pnw_mul_pos n a a x2 Hn Ha Ha Sa Sa Pa Pa E2) as (X2l & X2h).
  assert (Hl2 : (lA * lA * (1 - eps n) <= lo_R x2)%R).
  { apply Rle_trans with (2 := X2l). apply Rmult_le_compat_r; [lra |].
    apply Rmult_le_compat; lra. }
  assert (Hu2 : (hi_R x2 <= uA * uA * (1 + eps n))%R).
  { apply Rle_trans with (1 := X2h). apply Rmult_le_compat_r; [lra |].
    apply Rmult_le_compat; lra. }
  assert (P2 : (0 < lA * lA * (1 - eps n))%R).
  { apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat |]; lra. }
  destruct (IH n x2 _ _ _ r Hn Ok2 L2 HE2 Hp2 P2 Hl2 Hu2 Er) as (Rl & Rh).
  pose proof (encl_lo_le_hi n r Okr) as Hlr.
  replace (lA * lA * (1 - eps n) * (1 - eps n))%R
    with (lA * (1 - eps n) * (lA * (1 - eps n)))%R in Rl by ring.
  replace (uA * uA * (1 + eps n) * (1 + eps n))%R
    with (uA * (1 + eps n) * (uA * (1 + eps n)))%R in Rh by ring.
  assert (Q : (0 < (lA * (1 - eps n) * (lA * (1 - eps n))) ^ Pos.to_nat q)%R).
  { apply pow_lt. apply Rmult_lt_0_compat; apply Rmult_lt_0_compat; lra. }
  assert (Pr : (0 < lo_R r)%R) by (apply (pnw_pos _ _ (eps n) Q); lra).
  assert (Pr' : (0 <= lo_R r)%R) by lra.
  destruct (pnw_mul_pos n a r c Hn Ha Okr Sa Sr Pa Pr' Ec) as (Cl & Ch).
  rewrite !pow_xI.
  split.
  + apply Rle_trans with ((lo_R a * (1 - eps n)) * (lo_R r * (1 - eps n)))%R.
    * apply Rmult_le_compat;
        [apply Rmult_le_pos; lra | apply Rlt_le, Q | apply Rmult_le_compat_r; lra | exact Rl].
    * replace ((lo_R a * (1 - eps n)) * (lo_R r * (1 - eps n)))%R
        with (lo_R a * lo_R r * (1 - eps n) * (1 - eps n))%R by ring.
      apply Rmult_le_compat_r; lra.
  + apply Rle_trans with ((hi_R a * (1 + eps n)) * (hi_R r * (1 + eps n)))%R.
    * replace ((hi_R a * (1 + eps n)) * (hi_R r * (1 + eps n)))%R
        with (hi_R a * hi_R r * (1 + eps n) * (1 + eps n))%R by ring.
      apply Rmult_le_compat_r; lra.
    * apply Rmult_le_compat;
        [apply Rmult_le_pos; lra | apply Rmult_le_pos; lra | apply Rmult_le_compat_r; lra
        | exact Rh].
- (* [(x^2)^q] *)
  rewrite Pos2Z.inj_xO in Hp.
  pose proof (Pos2Z.is_pos q) as Hq.
  assert (HE1 : 0 <= E <= 2 ^ 60) by nia.
  destruct (pown_mul n a a E E Hn Ha Ha La La HE1 HE1) as (x2 & E2 & Ok2 & L2 & _ & _).
  assert (HE2 : 0 <= E + E + 2 ^ 13) by lia.
  assert (Hp2 : Zpos q * (E + E + 2 ^ 13 + 2 ^ 13) <= 2 ^ 60) by nia.
  cbn [DyadicPow.powi] in Ec. rewrite E2 in Ec. cbv beta iota in Ec.
  assert (Sa : encl_small a) by (apply (encl_le_small E); [lia | exact La]).
  assert (Pa : (0 <= lo_R a)%R) by lra.
  destruct (pnw_mul_pos n a a x2 Hn Ha Ha Sa Sa Pa Pa E2) as (X2l & X2h).
  assert (Hl2 : (lA * lA * (1 - eps n) <= lo_R x2)%R).
  { apply Rle_trans with (2 := X2l). apply Rmult_le_compat_r; [lra |].
    apply Rmult_le_compat; lra. }
  assert (Hu2 : (hi_R x2 <= uA * uA * (1 + eps n))%R).
  { apply Rle_trans with (1 := X2h). apply Rmult_le_compat_r; [lra |].
    apply Rmult_le_compat; lra. }
  assert (P2 : (0 < lA * lA * (1 - eps n))%R).
  { apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat |]; lra. }
  destruct (IH n x2 _ _ _ c Hn Ok2 L2 HE2 Hp2 P2 Hl2 Hu2 Ec) as (Rl & Rh).
  rewrite !pow_xO.
  replace (lA * (1 - eps n) * (lA * (1 - eps n)))%R
    with (lA * lA * (1 - eps n) * (1 - eps n))%R by ring.
  replace (uA * (1 + eps n) * (uA * (1 + eps n)))%R
    with (uA * uA * (1 + eps n) * (1 + eps n))%R by ring.
  split; assumption.
- (* [x] *)
  cbn [DyadicPow.powi] in Ec. injection Ec as <-.
  change (Pos.to_nat 1) with 1%nat. rewrite !pow_1.
  split; apply Rmult_le_compat_r; lra.
Qed.

(** ** The width *)

Theorem ev_pown_width :
  forall x k n a,
  level_ok n -> is_finite x = true -> (0 < B2R x)%R -> k <> 0 -> is_i32 k ->
  DyadicPow.ev_pown x k n = Some a ->
  (wid a <= Rabs (powerRZ (B2R x) k) * IZR (Z.abs k) * bpow radix2 (3 - dprec n))%R.
Proof.
intros x k n a Hn Fx Hx Hk Hi E.
destruct (ev_pown_correct x k n a Hn Fx Hx Hk Hi E) as (Oka & _).
assert (Hkp : exists p, Z.abs k = Zpos p).
{ exists (Z.to_pos (Z.abs k)). rewrite Z2Pos.id by lia. reflexivity. }
destruct Hkp as (p & Hkp).
assert (Hp31 : Zpos p <= 2 ^ 31) by (rewrite <- Hkp; unfold is_i32 in Hi; lia).
rewrite Hkp, bpow_eps. change (bpow radix2 (3 - 1)) with 4%R.
unfold DyadicPow.ev_pown in E. rewrite Hkp in E. change (Z.to_pos (Zpos p)) with p in E.
destruct (Dyadic.encl_point n x) as [px |] eqn:Epx; [| discriminate E].
cbv beta iota in E.
destruct (point_step n x px Hn Epx) as (Okx & Lx & Vlo & Vhi & _).
assert (Hp : Zpos p * (2 ^ 13 + 2 ^ 13) <= 2 ^ 60) by lia.
assert (H13 : 0 <= 2 ^ 13) by lia.
destruct (powi_spec p n px (2 ^ 13) Hn Okx Lx H13 Hp) as (c & Ec & Okc & Lc & _ & _).
destruct (pnw_powi p n px (2 ^ 13) (B2R x) (B2R x) c Hn Okx Lx H13 Hp Hx
  (Req_le _ _ (eq_sym Vlo)) (Req_le _ _ Vhi) Ec) as (Cl & Ch).
rewrite Ec in E. cbv beta iota in E.
destruct (pnw_m_small n p Hn Hp31) as (Hm1 & Ht).
pose proof (eps_pos n) as He.
destruct (pnw_bounds (B2R x) (Pos.to_nat p) (eps n) (lo_R c) (hi_R c) Hx He Hm1 Ht Cl Ch)
  as (L1 & L2 & Het & Plc).
pose proof (encl_lo_le_hi n c Okc) as Hlh.
pose proof (encl_lo_le_hi n a Oka) as Hla.
assert (HP : (0 < B2R x ^ Pos.to_nat p)%R) by (apply pow_lt; exact Hx).
rewrite <- (positive_nat_Z p), <- INR_IZR_INZ.
destruct k as [| q | q]; [contradiction Hk; reflexivity | |];
  cbn [Z.abs] in Hkp; injection Hkp as Hq; subst q.
- change (Zpos p <? 0) with false in E. cbv beta iota in E. injection E as <-.
  change (powerRZ (B2R x) (Zpos p)) with (B2R x ^ Pos.to_nat p)%R.
  rewrite Rabs_pos_eq by lra.
  replace (B2R x ^ Pos.to_nat p * INR (Pos.to_nat p) * (4 * eps n))%R
    with (B2R x ^ Pos.to_nat p * (4 * (INR (Pos.to_nat p) * eps n)))%R by ring.
  unfold wid. apply (pnw_wid_pos _ (eps n)); lra.
- change (Zneg p <? 0) with true in E. cbv beta iota in E.
  destruct (Dyadic.encl_point n DyadicExp.one) as [o |] eqn:Eo; [| discriminate E].
  cbv beta iota in E.
  destruct (point_step n DyadicExp.one o Hn Eo) as (Oko & Lo & Volo & Vohi & _).
  rewrite (proj2 one_B2R) in Volo, Vohi.
  assert (So : encl_small o) by (apply (encl_le_small (2 ^ 13)); [lia | exact Lo]).
  assert (Sc : encl_small c).
  { apply (encl_le_small (Zpos p * (2 ^ 13 + 2 ^ 13) - 2 ^ 13)); [lia | exact Lc]. }
  assert (Po : (0 <= lo_R o)%R) by lra.
  destruct (pnw_div_pos n o c a Hn Oko Okc So Sc Po Plc E) as (Al & Ah).
  rewrite Volo in Al. rewrite Vohi in Ah.
  change (powerRZ (B2R x) (Zneg p)) with (/ B2R x ^ Pos.to_nat p)%R.
  rewrite Rabs_pos_eq by (apply Rlt_le, Rinv_0_lt_compat; exact HP).
  replace (/ B2R x ^ Pos.to_nat p * INR (Pos.to_nat p) * (4 * eps n))%R
    with (/ B2R x ^ Pos.to_nat p * (4 * (INR (Pos.to_nat p) * eps n)))%R by ring.
  unfold wid. apply (pnw_wid_neg _ (eps n) _ (lo_R c) (hi_R c)); lra.
Qed.
