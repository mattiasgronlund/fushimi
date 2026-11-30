(** * Arithmetic for the width of [atan_encl] in the dyadic kernel

    Bounds on real numbers that [DyAtanEnclArg.v] and [DyAtanWidth.v]
    use for the four cases of [atan_encl] of [DyadicAtan] in [Model.v].
    [e] stands for [eps n], at most [/ 1000000] here. [L] and [H] are
    the lower and upper bounds of the argument [w], with [H - L <= 8 L e].
    In each case the argument [u] of [atan_series] is at most a few [e]
    wide and at most [21/50] in magnitude ([aw_case2_u], [aw_case3_u],
    [aw_case4_u]); [aw_case1] and [aw_fin] give the width of the result.
    [aw_atan_lb] is [x - x^3/3 <= atan x] for [0 <= x], from
    [atan_tail_bounds] of [AtanSeries.v]. *)

From Stdlib Require Import Reals Lra.
From Fushimi Require Import AtanSeries.
Open Scope R_scope.

Lemma aw_div2 :
  forall X1 X2 B B0 Y,
  0 < B0 -> B0 <= B -> 0 <= X1 -> 0 <= X2 -> X1 * B0 + X2 <= Y * (B0 * B0) ->
  X1 / B + X2 / (B * B) <= Y.
Proof.
intros X1 X2 B B0 Y H0 HB H1 H2 HY.
assert (I1 : / B <= / B0) by (apply Rinv_le_contravar; lra).
assert (I2 : / (B * B) <= / (B0 * B0)).
{ apply Rinv_le_contravar; [nra | apply Rmult_le_compat; lra]. }
assert (E : X1 / B0 + X2 / (B0 * B0) = (X1 * B0 + X2) * / (B0 * B0)) by (field; lra).
assert (F : (X1 * B0 + X2) * / (B0 * B0) <= Y).
{ apply (Rmult_le_reg_r (B0 * B0)); [nra|].
  rewrite Rmult_assoc, Rinv_l by nra. lra. }
unfold Rdiv in *.
assert (X1 * / B <= X1 * / B0) by (apply Rmult_le_compat_l; lra).
assert (X2 * / (B * B) <= X2 * / (B0 * B0)) by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Lemma aw_atan_lb : forall x, 0 <= x -> x - x ^ 3 / 3 <= atan x.
Proof.
intros x Hx. destruct (atan_tail_bounds 1 x) as (T & HT & E).
replace (INR (2 * 1 + 1)) with 3 in HT by (cbn; ring).
assert (Hs : atan_sum 1 x = x) by (cbn; field).
rewrite Hs in E. cbn [Nat.mul Nat.add] in E.
assert (H3 : 0 <= x ^ 3) by (apply pow_le; exact Hx).
nra.
Qed.

Lemma aw_atan_le : forall x y, x <= y -> atan x <= atan y.
Proof.
intros x y H. destruct (Rle_lt_or_eq_dec x y H) as [H' | <-]; [| lra].
apply Rlt_le, atan_increasing, H'.
Qed.

Lemma aw_eps : forall e, e <= / 1000000 -> 2 * e <= / 500000.
Proof. intros e H. lra. Qed.

Lemma aw_case1 :
  forall L H e Wc,
  0 <= L <= H -> H <= 53 / 128 -> 0 < e <= / 1000000 -> H - L <= 8 * L * e ->
  Wc <= 8 / 5 * (H - L) + 18 * H * e ->
  Wc <= 56 * atan L * e /\ Wc <= 24 * e.
Proof.
intros L H e Wc HL HH He HW Hc.
pose proof (aw_atan_lb L (proj1 HL)) as A.
assert (HLe : 0 <= L * e) by nra.
assert (H1 : H * e <= L * e + 8 * (L * e) * e) by nra.
assert (H2 : (L * e) * e <= (L * e) / 1000000) by nra.
assert (Hc' : Wc <= 3081 / 100 * (L * e)) by lra.
assert (HL3 : L ^ 3 <= 172 / 1000 * L) by (cbn; nra).
assert (A' : (L - L ^ 3 / 3) * e <= atan L * e) by (apply Rmult_le_compat_r; lra).
assert (HL3e : L ^ 3 * e <= 172 / 1000 * L * e) by (apply Rmult_le_compat_r; lra).
split; [nra|].
assert (L * e <= 53 / 128 * e) by nra.
lra.
Qed.

Lemma aw_div_split :
  forall Wa Ma Wb Bb e, 0 < Bb ->
  Wa / Bb + Ma * Wb / (Bb * Bb) + 2 * (Ma / Bb) * e = (Wa + 2 * Ma * e) / Bb + Ma * Wb / (Bb * Bb).
Proof. intros. field. lra. Qed.

(** A bound [Ma / Bb * (1 + e) <= Ku] from one on [Ma]. *)
Lemma aw_quot_le :
  forall Ma Bb B0 e Mb Ku,
  0 < B0 -> B0 <= Bb -> 0 <= Ma <= Mb -> 0 <= e -> Mb * (1 + e) <= Ku * B0 ->
  Ma / Bb * (1 + e) <= Ku.
Proof.
intros Ma Bb B0 e Mb Ku H0 HB HM He HK.
assert (I1 : / Bb <= / B0) by (apply Rinv_le_contravar; lra).
assert (Ma / Bb <= Mb / B0).
{ unfold Rdiv. apply Rmult_le_compat; [lra | left; apply Rinv_0_lt_compat; lra | lra | exact I1]. }
assert (Mb / B0 * (1 + e) <= Ku).
{ apply (Rmult_le_reg_r B0); [lra|]. unfold Rdiv.
  replace (Mb * / B0 * (1 + e) * B0) with (Mb * (1 + e)) by (field; lra). exact HK. }
assert (Ma / Bb * (1 + e) <= Mb / B0 * (1 + e)) by (apply Rmult_le_compat_r; lra).
lra.
Qed.

Lemma aw_case2_poly :
  forall L, 414 / 1000 <= L <= 1 ->
  (4 + 4 * L + 2 / 1000000) * ((1 + L) * (1 - / 1000000))
  + (1 - L) * (1 + / 1000000) * (10 * L + 2 + 16 / 1000000)
  <= 583 / 100 * ((1 + L) * (1 - / 1000000) * ((1 + L) * (1 - / 1000000))).
Proof. intros L HL. nra. Qed.

Lemma aw_case2_u :
  forall L H e Wa Ma Wb Bb Wu Mu,
  414 / 1000 <= L <= H -> H < 1 -> H - L <= 8 * L * e -> 0 < e <= / 1000000 ->
  Wa <= (H - L) + (Rabs (1 - H) + Rabs (1 - L)) * e -> 0 <= Wa ->
  0 <= Ma <= (1 - L) * (1 + e) -> 0 <= Wb <= (H - L) + 2 * (1 + H) * e ->
  (1 + L) * (1 - e) <= Bb ->
  Wu <= Wa / Bb + Ma * Wb / (Bb * Bb) + 2 * (Ma / Bb) * e -> Mu <= Ma / Bb * (1 + e) ->
  Wu <= 583 / 100 * e /\ Mu <= 415 / 1000.
Proof.
intros L H e Wa Ma Wb Bb Wu Mu HL HH HW He Ha Ha0 HMa HWb HBb HWu HMu.
rewrite (Rabs_pos_eq (1 - H)), (Rabs_pos_eq (1 - L)) in Ha by lra.
set (B0 := ((1 + L) * (1 - / 1000000))).
assert (HB0 : 0 < B0) by (unfold B0; apply Rmult_lt_0_compat; lra).
assert (HB0b : B0 <= Bb).
{ apply (Rle_trans _ ((1 + L) * (1 - e))); [apply Rmult_le_compat_l; lra | exact HBb]. }
assert (Hee : e * e <= e * / 1000000) by (apply Rmult_le_compat_l; lra).
assert (HLe : L * e <= e) by (rewrite <- (Rmult_1_l e) at 2; apply Rmult_le_compat_r; lra).
assert (HLH : L * e <= H * e) by (apply Rmult_le_compat_r; lra).
assert (HMa' : Ma <= (1 - L) * (1 + / 1000000)).
{ apply (Rle_trans _ ((1 - L) * (1 + e))); [lra | apply Rmult_le_compat_l; lra]. }
split.
- rewrite aw_div_split in HWu by lra.
  assert (X1 : Wa + 2 * Ma * e <= (4 + 4 * L + 2 / 1000000) * e).
  { assert (Ma * e <= (1 - L) * (1 + e) * e) by (apply Rmult_le_compat_r; lra).
    assert (0 <= L * e * e) by (apply Rmult_le_pos; [apply Rmult_le_pos |]; lra).
    lra. }
  assert (X2 : Ma * Wb <= (1 - L) * (1 + / 1000000) * ((10 * L + 2 + 16 / 1000000) * e)).
  { apply Rmult_le_compat; [lra | lra | exact HMa' |].
    assert ((H - L) * e <= 8 * L * e * e) by (apply Rmult_le_compat_r; lra).
    assert (L * e * e <= e * e) by (apply Rmult_le_compat_r; [lra | exact HLe]).
    lra. }
  assert (S : (Wa + 2 * Ma * e) / Bb + Ma * Wb / (Bb * Bb) <= 583 / 100 * e).
  { apply (aw_div2 _ _ _ B0); [exact HB0 | exact HB0b | | apply Rmult_le_pos; lra |].
    { assert (0 <= Ma * e) by (apply Rmult_le_pos; lra). lra. }
    pose proof (aw_case2_poly L ltac:(lra)) as P. fold B0 in P.
    assert (Q : (Wa + 2 * Ma * e) * B0 <= (4 + 4 * L + 2 / 1000000) * e * B0)
      by (apply Rmult_le_compat_r; lra).
    assert (Pe : ((4 + 4 * L + 2 / 1000000) * B0
      + (1 - L) * (1 + / 1000000) * (10 * L + 2 + 16 / 1000000)) * e
      <= 583 / 100 * (B0 * B0) * e) by (apply Rmult_le_compat_r; lra).
    lra. }
  lra.
- apply (Rle_trans _ _ _ HMu). apply (aw_quot_le _ _ B0 _ ((1 - L) * (1 + / 1000000)));
    [exact HB0 | exact HB0b | lra | lra |].
  assert (HB : (1 - L) * (1 + / 1000000) * (1 + e) <= (1 - L) * (1 + / 1000000) * (1 + / 1000000))
    by (apply Rmult_le_compat_l; [apply Rmult_le_pos |]; lra).
  unfold B0. nra.
Qed.

Lemma aw_round_le :
  forall x y e, Rabs (y - x) <= Rabs x * e -> x - Rabs x * e <= y <= x + Rabs x * e.
Proof.
intros x y e H. pose proof (Rle_abs (y - x)). pose proof (Rle_abs (- (y - x))).
rewrite Rabs_Ropp in *. lra.
Qed.

Lemma aw_case2_amax :
  forall L H e la ha,
  L <= H -> H < 1 -> 0 < e <= / 1000000 ->
  Rabs (la - (1 - H)) <= Rabs (1 - H) * e -> Rabs (ha - (1 - L)) <= Rabs (1 - L) * e ->
  - ((1 - L) * (1 + e)) <= la /\ ha <= (1 - L) * (1 + e).
Proof.
intros L H e la ha HL HH He Hla Hha.
apply aw_round_le in Hla. apply aw_round_le in Hha.
rewrite (Rabs_pos_eq (1 - H)) in Hla by lra. rewrite (Rabs_pos_eq (1 - L)) in Hha by lra.
assert (0 <= (1 - H) * e) by (apply Rmult_le_pos; lra).
assert (0 <= (1 - L) * e) by (apply Rmult_le_pos; lra).
assert (0 <= (H - L) * e) by (apply Rmult_le_pos; lra).
split; lra.
Qed.

Lemma aw_case3_amax :
  forall L H e la ha,
  3 / 4 <= L <= 309 / 128 -> L <= H -> 1 <= H -> H - L <= 8 * L * e -> 0 < e <= / 1000000 ->
  Rabs (la - (L - 1)) <= Rabs (L - 1) * e -> Rabs (ha - (H - 1)) <= Rabs (H - 1) * e ->
  - (L - 1 + 70 / 1000000) <= la /\ ha <= L - 1 + 70 / 1000000.
Proof.
intros L H e la ha HL HLH HH HW He Hla Hha.
apply aw_round_le in Hla. apply aw_round_le in Hha.
assert (HLe : L * e <= 309 / 128 * e) by (apply Rmult_le_compat_r; lra).
rewrite (Rabs_pos_eq (H - 1)) in Hha by lra.
assert ((H - 1) * e <= (L - 1 + 20 * e) * e) by (apply Rmult_le_compat_r; lra).
assert (Hee : e * e <= e * / 1000000) by (apply Rmult_le_compat_l; lra).
split; [| lra].
destruct (Rle_or_lt 1 L) as [H1 | H1].
- rewrite Rabs_pos_eq in Hla by lra.
  assert (0 <= (L - 1) * e) by (apply Rmult_le_pos; lra). lra.
- rewrite Rabs_left1 in Hla by lra.
  assert ((1 - L) * e <= 20 * e * e) by (apply Rmult_le_compat_r; lra). lra.
Qed.

Lemma aw_case3_poly_T2 :
  forall L, 3 / 4 <= L <= 309 / 128 ->
  (12 * L - 4 + 200 / 1000000) * ((1 + L) * (1 - / 1000000))
  + (L - 1 + 70 / 1000000) * (10 * L + 2 + 40 / 1000000)
  <= 106 / 10 * ((1 + L) * (1 - / 1000000) * ((1 + L) * (1 - / 1000000))).
Proof. intros L HL. nra. Qed.

Lemma aw_case3_poly_65 :
  forall L, 3 / 4 <= L <= 6 / 5 ->
  (12 * L - 4 + 200 / 1000000) * ((1 + L) * (1 - / 1000000))
  + (L - 1 + 70 / 1000000) * (10 * L + 2 + 40 / 1000000)
  <= 54 / 10 * ((1 + L) * (1 - / 1000000) * ((1 + L) * (1 - / 1000000))).
Proof. intros L HL. nra. Qed.

Lemma aw_case3_u :
  forall L H e Wa Ma Wb Bb Wu Mu K Ku,
  3 / 4 <= L <= 309 / 128 -> L <= H -> 1 <= H -> H - L <= 8 * L * e -> 0 < e <= / 1000000 ->
  Wa <= (H - L) + (Rabs (L - 1) + Rabs (H - 1)) * e -> 0 <= Wa ->
  0 <= Ma <= L - 1 + 70 / 1000000 -> 0 <= Wb <= (H - L) + 2 * (H + 1) * e ->
  (1 + L) * (1 - e) <= Bb ->
  Wu <= Wa / Bb + Ma * Wb / (Bb * Bb) + 2 * (Ma / Bb) * e -> Mu <= Ma / Bb * (1 + e) ->
  (12 * L - 4 + 200 / 1000000) * ((1 + L) * (1 - / 1000000))
  + (L - 1 + 70 / 1000000) * (10 * L + 2 + 40 / 1000000)
  <= K * ((1 + L) * (1 - / 1000000) * ((1 + L) * (1 - / 1000000))) ->
  (L - 1 + 70 / 1000000) * (1 + / 1000000) <= Ku * ((1 + L) * (1 - / 1000000)) ->
  Wu <= K * e /\ Mu <= Ku.
Proof.
intros L H e Wa Ma Wb Bb Wu Mu K Ku HL HLH HH HW He Ha Ha0 HMa HWb HBb HWu HMu HP HK.
set (B0 := ((1 + L) * (1 - / 1000000))) in *.
assert (HB0 : 0 < B0) by (unfold B0; apply Rmult_lt_0_compat; lra).
assert (HB0b : B0 <= Bb).
{ apply (Rle_trans _ ((1 + L) * (1 - e))); [apply Rmult_le_compat_l; lra | exact HBb]. }
assert (Hee : e * e <= e * / 1000000) by (apply Rmult_le_compat_l; lra).
assert (HLe : L * e <= 309 / 128 * e) by (apply Rmult_le_compat_r; lra).
assert (HA : Rabs (L - 1) + Rabs (H - 1) <= 2 * L - 2 + 60 * e).
{ rewrite (Rabs_pos_eq (H - 1)) by lra.
  destruct (Rle_or_lt 1 L) as [H1 | H1];
    [rewrite Rabs_pos_eq by lra | rewrite Rabs_left1 by lra]; lra. }
split.
- rewrite aw_div_split in HWu by lra.
  assert (X1 : Wa + 2 * Ma * e <= (12 * L - 4 + 200 / 1000000) * e).
  { assert ((Rabs (L - 1) + Rabs (H - 1)) * e <= (2 * L - 2 + 60 * e) * e)
      by (apply Rmult_le_compat_r; lra).
    assert (Ma * e <= (L - 1 + 70 / 1000000) * e) by (apply Rmult_le_compat_r; lra).
    lra. }
  assert (X2 : Ma * Wb <= (L - 1 + 70 / 1000000) * ((10 * L + 2 + 40 / 1000000) * e)).
  { apply Rmult_le_compat; [lra | lra | lra |].
    assert ((H - L) * e <= 8 * L * e * e) by (apply Rmult_le_compat_r; lra).
    assert (L * e * e <= 309 / 128 * e * e) by (apply Rmult_le_compat_r; lra).
    lra. }
  assert (S : (Wa + 2 * Ma * e) / Bb + Ma * Wb / (Bb * Bb) <= K * e).
  { apply (aw_div2 _ _ _ B0); [exact HB0 | exact HB0b | | apply Rmult_le_pos; lra |].
    { assert (0 <= Ma * e) by (apply Rmult_le_pos; lra). lra. }
    assert (Q : (Wa + 2 * Ma * e) * B0 <= (12 * L - 4 + 200 / 1000000) * e * B0)
      by (apply Rmult_le_compat_r; lra).
    assert (Pe : ((12 * L - 4 + 200 / 1000000) * B0
      + (L - 1 + 70 / 1000000) * (10 * L + 2 + 40 / 1000000)) * e
      <= K * (B0 * B0) * e) by (apply Rmult_le_compat_r; lra).
    lra. }
  lra.
- apply (Rle_trans _ _ _ HMu). apply (aw_quot_le _ _ B0 _ (L - 1 + 70 / 1000000));
    [exact HB0 | exact HB0b | lra | lra |].
  assert ((L - 1 + 70 / 1000000) * (1 + e) <= (L - 1 + 70 / 1000000) * (1 + / 1000000))
    by (apply Rmult_le_compat_l; lra).
  lra.
Qed.

Lemma aw_case4_u :
  forall L H e Wu Mu,
  309 / 128 < L <= H -> H - L <= 8 * L * e -> 0 < e <= / 1000000 ->
  Wu <= 0 / L + 1 * (H - L) / (L * L) + 2 * (1 / L) * e -> Mu <= 1 / L * (1 + e) ->
  Wu <= 42 / 10 * e /\ Mu <= 415 / 1000.
Proof.
intros L H e Wu Mu HL HW He HWu HMu. split.
- replace (0 / L + 1 * (H - L) / (L * L) + 2 * (1 / L) * e)
    with (2 * e / L + (H - L) / (L * L)) in HWu by (field; lra).
  apply (Rle_trans _ _ _ HWu). apply (aw_div2 _ _ _ L); [lra | lra | lra | lra |].
  assert (10 * (L * e) <= 42 / 10 * L * (L * e)).
  { apply Rmult_le_compat_r; [apply Rmult_le_pos | ]; lra. }
  lra.
- apply (Rle_trans _ _ _ HMu). apply (aw_quot_le _ _ L _ 1); [lra | lra | lra | lra | lra].
Qed.

Lemma aw_fin :
  forall e Wc Wp Mp Ws Ms Wu Mu kp mp K Ku,
  0 <= e -> Mp <= mp -> Wp <= kp * e -> Wu <= K * e -> Mu <= Ku ->
  Ws <= 8 / 5 * Wu + 18 * Mu * e -> Ms <= 6 / 5 * Mu ->
  Wc <= Wp + Ws + 2 * (Mp + Ms) * e ->
  Wc <= (kp + 8 / 5 * K + 18 * Ku + 2 * (mp + 6 / 5 * Ku)) * e.
Proof.
intros e Wc Wp Mp Ws Ms Wu Mu kp mp K Ku He HMp HWp HWu HMu HWs HMs HWc.
assert (Mu * e <= Ku * e) by (apply Rmult_le_compat_r; lra).
assert (Mp * e <= mp * e) by (apply Rmult_le_compat_r; lra).
assert (Ms * e <= 6 / 5 * Mu * e) by (apply Rmult_le_compat_r; lra).
lra.
Qed.
