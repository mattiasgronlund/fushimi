(** The 256-bit integer operations of the accurate stage of atan, asin
    and acos ([src/dyadic/atan/acc.rs], [DyadicAtan] of [Model.v]). A
    [DyadicAtan.Pair] [(hi, lo)] stands for the integer hi 2^128 + lo
    ([pv]), and its halves are [u128]s ([pair_ok]).

    For pairs whose halves are [u128]s: [pair_lt] and [pair_le] compare
    the integers ([pair_lt_correct], [pair_le_correct]); [add_pair],
    [sub_pair] and [shl_pair] add, subtract and multiply by 2^s where the
    exact result is a pair ([add_pair_correct], [sub_pair_correct],
    [shl_pair_correct]); [Wide.mul_wide] of two [u128]s is their product
    as a pair ([mul_wide_pair], from [AccPowArith.mul_wide_correct]), and
    [scaled x c s] is x c 2^s ([scaled_correct]); [limbs_pair] reads the
    3 limbs of a table entry ([limbs_pair_correct]); [bit_len] is the
    number of bits of the integer ([bit_len_correct]); [to_bounds lo hi
    e] gives [u128]s [l] and [h] with l 2^e' <= lo 2^e and hi 2^e <= h
    2^e', where e' is e + bit_len hi - 128 ([to_bounds_correct], from
    [AccPowArith.shr_dn_correct] and [shr_up_correct]); and [quot_dn a b]
    and [quot_up a b q0] are [u128]s [q] with q b <= a 2^127 and a 2^127
    <= q b ([quot_dn_correct], [quot_up_correct]), for any seed [q0] of
    [quot_up]. These two are sound by their last comparisons alone, with
    the pair [(a >> 1, a << 127)], which is a 2^127: the float guesses of
    [quot] and [quot_loop] and the seed matter only for the range of [q],
    which [f64_u128] ([f64_u128_range]) and [checked_u 128] keep in [[0,
    2^128)]. [Assumptions.v] prints the lemmas of this file that
    [rocq/README.md] names. *)

From Stdlib Require Import ZArith Reals Lra Lia.
From Flocq Require Import Core.Core.
From Fushimi Require Import Model AccPowArith.
From Fushimi Require Limbs.

Open Scope Z_scope.

(** [pv p] is the value hi 2^128 + lo of the pair [p = (hi, lo)], and
    [pair_ok p] says that both its halves are [u128]s. *)
Definition pv (p : DyadicAtan.Pair) : Z := fst p * 2 ^ 128 + snd p.

Definition pair_ok (p : DyadicAtan.Pair) : Prop :=
  0 <= fst p < 2 ^ 128 /\ 0 <= snd p < 2 ^ 128.

(** ** Helpers on [Z] *)

(** [Some x = Some y] gives [x = y] with [x] as it is, as in
    [AccPowArith.v]: [injection] unfolds [2 ^ 128] in [x]. *)
Local Lemma some_eq : forall (A : Type) (x y : A), Some x = Some y -> x = y.
Proof. intros A x y H. injection H. intros E. exact E. Qed.

Local Lemma split_div : forall x d, 0 < d -> x = x / d * d + x mod d /\ 0 <= x mod d < d.
Proof.
  intros x d Hd. split.
  - rewrite Z.mul_comm. apply Z.div_mod. lia.
  - apply Z.mod_pos_bound. exact Hd.
Qed.

Local Lemma checked_u_range :
  forall w z q, checked_u w z = Some q -> q = z /\ 0 <= z < 2 ^ w.
Proof.
  intros w z q. unfold checked_u.
  destruct (Z.leb_spec 0 z) as [Z0 | Z0], (Z.ltb_spec z (2 ^ w)) as [Z1 | Z1]; cbn [andb];
    intros H; try discriminate H.
  apply some_eq in H. split; [symmetry; exact H | lia].
Qed.

(** The bits of [Z.lor a b] are those of [a] and [b], so it is below
    2^n where they are. *)
Local Lemma lor_lt :
  forall a b n, 0 <= n -> 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n -> 0 <= Z.lor a b < 2 ^ n.
Proof.
  intros a b n Hn Ha Hb.
  assert (E : Z.lor a b = Z.lor a b mod 2 ^ n).
  { apply Z.bits_inj'. intros i Hi.
    destruct (Z.lt_ge_cases i n) as [Hlt | Hge].
    - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
    - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.lor_spec.
      rewrite <- (Z.mod_small a (2 ^ n)) by lia. rewrite <- (Z.mod_small b (2 ^ n)) by lia.
      rewrite !Z.mod_pow2_bits_high by lia. reflexivity. }
  rewrite E. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

(** A quotient by a positive integer is at most the dividend. *)
Local Lemma div_le : forall x d, 0 <= x -> 0 < d -> x / d <= x.
Proof. intros x d Hx Hd. apply Z.div_le_upper_bound; nia. Qed.

(** ** Comparisons, sums and differences *)

Lemma pair_lt_correct :
  forall a b, pair_ok a -> pair_ok b -> DyadicAtan.pair_lt a b = (pv a <? pv b).
Proof.
  intros [a1 a0] [b1 b0]. unfold pair_ok, pv, DyadicAtan.pair_lt. cbn [fst snd].
  intros [Ha1 Ha0] [Hb1 Hb0].
  destruct (Z.ltb_spec a1 b1), (Z.eqb_spec a1 b1), (Z.ltb_spec a0 b0),
    (Z.ltb_spec (a1 * 2 ^ 128 + a0) (b1 * 2 ^ 128 + b0));
    cbn [orb andb]; solve [reflexivity | exfalso; lia].
Qed.

Lemma pair_le_correct :
  forall a b, pair_ok a -> pair_ok b -> DyadicAtan.pair_le a b = (pv a <=? pv b).
Proof.
  intros [a1 a0] [b1 b0]. unfold pair_ok, pv, DyadicAtan.pair_le. cbn [fst snd].
  intros [Ha1 Ha0] [Hb1 Hb0].
  destruct (Z.ltb_spec a1 b1), (Z.eqb_spec a1 b1), (Z.leb_spec a0 b0),
    (Z.leb_spec (a1 * 2 ^ 128 + a0) (b1 * 2 ^ 128 + b0));
    cbn [orb andb]; solve [reflexivity | exfalso; lia].
Qed.

Lemma add_pair_correct :
  forall a b, pair_ok a -> pair_ok b -> pv a + pv b < 2 ^ 256 ->
  pair_ok (DyadicAtan.add_pair a b) /\ pv (DyadicAtan.add_pair a b) = pv a + pv b.
Proof.
  intros [a1 a0] [b1 b0]. unfold pair_ok, pv, DyadicAtan.add_pair. cbn [fst snd].
  intros [Ha1 Ha0] [Hb1 Hb0] Hs.
  destruct (Z.leb_spec (2 ^ 128) (a0 + b0)) as [C | C]; cbn [fst snd].
  - (* A carry. *)
    rewrite Limbs.mod_sub_once by lia. repeat split; lia.
  - rewrite Z.mod_small by lia. repeat split; lia.
Qed.

Lemma sub_pair_correct :
  forall a b, pair_ok a -> pair_ok b -> pv b <= pv a ->
  pair_ok (DyadicAtan.sub_pair a b) /\ pv (DyadicAtan.sub_pair a b) = pv a - pv b.
Proof.
  intros [a1 a0] [b1 b0]. unfold pair_ok, pv, DyadicAtan.sub_pair. cbn [fst snd].
  intros [Ha1 Ha0] [Hb1 Hb0] Hs.
  destruct (Z.ltb_spec a0 b0) as [C | C]; cbn [fst snd].
  - (* A borrow. *)
    rewrite Limbs.mod_add_once by lia. repeat split; lia.
  - rewrite Z.mod_small by lia. repeat split; lia.
Qed.

(** ** Shifts and products *)

Lemma shl_pair_correct :
  forall p s, pair_ok p -> 0 <= s < 256 -> pv p * 2 ^ s < 2 ^ 256 ->
  pair_ok (DyadicAtan.shl_pair p s) /\ pv (DyadicAtan.shl_pair p s) = pv p * 2 ^ s.
Proof.
  intros [hi lo] s. unfold pair_ok, pv, DyadicAtan.shl_pair. cbn [fst snd].
  intros [Hh Hl] Hs Hp.
  assert (P0 : 0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
  destruct (Z.leb_spec 128 s) as [S1 | S1]; cbn [fst snd].
  { (* [hi = 0], and lo 2^(s - 128) is below 2^128. *)
    assert (P : 2 ^ s = 2 ^ (s - 128) * 2 ^ 128)
      by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (P1 : 0 < 2 ^ (s - 128)) by (apply Z.pow_pos_nonneg; lia).
    assert (P2 : 2 ^ 128 <= 2 ^ (s - 128) * 2 ^ 128) by nia.
    assert (H0 : hi = 0) by nia. subst hi.
    rewrite Z.shiftl_mul_pow2 by lia. rewrite P in Hp |- *.
    rewrite Z.mod_small by nia. repeat split; nia. }
  destruct (Z.ltb_spec 0 s) as [S2 | S2]; cbn [fst snd].
  { (* The high [s] bits of [lo] move to [hi]. *)
    assert (P : 2 ^ 128 = 2 ^ (128 - s) * 2 ^ s)
      by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (P1 : 0 < 2 ^ (128 - s)) by (apply Z.pow_pos_nonneg; lia).
    assert (Hh' : hi * 2 ^ s < 2 ^ 128) by nia.
    rewrite !Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
    rewrite (Z.mod_small (hi * 2 ^ s)) by nia.
    assert (M : lo * 2 ^ s mod 2 ^ 128 = lo mod 2 ^ (128 - s) * 2 ^ s)
      by (rewrite P; apply Z.mul_mod_distr_r; lia).
    rewrite M.
    assert (Q : 0 <= lo / 2 ^ (128 - s) < 2 ^ s).
    { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    rewrite Limbs.lor_low by lia.
    destruct (split_div lo (2 ^ (128 - s)) P1) as [E R].
    set (q := lo / 2 ^ (128 - s)) in *. set (r := lo mod 2 ^ (128 - s)) in *.
    set (B := 2 ^ (128 - s)) in *. set (C := 2 ^ s) in *. clearbody q r B C.
    assert (V : (hi * C + q) * 2 ^ 128 + r * C = (hi * 2 ^ 128 + lo) * C)
      by (rewrite P, E; ring).
    assert (RC : 0 <= r * C < 2 ^ 128) by (rewrite P; nia).
    split; [split; split | exact V]; nia. }
  (* [s = 0]. *)
  replace s with 0 by lia. rewrite Z.mul_1_r. repeat split; lia.
Qed.

Lemma mul_wide_pair :
  forall a b, 0 <= a < 2 ^ 128 -> 0 <= b < 2 ^ 128 ->
  pair_ok (Wide.mul_wide a b) /\ pv (Wide.mul_wide a b) = a * b.
Proof.
  intros a b Ha Hb. rewrite mul_wide_correct by assumption. unfold pair_ok, pv. cbn [fst snd].
  assert (P : 0 <= a * b < 2 ^ 256) by nia.
  destruct (split_div (a * b) (2 ^ 128) ltac:(lia)) as [E R].
  split; [split; split | lia].
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; lia.
  - lia.
  - lia.
Qed.

Lemma scaled_correct :
  forall x c s, 0 <= x < 2 ^ 128 -> 0 <= c < 2 ^ 128 -> 0 <= s < 256 ->
  x * c * 2 ^ s < 2 ^ 256 ->
  pair_ok (DyadicAtan.scaled x c s) /\ pv (DyadicAtan.scaled x c s) = x * c * 2 ^ s.
Proof.
  intros x c s Hx Hc Hs Hp. unfold DyadicAtan.scaled.
  destruct (mul_wide_pair x c Hx Hc) as [W V].
  rewrite <- V. apply shl_pair_correct; [exact W | exact Hs | rewrite V; exact Hp].
Qed.

(** ** Table entries and bit lengths *)

Lemma limbs_pair_correct :
  forall l0 l1 l2, 0 <= l0 < 2 ^ 64 -> 0 <= l1 < 2 ^ 64 -> 0 <= l2 < 2 ^ 128 ->
  pair_ok (DyadicAtan.limbs_pair (l0 :: l1 :: l2 :: nil)) /\
  pv (DyadicAtan.limbs_pair (l0 :: l1 :: l2 :: nil)) = l0 + l1 * 2 ^ 64 + l2 * 2 ^ 128.
Proof.
  intros l0 l1 l2 H0 H1 H2. unfold pair_ok, pv, DyadicAtan.limbs_pair. cbn [fst snd List.nth].
  rewrite Z.shiftl_mul_pow2, Limbs.lor_low by lia.
  repeat split; lia.
Qed.

Lemma bit_len_correct :
  forall p, pair_ok p ->
  0 <= DyadicAtan.bit_len p <= 256 /\ pv p < 2 ^ DyadicAtan.bit_len p /\
  (0 < pv p -> 2 ^ (DyadicAtan.bit_len p - 1) <= pv p).
Proof.
  intros [hi lo]. unfold pair_ok, pv, DyadicAtan.bit_len, leading_zeros. cbn [fst snd].
  intros [Hh Hl].
  destruct (Z.eqb_spec hi 0) as [H0 | H0]; cbn [negb].
  - subst hi. destruct (Z.eqb_spec lo 0) as [L0 | L0].
    + (* The pair is 0, of 0 bits. *)
      subst lo. rewrite Z.sub_diag, Z.pow_0_r. repeat split; lia.
    + (* [lo] has log2 lo + 1 bits. *)
      assert (K := Z.log2_spec lo ltac:(lia)).
      assert (K2 : Z.log2 lo < 128) by (apply Z.log2_lt_pow2; lia).
      pose proof (Z.log2_nonneg lo) as K0.
      set (k := Z.log2 lo) in *. clearbody k.
      rewrite Z.pow_succ_r in K by exact K0.
      replace (128 - (128 - 1 - k)) with (k + 1) by lia.
      replace (k + 1 - 1) with k by lia.
      rewrite Z.pow_add_r, Z.pow_1_r by lia. repeat split; lia.
  - (* [hi] has log2 hi + 1 bits. *)
    assert (K := Z.log2_spec hi ltac:(lia)).
    assert (K2 : Z.log2 hi < 128) by (apply Z.log2_lt_pow2; lia).
    pose proof (Z.log2_nonneg hi) as K0.
    set (k := Z.log2 hi) in *. clearbody k.
    rewrite Z.pow_succ_r in K by exact K0.
    replace (256 - (128 - 1 - k)) with (k + 1 + 128) by lia.
    replace (k + 1 + 128 - 1) with (k + 128) by lia.
    rewrite !Z.pow_add_r, Z.pow_1_r by lia. repeat split; lia.
Qed.

(** ** Bounds *)

(** [Wide.shr_dn] of a pair of [u128]s is a [u128]: every result is 0,
    [lo], a right shift of [hi], an [or] of two [u128]s or a [mod 2 ^
    128]. *)
Local Lemma shr_dn_lt :
  forall hi lo s q, 0 <= hi < 2 ^ 128 -> 0 <= lo < 2 ^ 128 ->
  Wide.shr_dn (hi, lo) s = Some q -> q < 2 ^ 128.
Proof.
  intros hi lo s q Hh Hl. unfold Wide.shr_dn. cbv beta iota.
  destruct (Z.leb_spec 256 s) as [S1 | S1].
  { intros H. apply some_eq in H. lia. }
  destruct (Z.leb_spec 128 s) as [S2 | S2].
  { intros H. apply some_eq in H. subst q. rewrite Z.shiftr_div_pow2 by lia.
    assert (P1 : 0 < 2 ^ (s - 128)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (div_le hi (2 ^ (s - 128)) ltac:(lia) P1). lia. }
  destruct (Z.ltb_spec 0 s) as [S3 | S3].
  { destruct (Z.shiftr hi s =? 0); cbn [negb]; intros H; [| discriminate H].
    apply some_eq in H. subst q.
    assert (P2 : 0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
    pose proof (div_le lo (2 ^ s) ltac:(lia) P2).
    rewrite Z.shiftr_div_pow2 by lia.
    apply lor_lt; [lia | apply Z.mod_pos_bound; lia |].
    split; [apply Z.div_pos |]; lia. }
  destruct (hi =? 0); cbn [negb]; [| intros H; discriminate H].
  destruct (s =? 0).
  { intros H. apply some_eq in H. lia. }
  destruct ((-128 <? s) && (Z.shiftr lo (128 + s) =? 0)).
  { intros H. apply some_eq in H. subst q. apply Z.mod_pos_bound. lia. }
  destruct (lo =? 0); intros H; [apply some_eq in H; lia | discriminate H].
Qed.

(** [Wide.shr_up] is a [u128] by its [checked_u 128]. *)
Local Lemma shr_up_lt :
  forall hi lo s q, Wide.shr_up (hi, lo) s = Some q -> 0 <= q < 2 ^ 128.
Proof.
  intros hi lo s q. unfold Wide.shr_up. cbv beta iota zeta.
  destruct (Wide.shr_dn (hi, lo) s) as [q0 |]; [| intros H; discriminate H].
  intros H. apply checked_u_range in H. lia.
Qed.

Lemma to_bounds_correct :
  forall lo hi e l h e', pair_ok lo -> pair_ok hi ->
  DyadicAtan.to_bounds lo hi e = Some (l, h, e') ->
  0 <= l < 2 ^ 128 /\ 0 <= h < 2 ^ 128 /\ e' = e + DyadicAtan.bit_len hi - 128 /\
  (IZR l * bpow radix2 e' <= IZR (pv lo) * bpow radix2 e)%R /\
  (IZR (pv hi) * bpow radix2 e <= IZR h * bpow radix2 e')%R.
Proof.
  intros [lo1 lo0] [hi1 hi0] e l h e'. unfold pair_ok, pv, DyadicAtan.to_bounds. cbn [fst snd].
  intros [L1 L0] [H1 H0].
  set (s := DyadicAtan.bit_len (hi1, hi0) - 128).
  destruct (Wide.shr_dn (lo1, lo0) s) as [l0 |] eqn:Dl; [| intros H; discriminate H].
  destruct (Wide.shr_up (hi1, hi0) s) as [h0 |] eqn:Dh; [| intros H; discriminate H].
  intros H. apply some_eq in H.
  apply pair_equal_spec in H as [H Ee]. apply pair_equal_spec in H as [El Eh]. subst l h e'.
  destruct (shr_dn_correct lo1 lo0 s l0 L1 L0 Dl) as [Gl Bl].
  destruct (shr_up_correct hi1 hi0 s h0 H1 H0 Dh) as [Gh Bh].
  pose proof (shr_dn_lt lo1 lo0 s l0 L1 L0 Dl).
  pose proof (shr_up_lt hi1 hi0 s h0 Dh).
  split; [lia |]. split; [lia |]. split; [unfold s; lia |].
  replace (e + s) with (s + e) by ring. rewrite bpow_plus, <- !Rmult_assoc.
  pose proof (bpow_ge_0 radix2 e).
  split; apply Rmult_le_compat_r; assumption.
Qed.

(** ** Quotients *)

(** [f64_u128] gives a [u128]: a shift of a [m] below 2^53 to the right,
    or by at most 75 bits to the left. *)
Lemma f64_u128_range : forall c, 0 <= DyadicAtan.f64_u128 c < 2 ^ 128.
Proof.
  intros c. unfold DyadicAtan.f64_u128. cbv zeta.
  set (b := to_bits c). clearbody b.
  set (e := Z.min (Z.shiftr b 52) 1150).
  assert (He : e <= 1150) by apply Z.le_min_r.
  clearbody e.
  set (m := Z.lor (Z.land b (2 ^ 52 - 1)) (2 ^ 52)).
  assert (Hm : 0 <= m < 2 ^ 53).
  { unfold m. rewrite Z.sub_1_r, <- Z.ones_equiv, Z.land_ones by lia.
    apply lor_lt; [lia | | lia].
    pose proof (Z.mod_pos_bound b (2 ^ 52) ltac:(lia)). lia. }
  clearbody m.
  destruct (Z.ltb_spec e 1075) as [E1 | E1].
  { set (k := Z.min (1075 - e) 63).
    assert (Hk : 0 <= k) by (apply Z.min_glb; lia).
    clearbody k.
    rewrite Z.shiftr_div_pow2 by exact Hk.
    assert (P : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
    pose proof (div_le m (2 ^ k) ltac:(lia) P).
    split; [apply Z.div_pos |]; lia. }
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (P : 2 ^ (e - 1075) <= 2 ^ 75) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ (e - 1075)) by (apply Z.pow_pos_nonneg; lia).
  assert (P128 : 2 ^ 128 = 2 ^ 53 * 2 ^ 75) by reflexivity.
  nia.
Qed.

(** Each step of [quot_loop] keeps [q] a [u128] by its [checked_u 128].
    [AccAtan2Arith.quot_mid_correct] uses it too. *)
Lemma quot_loop_range :
  forall n a b bf q0 q, 0 <= q0 < 2 ^ 128 -> DyadicAtan.quot_loop n a b bf q0 = Some q ->
  0 <= q < 2 ^ 128.
Proof.
  induction n as [| n IH]; intros a b bf q0 q Hq0 H; cbn [DyadicAtan.quot_loop] in H.
  - apply some_eq in H. lia.
  - destruct (DyadicAtan.quot_rem a b q0) as [neg r].
    match type of H with
    | (match ?t with Some _ => _ | None => _ end) = _ =>
        destruct t as [q1 |] eqn:E; [| discriminate H]
    end.
    apply (IH a b bf q1 q); [| exact H].
    destruct neg; apply checked_u_range in E; lia.
Qed.

(** Its first step makes [q] a [u128], whatever [q] it starts from. *)
Local Lemma quot_loop_range_S :
  forall n a b bf q0 q, DyadicAtan.quot_loop (S n) a b bf q0 = Some q -> 0 <= q < 2 ^ 128.
Proof.
  intros n a b bf q0 q H. cbn [DyadicAtan.quot_loop] in H.
  destruct (DyadicAtan.quot_rem a b q0) as [neg r].
  match type of H with
  | (match ?t with Some _ => _ | None => _ end) = _ =>
      destruct t as [q1 |] eqn:E; [| discriminate H]
  end.
  apply (quot_loop_range n a b bf q1 q); [| exact H].
  destruct neg; apply checked_u_range in E; lia.
Qed.

Local Lemma quot_range : forall a b q, DyadicAtan.quot a b = Some q -> 0 <= q < 2 ^ 128.
Proof.
  intros a b q H. unfold DyadicAtan.quot in H. cbv beta zeta in H.
  exact (quot_loop_range _ _ _ _ _ _ (f64_u128_range _) H).
Qed.

(** The pair [x] of [quot_dn] and [quot_up], [(a >> 1, a << 127)], is a
    2^127. *)
Local Lemma half_pair :
  forall a, 0 <= a < 2 ^ 128 ->
  pair_ok (Z.shiftr a 1, Z.shiftl a 127 mod 2 ^ 128) /\
  pv (Z.shiftr a 1, Z.shiftl a 127 mod 2 ^ 128) = a * 2 ^ 127.
Proof.
  intros a Ha. unfold pair_ok, pv. cbn [fst snd].
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. rewrite Z.pow_1_r.
  assert (M : a * 2 ^ 127 mod 2 ^ 128 = a mod 2 * 2 ^ 127).
  { replace (2 ^ 128) with (2 * 2 ^ 127) by reflexivity. apply Z.mul_mod_distr_r; lia. }
  rewrite M.
  destruct (split_div a 2 ltac:(lia)) as [E R].
  set (q := a / 2) in *. set (r := a mod 2) in *. clearbody q r.
  repeat split; lia.
Qed.

Lemma quot_dn_correct :
  forall a b q, 0 <= a < 2 ^ 128 -> 0 <= b < 2 ^ 128 -> DyadicAtan.quot_dn a b = Some q ->
  0 <= q < 2 ^ 128 /\ q * b <= a * 2 ^ 127.
Proof.
  intros a b q Ha Hb. unfold DyadicAtan.quot_dn.
  destruct (half_pair a Ha) as [Xok Xv].
  set (x := (Z.shiftr a 1, Z.shiftl a 127 mod 2 ^ 128)) in *. cbv zeta.
  destruct (DyadicAtan.quot a b) as [q0 |] eqn:Q; [| intros H; discriminate H].
  pose proof (quot_range a b q0 Q) as Hq0.
  destruct (mul_wide_pair q0 b Hq0 Hb) as [W0ok W0v].
  rewrite (pair_le_correct _ _ W0ok Xok), W0v, Xv.
  destruct (Z.leb_spec (q0 * b) (a * 2 ^ 127)) as [C0 | C0].
  { intros H. apply some_eq in H. subst q. split; [exact Hq0 | exact C0]. }
  destruct (Z.eqb_spec q0 0) as [Z0 | Z0]; cbn [negb andb]; [intros H; discriminate H |].
  assert (Hq1 : 0 <= q0 - 1 < 2 ^ 128) by lia.
  destruct (mul_wide_pair (q0 - 1) b Hq1 Hb) as [W1ok W1v].
  rewrite (pair_le_correct _ _ W1ok Xok), W1v, Xv.
  destruct (Z.leb_spec ((q0 - 1) * b) (a * 2 ^ 127)) as [C1 | C1]; intros H; [| discriminate H].
  apply some_eq in H. subst q. split; [exact Hq1 | exact C1].
Qed.

Lemma quot_up_correct :
  forall a b q0 q, 0 <= a < 2 ^ 128 -> 0 <= b < 2 ^ 128 -> DyadicAtan.quot_up a b q0 = Some q ->
  0 <= q < 2 ^ 128 /\ a * 2 ^ 127 <= q * b.
Proof.
  intros a b q0 q Ha Hb. unfold DyadicAtan.quot_up.
  destruct (half_pair a Ha) as [Xok Xv].
  set (x := (Z.shiftr a 1, Z.shiftl a 127 mod 2 ^ 128)) in *. cbv zeta.
  destruct (DyadicAtan.quot_loop 1 a b (DyadicAtan.u128_f64 b) q0) as [q1 |] eqn:Q;
    [| intros H; discriminate H].
  pose proof (quot_loop_range_S 0 a b _ q0 q1 Q) as Hq1.
  destruct (mul_wide_pair q1 b Hq1 Hb) as [W1ok W1v].
  rewrite (pair_le_correct _ _ Xok W1ok), W1v, Xv.
  destruct (Z.leb_spec (a * 2 ^ 127) (q1 * b)) as [C1 | C1].
  { intros H. apply some_eq in H. subst q. split; [exact Hq1 | exact C1]. }
  destruct (checked_u 128 (q1 + 1)) as [q2 |] eqn:E; [| intros H; discriminate H].
  apply checked_u_range in E as [E2 Hq2]. subst q2.
  destruct (mul_wide_pair (q1 + 1) b Hq2 Hb) as [W2ok W2v].
  rewrite (pair_le_correct _ _ Xok W2ok), W2v, Xv.
  destruct (Z.leb_spec (a * 2 ^ 127) ((q1 + 1) * b)) as [C2 | C2]; intros H; [| discriminate H].
  apply some_eq in H. subst q. split; [exact Hq2 | exact C2].
Qed.
