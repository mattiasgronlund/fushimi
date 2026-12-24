(** The 512-bit products, the 256-bit quotient and the [Dyadic<3>]s of the
    accurate stage of atan2 ([src/dyadic/atan/acc_atan2.rs], [DyadicAtan]
    of [Model.v]), on the pairs of [AccAtanArith.v] ([pv], [pair_ok]).

    [mul_hi_correct]: [mul_hi a b up] is pv a pv b / 2^256 rounded down,
    or up where [up], as a pair: the four products of 128-bit halves
    ([AccAtanArith.mul_wide_pair]) add to (H, w, l) at 2^256, 2^128 and 1,
    where the carries [c1] and [c2] of the middle column go to H, and the
    rounding up adds 1 where w or l is not 0. The rounded quotient stays
    below 2^256, as pv a pv b < (2^256 - 1) 2^256.

    [sqr_hi_correct]: [sqr_hi a] is (pv a)^2 / 2^256 rounded down, as
    [mul_hi a a false]: with a = (a1, a0), 2 a1 a0 = m 2^128 + d, where m
    is the shift of the product a1 a0 right by 127 bits and d its low
    half doubled [mod 2 ^ 128], so that m goes to 2^256 and d to the
    middle column, whose sum with the high half of a0^2 carries [c].

    [quot_mid_correct]: [quot_mid a b] is a [u128] q within 2^28 of a
    2^127 / b, for any [u128]s a and b, by its check alone: that the high
    halves of q b and a 2^127 are less than k = floor(b / 2^100) apart,
    so at most k - 1, which gives |q b - a 2^127| < k 2^128 <= 2^28 b,
    as the low halves are less than 2^128 apart. The float guess matters
    only for the range of q ([AccAtanArith.quot_loop_range]).

    [wide_quot_correct]: [wide_quot a b] gives pairs [ql] and [qh] with
    ql b <= a 2^254 <= qh b and qh <= ql + 2^29 < 2^256, from [q1 =
    quot_dn a b] (q1 b <= a 2^127, [AccAtanArith.quot_dn_correct]), the
    remainder r = a 2^127 - q1 b, which it checks to be below 2^128, and
    for the low 127 bits [q2 = quot_mid r b], minus 2^28, or 0 where that
    is negative, and plus 2^28.

    [wide_dyadic_correct]: [wide_dyadic neg p] is (-1)^neg pv p 2^-190
    exactly, as a normalized [Dyadic<3>]: [bit_len] puts the top bit of
    p at 2^191 ([AccAtanArith.bit_len_correct], [shl_pair_correct]), and
    the three 64-bit limbs hold the 192 bits. [Assumptions.v] prints the
    lemmas of this file that [rocq/README.md] names. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core.
From Fushimi Require Import Model AccPowArith AccAtanArith DyRound.
From Fushimi Require Limbs AccAtanPoly.

Open Scope Z_scope.

(** ** Helpers *)

Local Lemma some_eq : forall (A : Type) (x y : A), Some x = Some y -> x = y.
Proof. intros A x y H. injection H. intros E. exact E. Qed.

Local Lemma pair_ok_low : forall c, 0 <= c < 2 ^ 128 -> pair_ok (0, c).
Proof. intros c Hc. unfold pair_ok. cbn [fst snd]. lia. Qed.

Local Lemma pv_low : forall c, pv (0, c) = c.
Proof. intros c. unfold pv. cbn [fst snd]. ring. Qed.

(** [add_pair q (0, c)] adds [c] where the sum is below 2^256. *)
Local Lemma add_low :
  forall q c, pair_ok q -> 0 <= c < 2 ^ 128 -> pv q + c < 2 ^ 256 ->
  pair_ok (DyadicAtan.add_pair q (0, c)) /\ pv (DyadicAtan.add_pair q (0, c)) = pv q + c.
Proof.
intros q c Hq Hc Hs.
destruct (add_pair_correct q (0, c) Hq (pair_ok_low c Hc) ltac:(rewrite pv_low; exact Hs))
  as [P V].
rewrite pv_low in V. split; [exact P | exact V].
Qed.

(** The pair [(a >> 1, a << 127)] is a 2^127, as [half_pair] of
    [AccAtanArith.v]. *)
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
pose proof (Z.div_mod a 2 ltac:(lia)) as E.
pose proof (Z.mod_pos_bound a 2 ltac:(lia)) as R.
set (q := a / 2) in *. set (r := a mod 2) in *. clearbody q r.
repeat split; lia.
Qed.

(** A sum of [u128]s and the carry out of it *)
Local Lemma carry_split :
  forall s, 0 <= s < 2 ^ 129 ->
  s = (if 2 ^ 128 <=? s then 1 else 0) * 2 ^ 128 + s mod 2 ^ 128 /\
  0 <= s mod 2 ^ 128 < 2 ^ 128.
Proof.
intros s Hs. destruct (Z.leb_spec (2 ^ 128) s) as [C | C].
- rewrite Limbs.mod_sub_once by lia. lia.
- rewrite Z.mod_small by lia. lia.
Qed.

(** ** [mul_hi] *)

Lemma mul_hi_correct :
  forall a b up, pair_ok a -> pair_ok b ->
  pair_ok (DyadicAtan.mul_hi a b up) /\
  pv (DyadicAtan.mul_hi a b up) =
    pv a * pv b / 2 ^ 256 + (if up && negb (pv a * pv b mod 2 ^ 256 =? 0) then 1 else 0).
Proof.
intros [a1 a0] [b1 b0] up [Ha1 Ha0] [Hb1 Hb0]. cbn [fst snd] in *.
change (pv (a1, a0)) with (a1 * 2 ^ 128 + a0). change (pv (b1, b0)) with (b1 * 2 ^ 128 + b0).
unfold DyadicAtan.mul_hi. cbn [fst snd]. cbv zeta.
destruct (mul_wide_pair a1 b1 Ha1 Hb1) as [Phh Vhh].
destruct (mul_wide_pair a1 b0 Ha1 Hb0) as [Phl Vhl].
destruct (mul_wide_pair a0 b1 Ha0 Hb1) as [Plh Vlh].
destruct (mul_wide_pair a0 b0 Ha0 Hb0) as [Pll Vll].
destruct (Wide.mul_wide a1 b1) as [hh1 hh0].
destruct (Wide.mul_wide a1 b0) as [hl1 hl0].
destruct (Wide.mul_wide a0 b1) as [lh1 lh0].
destruct (Wide.mul_wide a0 b0) as [ll1 ll0].
cbn [fst snd].
assert (Phh' := Phh). unfold pair_ok in Phh', Phl, Plh, Pll. unfold pv in Vhh, Vhl, Vlh, Vll.
cbn [fst snd] in Phh', Phl, Plh, Pll, Vhh, Vhl, Vlh, Vll.
(* the middle column: [ll1 + hl0 + lh0 = (c1 + c2) 2^128 + w] *)
destruct (carry_split (ll1 + hl0) ltac:(lia)) as [E1 R1].
set (c1 := 2 ^ 128 <=? ll1 + hl0) in *. set (w1 := (ll1 + hl0) mod 2 ^ 128) in *.
destruct (carry_split (w1 + lh0) ltac:(lia)) as [E2 R2].
set (c2 := 2 ^ 128 <=? w1 + lh0) in *. set (w := (w1 + lh0) mod 2 ^ 128) in *.
set (k1 := if c1 then 1 else 0) in *. set (k2 := if c2 then 1 else 0) in *.
assert (K1 : 0 <= k1 <= 1) by (unfold k1; destruct c1; lia).
assert (K2 : 0 <= k2 <= 1) by (unfold k2; destruct c2; lia).
clearbody k1 k2 w1 w.
set (Pa := (a1 * 2 ^ 128 + a0)). set (Pb := (b1 * 2 ^ 128 + b0)).
set (H := pv (hh1, hh0) + hl1 + lh1 + (k1 + k2)).
assert (E : Pa * Pb = H * 2 ^ 256 + (w * 2 ^ 128 + ll0)).
{ unfold Pa, Pb, H, pv. cbn [fst snd].
  replace ((a1 * 2 ^ 128 + a0) * (b1 * 2 ^ 128 + b0))
    with (a1 * b1 * 2 ^ 256 + a1 * b0 * 2 ^ 128 + a0 * b1 * 2 ^ 128 + a0 * b0) by ring.
  rewrite <- Vhh, <- Vhl, <- Vlh, <- Vll. lia. }
assert (Rw : 0 <= w * 2 ^ 128 + ll0 < 2 ^ 256) by lia.
assert (Q : Pa * Pb / 2 ^ 256 = H).
{ symmetry. apply (Z.div_unique _ _ _ (w * 2 ^ 128 + ll0)); [left; exact Rw | lia]. }
assert (M : Pa * Pb mod 2 ^ 256 = w * 2 ^ 128 + ll0).
{ symmetry. apply (Z.mod_unique _ _ H); [left; exact Rw | lia]. }
rewrite Q, M.
(* [H <= 2^256 - 2], as [Pa Pb <= (2^256 - 1)^2] *)
assert (HB : H <= 2 ^ 256 - 2).
{ assert (Ba : 0 <= Pa <= 2 ^ 256 - 1) by (unfold Pa; lia).
  assert (Bb : 0 <= Pb <= 2 ^ 256 - 1) by (unfold Pb; lia).
  assert (N1 : 2 <= 2 ^ 256) by lia.
  set (N := 2 ^ 256) in *. clearbody N Pa Pb H.
  assert (Bp : Pa * Pb <= (N - 1) * (N - 1)) by (apply Z.mul_le_mono_nonneg; lia).
  assert (HN : H * N <= (N - 1) * (N - 1)) by lia.
  destruct (Z_le_gt_dec H (N - 2)) as [L | L]; [exact L | exfalso].
  assert (C : (N - 1) * N <= H * N) by (apply Z.mul_le_mono_nonneg_r; lia).
  lia. }
unfold H, pv in HB. cbn [fst snd] in HB.
destruct (add_low (hh1, hh0) hl1 Phh ltac:(lia) ltac:(unfold pv; cbn [fst snd]; lia))
  as [P1 V1].
destruct (add_low _ lh1 P1 ltac:(lia) ltac:(rewrite V1; unfold pv; cbn [fst snd]; lia))
  as [P2 V2].
destruct (add_low _ (k1 + k2) P2 ltac:(lia) ltac:(rewrite V2, V1; unfold pv; cbn [fst snd]; lia))
  as [P3 V3].
assert (Bit : (negb (w =? 0) || negb (ll0 =? 0))%bool = negb (w * 2 ^ 128 + ll0 =? 0)).
{ destruct (Z.eqb_spec w 0), (Z.eqb_spec ll0 0), (Z.eqb_spec (w * 2 ^ 128 + ll0) 0);
    cbn [negb orb]; first [reflexivity | exfalso; lia]. }
rewrite Bit.
set (bit := if up && negb (w * 2 ^ 128 + ll0 =? 0) then 1 else 0).
assert (B : 0 <= bit <= 1) by (unfold bit; destruct (up && negb (w * 2 ^ 128 + ll0 =? 0)); lia).
destruct (add_low _ bit P3 ltac:(lia)
            ltac:(rewrite V3, V2, V1; unfold pv; cbn [fst snd]; lia)) as [P4 V4].
split; [exact P4 |]. rewrite V4, V3, V2, V1. unfold H. ring.
Qed.

(** [mul_hi] as bounds: rounded down and up *)
Lemma mul_hi_dn :
  forall a b, pair_ok a -> pair_ok b ->
  pair_ok (DyadicAtan.mul_hi a b false) /\
  pv (DyadicAtan.mul_hi a b false) * 2 ^ 256 <= pv a * pv b.
Proof.
intros a b Ha Hb. destruct (mul_hi_correct a b false Ha Hb) as [P V]. cbn [andb] in V.
split; [exact P |]. rewrite V, Z.add_0_r.
pose proof (Z.mul_div_le (pv a * pv b) (2 ^ 256) ltac:(lia)). lia.
Qed.

Lemma mul_hi_up :
  forall a b, pair_ok a -> pair_ok b ->
  pair_ok (DyadicAtan.mul_hi a b true) /\
  pv a * pv b <= pv (DyadicAtan.mul_hi a b true) * 2 ^ 256 /\
  (pv (DyadicAtan.mul_hi a b true) - 1) * 2 ^ 256 < pv a * pv b.
Proof.
intros a b Ha Hb. destruct (mul_hi_correct a b true Ha Hb) as [P V]. cbn [andb] in V.
split; [exact P |]. rewrite V.
pose proof (Z.div_mod (pv a * pv b) (2 ^ 256) ltac:(lia)) as E.
pose proof (Z.mod_pos_bound (pv a * pv b) (2 ^ 256) ltac:(lia)) as R.
set (D := 2 ^ 256) in *. set (Q := pv a * pv b / D) in *. set (M := pv a * pv b mod D) in *.
destruct (Z.eqb_spec M 0); cbn [negb]; split; nia.
Qed.

(** ** [sqr_hi] *)

Lemma sqr_hi_correct :
  forall a, pair_ok a ->
  pair_ok (DyadicAtan.sqr_hi a) /\ pv (DyadicAtan.sqr_hi a) = pv a * pv a / 2 ^ 256.
Proof.
intros [a1 a0] [Ha1 Ha0]. cbn [fst snd] in *.
change (pv (a1, a0)) with (a1 * 2 ^ 128 + a0).
unfold DyadicAtan.sqr_hi. cbn [fst snd]. cbv zeta.
destruct (mul_wide_pair a1 a1 Ha1 Ha1) as [Phh Vhh].
destruct (mul_wide_pair a1 a0 Ha1 Ha0) as [Phl Vhl].
destruct (mul_wide_pair a0 a0 Ha0 Ha0) as [Pll Vll].
(* [2 a1 a0 = m 2^128 + d], with the bit that [snd hl << 1] drops in [m] *)
destruct (AccAtanPoly.shr_pair_val _ 127 false Phl ltac:(lia)) as [Pm Vm].
cbn [andb] in Vm. rewrite Z.add_0_r, Vhl in Vm.
rewrite Z.shiftl_mul_pow2, Z.pow_1_r by lia.
unfold pair_ok in Phl, Pll. unfold pv in Vhl, Vll.
match type of Vll with fst ?p * _ + snd _ = _ => set (l1 := fst p) in *; set (l0 := snd p) in * end.
match type of Vhl with fst ?p * _ + snd _ = _ => set (m1 := fst p) in *; set (m0 := snd p) in * end.
assert (Ed : m0 * 2 mod 2 ^ 128 = 2 * (a1 * a0) - 2 ^ 128 * (a1 * a0 / 2 ^ 127)).
{ replace (m0 * 2 mod 2 ^ 128) with (2 * (a1 * a0) mod 2 ^ 128).
  - replace (2 ^ 128) with (2 * 2 ^ 127) by reflexivity.
    rewrite Z.mul_mod_distr_l by lia. rewrite Z.mod_eq by lia. ring.
  - rewrite <- Vhl. replace (2 * (m1 * 2 ^ 128 + m0)) with (m0 * 2 + 2 * m1 * 2 ^ 128) by ring.
    apply Z.mod_add. lia. }
pose proof (Z.mod_pos_bound (m0 * 2) (2 ^ 128) ltac:(lia)) as Rd.
set (d := m0 * 2 mod 2 ^ 128) in *. set (m := a1 * a0 / 2 ^ 127) in *.
destruct (carry_split (l1 + d) ltac:(lia)) as [Ec Rc].
set (c := if 2 ^ 128 <=? l1 + d then 1 else 0) in *.
assert (Kc : 0 <= c <= 1) by (unfold c; destruct (2 ^ 128 <=? l1 + d); lia).
set (w := (l1 + d) mod 2 ^ 128) in *. clearbody c w.
set (H := a1 * a1 + m + c).
assert (E : (a1 * 2 ^ 128 + a0) * (a1 * 2 ^ 128 + a0) = H * 2 ^ 256 + (w * 2 ^ 128 + l0)).
{ unfold H.
  replace ((a1 * 2 ^ 128 + a0) * (a1 * 2 ^ 128 + a0))
    with (a1 * a1 * 2 ^ 256 + 2 * (a1 * a0) * 2 ^ 128 + a0 * a0) by ring.
  rewrite <- Vll. lia. }
assert (Q : (a1 * 2 ^ 128 + a0) * (a1 * 2 ^ 128 + a0) / 2 ^ 256 = H).
{ symmetry. apply (Z.div_unique _ _ _ (w * 2 ^ 128 + l0)); [left; lia | lia]. }
rewrite Q.
assert (Nm : 0 <= m) by (apply Z.div_pos; [apply Z.mul_nonneg_nonneg |]; lia).
assert (HB : H < 2 ^ 256).
{ rewrite <- Q. apply Z.div_lt_upper_bound; [lia |].
  apply Z.mul_lt_mono_nonneg; lia. }
destruct (add_pair_correct _ _ Phh Pm ltac:(rewrite Vhh, Vm; unfold H in HB; lia)) as [P1 V1].
destruct (add_low _ c P1 ltac:(lia) ltac:(rewrite V1, Vhh, Vm; exact HB)) as [P2 V2].
split; [exact P2 |]. rewrite V2, V1, Vhh, Vm. reflexivity.
Qed.

(** ** [quot_mid] and [wide_quot] *)

Lemma quot_mid_correct :
  forall a b q, 0 <= a < 2 ^ 128 -> 0 <= b < 2 ^ 128 -> DyadicAtan.quot_mid a b = Some q ->
  0 <= q < 2 ^ 128 /\ (q - 2 ^ 28) * b <= a * 2 ^ 127 <= (q + 2 ^ 28) * b.
Proof.
intros a b q Ha Hb H. unfold DyadicAtan.quot_mid in H. cbv beta zeta in H.
match type of H with
| (match ?t with Some _ => _ | None => _ end) = _ => destruct t as [q0 |] eqn:Q; [| discriminate H]
end.
pose proof (quot_loop_range 1 _ _ _ _ _ (f64_u128_range _) Q) as Hq.
destruct (mul_wide_pair q0 b Hq Hb) as [Wok Wv].
destruct (half_pair a Ha) as [Xok Xv].
unfold pair_ok in Wok, Xok. unfold pv in Wv, Xv. cbn [fst snd] in Xok, Xv.
rewrite (Z.shiftr_div_pow2 b 100) in H by lia.
pose proof (Z.mul_div_le b (2 ^ 100) ltac:(lia)) as Hk.
set (k := b / 2 ^ 100) in *.
match type of H with (if ?c then _ else _) = _ => destruct c eqn:C; [discriminate H |] end.
apply Z.leb_gt, Z.abs_lt in C. apply some_eq in H. subst q0.
split; [exact Hq |]. lia.
Qed.

Lemma wide_quot_correct :
  forall a b ql qh, 0 <= a < 2 ^ 128 -> 0 <= b < 2 ^ 128 ->
  DyadicAtan.wide_quot a b = Some (ql, qh) ->
  pair_ok ql /\ pair_ok qh /\ pv ql * b <= a * 2 ^ 254 <= pv qh * b /\
  pv qh <= pv ql + 2 ^ 29 < 2 ^ 256.
Proof.
intros a b ql qh Ha Hb H. unfold DyadicAtan.wide_quot in H.
destruct (DyadicAtan.quot_dn a b) as [q1 |] eqn:Q1; [| discriminate H].
cbv beta iota zeta in H.
destruct (quot_dn_correct a b q1 Ha Hb Q1) as [Hq1 C1].
destruct (half_pair a Ha) as [Xok Xv].
destruct (mul_wide_pair q1 b Hq1 Hb) as [Wok Wv].
destruct (sub_pair_correct _ _ Xok Wok ltac:(rewrite Wv, Xv; lia)) as [Rok Rv].
rewrite Wv, Xv in Rv.
set (r := DyadicAtan.sub_pair (Z.shiftr a 1, Z.shiftl a 127 mod 2 ^ 128) (Wide.mul_wide q1 b)) in *.
clearbody r.
destruct (Z.eqb_spec (fst r) 0) as [R0 | R0]; cbn [negb] in H; [| discriminate H].
destruct Rok as [_ Rlo].
assert (Er : snd r = a * 2 ^ 127 - q1 * b) by (unfold pv in Rv; rewrite R0 in Rv; lia).
destruct (DyadicAtan.quot_mid (snd r) b) as [q2 |] eqn:Q2; [| discriminate H].
cbv beta iota in H.
destruct (quot_mid_correct _ b q2 Rlo Hb Q2) as [Hq2 [C2l C2h]].
apply some_eq, pair_equal_spec in H as [<- <-]. unfold DyadicAtan.QUOT_ERR.
destruct (half_pair q1 Hq1) as [Qok Qv].
set (m := Z.max 0 (q2 - 2 ^ 28)).
assert (Hm : 0 <= m <= q2 /\ q2 - 2 ^ 28 <= m /\ (m = 0 \/ m = q2 - 2 ^ 28)) by (unfold m; lia).
clearbody m.
destruct (add_low _ m Qok ltac:(lia) ltac:(rewrite Qv; lia)) as [Pl Vl].
destruct (add_low _ q2 Qok Hq2 ltac:(rewrite Qv; lia)) as [Pq Vq].
destruct (add_low _ (2 ^ 28) Pq ltac:(lia) ltac:(rewrite Vq, Qv; lia)) as [Ph Vh].
split; [exact Pl |]. split; [exact Ph |].
rewrite Vl, Vh, Vq, Qv. split; [| lia].
(* [m b <= r 2^127], where [m] is 0 or [q2 - 2^28] *)
assert (Cm : m * b <= snd r * 2 ^ 127) by (destruct Hm as (_ & _ & [-> | ->]); lia).
rewrite Er in Cm, C2h. clear - Cm C2h. split; lia.
Qed.

(** ** [wide_dyadic] *)

(** [bit_len] of 0 is 0. *)
Local Lemma bit_len_zero : forall p, pair_ok p -> pv p = 0 -> DyadicAtan.bit_len p = 0.
Proof.
intros [hi lo] [Hh Hl] E. unfold pv in E. cbn [fst snd] in *.
assert (hi = 0) by nia. assert (lo = 0) by lia. subst. reflexivity.
Qed.

Lemma wide_dyadic_correct :
  forall neg p d, pair_ok p -> DyadicAtan.wide_dyadic neg p = Some d ->
  dy_ok 3 d /\ Dyadic.dy_R d = cond_Ropp neg (IZR (pv p) * bpow radix2 (-190))%R.
Proof.
intros neg p d Hp H. unfold DyadicAtan.wide_dyadic in H. cbv zeta in H.
destruct (bit_len_correct p Hp) as (L0 & L1 & L2).
set (l := DyadicAtan.bit_len p) in *.
destruct ((l =? 0) || (192 <? l))%bool eqn:C; [cbv beta iota in H; discriminate H |].
apply Bool.orb_false_iff in C as [C1 C2]. apply Z.eqb_neq in C1. apply Z.ltb_ge in C2.
(* [p] is not 0, as [bit_len (0, 0)] is 0. *)
assert (Pp : 0 < pv p).
{ assert (N0 : 0 <= pv p) by (destruct Hp; unfold pv; nia).
  destruct (Z.eq_dec (pv p) 0) as [E0 | E0]; [| lia].
  exfalso. apply C1. unfold l. exact (bit_len_zero p Hp E0). }
specialize (L2 Pp).
assert (S0 : 0 <= 192 - l < 256) by lia.
assert (Bs : pv p * 2 ^ (192 - l) < 2 ^ 192).
{ replace (2 ^ 192) with (2 ^ l * 2 ^ (192 - l)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  apply Z.mul_lt_mono_pos_r; [apply Z.pow_pos_nonneg; lia | exact L1]. }
assert (Bt : 2 ^ 191 <= pv p * 2 ^ (192 - l)).
{ replace (2 ^ 191) with (2 ^ (l - 1) * 2 ^ (192 - l)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg; lia | exact L2]. }
destruct (shl_pair_correct p (192 - l) Hp S0 ltac:(lia)) as [Sok Sv].
destruct (DyadicAtan.shl_pair p (192 - l)) as [hi lo].
cbv beta iota in H. apply some_eq in H. subst d.
destruct Sok as [Hh Hl]. change (pv (hi, lo)) with (hi * 2 ^ 128 + lo) in Sv. cbn [fst snd] in Hh, Hl.
assert (Hh' : hi < 2 ^ 64) by lia.
assert (M0 : 0 <= lo mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
assert (M1 : 0 <= Z.shiftr lo 64 < 2 ^ 64).
{ rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia |].
  apply Z.div_lt_upper_bound; lia. }
assert (Hm : hi mod 2 ^ 64 = hi) by (apply Z.mod_small; lia).
assert (Hv : Limbs.val (lo mod 2 ^ 64 :: Z.shiftr lo 64 :: hi mod 2 ^ 64 :: nil) =
             pv p * 2 ^ (192 - l)).
{ cbn [Limbs.val]. rewrite Hm, Z.shiftr_div_pow2 by lia.
  pose proof (Z.div_mod lo (2 ^ 64) ltac:(lia)). lia. }
split.
- unfold dy_ok. cbn [Dyadic.dy_m Dyadic.dy_exp Dyadic.dy_neg length]. rewrite Hv.
  split; [unfold Limbs.limbs_ok; repeat constructor; lia |].
  split; [reflexivity |]. split; [lia |]. right. change (dprec 3 - 1) with 191. exact Bt.
- unfold Dyadic.dy_R. cbn [Dyadic.dy_m Dyadic.dy_exp Dyadic.dy_neg]. rewrite Hv.
  rewrite mult_IZR.
  assert (Ep : IZR (2 ^ (192 - l)) = bpow radix2 (192 - l)).
  { change (2 ^ (192 - l)) with (Zpower radix2 (192 - l)). apply IZR_Zpower. lia. }
  rewrite Ep, Rmult_assoc, <- bpow_plus. replace (192 - l + (-190 - (192 - l))) with (-190) by ring.
  destruct neg; reflexivity.
Qed.
