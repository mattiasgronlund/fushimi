(** The accurate stage of atan, asin and acos ([src/dyadic/atan/acc.rs]),
    which the drivers of [src/dyadic/atan.rs] try after the fast path and
    before [ziv] and [ziv_near]: bounds on the result at 2^-190, rounded
    outward to [Dyadic<2>]s ([DyadicAtan.to_dyadics]), and a result only
    where both round to the same [f64] ([DyadicAtan.round_dir] and
    [DyadicAtan.round_near]), as in [AccPow.v].

    The last step, which asin ([AccAtanAsin.v]) and acos ([AccAtanAcos.v])
    share: [to_dyadics_correct], that the [Dyadic<2>]s of two 256-bit
    bounds [rl 2^-190 <= y <= rh 2^-190] bound [y], or [-y] for a negative
    result, as [pair_dyadic] rounds each to 128 bits
    ([pair_dyadic_correct]); [round_dir_correct] and
    [round_near_correct], that the [f64]
    where both [Dyadic<2>]s round to the same bits is the rounding of any
    [y] between them, as in the rounding test of [ziv]
    ([DyDriver.round_between], [DyDriverNear.near_between]); and
    [round_dir_some] and [round_near_some], that neither panics.

    The stage of atan, for every finite x: [acc_atan_bounds_correct], that
    the [Dyadic<2>]s of [DyadicAtan.acc_atan_bounds], where it gives them,
    bound atan x; [acc_atan_dir_correct] and [acc_atan_near_correct], that
    a result of [DyadicAtan.acc_atan_dir] or [DyadicAtan.acc_atan_near] is
    the rounding of atan x; and [acc_atan_dir_some] and
    [acc_atan_near_some], that neither panics. The stage checks its own
    domain 2^-27 <= t < 2^54, t = |x|, and gives [Some None] outside it,
    so the theorems need no range. Inside it, t = m 2^-k exactly
    ([AccAtanFront.acc_split_correct]), so [(m 2^75, m 2^75, -k - 75)]
    stands for t in [u128]s, and [(2^127, 2^127, -127)] for 1; for t <=
    1, [AccAtanAngle.acc_angle_correct] bounds atan(t / 1) and
    [acc_turn 0] keeps it; above 1, it bounds atan(1 / t) and [acc_turn 1]
    subtracts it from π/2, which gives atan t
    ([AtanIdent.atan_half_inv]). The sign of x comes last, by atan(-t) =
    -atan t ([acc_atan_pairs]).

    [Assumptions.v] prints the lemmas of this file that
    [rocq/README.md] names. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs DyRound DyConv DyDriver NearF64 DyConvNear
  DyDriverNear AccAtanArith.
From Fushimi Require Encoding AccAtanAngle AccAtanFront AtanIdent.

Open Scope R_scope.

Local Lemma pow2_R : forall s, (0 <= s)%Z -> IZR (2 ^ s) = bpow radix2 s.
Proof. intros s Hs. change (2 ^ s)%Z with (Zpower radix2 s). apply IZR_Zpower. exact Hs. Qed.

(** ** [pair_dyadic] *)

(** A nonzero pair [p] of [L] bits, shifted by s = L - 128: [Wide.shr_dn]
    gives its top 128 bits [M], and [Wide.shr_up] adds 1 to [M] exactly
    where it drops bits, where [pv p] is not M 2^s. *)
Local Lemma shr_top :
  forall p, pair_ok p -> (0 < pv p)%Z ->
  exists M (dropped : bool),
  Wide.shr_dn p (DyadicAtan.bit_len p - 128) = Some M /\
  Wide.shr_up p (DyadicAtan.bit_len p - 128) = checked_u 128 (M + if dropped then 1 else 0) /\
  (2 ^ 127 <= M < 2 ^ 128)%Z /\
  IZR M * bpow radix2 (DyadicAtan.bit_len p - 128) <= IZR (pv p) <
    IZR (M + 1) * bpow radix2 (DyadicAtan.bit_len p - 128) /\
  (dropped = false <-> IZR (pv p) = IZR M * bpow radix2 (DyadicAtan.bit_len p - 128)).
Proof.
intros [hi lo] Hp Hpos.
destruct (bit_len_correct _ Hp) as (L0 & L1 & L2). specialize (L2 Hpos).
set (s := (DyadicAtan.bit_len (hi, lo) - 128)%Z).
assert (Es : DyadicAtan.bit_len (hi, lo) = (s + 128)%Z) by (unfold s; ring).
rewrite Es in L0, L1, L2. clearbody s.
destruct Hp as [Hh Hl]. unfold pv in *. cbn [fst snd] in *.
assert (Ls : (-128 < s)%Z).
{ destruct (Z.eq_dec s (-128)) as [E | E]; [| lia].
  subst s. cbn in L1, Hpos. lia. }
destruct (Z.ltb_spec 0 s) as [Sp | Sn].
- (* s > 0: M is the quotient by 2^s, rounded down. *)
  assert (P2 : (0 < 2 ^ s)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Ph : (2 ^ (s + 128) = 2 ^ s * 2 ^ 128)%Z) by (apply Z.pow_add_r; lia).
  assert (Pl : (2 ^ (s + 128 - 1) = 2 ^ s * 2 ^ 127)%Z)
    by (rewrite <- Z.pow_add_r by lia; f_equal; ring).
  assert (Hhi : (hi < 2 ^ s)%Z) by lia.
  set (v := (hi * 2 ^ 128 + lo)%Z) in *.
  pose proof (Z.div_mod v (2 ^ s) ltac:(lia)) as Ev.
  pose proof (Z.mod_pos_bound v (2 ^ s) P2) as Rv.
  set (M := (v / 2 ^ s)%Z) in *. set (r := (v mod 2 ^ s)%Z) in *.
  (* The low [s] bits of [lo] are those of [v], as s <= 128. *)
  assert (Er : (lo mod 2 ^ s = r)%Z).
  { unfold r, v. destruct (Z.eq_dec s 128) as [E | E].
    - rewrite E, Z.add_comm, Z.mod_add by lia. reflexivity.
    - assert (P : (2 ^ 128 = 2 ^ (128 - s) * 2 ^ s)%Z)
        by (rewrite <- Z.pow_add_r by lia; f_equal; ring).
      rewrite P, Z.mul_assoc, Z.add_comm, Z.mod_add by lia. reflexivity. }
  assert (Hdn : Wide.shr_dn (hi, lo) s = Some M).
  { unfold Wide.shr_dn.
    destruct (Z.leb_spec 256 s) as [S1 | S1]; [lia |].
    destruct (Z.leb_spec 128 s) as [S2 | S2]; cbv beta iota.
    - assert (E : s = 128%Z) by lia. subst s.
      f_equal. rewrite Z.sub_diag, Z.shiftr_0_r. unfold M, v.
      rewrite Z.div_add_l, Z.div_small by lia. ring.
    - destruct (Z.ltb_spec 0 s) as [_ | S3]; [| lia]. cbv beta iota.
      rewrite (Z.shiftr_div_pow2 hi s), (Z.div_small hi) by lia. cbn [Z.eqb negb].
      f_equal.
      (* [hi << (128 - s) | lo >> s] is v / 2^s, as [shr_combine] of
         [AccPowArith.v] shows. *)
      assert (P : (2 ^ 128 = 2 ^ (128 - s) * 2 ^ s)%Z)
        by (rewrite <- Z.pow_add_r by lia; f_equal; ring).
      assert (P1 : (0 < 2 ^ (128 - s))%Z) by (apply Z.pow_pos_nonneg; lia).
      rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
      rewrite Z.mod_small by (rewrite P; nia).
      rewrite Limbs.lor_low by
        (lia || (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia)).
      unfold M, v. rewrite P.
      replace (hi * (2 ^ (128 - s) * 2 ^ s) + lo)%Z with (hi * 2 ^ (128 - s) * 2 ^ s + lo)%Z
        by ring.
      rewrite Z.div_add_l by lia. reflexivity. }
  exists M, (negb (r =? 0)).
  split; [exact Hdn |]. split.
  { unfold Wide.shr_up. cbv beta iota zeta. rewrite Hdn. cbv beta iota zeta.
    destruct (Z.leb_spec 256 s) as [S1 | S1]; [lia |].
    destruct (Z.leb_spec 128 s) as [S2 | S2]; cbv beta iota.
    - assert (E : s = 128%Z) by lia. rewrite <- Er. subst s.
      rewrite Z.sub_diag. change (Z.shiftl 1 0 - 1)%Z with 0%Z. rewrite Z.land_0_r.
      rewrite Z.mod_small by lia.
      destruct (lo =? 0)%Z; reflexivity.
    - destruct (Z.ltb_spec 0 s) as [_ | S3]; [| lia]. cbv beta iota.
      rewrite Z.shiftl_1_l, Z.sub_1_r, <- Z.ones_equiv, Z.land_ones, Er by lia.
      reflexivity. }
  split; [split; unfold M; [apply Z.div_le_lower_bound | apply Z.div_lt_upper_bound]; lia |].
  rewrite <- (pow2_R s) by lia. rewrite <- !mult_IZR.
  split; [split; [apply IZR_le | apply IZR_lt]; lia |].
  split.
  + intros H. apply Bool.negb_false_iff, Z.eqb_eq in H. f_equal. lia.
  + intros H. apply eq_IZR in H. apply Bool.negb_false_iff, Z.eqb_eq. lia.
- (* s <= 0: hi is 0, and M is lo 2^-s exactly. *)
  assert (Ph : (2 ^ (s + 128) * 2 ^ (- s) = 2 ^ 128)%Z)
    by (rewrite <- Z.pow_add_r by lia; f_equal; ring).
  assert (Pl : (2 ^ (s + 128 - 1) * 2 ^ (- s) = 2 ^ 127)%Z)
    by (rewrite <- Z.pow_add_r by lia; f_equal; ring).
  assert (P2 : (0 < 2 ^ (- s))%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (P4 : (2 ^ (s + 128) <= 2 ^ 128)%Z) by (apply Z.pow_le_mono_r; lia).
  assert (H0 : hi = 0%Z) by lia. subst hi.
  set (M := (lo * 2 ^ (- s))%Z).
  assert (HM : (2 ^ 127 <= M < 2 ^ 128)%Z).
  { unfold M. split.
    - rewrite <- Pl. apply Z.mul_le_mono_nonneg_r; lia.
    - rewrite <- Ph. apply Z.mul_lt_mono_pos_r; lia. }
  assert (Hdn : Wide.shr_dn (0%Z, lo) s = Some M).
  { unfold Wide.shr_dn.
    destruct (Z.leb_spec 256 s) as [S1 | S1]; [lia |].
    destruct (Z.leb_spec 128 s) as [S2 | S2]; [lia |].
    destruct (Z.ltb_spec 0 s) as [S3 | _]; [lia |].
    cbv beta iota. cbn [Z.eqb negb].
    destruct (Z.eqb_spec s 0) as [S5 | S5]; cbv beta iota.
    - f_equal. unfold M. rewrite S5. cbn. ring.
    - destruct (Z.ltb_spec (-128) s) as [_ | S6]; [| lia].
      replace (128 + s)%Z with (s + 128)%Z by ring.
      rewrite Z.shiftr_div_pow2, Z.div_small by lia. cbn [Z.eqb andb].
      f_equal. unfold M in *. rewrite Z.shiftl_mul_pow2 by lia. apply Z.mod_small. lia. }
  exists M, false.
  split; [exact Hdn |]. split.
  { unfold Wide.shr_up. cbv beta iota zeta. rewrite Hdn. cbv beta iota zeta.
    destruct (Z.leb_spec 256 s) as [S1 | S1]; [lia |].
    destruct (Z.leb_spec 128 s) as [S2 | S2]; [lia |].
    destruct (Z.ltb_spec 0 s) as [S3 | _]; [lia |].
    reflexivity. }
  split; [exact HM |].
  replace (0 * 2 ^ 128 + lo)%Z with lo by ring.
  (* M 2^s is lo. *)
  assert (E : IZR M * bpow radix2 s = IZR lo).
  { unfold M. rewrite mult_IZR, pow2_R by lia. rewrite Rmult_assoc, <- bpow_plus.
    replace (- s + s)%Z with 0%Z by ring. cbn [bpow]. ring. }
  rewrite E, plus_IZR, Rmult_plus_distr_r, E.
  pose proof (bpow_gt_0 radix2 s).
  split; [lra |]. split; intros _; reflexivity.
Qed.

(** A [Dyadic<2>] with a mantissa [m] of 128 bits in two limbs, as
    [pair_dyadic] makes it, is normalized. *)
Local Lemma limbs2_ok :
  forall neg e m,
  (2 ^ 127 <= m < 2 ^ 128)%Z -> (- 2 ^ 63 <= e < 2 ^ 63)%Z ->
  dy_ok 2 {| Dyadic.dy_neg := neg; Dyadic.dy_exp := e;
             Dyadic.dy_m := (m mod 2 ^ 64 :: Z.shiftr m 64 :: nil)%Z |} /\
  Dyadic.dy_R {| Dyadic.dy_neg := neg; Dyadic.dy_exp := e;
                 Dyadic.dy_m := (m mod 2 ^ 64 :: Z.shiftr m 64 :: nil)%Z |} =
    cond_Ropp neg (IZR m * bpow radix2 e).
Proof.
intros neg e m Hm He.
assert (L0 : (0 <= m mod 2 ^ 64 < 2 ^ 64)%Z) by (apply Z.mod_pos_bound; lia).
assert (L1 : (0 <= Z.shiftr m 64 < 2 ^ 64)%Z).
{ rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia |].
  apply Z.div_lt_upper_bound; [lia |]. rewrite <- Z.pow_add_r by lia. exact (proj2 Hm). }
assert (Hv : Limbs.val (m mod 2 ^ 64 :: Z.shiftr m 64 :: nil)%Z = m).
{ cbn [Limbs.val]. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.div_mod m (2 ^ 64) ltac:(lia)). lia. }
split.
- unfold dy_ok. cbn [Dyadic.dy_m Dyadic.dy_exp Dyadic.dy_neg length]. rewrite Hv.
  split; [unfold limbs_ok; repeat constructor; lia |].
  split; [reflexivity |]. split; [exact He |]. right. change (dprec 2 - 1)%Z with 127%Z. lia.
- unfold Dyadic.dy_R. cbn [Dyadic.dy_m Dyadic.dy_exp Dyadic.dy_neg]. rewrite Hv. reflexivity.
Qed.

(** [pair_dyadic neg p up] is [pv p 2^-190] rounded to 128 bits, up if
    [up] and down otherwise, and negated if [neg]. *)
Lemma pair_dyadic_correct :
  forall neg p up,
  pair_ok p ->
  dy_ok 2 (DyadicAtan.pair_dyadic neg p up) /\
  Dyadic.dy_R (DyadicAtan.pair_dyadic neg p up) =
    cond_Ropp neg (dround 2 up (IZR (pv p) * bpow radix2 (-190))).
Proof.
intros neg [hi lo] up Hp.
assert (L2 : level_ok 2) by (unfold level_ok; lia).
unfold DyadicAtan.pair_dyadic. cbv zeta. cbn [fst snd].
destruct ((hi =? 0)%Z && (lo =? 0)%Z) eqn:Z0; cbv beta iota.
{ (* The pair is 0, and so is the result. *)
  apply andb_prop in Z0 as [Z1 Z2]. apply Z.eqb_eq in Z1, Z2. subst hi lo.
  destruct (dy_zero_ok 2) as (Ok & R0 & _). split; [exact Ok |]. rewrite R0.
  assert (E0 : IZR (pv (0%Z, 0%Z)) * bpow radix2 (-190) = 0).
  { unfold pv. cbn [fst snd]. rewrite Z.mul_0_l, Z.add_0_l, Rmult_0_l. reflexivity. }
  rewrite E0, dround_id; [| exact L2 | apply generic_format_0].
  destruct neg; cbn [cond_Ropp]; ring. }
assert (Hpos : (0 < pv (hi, lo))%Z).
{ destruct Hp as [Hh Hl]. unfold pv in *. cbn [fst snd] in *.
  apply Bool.andb_false_iff in Z0 as [Z1 | Z1]; apply Z.eqb_neq in Z1; lia. }
destruct (shr_top (hi, lo) Hp Hpos) as (M & dropped & Hdn & Hup & HM & Hv & Hd).
pose proof (bit_len_correct _ Hp) as (B0 & _).
set (s := (DyadicAtan.bit_len (hi, lo) - 128)%Z) in *.
assert (Hs : (-128 <= s <= 128)%Z) by (unfold s; lia). clearbody s.
(* At 2^-190, [pv p 2^-190] is in [M 2^(s - 190), (M + 1) 2^(s - 190)). *)
set (v := IZR (pv (hi, lo)) * bpow radix2 (-190)).
pose proof (bpow_gt_0 radix2 (-190)) as B190.
assert (Hb : forall z, IZR z * bpow radix2 (s - 190) = IZR z * bpow radix2 s * bpow radix2 (-190)).
{ intros z. replace (s - 190)%Z with (s + -190)%Z by ring. rewrite bpow_plus. ring. }
assert (Hv' : IZR M * bpow radix2 (s - 190) <= v < IZR (M + 1) * bpow radix2 (s - 190)).
{ rewrite !Hb. unfold v. destruct Hv as [Hv1 Hv2].
  split; [apply Rmult_le_compat_r | apply Rmult_lt_compat_r]; lra. }
assert (Hd' : dropped = false <-> v = IZR M * bpow radix2 (s - 190)).
{ rewrite Hb. unfold v. split; intros E.
  - apply Hd in E. rewrite E. reflexivity.
  - apply Hd. apply (Rmult_eq_reg_r (bpow radix2 (-190))); [exact E | apply Rgt_not_eq, B190]. }
assert (HM' : (2 ^ (dprec 2 - 1) <= M < 2 ^ dprec 2)%Z)
  by (change (dprec 2 - 1)%Z with 127%Z; change (dprec 2) with 128%Z; exact HM).
assert (CU : forall z, (0 <= z < 2 ^ 128)%Z -> checked_u 128 z = Some z).
{ intros z Hz. unfold checked_u.
  rewrite (proj2 (Z.leb_le _ _)), (proj2 (Z.ltb_lt _ _)) by lia. reflexivity. }
destruct up; cbv beta iota.
- (* Up: [M], or [M + 1] where [shr_up] drops bits. *)
  rewrite Hup, (dround_mag 2 true M (s - 190) v dropped L2 HM' Hv' Hd').
  destruct dropped; cbn [andb].
  + destruct (Z.eq_dec (M + 1) (2 ^ 128)) as [E | E].
    * (* [M + 1] is 2^128, which [pair_dyadic] writes as 2^127 2^1. *)
      rewrite E. change (checked_u 128 (2 ^ 128)) with (@None Z). cbv beta iota.
      destruct (limbs2_ok neg (s - 189) (2 ^ 127)) as [Ok R]; [lia | lia |].
      split; [exact Ok |]. rewrite R. f_equal.
      rewrite !pow2_R by lia. rewrite <- !bpow_plus. f_equal. ring.
    * rewrite (CU (M + 1)%Z) by lia. cbv beta iota. apply limbs2_ok; lia.
  + rewrite Z.add_0_r, (CU M) by lia. cbv beta iota. apply limbs2_ok; lia.
- (* Down: [M]. *)
  rewrite Hdn, (dround_mag 2 false M (s - 190) v dropped L2 HM' Hv' Hd'), Bool.andb_false_r.
  cbv beta iota. apply limbs2_ok; lia.
Qed.

(** Where two pairs bound [y] at 2^-190, [to_dyadics] gives two
    [Dyadic<2>]s that bound [y], or [-y] if [neg]: the bound below is
    rounded down, and the one above rounded up. *)
Theorem to_dyadics_correct :
  forall neg rl rh y,
  pair_ok rl -> pair_ok rh ->
  IZR (pv rl) * bpow radix2 (-190) <= y <= IZR (pv rh) * bpow radix2 (-190) ->
  exists l h,
  DyadicAtan.to_dyadics neg (rl, rh) = Some (l, h) /\ dy_ok 2 l /\ dy_ok 2 h /\
  Dyadic.dy_R l <= (if neg then - y else y) <= Dyadic.dy_R h.
Proof.
intros neg rl rh y Ol Oh Hy.
assert (L2 : level_ok 2) by (unfold level_ok; lia).
unfold DyadicAtan.to_dyadics.
pose proof (dround_bounds 2 (IZR (pv rh) * bpow radix2 (-190)) L2) as Bh.
pose proof (dround_bounds 2 (IZR (pv rl) * bpow radix2 (-190)) L2) as Bl.
destruct neg; cbv beta iota.
- (* -y is between -(rh 2^-190) and -(rl 2^-190). *)
  destruct (pair_dyadic_correct true rh true Oh) as [Hl Rl].
  destruct (pair_dyadic_correct true rl false Ol) as [Hh Rh].
  eexists. eexists. split; [reflexivity |]. split; [exact Hl |]. split; [exact Hh |].
  rewrite Rl, Rh. cbn [cond_Ropp]. lra.
- destruct (pair_dyadic_correct false rl false Ol) as [Hl Rl].
  destruct (pair_dyadic_correct false rh true Oh) as [Hh Rh].
  eexists. eexists. split; [reflexivity |]. split; [exact Hl |]. split; [exact Hh |].
  rewrite Rl, Rh. cbn [cond_Ropp]. lra.
Qed.

(** Where both bounds round to the same bits, the result is the rounding
    of every [y] between them. *)
Theorem round_dir_correct :
  forall l h y up v,
  dy_ok 2 l -> dy_ok 2 h -> Dyadic.dy_R l <= y <= Dyadic.dy_R h ->
  DyadicAtan.round_dir (Some (l, h)) up = Some (Some v) -> rounds up y v.
Proof.
intros l h y up v Hl Hh Hb A.
assert (L2 : level_ok 2) by (unfold level_ok; lia).
unfold DyadicAtan.round_dir in A. cbv beta iota in A.
destruct (to_f64_correct 2 l up L2 Hl) as (a & Ea & Ra).
destruct (to_f64_correct 2 h up L2 Hh) as (b & Eb & Rb).
rewrite Ea, Eb in A. cbv beta iota in A.
destruct (Z.eqb_spec (to_bits a) (to_bits b)) as [Q |]; cbv beta iota in A;
  [| discriminate A].
injection A as <-.
(* The same bits are the same [f64], which [eq] takes as equal to itself
   as it is not a NaN. *)
assert (a = b) as <-.
{ rewrite <- (Encoding.from_to_bits a), <- (Encoding.from_to_bits b), Q. reflexivity. }
exact (round_between _ _ _ _ _ _ Hb Ra Rb (round_same _ _ _ _ Ra Ra)).
Qed.

Theorem round_near_correct :
  forall l h y v,
  dy_ok 2 l -> dy_ok 2 h -> Dyadic.dy_R l <= y <= Dyadic.dy_R h ->
  DyadicAtan.round_near (Some (l, h)) = Some (Some v) -> near_round y v.
Proof.
intros l h y v Hl Hh Hb A.
assert (L2 : level_ok 2) by (unfold level_ok; lia).
unfold DyadicAtan.round_near in A. cbv beta iota in A.
destruct (to_f64_near_correct 2 l L2 Hl) as (a & Ea & Ra & _).
destruct (to_f64_near_correct 2 h L2 Hh) as (b & Eb & Rb & _).
rewrite Ea, Eb in A. cbv beta iota in A.
destruct (Z.eqb_spec (to_bits a) (to_bits b)) as [Q |]; cbv beta iota in A;
  [| discriminate A].
injection A as <-.
assert (a = b) as <-.
{ rewrite <- (Encoding.from_to_bits a), <- (Encoding.from_to_bits b), Q. reflexivity. }
exact (near_between _ _ _ _ Hb Ra Rb).
Qed.

(** Neither panics on two normalized [Dyadic<2>]s. *)
Theorem round_dir_some :
  forall l h up, dy_ok 2 l -> dy_ok 2 h -> DyadicAtan.round_dir (Some (l, h)) up <> None.
Proof.
intros l h up Hl Hh.
assert (L2 : level_ok 2) by (unfold level_ok; lia).
unfold DyadicAtan.round_dir. cbv beta iota.
destruct (to_f64_correct 2 l up L2 Hl) as (a & Ea & _).
destruct (to_f64_correct 2 h up L2 Hh) as (b & Eb & _).
rewrite Ea, Eb. cbv beta iota. discriminate.
Qed.

Theorem round_near_some :
  forall l h, dy_ok 2 l -> dy_ok 2 h -> DyadicAtan.round_near (Some (l, h)) <> None.
Proof.
intros l h Hl Hh.
assert (L2 : level_ok 2) by (unfold level_ok; lia).
unfold DyadicAtan.round_near. cbv beta iota.
destruct (to_f64_near_correct 2 l L2 Hl) as (a & Ea & _).
destruct (to_f64_near_correct 2 h L2 Hh) as (b & Eb & _).
rewrite Ea, Eb. cbv beta iota. discriminate.
Qed.

(** ** The stage of atan *)

(** [Some x = Some y] gives [x = y] with [x] as it is, as in
    [AccAtanArith.v]. *)
Local Lemma some_eq : forall (A : Type) (x y : A), Some x = Some y -> x = y.
Proof. intros A x y H. injection H. intros E. exact E. Qed.

(** The literals [TINY_ASIN] = 2^-27 and [1.0], as
    [DyAtanTiny.asin_lit_tiny] and [DyExp.one_B2R]. *)
Local Lemma tiny_facts :
  is_finite DyadicAtan.tiny_asin = true /\ B2R DyadicAtan.tiny_asin = bpow radix2 (-27).
Proof.
split; [vm_compute; reflexivity |].
rewrite <- (SF2R_B2SF _ _ DyadicAtan.tiny_asin).
let s := eval vm_compute in (B2SF DyadicAtan.tiny_asin) in
replace (B2SF DyadicAtan.tiny_asin) with s by (vm_compute; reflexivity).
cbn [SF2R cond_Zopp]; unfold F2R; cbn [Fnum Fexp].
change (IZR 4503599627370496) with (bpow radix2 52). rewrite <- bpow_plus.
reflexivity.
Qed.

Local Lemma one_facts : is_finite DyadicExp.one = true /\ B2R DyadicExp.one = 1.
Proof.
split; [vm_compute; reflexivity |].
rewrite <- SF2R_B2SF.
replace (B2SF DyadicExp.one) with (SpecFloat.S754_finite false 4503599627370496 (-52))
  by (vm_compute; reflexivity).
unfold SF2R, F2R. cbn [Fnum Fexp SpecFloat.cond_Zopp].
change (bpow radix2 (-52)) with (/ 4503599627370496).
lra.
Qed.

(** Where [acc_atan] gives two pairs and a sign, the pairs bound atan |x|
    at 2^-190, and the sign takes it to atan x. *)
Local Lemma acc_atan_pairs :
  forall x rl rh neg,
  is_finite x = true ->
  DyadicAtan.acc_atan x = Some (rl, rh, neg) ->
  pair_ok rl /\ pair_ok rh /\
  IZR (pv rl) * bpow radix2 (-190) <= atan (Rabs (B2R x)) <= IZR (pv rh) * bpow radix2 (-190) /\
  (if neg then - atan (Rabs (B2R x)) else atan (Rabs (B2R x))) = atan (B2R x).
Proof.
intros x rl rh neg Fx A.
unfold DyadicAtan.acc_atan in A. cbv zeta in A.
(* t = |x| *)
assert (Ft : is_finite (fabs x) = true) by (unfold fabs; rewrite is_finite_Babs; exact Fx).
assert (Bt : B2R (fabs x) = Rabs (B2R x)) by (unfold fabs; apply B2R_Babs).
set (t := fabs x) in *.
(* The domain: 2^-27 <= t; t < 2^54 is not needed. *)
destruct (Model.le DyadicAtan.tiny_asin t) eqn:G; cbn [andb negb] in A; [| discriminate A].
destruct (Model.lt t DyadicAtan.huge_atan); cbn [negb] in A; [| discriminate A].
assert (Lt : bpow radix2 (-27) <= B2R t).
{ destruct tiny_facts as [Fy Hy]. unfold Model.le in G. rewrite Bleb_correct in G by assumption.
  rewrite Hy in G. destruct (Rle_bool_spec (bpow radix2 (-27)) (B2R t)) as [L | L];
    [exact L | discriminate G]. }
assert (Tp : 0 < B2R t) by (pose proof (bpow_gt_0 radix2 (-27)); lra).
assert (Ht : bpow radix2 (-1022) <= B2R t)
  by (apply Rle_trans with (bpow radix2 (-27)); [apply bpow_le; lia | exact Lt]).
(* t = m 2^-k, so [tb] stands for t, and [one] for 1. *)
pose proof (AccAtanFront.acc_split_correct t Ft Ht) as Sp.
destruct (DyadicAtan.acc_split t) as [m k]. destruct Sp as [Hm Hv].
cbv beta iota in A.
assert (Tb : (0 <= Z.shiftl m 75 < 2 ^ 128)%Z) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
assert (Tv : IZR (Z.shiftl m 75) * bpow radix2 (- k - 75) = B2R t).
{ rewrite Hv, Z.shiftl_mul_pow2, mult_IZR, pow2_R by lia.
  rewrite Rmult_assoc, <- bpow_plus. replace (75 + (- k - 75))%Z with (- k)%Z by ring.
  reflexivity. }
assert (Ob : (0 <= 2 ^ 127 < 2 ^ 128)%Z) by lia.
assert (Ov : IZR (2 ^ 127) * bpow radix2 (-127) = 1).
{ rewrite pow2_R by lia. rewrite <- bpow_plus. reflexivity. }
(* The pairs of the arm, and the sign *)
lazymatch type of A with
| (match ?S with _ => _ end) = _ => destruct S as [[ul uh] |] eqn:ER; [| discriminate A]
end.
cbn [fst snd] in A. apply some_eq in A. apply pair_equal_spec in A as [A Hs].
apply pair_equal_spec in A as [A1 A2]. subst rl rh neg.
assert (Hs : (if Model.lt x Model.zero then - atan (Rabs (B2R x)) else atan (Rabs (B2R x)))
             = atan (B2R x)).
{ assert (Fz : is_finite Model.zero = true) by reflexivity.
  assert (Bz : B2R Model.zero = 0) by reflexivity.
  unfold Model.lt. rewrite Bltb_correct, Bz by assumption.
  destruct (Rlt_bool_spec (B2R x) 0) as [N | N].
  - rewrite Rabs_left by exact N. rewrite atan_opp. cbv beta iota. ring.
  - rewrite Rabs_pos_eq by lra. reflexivity. }
cut (pair_ok ul /\ pair_ok uh /\
     IZR (pv ul) * bpow radix2 (-190) <= atan (B2R t) <= IZR (pv uh) * bpow radix2 (-190)).
{ rewrite Bt. intros (P1 & P2 & Hb). split; [exact P1 |]. split; [exact P2 |].
  split; [exact Hb | exact Hs]. }
destruct (Model.le t DyadicExp.one) eqn:Le1; cbv beta iota in ER.
- (* t <= 1: atan(t / 1), turn 0 *)
  lazymatch type of ER with
  | (match ?S with _ => _ end) = _ => destruct S as [[al ah] |] eqn:Ang; [| discriminate ER]
  end.
  cbv beta iota in ER. apply some_eq in ER.
  assert (Hn : IZR (Z.shiftl m 75) * bpow radix2 (- k - 75) <= B2R t <=
               IZR (Z.shiftl m 75) * bpow radix2 (- k - 75)) by (rewrite Tv; lra).
  assert (Hd : IZR (2 ^ 127) * bpow radix2 (-127) <= 1 <= IZR (2 ^ 127) * bpow radix2 (-127))
    by (rewrite Ov; lra).
  destruct (AccAtanAngle.acc_angle_correct _ _ _ _ _ _ _ _ _ _ _ Tb Tb Ob Ob (Rlt_le _ _ Tp)
              Rlt_0_1 Hn Hd Ang) as (Pal & Pah & Hah & Ha).
  replace (B2R t / 1) with (B2R t) in Ha by field.
  pose proof (AccAtanAngle.acc_turn_correct 0%Z false al ah (atan (B2R t)) ltac:(lia)
                ltac:(intros E; discriminate E) Pal Pah Hah Ha) as T.
  rewrite ER in T. cbv beta iota in T. destruct T as (P1 & P2 & Hb).
  rewrite Rmult_0_l, Rplus_0_l in Hb.
  split; [exact P1 |]. split; [exact P2 | exact Hb].
- (* t > 1: π/2 - atan(1 / t), turn 1 minus *)
  assert (T1 : 1 < B2R t).
  { destruct one_facts as [Fo Ho]. unfold Model.le in Le1. rewrite Bleb_correct in Le1 by assumption.
    rewrite Ho in Le1. destruct (Rle_bool_spec (B2R t) 1) as [L | L]; [discriminate Le1 | exact L]. }
  lazymatch type of ER with
  | (match ?S with _ => _ end) = _ => destruct S as [[al ah] |] eqn:Ang; [| discriminate ER]
  end.
  cbv beta iota in ER. apply some_eq in ER.
  assert (Hd : IZR (Z.shiftl m 75) * bpow radix2 (- k - 75) <= B2R t <=
               IZR (Z.shiftl m 75) * bpow radix2 (- k - 75)) by (rewrite Tv; lra).
  assert (Hn : IZR (2 ^ 127) * bpow radix2 (-127) <= 1 <= IZR (2 ^ 127) * bpow radix2 (-127))
    by (rewrite Ov; lra).
  destruct (AccAtanAngle.acc_angle_correct _ _ _ _ _ _ _ _ _ _ _ Ob Ob Tb Tb Rle_0_1 Tp Hn Hd Ang)
    as (Pal & Pah & Hah & Ha).
  pose proof (AccAtanAngle.acc_turn_correct 1%Z true al ah (atan (1 / B2R t)) ltac:(lia)
                ltac:(intros _; lia) Pal Pah Hah Ha) as T.
  rewrite ER in T. cbv beta iota in T. destruct T as (P1 & P2 & Hb).
  rewrite (AtanIdent.atan_half_inv (B2R t) Tp).
  replace (1 * (PI / 2) + - atan (1 / B2R t)) with (PI / 2 - atan (1 / B2R t)) in Hb by ring.
  split; [exact P1 |]. split; [exact P2 | exact Hb].
Qed.

Theorem acc_atan_bounds_correct :
  forall x l h,
  is_finite x = true ->
  DyadicAtan.acc_atan_bounds x = Some (Some (l, h)) ->
  dy_ok 2 l /\ dy_ok 2 h /\ Dyadic.dy_R l <= atan (B2R x) <= Dyadic.dy_R h.
Proof.
intros x l h Fx B.
unfold DyadicAtan.acc_atan_bounds in B.
destruct (DyadicAtan.acc_atan x) as [[[rl rh] neg] |] eqn:A; cbv beta iota in B;
  [| discriminate B].
destruct (acc_atan_pairs x rl rh neg Fx A) as (Pl & Ph & Hy & Hs).
destruct (to_dyadics_correct neg rl rh _ Pl Ph Hy) as (l' & h' & E & Hl & Hh & Hb).
rewrite E in B. cbv beta iota in B. apply some_eq, some_eq in B.
apply pair_equal_spec in B as [<- <-].
rewrite Hs in Hb.
split; [exact Hl |]. split; [exact Hh | exact Hb].
Qed.

Theorem acc_atan_dir_correct :
  forall x (up : bool) v,
  is_finite x = true ->
  DyadicAtan.acc_atan_dir x up = Some (Some v) ->
  rounds up (atan (B2R x)) v.
Proof.
intros x up v Fx A.
unfold DyadicAtan.acc_atan_dir in A.
destruct (DyadicAtan.acc_atan_bounds x) as [[[l h] |] |] eqn:B; cbv beta iota in A.
- destruct (acc_atan_bounds_correct x l h Fx B) as (Hl & Hh & Hb).
  exact (round_dir_correct l h _ up v Hl Hh Hb A).
- unfold DyadicAtan.round_dir in A. discriminate A.
- discriminate A.
Qed.

Theorem acc_atan_near_correct :
  forall x v,
  is_finite x = true ->
  DyadicAtan.acc_atan_near x = Some (Some v) ->
  near_round (atan (B2R x)) v.
Proof.
intros x v Fx A.
unfold DyadicAtan.acc_atan_near in A.
destruct (DyadicAtan.acc_atan_bounds x) as [[[l h] |] |] eqn:B; cbv beta iota in A.
- destruct (acc_atan_bounds_correct x l h Fx B) as (Hl & Hh & Hb).
  exact (round_near_correct l h _ v Hl Hh Hb A).
- unfold DyadicAtan.round_near in A. discriminate A.
- discriminate A.
Qed.

(** Neither panics: where [acc_atan] gives pairs, [to_dyadics] gives
    normalized [Dyadic<2>]s ([to_dyadics_correct]). *)
Theorem acc_atan_dir_some :
  forall x (up : bool), is_finite x = true -> DyadicAtan.acc_atan_dir x up <> None.
Proof.
intros x up Fx.
unfold DyadicAtan.acc_atan_dir, DyadicAtan.acc_atan_bounds.
destruct (DyadicAtan.acc_atan x) as [[[rl rh] neg] |] eqn:A; cbv beta iota.
- destruct (acc_atan_pairs x rl rh neg Fx A) as (Pl & Ph & Hy & _).
  destruct (to_dyadics_correct neg rl rh _ Pl Ph Hy) as (l & h & E & Hl & Hh & _).
  rewrite E. cbv beta iota. exact (round_dir_some l h up Hl Hh).
- unfold DyadicAtan.round_dir. cbv beta iota. discriminate.
Qed.

Theorem acc_atan_near_some :
  forall x, is_finite x = true -> DyadicAtan.acc_atan_near x <> None.
Proof.
intros x Fx.
unfold DyadicAtan.acc_atan_near, DyadicAtan.acc_atan_bounds.
destruct (DyadicAtan.acc_atan x) as [[[rl rh] neg] |] eqn:A; cbv beta iota.
- destruct (acc_atan_pairs x rl rh neg Fx A) as (Pl & Ph & Hy & _).
  destruct (to_dyadics_correct neg rl rh _ Pl Ph Hy) as (l & h & E & Hl & Hh & _).
  rewrite E. cbv beta iota. exact (round_near_some l h Hl Hh).
- unfold DyadicAtan.round_near. cbv beta iota. discriminate.
Qed.
