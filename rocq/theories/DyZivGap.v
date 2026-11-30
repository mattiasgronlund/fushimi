(** * A level of Ziv's strategy passes once its enclosure is narrower than a gap

    [ziv_at_passes] of [DyDriver.v] says that, for a real number [r]
    that is not an [f64], a level passes the rounding test where its
    enclosure of [r] is narrower than some width that depends only on
    [r]. [ziv_at_passes_gap] names that width: a level passes, in both
    directions, once its enclosure of [r] is at most [d] wide, where
    every [f64] is farther than [d] from [r].
    [ziv_near_at_passes_gap] is the same for the test of [ziv_near_at],
    with the numbers of 54 bits, [grid54], in place of the [f64]s: they
    hold every [f64], every midpoint of two adjacent [f64]s, and
    [2^1024 - 2^970], from which [near_round] of [NearF64.v] rounds to an
    infinity ([f64_format_grid54], [mid_grid54], [grid54_thr]). Neither
    lemma says which numbers are that far from the [f64]s or from
    [grid54]. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs IdealGetD DyRound DyConv DyOps OfPointCore DyDriver
  NearF64 NearCells DyConvNear DyDriverNear DyWidth.

Open Scope Z_scope.

(** The numbers of 54 bits with exponents down to [-1075]. *)
Definition grid54 (g : R) : Prop := generic_format radix2 (FLT_exp (-1075) 54) g.

(** ** Helpers *)

(** The format of the finite [f64]s without the bound above, in which
    [near_round] rounds. *)
Local Notation F53 := (generic_format radix2 (FLT_exp (-1074) 53)).

(** [f64::MAX] and half of its ulp, from which [near_round] rounds to an
    infinity. *)
Local Notation thr := (bpow radix2 1024 - bpow radix2 970)%R.

Local Instance prec_gt_0_54 : Prec_gt_0 54 := eq_refl.

(** Every number of 53 bits with exponents down to [-1074] is one of
    [grid54]. *)
Lemma F53_grid54 : forall g, F53 g -> grid54 g.
Proof.
intros g Hg. unfold grid54.
apply (generic_inclusion_mag radix2 (FLT_exp (-1074) 53)); [| exact Hg].
intros _. unfold FLT_exp. lia.
Qed.

(** [2^1024 - 2^970 = (2^54 - 1) 2^970] is one of [grid54]. *)
Lemma grid54_thr : grid54 thr.
Proof.
unfold grid54. apply generic_format_FLT.
exists (Float radix2 (Zpower radix2 54 - 1) 970).
- unfold F2R; cbn [Fnum Fexp]. rewrite minus_IZR, IZR_Zpower by lia.
  rewrite Rmult_minus_distr_r, <- bpow_plus. change (54 + 970) with 1024. ring.
- change (Zpower radix2 54) with 18014398509481984. cbn [Fnum]. lia.
- cbn [Fexp]. lia.
Qed.

(** The midpoint of the two neighbours in [F53] of a number [x] that is
    not in [F53] is one of [grid54]: with [c] the exponent of [x] in
    [F53] and [k = floor(x 2^-c)], below [2^53] in magnitude, the
    neighbours are [k 2^c] and [(k + 1) 2^c] ([round_UP_DN_ulp]), and
    their midpoint is [(2 k + 1) 2^(c - 1)]. *)
Lemma mid_grid54 :
  forall x, ~ F53 x ->
  grid54 ((round radix2 (FLT_exp (-1074) 53) Zfloor x +
           round radix2 (FLT_exp (-1074) 53) Zceil x) / 2).
Proof.
intros x Hx.
assert (Hx0 : x <> 0%R) by (intros ->; apply Hx, generic_format_0).
rewrite (round_UP_DN_ulp radix2 (FLT_exp (-1074) 53) x Hx).
rewrite (ulp_neq_0 radix2 (FLT_exp (-1074) 53) x Hx0).
pose proof (scaled_mantissa_lt_bpow radix2 (FLT_exp (-1074) 53) x) as Hs.
assert (Hm : (mag radix2 x - cexp radix2 (FLT_exp (-1074) 53) x <= 53)%Z)
  by (unfold cexp, FLT_exp; lia).
assert (Hc : (-1074 <= cexp radix2 (FLT_exp (-1074) 53) x)%Z) by (unfold cexp, FLT_exp; lia).
apply (bpow_le radix2) in Hm.
change (round radix2 (FLT_exp (-1074) 53) Zfloor x) with
  (F2R (Float radix2 (Zfloor (scaled_mantissa radix2 (FLT_exp (-1074) 53) x))
     (cexp radix2 (FLT_exp (-1074) 53) x))).
set (s := scaled_mantissa radix2 (FLT_exp (-1074) 53) x) in *.
set (c := cexp radix2 (FLT_exp (-1074) 53) x) in *.
pose proof (Zfloor_lb s) as Hk1. pose proof (Zfloor_ub s) as Hk2.
set (k := Zfloor s) in *.
assert (E53 : bpow radix2 53 = IZR 9007199254740992) by reflexivity.
assert (Hs' : (- bpow radix2 53 < s < bpow radix2 53)%R)
  by (revert Hs; unfold Rabs; destruct Rcase_abs; intros; lra).
rewrite E53 in Hs'.
assert (Hk : -9007199254740992 <= k < 9007199254740992).
{ split.
  - assert (H : (IZR (-9007199254740992 - 1) < IZR k)%R) by (rewrite minus_IZR; lra).
    apply lt_IZR in H. lia.
  - apply lt_IZR. lra. }
assert (Ec : bpow radix2 c = (2 * bpow radix2 (c - 1))%R).
{ change 2%R with (bpow radix2 1). rewrite <- bpow_plus. f_equal. ring. }
apply generic_format_FLT.
exists (Float radix2 (2 * k + 1) (c - 1)).
- unfold F2R; cbn [Fnum Fexp]. rewrite plus_IZR, mult_IZR, Ec. field.
- change (Zpower radix2 54) with 18014398509481984. cbn [Fnum]. lia.
- cbn [Fexp]. lia.
Qed.

(** Two numbers [lo <= hi] with no element of [grid54] between them
    round to nearest to the same number of [F53]: they have the same
    neighbours in [F53], which are in [grid54], and lie on one side of
    the midpoint of these, which is in [grid54] too ([mid_grid54]). *)
Lemma near_transfer :
  forall lo hi,
  (lo <= hi)%R -> (forall g, grid54 g -> (lo <= g <= hi)%R -> False) ->
  round radix2 (FLT_exp (-1074) 53) ZnearestE lo = round radix2 (FLT_exp (-1074) 53) ZnearestE hi.
Proof.
intros lo hi Hle Hno.
assert (Hlo : ~ F53 lo) by (intros H; apply (Hno lo (F53_grid54 lo H)); lra).
pose proof (mid_grid54 lo Hlo) as Hm.
pose proof (round_DN_pt radix2 (FLT_exp (-1074) 53) lo) as Dl.
pose proof (round_UP_pt radix2 (FLT_exp (-1074) 53) lo) as Ul.
set (dn := round radix2 (FLT_exp (-1074) 53) Zfloor lo) in *.
set (up := round radix2 (FLT_exp (-1074) 53) Zceil lo) in *.
assert (Hd : dn <> lo) by (intros E; apply Hlo; rewrite <- E; apply Dl).
assert (Hu : up <> lo) by (intros E; apply Hlo; rewrite <- E; apply Ul).
pose proof (proj1 (proj2 Dl)) as Hdl. pose proof (proj1 (proj2 Ul)) as Hlu.
assert (Huh : (hi < up)%R).
{ destruct (Rlt_or_le hi up) as [H|H]; [exact H |].
  exfalso. apply (Hno up (F53_grid54 up (proj1 Ul))). lra. }
assert (Dh : Rnd_DN_pt F53 hi dn).
{ split; [apply Dl | split; [lra |]].
  intros g Fg Hg. destruct (Rle_or_lt g lo) as [H|H]; [exact (proj2 (proj2 Dl) g Fg H) |].
  exfalso. apply (Hno g (F53_grid54 g Fg)). lra. }
assert (Uh : Rnd_UP_pt F53 hi up).
{ split; [apply Ul | split; [lra |]].
  intros g Fg Hg. apply (proj2 (proj2 Ul) g Fg). lra. }
destruct (Rlt_or_le ((dn + up) / 2) lo) as [H|H].
- (* Both are above the midpoint. *)
  assert (H' : ((dn + up) / 2 < hi)%R) by lra.
  rewrite (round_N_eq_UP_pt radix2 _ (fun t => negb (Z.even t)) lo dn up Dl Ul H).
  rewrite (round_N_eq_UP_pt radix2 _ (fun t => negb (Z.even t)) hi dn up Dh Uh H').
  reflexivity.
- (* Both are below the midpoint, which is not in [[lo, hi]]. *)
  assert (H' : (hi < (dn + up) / 2)%R).
  { destruct (Rlt_or_le hi ((dn + up) / 2)) as [H'|H']; [exact H' |].
    exfalso. apply (Hno _ Hm). lra. }
  assert (H'' : (lo < (dn + up) / 2)%R) by lra.
  rewrite (round_N_eq_DN_pt radix2 _ (fun t => negb (Z.even t)) lo dn up Dl Ul H'').
  rewrite (round_N_eq_DN_pt radix2 _ (fun t => negb (Z.even t)) hi dn up Dh Uh H').
  reflexivity.
Qed.

(** A finite [f64] with a nonzero value is not a zero. *)
Lemma finite_strict_nonzero :
  forall v : f64, is_finite v = true -> B2R v <> 0%R -> is_finite_strict v = true.
Proof.
intros [s|s| |s m e Hb] F Z; try discriminate F; [exfalso; apply Z; reflexivity | reflexivity].
Qed.

(** Two numbers [lo <= hi] with no element of [grid54] between them
    round to nearest to the same [f64]: [0] and [±(2^1024 - 2^970)] are
    in [grid54], so [lo] and [hi] are nonzero, of one sign, and both
    below or both at or above the threshold of the infinities. Below it,
    they round to the same number of [F53] ([near_transfer]), which fixes
    the [f64] if nonzero, and their sign fixes a zero. *)
Lemma near_round_same :
  forall lo hi v1 v2,
  (lo <= hi)%R -> (forall g, grid54 g -> (lo <= g <= hi)%R -> False) ->
  near_round lo v1 -> near_round hi v2 -> v1 = v2.
Proof.
intros lo hi v1 v2 Hle Hno R1 R2.
assert (Hs : (0 < lo \/ hi < 0)%R).
{ destruct (Rlt_or_le 0 lo) as [H|H]; [left; exact H |].
  destruct (Rlt_or_le hi 0) as [H'|H']; [right; exact H' |].
  exfalso. exact (Hno 0%R (generic_format_0 _ _) (conj H H')). }
assert (HT : (thr < lo \/ hi < thr)%R).
{ destruct (Rlt_or_le thr lo) as [H|H]; [left; exact H |].
  destruct (Rlt_or_le hi thr) as [H'|H']; [right; exact H' |].
  exfalso. exact (Hno _ grid54_thr (conj H H')). }
assert (HTn : (- thr < lo \/ hi < - thr)%R).
{ destruct (Rlt_or_le (- thr) lo) as [H|H]; [left; exact H |].
  destruct (Rlt_or_le hi (- thr)) as [H'|H']; [right; exact H' |].
  exfalso. exact (Hno _ (generic_format_opp _ _ _ grid54_thr) (conj H H')). }
assert (Hsg : Rlt_bool lo 0 = Rlt_bool hi 0).
{ destruct Hs as [Hs|Hs];
    [rewrite !Rlt_bool_false by lra | rewrite !Rlt_bool_true by lra]; reflexivity. }
assert (Hlo0 : lo <> 0%R) by (destruct Hs; [apply Rgt_not_eq | apply Rlt_not_eq]; lra).
assert (Hhi0 : hi <> 0%R) by (destruct Hs; [apply Rgt_not_eq | apply Rlt_not_eq]; lra).
assert (HA : (thr <= Rabs lo)%R <-> (thr <= Rabs hi)%R).
{ destruct Hs as [Hs|Hs].
  - rewrite (Rabs_pos_eq lo), (Rabs_pos_eq hi) by lra. destruct HT; split; intros; lra.
  - rewrite (Rabs_left lo), (Rabs_left hi) by lra. destruct HTn; split; intros; lra. }
revert R1 R2. unfold near_round.
destruct (Rle_dec thr (Rabs lo)) as [A1|A1]; destruct (Rle_dec thr (Rabs hi)) as [A2|A2];
  intros R1 R2.
- rewrite R1, R2, Hsg. reflexivity.
- exfalso. apply A2, HA, A1.
- exfalso. apply A1, HA, A2.
- destruct R1 as (F1 & B1 & S1). destruct R2 as (F2 & B2 & S2).
  assert (EB : B2R v1 = B2R v2) by (rewrite B1, B2; apply near_transfer; assumption).
  rewrite <- EB in S2.
  destruct (Req_dec (B2R v1) 0) as [Z|Z].
  + apply B2R_Bsign_inj; [exact F1 | exact F2 | exact EB |].
    rewrite (S1 Hlo0 Z), (S2 Hhi0 Z). exact Hsg.
  + apply B2R_inj; [apply finite_strict_nonzero; assumption | | exact EB].
    apply finite_strict_nonzero; [exact F2 | rewrite <- EB; exact Z].
Qed.

(** [gap_interval] of [DyDriver.v] for an [x] at most [d] from [r] and
    every element of [F] farther than [d]. *)
Lemma gap_interval_le :
  forall (F : R -> Prop) d r x,
  (forall g, F g -> (d < Rabs (g - r))%R) -> (Rabs (x - r) <= d)%R ->
  forall g, F g -> (Rmin x r <= g <= Rmax x r)%R -> False.
Proof.
intros F d r x Hgap Hx g Fg Hg. specialize (Hgap g Fg).
revert Hgap Hx Hg. unfold Rmin, Rmax, Rabs.
destruct (Rle_dec x r); destruct (Rcase_abs (g - r)); destruct (Rcase_abs (x - r)); intros; lra.
Qed.

(** ** The lemmas *)

Lemma f64_format_grid54 : forall g, f64_format g -> grid54 g.
Proof.
intros g (w & _ & <-). apply F53_grid54.
change (generic_format radix2 (SpecFloat.fexp 53 1024) (B2R w)).
apply generic_format_B2R.
Qed.

Lemma ziv_at_passes_gap :
  forall n up ev a r d,
  level_ok n -> ev n = Some a -> encl_ok n a -> encl_has a r ->
  (forall g, f64_format g -> (d < Rabs (g - r))%R) -> (wid a <= d)%R ->
  exists v, Dyadic.ziv_at ev n up = Some (Some v).
Proof.
intros n up ev a r d Hn Ea (Hlo & Hhi & Hle) (Hr1 & Hr2) Hgap Hw.
unfold wid, lo_R, hi_R in Hw.
destruct (to_f64_correct n (Dyadic.en_lo a) up Hn Hlo) as (v1 & E1 & R1).
destruct (to_f64_correct n (Dyadic.en_hi a) up Hn Hhi) as (v2 & E2 & R2).
unfold Dyadic.ziv_at, Dyadic.round_bounds. rewrite Ea, E1, E2. cbv beta iota.
(* Each bound is at most [wid a <= d] from [r], so no [f64] lies
   between it and [r]. *)
apply round_transfer with (r := r) in R1;
  [| apply gap_interval_le with d; [exact Hgap | unfold Rabs; destruct Rcase_abs; lra]].
apply round_transfer with (r := r) in R2;
  [| apply gap_interval_le with d; [exact Hgap | unfold Rabs; destruct Rcase_abs; lra]].
rewrite (round_same _ _ _ _ R1 R2). eexists. reflexivity.
Qed.

Lemma ziv_near_at_passes_gap :
  forall n ev a r d,
  level_ok n -> ev n = Some a -> encl_ok n a -> encl_has a r ->
  (forall g, grid54 g -> (d < Rabs (g - r))%R) -> (wid a <= d)%R ->
  exists v, Dyadic.ziv_near_at ev n = Some (Some v).
Proof.
intros n ev a r d Hn Ea (Hlo & Hhi & Hle) (Hr1 & Hr2) Hgap Hw.
unfold wid, lo_R, hi_R in Hw.
destruct (to_f64_near_correct n (Dyadic.en_lo a) Hn Hlo) as (v1 & E1 & R1 & _).
destruct (to_f64_near_correct n (Dyadic.en_hi a) Hn Hhi) as (v2 & E2 & R2 & _).
(* An element of [grid54] in [[lo, hi]] would be at most [wid a <= d]
   from [r]. *)
assert (v1 = v2) as <-.
{ apply (near_round_same _ _ _ _ Hle); [| exact R1 | exact R2].
  intros g Gg Hg. specialize (Hgap g Gg). revert Hgap.
  unfold Rabs; destruct Rcase_abs; intros; lra. }
unfold Dyadic.ziv_near_at, Dyadic.round_bounds_near. rewrite Ea. cbv beta iota.
rewrite E1. cbv beta iota. rewrite E2. cbv beta iota.
rewrite Z.eqb_refl. eexists. reflexivity.
Qed.
