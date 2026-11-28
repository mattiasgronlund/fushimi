(** * The operations on enclosures of the dyadic kernel return

    [Model.v] models each [assert!] and [expect] of [src/dyadic.rs] as
    [None]. The lemmas of [DyDriver.v] about the operations on enclosures
    show that each returns, for valid operands with exponents of at most
    [2^61] ([encl_small]), a divisor that lies above 0 or below 0 or a
    [u64] divisor other than 0, and the argument of a square root with an
    upper bound of at least 0, as [from_f64_correct] of [DyConv.v] does
    for [from_f64] at a finite [f64], and the step lemmas of [DyGrow.v]
    bound the exponents of its result. Each lemma [X_some] below states
    the two together, for exponents of at most [2^60] ([encl_le]) and a
    shift of at most [2^20], so that a chain of operations carries
    [encl_ok] and [encl_le] from one step to the next: [from_f64_some],
    [point_some], [add_some], [sub_some], [mul_some], [div_some],
    [sqrt_some], [mul_u64_some], [div_u64_some] and [shl_some].
    [DyadicConsts.pi], whose enclosure of π [DyConstPi.v] proves, returns
    at every level ([pi_some]), and [ziv] and [ziv_near] return if the
    evaluation returns a valid enclosure at every level ([ziv_some] and
    [ziv_near_some]). A valid dyadic number of value at least 0, at a
    level from 1 to 64, has the sign [false] ([nonneg_not_neg]), which is
    what the [assert!] of [atan_encl] tests. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs DyRound DyConv DyConvNear DyOps DyDriver DyGrow
  DyConst DyExp DyLogHyp DyConstPi.

Open Scope Z_scope.

(** ** Rounding to [dprec n] bits *)

(** [1] has [dprec n] bits. *)
Lemma np_round_1 : forall n up, level_ok n -> dround n up 1 = 1%R.
Proof.
intros n up Hn. pose proof (dprec_gt_0 n Hn). apply dround_id; [exact Hn|].
apply generic_format_FLX_1; assumption.
Qed.

Lemma np_rd_nonneg : forall n r, level_ok n -> (0 <= r)%R -> (0 <= dround n false r)%R.
Proof.
intros n r Hn Hr. rewrite <- (dround_0 n false Hn). apply dround_le; assumption.
Qed.

(** The relative width of a rounding to [dprec n >= 64] bits,
    [2^(1 - dprec n)], is at most [2^-3]. *)
Lemma np_eps : forall n, level_ok n -> (0 < bpow radix2 (1 - dprec n) <= / 8)%R.
Proof.
intros n Hn. pose proof (dprec_bounds n Hn). split; [apply bpow_gt_0|].
apply (Rle_trans _ (bpow radix2 (-3))); [apply bpow_le; lia|].
cbn [bpow radix_val radix2]. lra.
Qed.

(** Rounding to [dprec n] bits has no underflow. *)
Lemma np_rd_pos : forall n r, level_ok n -> (0 < r)%R -> (0 < dround n false r)%R.
Proof.
(* [RD r >= r (1 - 2^-3)] by [dround_width]. *)
intros n r Hn Hr. pose proof (dround_bounds n r Hn) as B. pose proof (dround_width n r Hn) as W.
pose proof (np_eps n Hn) as Ep. rewrite (Rabs_pos_eq r) in W by lra.
assert (r * bpow radix2 (1 - dprec n) <= r / 8)%R by nra.
lra.
Qed.

Lemma np_rd_ge1 : forall n r, level_ok n -> (1 <= r)%R -> (1 <= dround n false r)%R.
Proof.
intros n r Hn Hr. rewrite <- (np_round_1 n false Hn). apply dround_le; assumption.
Qed.

(** ** Signs *)

(** A valid dyadic number is 0 with the sign [false], or of magnitude at
    least [2^(dprec n - 1)] times a power of 2 with the sign of its
    value. *)
Lemma nonneg_not_neg :
  forall n d, level_ok n -> dy_ok n d -> (0 <= Dyadic.dy_R d)%R -> Dyadic.dy_neg d = false.
Proof.
intros n d Hn (_ & _ & _ & Hc) H0.
destruct Hc as [(_ & Hneg & _) | Hm]; [exact Hneg|].
destruct (Dyadic.dy_neg d) eqn:En; [|reflexivity].
exfalso. rewrite dy_R_eq, En in H0. unfold cond_Ropp in H0.
pose proof (dprec_bounds n Hn).
assert (Hp : 0 < 2 ^ (dprec n - 1)) by (apply pow2_pos; lia).
assert (0 < IZR (Limbs.val (Dyadic.dy_m d)) * bpow radix2 (Dyadic.dy_exp d))%R
  by (apply Rmult_lt_0_compat; [apply IZR_lt; lia | apply bpow_gt_0]).
lra.
Qed.

(** ** Operations *)

Lemma from_f64_some :
  forall n x,
  level_ok n -> is_finite x = true ->
  exists d,
  Dyadic.from_f64 n x = Some d /\ dy_ok n d /\ - 2 ^ 13 <= Dyadic.dy_exp d <= 2 ^ 13 /\
  Dyadic.dy_R d = B2R x.
Proof.
intros n x Hn Hx.
destruct (from_f64_correct n x Hn Hx) as (d & Ed & _).
destruct (from_f64_step n x d Hn Ed) as (Od & Le & Vd & _).
exists d. exact (conj Ed (conj Od (conj Le Vd))).
Qed.

Lemma point_some :
  forall n x,
  level_ok n -> is_finite x = true ->
  exists c,
  Dyadic.encl_point n x = Some c /\ encl_ok n c /\ encl_le (2 ^ 13) c /\
  lo_R c = B2R x /\ hi_R c = B2R x.
Proof.
intros n x Hn Hx.
destruct (encl_point_correct n x Hn Hx) as (c & Ec & _).
destruct (point_step n x c Hn Ec) as (Oc & Lc & Vlo & Vhi & _).
exists c. exact (conj Ec (conj Oc (conj Lc (conj Vlo Vhi)))).
Qed.

Lemma add_some :
  forall n a b Ea Eb,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_le Ea a -> encl_le Eb b ->
  0 <= Ea <= 2 ^ 60 -> 0 <= Eb <= 2 ^ 60 ->
  exists c,
  Dyadic.encl_add n a b = Some c /\ encl_ok n c /\ encl_le (Z.max Ea Eb + 2 ^ 13) c /\
  lo_R c = dround n false (lo_R a + lo_R b) /\ hi_R c = dround n true (hi_R a + hi_R b) /\
  forall x y, encl_has a x -> encl_has b y -> encl_has c (x + y).
Proof.
intros n a b Ea Eb Hn Ha Hb La Lb HEa HEb.
assert (Sa : encl_small a) by (apply (encl_le_small Ea); [lia | exact La]).
assert (Sb : encl_small b) by (apply (encl_le_small Eb); [lia | exact Lb]).
destruct (encl_add_correct n a b Hn Ha Hb Sa Sb) as (c & Ec & Oc & Vlo & Vhi & Hc).
destruct (add_step n a b c Ea Eb Hn Ha Hb La Lb HEa HEb Ec) as (_ & Lc & _).
exists c. exact (conj Ec (conj Oc (conj Lc (conj Vlo (conj Vhi Hc))))).
Qed.

Lemma sub_some :
  forall n a b Ea Eb,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_le Ea a -> encl_le Eb b ->
  0 <= Ea <= 2 ^ 60 -> 0 <= Eb <= 2 ^ 60 ->
  exists c,
  Dyadic.encl_sub n a b = Some c /\ encl_ok n c /\ encl_le (Z.max Ea Eb + 2 ^ 13) c /\
  lo_R c = dround n false (lo_R a - hi_R b) /\ hi_R c = dround n true (hi_R a - lo_R b) /\
  forall x y, encl_has a x -> encl_has b y -> encl_has c (x - y).
Proof.
intros n a b Ea Eb Hn Ha Hb La Lb HEa HEb.
assert (Sa : encl_small a) by (apply (encl_le_small Ea); [lia | exact La]).
assert (Sb : encl_small b) by (apply (encl_le_small Eb); [lia | exact Lb]).
destruct (encl_sub_correct n a b Hn Ha Hb Sa Sb) as (c & Ec & Oc & Vlo & Vhi & Hc).
destruct (sub_step n a b c Ea Eb Hn Ha Hb La Lb HEa HEb Ec) as (_ & Lc & _).
exists c. exact (conj Ec (conj Oc (conj Lc (conj Vlo (conj Vhi Hc))))).
Qed.

Lemma mul_some :
  forall n a b Ea Eb,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_le Ea a -> encl_le Eb b ->
  0 <= Ea <= 2 ^ 60 -> 0 <= Eb <= 2 ^ 60 ->
  exists c,
  Dyadic.encl_mul n a b = Some c /\ encl_ok n c /\ encl_le (Ea + Eb + 2 ^ 13) c /\
  lo_R c =
  dround n false
    (Rmin (Rmin (Rmin (lo_R a * lo_R b) (lo_R a * hi_R b)) (hi_R a * lo_R b))
       (hi_R a * hi_R b)) /\
  hi_R c =
  dround n true
    (Rmax (Rmax (Rmax (lo_R a * lo_R b) (lo_R a * hi_R b)) (hi_R a * lo_R b))
       (hi_R a * hi_R b)) /\
  forall x y, encl_has a x -> encl_has b y -> encl_has c (x * y).
Proof.
intros n a b Ea Eb Hn Ha Hb La Lb HEa HEb.
assert (Sa : encl_small a) by (apply (encl_le_small Ea); [lia | exact La]).
assert (Sb : encl_small b) by (apply (encl_le_small Eb); [lia | exact Lb]).
destruct (encl_mul_correct n a b Hn Ha Hb Sa Sb) as (c & Ec & Oc & Vlo & Vhi & Hc).
destruct (mul_step n a b c Ea Eb Hn Ha Hb La Lb HEa HEb Ec) as (_ & Lc & _).
exists c. exact (conj Ec (conj Oc (conj Lc (conj Vlo (conj Vhi Hc))))).
Qed.

Lemma div_some :
  forall n a b Ea Eb,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_le Ea a -> encl_le Eb b ->
  0 <= Ea <= 2 ^ 60 -> 0 <= Eb <= 2 ^ 60 -> (0 < lo_R b \/ hi_R b < 0)%R ->
  exists c,
  Dyadic.encl_div n a b = Some c /\ encl_ok n c /\ encl_le (Ea + Eb + 2 ^ 13) c /\
  lo_R c =
  dround n false
    (Rmin (Rmin (Rmin (lo_R a / lo_R b) (lo_R a / hi_R b)) (hi_R a / lo_R b))
       (hi_R a / hi_R b)) /\
  hi_R c =
  dround n true
    (Rmax (Rmax (Rmax (lo_R a / lo_R b) (lo_R a / hi_R b)) (hi_R a / lo_R b))
       (hi_R a / hi_R b)) /\
  forall x y, encl_has a x -> encl_has b y -> encl_has c (x / y).
Proof.
intros n a b Ea Eb Hn Ha Hb La Lb HEa HEb H0.
assert (Sa : encl_small a) by (apply (encl_le_small Ea); [lia | exact La]).
assert (Sb : encl_small b) by (apply (encl_le_small Eb); [lia | exact Lb]).
destruct (encl_div_correct n a b Hn Ha Hb Sa Sb H0) as (c & Ec & Oc & Vlo & Vhi & Hc).
destruct (div_step n a b c Ea Eb Hn Ha Hb La Lb HEa HEb Ec) as (_ & Lc & _).
exists c. exact (conj Ec (conj Oc (conj Lc (conj Vlo (conj Vhi Hc))))).
Qed.

Lemma sqrt_some :
  forall n a E,
  level_ok n -> encl_ok n a -> encl_le E a -> 0 <= E <= 2 ^ 60 -> (0 <= hi_R a)%R ->
  exists c,
  Dyadic.encl_sqrt n a = Some c /\ encl_ok n c /\ encl_le (E + 2 ^ 13) c /\
  lo_R c = dround n false (sqrt (Rmax (lo_R a) 0)) /\ hi_R c = dround n true (sqrt (hi_R a)) /\
  forall x, (0 <= x)%R -> encl_has a x -> encl_has c (sqrt x).
Proof.
intros n a E Hn Ha La HE H0.
assert (Sa : encl_small a) by (apply (encl_le_small E); [lia | exact La]).
destruct (encl_sqrt_correct n a Hn Ha Sa H0) as (c & Ec & Oc & Vlo & Vhi & Hc).
destruct (sqrt_step n a c E Hn Ha La HE H0 Ec) as (_ & Lc & _).
exists c. exact (conj Ec (conj Oc (conj Lc (conj Vlo (conj Vhi Hc))))).
Qed.

Lemma mul_u64_some :
  forall n a k E,
  level_ok n -> encl_ok n a -> encl_le E a -> 0 <= E <= 2 ^ 60 -> 0 <= k < 2 ^ 64 ->
  exists c,
  Dyadic.encl_mul_u64 n a k = Some c /\ encl_ok n c /\ encl_le (E + 2 ^ 13) c /\
  lo_R c = dround n false (lo_R a * IZR k) /\ hi_R c = dround n true (hi_R a * IZR k) /\
  forall x, encl_has a x -> encl_has c (x * IZR k).
Proof.
intros n a k E Hn Ha La HE Hk.
assert (Sa : encl_small a) by (apply (encl_le_small E); [lia | exact La]).
destruct (encl_mul_u64_correct n a k Hn Ha Sa Hk) as (c & Ec & Oc & Vlo & Vhi & Hc).
destruct (mul_u64_step n a k c E Hn Ha La HE Hk Ec) as (_ & Lc & _).
exists c. exact (conj Ec (conj Oc (conj Lc (conj Vlo (conj Vhi Hc))))).
Qed.

Lemma div_u64_some :
  forall n a k E,
  level_ok n -> encl_ok n a -> encl_le E a -> 0 <= E <= 2 ^ 60 -> 0 < k < 2 ^ 64 ->
  exists c,
  Dyadic.encl_div_u64 n a k = Some c /\ encl_ok n c /\ encl_le (E + 2 ^ 13) c /\
  lo_R c = dround n false (lo_R a / IZR k) /\ hi_R c = dround n true (hi_R a / IZR k) /\
  forall x, encl_has a x -> encl_has c (x / IZR k).
Proof.
intros n a k E Hn Ha La HE Hk.
assert (Sa : encl_small a) by (apply (encl_le_small E); [lia | exact La]).
destruct (encl_div_u64_correct n a k Hn Ha Sa Hk) as (c & Ec & Oc & Vlo & Vhi & Hc).
destruct (div_u64_step n a k c E Hn Ha La HE Hk Ec) as (_ & Lc & _).
exists c. exact (conj Ec (conj Oc (conj Lc (conj Vlo (conj Vhi Hc))))).
Qed.

Lemma shl_some :
  forall n a k E,
  level_ok n -> encl_ok n a -> encl_le E a -> 0 <= E <= 2 ^ 60 -> - 2 ^ 20 <= k <= 2 ^ 20 ->
  exists c,
  Dyadic.encl_shl n a k = Some c /\ encl_ok n c /\ encl_le (E + Z.abs k) c /\
  lo_R c = (lo_R a * bpow radix2 k)%R /\ hi_R c = (hi_R a * bpow radix2 k)%R /\
  forall x, encl_has a x -> encl_has c (x * bpow radix2 k).
Proof.
intros n a k E Hn Ha La HE Hk.
assert (Sa : encl_small a) by (apply (encl_le_small E); [lia | exact La]).
assert (Hk' : - 2 ^ 62 <= k <= 2 ^ 62) by lia.
destruct (encl_shl_correct n a k Hn Ha Sa Hk') as (c & Ec & Oc & Vlo & Vhi & Hc).
destruct (shl_step n a k c E Hn Ha La HE Hk Ec) as (_ & Lc & _).
exists c. exact (conj Ec (conj Oc (conj Lc (conj Vlo (conj Vhi Hc))))).
Qed.

(** ** π *)

(** [dp_levels_ok_true] checks the split of [DyadicConsts.PI] at every
    level, so [split] returns [(h, l)] there, the point [[h, h]] and [l]
    are valid with small exponents ([dc_split_correct], [hh_correct]), and
    their sum returns ([add_some]); [pi_correct] then bounds it. *)
Lemma pi_some :
  forall n,
  level_ok n ->
  exists p, DyadicConsts.pi n = Some p /\ encl_ok n p /\ encl_le (2 ^ 15) p /\ encl_has p PI.
Proof.
intros n Hn.
assert (Hin : In n (seq 1 64)) by (apply in_seq; unfold level_ok in Hn; lia).
pose proof (proj1 (forallb_forall dp_level_okb (seq 1 64)) dp_levels_ok_true n Hin) as H.
unfold dp_level_okb in H.
destruct (DyadicConsts.split n DyadicConsts.PI (-4222) 0) as [[h l] |] eqn:E;
  rewrite ?E in H; [| discriminate H].
destruct (dc_split_correct n _ 4222 h l PI H ltac:(unfold dc_K; lia) PI_bounds)
  as (Hh & Heh & Hl & HEl & _).
destruct (hh_correct n h (2 ^ 13) Hh Heh) as (Ohh & Lhh & _).
destruct (add_some n _ l _ _ Hn Ohh Hl Lhh HEl ltac:(lia) ltac:(lia)) as (c & Ec & _).
assert (Ep : DyadicConsts.pi n = Some c) by (unfold DyadicConsts.pi; rewrite E; exact Ec).
exists c. split; [exact Ep|]. exact (pi_correct n c Hn Ep).
Qed.

(** ** The drivers *)

(** The levels of [ziv] and [ziv_near] before the cap. *)
Lemma np_levels_ok : forall k, In k (1 :: 2 :: 4 :: 8 :: 16 :: 32 :: nil)%nat -> level_ok k.
Proof.
intros k Hk. unfold level_ok.
repeat (destruct Hk as [<- | Hk]; [lia |]). destruct Hk.
Qed.

(** [round_bounds] returns at a level where the evaluation returns a
    valid enclosure, as [to_f64] returns on its bounds. *)
Lemma np_round_bounds :
  forall ev up n,
  level_ok n -> (exists a, ev n = Some a /\ encl_ok n a) ->
  exists lo hi, Dyadic.round_bounds ev n up = Some (lo, hi).
Proof.
intros ev up n Hn (a & Ea & Hlo & Hhi & _).
destruct (to_f64_correct n (Dyadic.en_lo a) up Hn Hlo) as (lo & Elo & _).
destruct (to_f64_correct n (Dyadic.en_hi a) up Hn Hhi) as (hi & Ehi & _).
exists lo, hi. unfold Dyadic.round_bounds. rewrite Ea. cbv beta iota.
rewrite Elo. cbv beta iota. rewrite Ehi. reflexivity.
Qed.

Lemma np_ziv_at :
  forall ev up n,
  level_ok n -> (exists a, ev n = Some a /\ encl_ok n a) ->
  exists r, Dyadic.ziv_at ev n up = Some r.
Proof.
intros ev up n Hn Hev.
destruct (np_round_bounds ev up n Hn Hev) as (lo & hi & E).
unfold Dyadic.ziv_at. rewrite E. eexists. reflexivity.
Qed.

Lemma np_ziv_levels :
  forall ev up start ls,
  (forall n, level_ok n -> exists a, ev n = Some a /\ encl_ok n a) ->
  (forall k, In k ls -> level_ok k) ->
  exists r, Dyadic.ziv_levels ev up start ls = Some r.
Proof.
intros ev up start ls Hev. induction ls as [|k ls IH]; intros Hls; cbn [Dyadic.ziv_levels].
- exists None. reflexivity.
- assert (Hk : level_ok k) by (apply Hls; left; reflexivity).
  destruct (IH (fun j Hj => Hls j (or_intror Hj))) as (r' & Er').
  destruct (start <=? k)%nat; [| exists r'; exact Er'].
  destruct (np_ziv_at ev up k Hk (Hev k Hk)) as (r & Er). rewrite Er.
  destruct r as [x |]; [exists (Some x); reflexivity | exists r'; exact Er'].
Qed.

Lemma np_ziv_cap :
  forall ev up,
  (forall n, level_ok n -> exists a, ev n = Some a /\ encl_ok n a) ->
  exists v, Dyadic.ziv_cap ev up = Some v.
Proof.
intros ev up Hev.
assert (H64 : level_ok 64) by (unfold level_ok; lia).
destruct (np_round_bounds ev up 64 H64 (Hev 64%nat H64)) as (lo & hi & E).
unfold Dyadic.ziv_cap. rewrite E. eexists. reflexivity.
Qed.

(** [ziv] tries the levels 1, 2, 4, 8, 16 and 32 from [start] on, and
    then the cap at 64. Each level converts the bounds of a valid
    enclosure with [to_f64], which returns ([to_f64_correct]). *)
Lemma ziv_some :
  forall ev up start,
  (forall n, level_ok n -> exists a, ev n = Some a /\ encl_ok n a) ->
  exists v, Dyadic.ziv ev up start = Some v.
Proof.
intros ev up start Hev.
destruct (np_ziv_levels ev up start _ Hev np_levels_ok) as (r & Er).
unfold Dyadic.ziv. rewrite Er.
destruct r as [x |]; [exists x; reflexivity | exact (np_ziv_cap ev up Hev)].
Qed.

(** The same steps rounded to nearest, with [to_f64_near_correct]. *)
Lemma np_round_bounds_near :
  forall ev n,
  level_ok n -> (exists a, ev n = Some a /\ encl_ok n a) ->
  exists lo hi, Dyadic.round_bounds_near ev n = Some (lo, hi).
Proof.
intros ev n Hn (a & Ea & Hlo & Hhi & _).
destruct (to_f64_near_correct n (Dyadic.en_lo a) Hn Hlo) as (lo & Elo & _).
destruct (to_f64_near_correct n (Dyadic.en_hi a) Hn Hhi) as (hi & Ehi & _).
exists lo, hi. unfold Dyadic.round_bounds_near. rewrite Ea. cbv beta iota.
rewrite Elo. cbv beta iota. rewrite Ehi. reflexivity.
Qed.

Lemma np_ziv_near_at :
  forall ev n,
  level_ok n -> (exists a, ev n = Some a /\ encl_ok n a) ->
  exists r, Dyadic.ziv_near_at ev n = Some r.
Proof.
intros ev n Hn Hev.
destruct (np_round_bounds_near ev n Hn Hev) as (lo & hi & E).
unfold Dyadic.ziv_near_at. rewrite E. eexists. reflexivity.
Qed.

Lemma np_ziv_near_levels :
  forall ev start ls,
  (forall n, level_ok n -> exists a, ev n = Some a /\ encl_ok n a) ->
  (forall k, In k ls -> level_ok k) ->
  exists r, Dyadic.ziv_near_levels ev start ls = Some r.
Proof.
intros ev start ls Hev. induction ls as [|k ls IH]; intros Hls; cbn [Dyadic.ziv_near_levels].
- exists None. reflexivity.
- assert (Hk : level_ok k) by (apply Hls; left; reflexivity).
  destruct (IH (fun j Hj => Hls j (or_intror Hj))) as (r' & Er').
  destruct (start <=? k)%nat; [| exists r'; exact Er'].
  destruct (np_ziv_near_at ev k Hk (Hev k Hk)) as (r & Er). rewrite Er.
  destruct r as [x |]; [exists (Some x); reflexivity | exists r'; exact Er'].
Qed.

Lemma np_ziv_near_cap :
  forall ev,
  (forall n, level_ok n -> exists a, ev n = Some a /\ encl_ok n a) ->
  exists v, Dyadic.ziv_near_cap ev = Some v.
Proof.
intros ev Hev.
assert (H64 : level_ok 64) by (unfold level_ok; lia).
destruct (np_round_bounds_near ev 64 H64 (Hev 64%nat H64)) as (lo & hi & E).
unfold Dyadic.ziv_near_cap. rewrite E. eexists. reflexivity.
Qed.

(** The same for [ziv_near], with [to_f64_near_correct]. *)
Lemma ziv_near_some :
  forall ev start,
  (forall n, level_ok n -> exists a, ev n = Some a /\ encl_ok n a) ->
  exists v, Dyadic.ziv_near ev start = Some v.
Proof.
intros ev start Hev.
destruct (np_ziv_near_levels ev start _ Hev np_levels_ok) as (r & Er).
unfold Dyadic.ziv_near. rewrite Er.
destruct r as [x |]; [exists x; reflexivity | exact (np_ziv_near_cap ev Hev)].
Qed.
