(** * asin and acos of the dyadic kernel never panic

    As [DyAtanSome.v] for atan: [asin_dir], [asin_near], [acos_dir] and
    [acos_near] of [DyadicAtan] in [Model.v] return [Some] at every
    argument ([asin_dir_some], [asin_near_some], [acos_dir_some] and
    [acos_near_some]). Their rules return [Some], the fast path declines
    with [None], the accurate stage returns at every finite [x]
    ([AccAtanAsin.acc_asin_dir_some], [AccAtanAcos.acc_acos_dir_some] and
    their forms rounded to nearest), and [ziv] and [ziv_near], where it
    declines, return ([ziv_some] and
    [ziv_near_some] of [DyNoPanic.v]), as [ev_asin] and [ev_acos] at a
    finite [x] with [|x| <= 1], the only arguments at which the drivers
    call them, return a valid enclosure at every level ([ev_asin_some]
    and [ev_acos_some]). [asin_parts] returns for [0 <= t <= 1]
    ([asin_parts_some]): [(1 - t)(1 + t)] holds a real of at least 0, so
    its upper bound is at least 0 and the square root returns; the
    divisor of each branch has a lower bound above 0; and the quotient,
    of numbers of at least 0, has a lower bound of at least 0, which
    [atan_encl_some] of [DyAtanEnclSome.v] takes. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal AtanReal DyRound DyConv DyOps
  DyDriver DyGrow DyConst DyExpCore DyExpRules DyExp ExpReal DyHyp DyHypRules DyLogRules
  DyLogCore DyLog DyLogHyp AtanSeries AtanIdent DyConstPi DyAtanTiny DyAtanCore DyAtan DyAsin
  DyConvNear DyNoPanic DyAtanEnclSome.
(* [FastAsin] for [fast_acos_range]. *)
From Fushimi Require FastAsin AccAtanAsin AccAtanAcos.

Open Scope Z_scope.

(** ** The parts and the evaluations *)

(** As [asin_parts_correct]: [1 - t] and [1 + t] hold [1 - t >= 0] and
    [1 + t >= 1], so their product holds [(1 - t)(1 + t) >= 0]. For [t <=
    3/4], the lower bounds [1 - t >= 1/4] and [1 + t >= 1] round down to
    numbers above 0, so the product and its square root have lower
    bounds above 0, and [t] over the root has bounds of at least 0. For
    [t > 3/4], the divisor [t] is above 0 and the root's lower bound is at
    least 0. *)
Lemma asin_parts_some :
  forall n t,
  level_ok n -> is_finite t = true -> (0 <= B2R t <= 1)%R ->
  exists s, DyadicAtan.asin_parts n t = Some s.
Proof.
intros n t Hn Ft Ht01. unfold DyadicAtan.asin_parts.
destruct DyExp.one_B2R as (F1 & E1).
destruct (point_some n t Hn Ft) as (x & Ex & Ox & Lx & Hxl & Hxh).
destruct (point_some n DyadicExp.one Hn F1) as (o & Eo & Oo & Lo & Hol & Hoh).
rewrite E1 in Hol, Hoh.
assert (Hx : encl_has x (B2R t)) by (unfold encl_has; unfold lo_R, hi_R in Hxl, Hxh; lra).
assert (Ho : encl_has o 1%R) by (unfold encl_has; unfold lo_R, hi_R in Hol, Hoh; lra).
assert (HE13 : 0 <= 2 ^ 13 <= 2 ^ 60) by lia.
destruct (sub_some n o x _ _ Hn Oo Ox Lo Lx HE13 HE13) as (a & Ea & Oa & La & Hal & Hah & Hav).
destruct (add_some n o x _ _ Hn Oo Ox Lo Lx HE13 HE13) as (b & Eb & Ob & Lb & Hbl & Hbh & Hbv).
assert (La' : encl_le (2 ^ 14) a) by (eapply encl_le_mono; [|exact La]; lia).
assert (Lb' : encl_le (2 ^ 14) b) by (eapply encl_le_mono; [|exact Lb]; lia).
assert (HE14 : 0 <= 2 ^ 14 <= 2 ^ 60) by lia.
destruct (mul_some n a b _ _ Hn Oa Ob La' Lb' HE14 HE14) as (p & Ep & Op & Lp & Hpl & Hph & Hpv).
pose proof (Hpv _ _ (Hav _ _ Ho Hx) (Hbv _ _ Ho Hx)) as Hp1.
assert (Hpp : (0 <= (1 - B2R t) * (1 + B2R t))%R) by nra.
assert (Hp0 : (0 <= hi_R p)%R) by (unfold hi_R; unfold encl_has in Hp1; lra).
assert (HE15 : 0 <= 2 ^ 14 + 2 ^ 14 + 2 ^ 13 <= 2 ^ 60) by lia.
destruct (sqrt_some n p _ Hn Op Lp HE15 Hp0) as (r & Er & Or & Lr & Hrl & Hrh & _).
assert (HE16 : 0 <= 2 ^ 14 + 2 ^ 14 + 2 ^ 13 + 2 ^ 13 <= 2 ^ 60) by lia.
assert (Hrr : (lo_R r <= hi_R r)%R) by exact (proj2 (proj2 Or)).
rewrite Ex; cbv beta iota. rewrite Eo; cbv beta iota. rewrite Ea; cbv beta iota.
rewrite Eb; cbv beta iota. rewrite Ep; cbv beta iota. rewrite Er; cbv beta iota.
destruct (Model.le t DyadicAtan.asin_split) eqn:L.
- (* [t <= 3/4]: [t / √((1 - t)(1 + t))] *)
  pose proof (le_R _ _ Ft ac_split_finite L) as Hl. rewrite ac_split_R in Hl.
  assert (Hla : (0 < lo_R a)%R) by (rewrite Hal, Hol, Hxh; apply np_rd_pos; [exact Hn | lra]).
  assert (Hlb : (1 <= lo_R b)%R) by (rewrite Hbl, Hol, Hxl; apply np_rd_ge1; [exact Hn | lra]).
  assert (Hab : (lo_R a <= hi_R a)%R) by exact (proj2 (proj2 Oa)).
  assert (Hbb : (lo_R b <= hi_R b)%R) by exact (proj2 (proj2 Ob)).
  assert (Hlp : (0 < lo_R p)%R).
  { rewrite Hpl. apply np_rd_pos; [exact Hn|].
    apply Rmin_glb_lt; [apply Rmin_glb_lt; [apply Rmin_glb_lt|]|];
      apply Rmult_lt_0_compat; lra. }
  assert (Hlr : (0 < lo_R r)%R).
  { rewrite Hrl. apply np_rd_pos; [exact Hn|].
    rewrite Rmax_left by lra. apply sqrt_lt_R0. exact Hlp. }
  destruct (div_some n x r _ _ Hn Ox Or Lx Lr HE13 HE16 (or_introl Hlr))
    as (q & Eq & Oq & Lq & Hql & _).
  assert (Hq0 : (0 <= lo_R q)%R).
  { rewrite Hql. apply np_rd_nonneg; [exact Hn|].
    apply Rmin_glb; [apply Rmin_glb; [apply Rmin_glb|]|];
      unfold Rdiv; apply Rle_mult_inv_pos; lra. }
  pose proof (nonneg_not_neg n _ Hn (proj1 Oq) Hq0) as Nq.
  assert (HE17 : 0 <= 2 ^ 13 + (2 ^ 14 + 2 ^ 14 + 2 ^ 13 + 2 ^ 13) + 2 ^ 13 <= 2 ^ 30) by lia.
  destruct (atan_encl_some n q _ Hn Oq Lq HE17 Nq) as (s & Es).
  rewrite Eq; cbv beta iota. rewrite Es; cbv beta iota. eexists. reflexivity.
- (* [t > 3/4]: [√((1 - t)(1 + t)) / t] *)
  pose proof (ac_not_le _ _ Ft ac_split_finite L) as Hl. rewrite ac_split_R in Hl.
  assert (Hlx : (0 < lo_R x)%R) by lra.
  assert (Hxx : (lo_R x <= hi_R x)%R) by lra.
  assert (Hr0 : (0 <= lo_R r)%R)
    by (rewrite Hrl; apply np_rd_nonneg; [exact Hn | apply sqrt_pos]).
  destruct (div_some n r x _ _ Hn Or Ox Lr Lx HE16 HE13 (or_introl Hlx))
    as (q & Eq & Oq & Lq & Hql & _).
  assert (Hq0 : (0 <= lo_R q)%R).
  { rewrite Hql. apply np_rd_nonneg; [exact Hn|].
    apply Rmin_glb; [apply Rmin_glb; [apply Rmin_glb|]|];
      unfold Rdiv; apply Rle_mult_inv_pos; lra. }
  pose proof (nonneg_not_neg n _ Hn (proj1 Oq) Hq0) as Nq.
  assert (HE17 : 0 <= 2 ^ 14 + 2 ^ 14 + 2 ^ 13 + 2 ^ 13 + 2 ^ 13 + 2 ^ 13 <= 2 ^ 30) by lia.
  destruct (atan_encl_some n q _ Hn Oq Lq HE17 Nq) as (s & Es).
  rewrite Eq; cbv beta iota. rewrite Es; cbv beta iota. eexists. reflexivity.
Qed.

(** [asin_parts] at [|x|], then [π/2 - acos |x|] below the split; the
    enclosure is valid by [ev_asin_correct]. *)
Lemma ev_asin_some :
  forall x n,
  level_ok n -> is_finite x = true -> (Rabs (B2R x) <= 1)%R ->
  exists a, DyadicAtan.ev_asin x n = Some a /\ encl_ok n a.
Proof.
intros x n Hn Fx Dx.
pose proof (Rabs_le_inv _ _ Dx) as Dx'.
destruct (as_fabs x Fx Dx') as (Ft & Dt).
assert (Hev : exists a, DyadicAtan.ev_asin x n = Some a).
{ unfold DyadicAtan.ev_asin.
  destruct (asin_parts_some n (fabs x) Hn Ft Dt) as ([s below] & Ep).
  destruct (asin_parts_correct n (fabs x) s below Hn Ft Dt Ep) as (Os & Ls & _).
  rewrite Ep; cbv beta iota.
  destruct below.
  - eexists. reflexivity.
  - destruct (pi_some n Hn) as (p & Epi & Op & Lp & _).
    destruct (shl_some n p (-1) _ Hn Op Lp ltac:(lia) ltac:(lia)) as (h & Eh & Oh & Lh & _).
    destruct (sub_some n h s _ _ Hn Oh Os Lh Ls ltac:(lia) ltac:(lia)) as (c & Ec & _).
    rewrite Epi; cbv beta iota. rewrite Eh; cbv beta iota. rewrite Ec; cbv beta iota.
    eexists. reflexivity. }
destruct Hev as (a & Ea).
exists a. split; [exact Ea|].
exact (proj1 (ev_asin_correct x n a Hn Fx Dx' Ea)).
Qed.

(** [asin_parts] at [|x|], then [π/2 - asin |x|] below the split, and
    [π - acos |x|] for [x < 0]; the enclosure is valid by
    [ev_acos_correct]. *)
Lemma ev_acos_some :
  forall x n,
  level_ok n -> is_finite x = true -> (Rabs (B2R x) <= 1)%R ->
  exists a, DyadicAtan.ev_acos x n = Some a /\ encl_ok n a.
Proof.
intros x n Hn Fx Dx.
pose proof (Rabs_le_inv _ _ Dx) as Dx'.
destruct (as_fabs x Fx Dx') as (Ft & Dt).
assert (Hev : exists a, DyadicAtan.ev_acos x n = Some a).
{ unfold DyadicAtan.ev_acos.
  destruct (asin_parts_some n (fabs x) Hn Ft Dt) as ([s below] & Ep).
  destruct (asin_parts_correct n (fabs x) s below Hn Ft Dt Ep) as (Os & Ls & _).
  destruct (pi_some n Hn) as (p & Epi & Op & Lp & _).
  destruct (shl_some n p (-1) _ Hn Op Lp ltac:(lia) ltac:(lia)) as (h & Eh & Oh & Lh & _).
  rewrite Ep; cbv beta iota.
  destruct below.
  - destruct (sub_some n h s _ _ Hn Oh Os Lh Ls ltac:(lia) ltac:(lia)) as (r & Er & Or & Lr & _).
    rewrite Epi; cbv beta iota. rewrite Eh; cbv beta iota. rewrite Er; cbv beta iota.
    destruct (lt x zero).
    + destruct (sub_some n p r _ _ Hn Op Or Lp Lr ltac:(lia) ltac:(lia)) as (c & Ec & _).
      rewrite Ec. eexists. reflexivity.
    + eexists. reflexivity.
  - cbv beta iota. destruct (lt x zero).
    + destruct (sub_some n p s _ _ Hn Op Os Lp Ls ltac:(lia) ltac:(lia)) as (c & Ec & _).
      rewrite Epi; cbv beta iota. rewrite Ec. eexists. reflexivity.
    + eexists. reflexivity. }
destruct Hev as (a & Ea).
exists a. split; [exact Ea|].
exact (proj1 (ev_acos_correct x n a Hn Fx Dx' Ea)).
Qed.

(** ** The functions *)

(** An [x] that is not NaN and not above 1 in magnitude is finite, as
    [|±∞| > 1]. *)
Lemma as_dom :
  forall x,
  is_nan x = false -> gt (fabs x) DyadicExp.one = false ->
  is_finite x = true /\ (Rabs (B2R x) <= 1)%R.
Proof.
intros x N G.
assert (Fx : is_finite x = true).
{ destruct x as [s|s| |s m e Hb]; [reflexivity | | discriminate N | reflexivity].
  destruct s; vm_compute in G; discriminate G. }
split; [exact Fx | exact (FastAsin.fast_acos_range x Fx G)].
Qed.

Theorem asin_dir_some : forall x up, exists v, DyadicAtan.asin_dir x up = Some v.
Proof.
intros x up. unfold DyadicAtan.asin_dir, DyadicAtan.asin_dir_with.
destruct (is_nan x) eqn:N; [eexists; reflexivity|].
destruct (gt (fabs x) DyadicExp.one) eqn:G1; [eexists; reflexivity|].
destruct (as_dom x N G1) as (Fx & Dx).
destruct (lt (fabs x) DyadicAtan.tiny_asin); [eexists; reflexivity|].
destruct (DyadicAtan.fast_asin_dir false x up); [eexists; reflexivity|].
destruct (DyadicAtan.acc_asin_dir x up) as [[w|]|] eqn:A; cbv beta iota.
- eexists; reflexivity.
- apply ziv_some. intros n Hn. exact (ev_asin_some x n Hn Fx Dx).
- exfalso. exact (AccAtanAsin.acc_asin_dir_some x up Fx A).
Qed.

Theorem asin_near_some : forall x, exists v, DyadicAtan.asin_near x = Some v.
Proof.
intros x. unfold DyadicAtan.asin_near, DyadicAtan.asin_near_with.
destruct (is_nan x) eqn:N; [eexists; reflexivity|].
destruct (gt (fabs x) DyadicExp.one) eqn:G1; [eexists; reflexivity|].
destruct (as_dom x N G1) as (Fx & Dx).
destruct (lt (fabs x) DyadicAtan.tiny_asin); [eexists; reflexivity|].
destruct (DyadicAtan.fast_asin_near false x); [eexists; reflexivity|].
destruct (DyadicAtan.acc_asin_near x) as [[w|]|] eqn:A; cbv beta iota.
- eexists; reflexivity.
- apply ziv_near_some. intros n Hn. exact (ev_asin_some x n Hn Fx Dx).
- exfalso. exact (AccAtanAsin.acc_asin_near_some x Fx A).
Qed.

Theorem acos_dir_some : forall x up, exists v, DyadicAtan.acos_dir x up = Some v.
Proof.
intros x up. unfold DyadicAtan.acos_dir, DyadicAtan.acos_dir_with.
destruct (is_nan x) eqn:N; [eexists; reflexivity|].
destruct (gt (fabs x) DyadicExp.one) eqn:G1; [eexists; reflexivity|].
destruct (as_dom x N G1) as (Fx & Dx).
destruct (DyadicAtan.fast_acos_dir false x up); [eexists; reflexivity|].
unfold DyadicAtan.acos_slow_dir_with.
destruct (DyadicAtan.acc_acos_dir x up) as [[w|]|] eqn:A; cbv beta iota.
- eexists; reflexivity.
- apply ziv_some. intros n Hn. exact (ev_acos_some x n Hn Fx Dx).
- exfalso. exact (AccAtanAcos.acc_acos_dir_some x up Fx A).
Qed.

Theorem acos_near_some : forall x, exists v, DyadicAtan.acos_near x = Some v.
Proof.
intros x. unfold DyadicAtan.acos_near, DyadicAtan.acos_near_with.
destruct (is_nan x) eqn:N; [eexists; reflexivity|].
destruct (gt (fabs x) DyadicExp.one) eqn:G1; [eexists; reflexivity|].
destruct (as_dom x N G1) as (Fx & Dx).
destruct (DyadicAtan.fast_acos_near false x); [eexists; reflexivity|].
unfold DyadicAtan.acos_slow_near_with.
destruct (DyadicAtan.acc_acos_near x) as [[w|]|] eqn:A; cbv beta iota.
- eexists; reflexivity.
- apply ziv_near_some. intros n Hn. exact (ev_acos_some x n Hn Fx Dx).
- exfalso. exact (AccAtanAcos.acc_acos_near_some x Fx A).
Qed.
