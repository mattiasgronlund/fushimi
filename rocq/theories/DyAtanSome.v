(** * atan and atan2 of the dyadic kernel never panic

    [Model.v] models each [assert!] and [expect] of [src/dyadic.rs] and
    [src/dyadic/atan.rs] as [None]. [atan_dir], [atan_near], [atan2_dir]
    and [atan2_near] of [DyadicAtan] return [Some] at every argument
    ([atan_dir_some], [atan_near_some], [atan2_dir_some] and
    [atan2_near_some]). The rules return [Some] or call [pi_times_with] at
    [±1/4], [±1/2], [±3/4] or [±1], whose constants [pi_bounds] gives; the
    fast path returns an [option] whose [None] declines, so that the
    driver goes on to the accurate stage, which returns at every finite
    [x] ([AccAtan.acc_atan_dir_some] and [AccAtan.acc_atan_near_some]),
    and for atan2 at every [y] and [x] ([AccAtan2.fast_acc_atan2_dir_some],
    [AccAtan2.fast_acc_atan2_dir2_some] and
    [AccAtan2.acc_atan2_near_some]), and where it declines to [ziv] or
    [ziv_near]; and these return by [ziv_some] and [ziv_near_some] of
    [DyNoPanic.v], as the evaluations [ev_atan] at a finite [x] and
    [ev_atan2] at finite [y <> 0] and [x <> 0], the only arguments at
    which the drivers call them, return a valid enclosure at every level
    ([ev_atan_some] and [ev_atan2_some]). Stage 0 of atan2, before its
    rules, returns an [option] too, and [Some] only at such [y] and [x]
    ([FastAtan2Row.fast_atan2_dir0_correct]).
    The quotients of atan2's rules at [x > 0] return too
    ([tiny_quotient_some] and [midpoint_quotient_some]). *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary LogReal AtanReal DyRound DyConv DyOps
  DyDriver DyGrow DyConst DyExpCore DyExpRules DyExp ExpReal DyHyp DyHypRules DyLogRules
  DyLogCore DyLog DyLogHyp AtanSeries AtanIdent DyConstPi DyAtanTiny DyAtanCore DyAtan
  MpfrRound NearF64 DyConvNear DyDriverNear DyAtanMidQ DyAtanNear AtanPiConst DyNoPanic
  DyAtanEnclSome.
From Fushimi Require AccAtan AccAtan2 FastAtan2Row.

Open Scope Z_scope.

(** ** The evaluations *)

(** [encl_point] of [|x|] has the lower bound [|x| >= 0], whose sign is
    [false] ([nonneg_not_neg]), so [atan_encl] returns
    ([atan_encl_some]); [ev_atan_correct] makes the result valid. *)
Lemma ev_atan_some :
  forall x n,
  level_ok n -> is_finite x = true ->
  exists a, DyadicAtan.ev_atan x n = Some a /\ encl_ok n a.
Proof.
intros x n Hn Fx.
assert (Fa : is_finite (fabs x) = true) by (unfold fabs; rewrite is_finite_Babs; exact Fx).
destruct (point_some n (fabs x) Hn Fa) as (t & Et & Ot & Lt & Lo & _).
unfold fabs in Lo. rewrite B2R_Babs in Lo.
assert (Nt : Dyadic.dy_neg (Dyadic.en_lo t) = false).
{ apply (nonneg_not_neg n); [exact Hn | exact (proj1 Ot) |].
  change (Dyadic.dy_R (Dyadic.en_lo t)) with (lo_R t). rewrite Lo. apply Rabs_pos. }
destruct (atan_encl_some n t (2 ^ 13) Hn Ot Lt ltac:(lia) Nt) as (r & Er).
assert (E : exists a, DyadicAtan.ev_atan x n = Some a).
{ unfold DyadicAtan.ev_atan. rewrite Et. cbv beta iota. rewrite Er. eexists; reflexivity. }
destruct E as (a & Ea). exists a. split; [exact Ea|].
exact (proj1 (ev_atan_correct x n a Hn Fx Ea)).
Qed.

(** The quotient of [|y|] and [|x|] (or of [|x|] and [|y|]) divides by a
    lower bound above 0 ([div_some]), and its lower bound, [|y| / |x|]
    rounded down, is at least 0 ([np_rd_nonneg]), so [atan_encl] returns;
    [atan_encl_correct] bounds the exponents of its result for [sub_some]
    and [add_some], and [ev_atan2_correct] makes the result valid. *)
Lemma ev_atan2_some :
  forall y x n,
  level_ok n -> is_finite y = true -> is_finite x = true -> B2R y <> 0%R -> B2R x <> 0%R ->
  exists a, DyadicAtan.ev_atan2 y x n = Some a /\ encl_ok n a.
Proof.
intros y x n Hn Fy Fx Y0 X0.
assert (Fay : is_finite (fabs y) = true) by (unfold fabs; rewrite is_finite_Babs; exact Fy).
assert (Fax : is_finite (fabs x) = true) by (unfold fabs; rewrite is_finite_Babs; exact Fx).
destruct (point_some n (fabs y) Hn Fay) as (ea & Ea & Oa & La & Loa & Hia).
destruct (point_some n (fabs x) Hn Fax) as (eb & Eb & Ob & Lb & Lob & Hib).
unfold fabs in Loa, Hia, Lob, Hib. rewrite B2R_Babs in Loa, Hia, Lob, Hib.
assert (Py : (0 < Rabs (B2R y))%R) by (apply Rabs_pos_lt; exact Y0).
assert (Px : (0 < Rabs (B2R x))%R) by (apply Rabs_pos_lt; exact X0).
assert (Ha : encl_has ea (Rabs (B2R y))) by (unfold encl_has, lo_R, hi_R in *; lra).
assert (Hb : encl_has eb (Rabs (B2R x))) by (unfold encl_has, lo_R, hi_R in *; lra).
(* A quotient of two points [u >= 0] and [v > 0] has a lower bound of
   the sign [false]. *)
assert (Nq :
  forall a b q u v,
  lo_R a = u -> hi_R a = u -> lo_R b = v -> hi_R b = v -> (0 <= u)%R -> (0 < v)%R ->
  encl_ok n q ->
  lo_R q =
  dround n false
    (Rmin (Rmin (Rmin (lo_R a / lo_R b) (lo_R a / hi_R b)) (hi_R a / lo_R b))
       (hi_R a / hi_R b)) ->
  Dyadic.dy_neg (Dyadic.en_lo q) = false).
{ intros a b q u v La' Ha' Lb' Hb' U V Oq Lq.
  apply (nonneg_not_neg n); [exact Hn | exact (proj1 Oq) |].
  change (Dyadic.dy_R (Dyadic.en_lo q)) with (lo_R q).
  rewrite Lq, La', Ha', Lb', Hb'.
  apply np_rd_nonneg; [exact Hn|].
  assert (Q : (0 <= u / v)%R)
    by (unfold Rdiv; apply Rmult_le_pos; [exact U | apply Rlt_le, Rinv_0_lt_compat, V]).
  repeat apply Rmin_glb; exact Q. }
assert (E : exists a, DyadicAtan.ev_atan2 y x n = Some a).
{ unfold DyadicAtan.ev_atan2. rewrite Ea, Eb. cbv beta iota.
  destruct (le (fabs y) (fabs x)).
  - assert (Pb : (0 < lo_R eb)%R) by (rewrite Lob; exact Px).
    destruct (div_some n ea eb (2 ^ 13) (2 ^ 13) Hn Oa Ob La Lb ltac:(lia) ltac:(lia)
                (or_introl Pb)) as (q & Eq & Oq & Lq & LoQ & _ & HasQ).
    rewrite Eq. cbv beta iota.
    pose proof (Nq ea eb q _ _ Loa Hia Lob Hib (Rabs_pos _) Px Oq LoQ) as Nq'.
    destruct (atan_encl_some n q _ Hn Oq Lq ltac:(lia) Nq') as (t & Et).
    destruct (atan_encl_correct n q t _ _ Hn Oq Lq ltac:(lia) (HasQ _ _ Ha Hb) Et)
      as (Ot & Lt & _).
    rewrite Et. cbv beta iota.
    destruct (gt x zero); [eexists; reflexivity|].
    destruct (pi_some n Hn) as (p & Ep & Op & Lp & _).
    rewrite Ep. cbv beta iota.
    destruct (sub_some n p t _ _ Hn Op Ot Lp Lt ltac:(lia) ltac:(lia)) as (r & Er & _).
    rewrite Er. eexists; reflexivity.
  - assert (Pa : (0 < lo_R ea)%R) by (rewrite Loa; exact Py).
    destruct (div_some n eb ea (2 ^ 13) (2 ^ 13) Hn Ob Oa Lb La ltac:(lia) ltac:(lia)
                (or_introl Pa)) as (q & Eq & Oq & Lq & LoQ & _ & HasQ).
    rewrite Eq. cbv beta iota.
    pose proof (Nq eb ea q _ _ Lob Hib Loa Hia (Rabs_pos _) Py Oq LoQ) as Nq'.
    destruct (atan_encl_some n q _ Hn Oq Lq ltac:(lia) Nq') as (t & Et).
    destruct (atan_encl_correct n q t _ _ Hn Oq Lq ltac:(lia) (HasQ _ _ Hb Ha) Et)
      as (Ot & Lt & _).
    rewrite Et. cbv beta iota.
    destruct (pi_some n Hn) as (p & Ep & Op & Lp & _).
    rewrite Ep. cbv beta iota.
    destruct (shl_some n p (-1) _ Hn Op Lp ltac:(lia) ltac:(lia)) as (h & Eh & Oh & Lh & _).
    rewrite Eh. cbv beta iota.
    destruct (gt x zero).
    + destruct (sub_some n h t _ _ Hn Oh Ot Lh Lt ltac:(lia) ltac:(lia)) as (r & Er & _).
      rewrite Er. eexists; reflexivity.
    + destruct (add_some n h t _ _ Hn Oh Ot Lh Lt ltac:(lia) ltac:(lia)) as (r & Er & _).
      rewrite Er. eexists; reflexivity. }
destruct E as (a & Ea'). exists a. split; [exact Ea'|].
exact (proj1 (ev_atan2_correct y x n a Hn Fy Fx Y0 X0 Ea')).
Qed.

(** ** The quotients of atan2's rules *)

(** At [x >= 2^996], [tiny_quotient_dyadic] converts [y] and [x]
    ([from_f64_correct]), divides by [x <> 0] ([div_correct]) and
    converts both quotients back ([to_f64_correct]); the other branches
    return [Some]. *)
Lemma tiny_quotient_some :
  forall y x,
  is_finite y = true -> is_finite x = true -> (0 < B2R x)%R ->
  exists q, DyadicAtan.tiny_quotient y x = Some q.
Proof.
intros y x Fy Fx Px. unfold DyadicAtan.tiny_quotient.
destruct (ge (Model.mul (fabs y) DyadicAtan.two_25) x); [eexists; reflexivity|].
destruct (ge x DyadicAtan.two_996); [|eexists; reflexivity].
assert (Hn : level_ok 1) by (unfold level_ok; lia).
destruct (from_f64_correct 1 y Hn Fy) as (a & Ea & Oa & Sa & _).
destruct (from_f64_correct 1 x Hn Fx) as (d & Ed & Od & Sd & Vd).
assert (Hd : Dyadic.dy_R d <> 0%R) by (rewrite Vd; lra).
destruct (div_correct 1 a d false Hn Oa Od Sa Sd Hd) as (lo & Elo & Olo & _).
destruct (div_correct 1 a d true Hn Oa Od Sa Sd Hd) as (hi & Ehi & Ohi & _).
destruct (to_f64_correct 1 lo false Hn Olo) as (q0 & Eq0 & _).
destruct (to_f64_correct 1 hi true Hn Ohi) as (q1 & Eq1 & _).
unfold DyadicAtan.tiny_quotient_dyadic.
rewrite Ea, Ed. cbv beta iota.
rewrite Elo, Ehi, Eq0, Eq1. eexists; reflexivity.
Qed.

(** The same for [midpoint_quotient_dyadic], whose [to_f64] rounds in the
    direction of the sign of the quotient. *)
Lemma midpoint_quotient_some :
  forall y x,
  is_finite y = true -> is_finite x = true -> (0 < B2R x)%R ->
  exists q, DyadicAtan.midpoint_quotient y x = Some q.
Proof.
intros y x Fy Fx Px. unfold DyadicAtan.midpoint_quotient.
destruct (ge (Model.mul (fabs y) DyadicAtan.two_1021) x); [eexists; reflexivity|].
destruct (ge x DyadicAtan.two_996); [|eexists; reflexivity].
assert (Hn : level_ok 1) by (unfold level_ok; lia).
destruct (from_f64_correct 1 y Hn Fy) as (a & Ea & Oa & Sa & _).
destruct (from_f64_correct 1 x Hn Fx) as (d & Ed & Od & Sd & Vd).
assert (Hd : Dyadic.dy_R d <> 0%R) by (rewrite Vd; lra).
destruct (div_correct 1 a d false Hn Oa Od Sa Sd Hd) as (lo & Elo & Olo & _).
destruct (div_correct 1 a d true Hn Oa Od Sa Sd Hd) as (hi & Ehi & Ohi & _).
destruct (to_f64_correct 1 lo (Dyadic.dy_neg lo) Hn Olo) as (f & Ef & _).
unfold DyadicAtan.midpoint_quotient_dyadic.
rewrite Ea, Ed. cbv beta iota zeta.
destruct (-1022 <? Dyadic.dy_exp a - Dyadic.dy_exp d); [eexists; reflexivity|].
rewrite Elo, Ehi. cbv beta iota zeta.
match goal with |- context [if ?c then _ else _] => destruct c end; [|eexists; reflexivity].
rewrite Ef. eexists; reflexivity.
Qed.

(** ** The rules *)

(** [pi_times_with] and [pi_times_near_with] return the constants of
    [pi_bounds] where it gives a pair, whatever the loop. *)
Lemma pi_times_some :
  forall z c up,
  DyadicAtan.pi_bounds (fabs c) <> None -> exists v, DyadicAtan.pi_times_with z c up = Some v.
Proof.
intros z c up H. unfold DyadicAtan.pi_times_with.
destruct (DyadicAtan.pi_bounds (fabs c)) as [[lo hi]|]; [eexists; reflexivity | contradiction].
Qed.

Lemma pi_times_near_some :
  forall z c,
  DyadicAtan.pi_bounds (fabs c) <> None -> exists v, DyadicAtan.pi_times_near_with z c = Some v.
Proof.
intros z c H. unfold DyadicAtan.pi_times_near_with.
destruct (DyadicAtan.pi_bounds (fabs c)) as [[lo hi]|]; [eexists; reflexivity | contradiction].
Qed.

(** [copysign c y] of a [c] with the sign [false] has the magnitude of
    [c]. *)
Lemma as_pi_bounds_copysign :
  forall c y,
  Bsign c = false -> DyadicAtan.pi_bounds (fabs c) <> None ->
  DyadicAtan.pi_bounds (fabs (copysign c y)) <> None.
Proof.
intros c y Sc H.
replace (fabs (copysign c y)) with (fabs c); [exact H|].
unfold copysign. rewrite Sc.
destruct (Bsign y); cbn [Bool.eqb]; unfold fabs, opp;
  destruct c as [s|s| |s m e Hb]; reflexivity.
Qed.

(** [pi_times_some] or [pi_times_near_some] ([L]) at [copysign c y] for
    one of the constants of the rules, decided by [vm_compute]. *)
Local Ltac as_pi_rule L :=
  apply L, as_pi_bounds_copysign;
  [ vm_compute; reflexivity | let E := fresh "E" in intros E; vm_compute in E; discriminate E ].

(** An [f64] that is not NaN and not [±∞] is finite. *)
Lemma as_finite :
  forall x : f64,
  is_nan x = false -> eq x infinity = false -> eq x DyadicExp.neg_infinity = false ->
  is_finite x = true.
Proof.
intros [s|s| |s m e Hb] N I J; try reflexivity.
- destruct s; vm_compute in I, J; discriminate.
- discriminate N.
Qed.

(** ** The functions *)

(** NaN gives [x], [|x| >= 2^54] (with [±∞]) [pi_times_with] at [±1/2],
    a tiny [x] its rule, and the others, finite, the fast path, the
    accurate stage, which never panics at a finite [x]
    ([AccAtan.acc_atan_dir_some]), or [ziv] of [ev_atan x]. *)
Theorem atan_dir_some : forall x up, exists v, DyadicAtan.atan_dir x up = Some v.
Proof.
intros x up. unfold DyadicAtan.atan_dir, DyadicAtan.atan_dir_with.
destruct (is_nan x) eqn:Nx; cbv iota; [eexists; reflexivity|].
destruct (ge (fabs x) DyadicAtan.huge_atan) eqn:G0; cbv iota; [as_pi_rule pi_times_some|].
assert (Fx : is_finite x = true).
{ destruct x as [s|s| |s m e Hb]; try reflexivity.
  - destruct s; vm_compute in G0; discriminate G0.
  - discriminate Nx. }
destruct (lt (fabs x) DyadicExp.tiny_hyp); cbv iota; [eexists; reflexivity|].
destruct (DyadicAtan.fast_atan_dir false x up); [eexists; reflexivity|].
unfold DyadicAtan.atan_slow_dir_with.
destruct (DyadicAtan.acc_atan_dir x up) as [[w|]|] eqn:A; cbv beta iota.
- eexists; reflexivity.
- apply ziv_some. intros n Hn. exact (ev_atan_some x n Hn Fx).
- exfalso. exact (AccAtan.acc_atan_dir_some x up Fx A).
Qed.

Theorem atan_near_some : forall x, exists v, DyadicAtan.atan_near x = Some v.
Proof.
intros x. unfold DyadicAtan.atan_near, DyadicAtan.atan_near_with.
destruct (is_nan x) eqn:Nx; cbv iota; [eexists; reflexivity|].
destruct (ge (fabs x) DyadicAtan.huge_atan) eqn:G0; cbv iota; [as_pi_rule pi_times_near_some|].
assert (Fx : is_finite x = true).
{ destruct x as [s|s| |s m e Hb]; try reflexivity.
  - destruct s; vm_compute in G0; discriminate G0.
  - discriminate Nx. }
destruct (lt (fabs x) DyadicExp.tiny_near); cbv iota; [eexists; reflexivity|].
destruct (DyadicAtan.fast_atan_near false x); [eexists; reflexivity|].
unfold DyadicAtan.atan_slow_near_with.
destruct (DyadicAtan.acc_atan_near x) as [[w|]|] eqn:A; cbv beta iota.
- eexists; reflexivity.
- apply ziv_near_some. intros n Hn. exact (ev_atan_some x n Hn Fx).
- exfalso. exact (AccAtan.acc_atan_near_some x Fx A).
Qed.

(** NaN gives NaN; the zero and infinite arguments [pi_times_with] at
    [±1/4], [±1/2], [±3/4] or [±1], or [y] or [±0]; and the others, finite
    [y <> 0] and [x <> 0], the quotient's rule at [x > 0], the fast path,
    the accurate stage ([AccAtan2.fast_acc_atan2_dir_some]) or [ziv] of
    [ev_atan2 y x]. *)
Lemma atan2_dir_rest_some :
  forall y x up, exists v, DyadicAtan.atan2_dir_rest_with Dyadic.ziv y x up = Some v.
Proof.
intros y x up. unfold DyadicAtan.atan2_dir_rest_with.
destruct (is_nan y || is_nan x) eqn:N; cbv iota; [eexists; reflexivity|].
apply Bool.orb_false_iff in N as [Ny Nx].
destruct (eq y zero) eqn:Ey0; cbv iota.
{ destruct (negb (Bsign x)); cbv iota; [eexists; reflexivity | as_pi_rule pi_times_some]. }
destruct (eq y infinity || eq y DyadicExp.neg_infinity) eqn:Yi; cbv iota.
{ destruct (eq x infinity); cbv iota; [as_pi_rule pi_times_some|].
  destruct (eq x DyadicExp.neg_infinity); cbv iota; as_pi_rule pi_times_some. }
destruct (eq x infinity) eqn:Xi; cbv iota; [eexists; reflexivity|].
destruct (eq x DyadicExp.neg_infinity) eqn:Xn; cbv iota; [as_pi_rule pi_times_some|].
destruct (eq x zero) eqn:Ex0; cbv iota; [as_pi_rule pi_times_some|].
apply Bool.orb_false_iff in Yi as [Yi Yn].
pose proof (as_finite y Ny Yi Yn) as Fy.
pose proof (as_finite x Nx Xi Xn) as Fx.
pose proof (proj2 (atn_eq_zero y Fy) Ey0) as Y0.
pose proof (proj2 (atn_eq_zero x Fx) Ex0) as X0.
assert (Hf : exists v,
  match DyadicAtan.fast_acc_atan2_dir false y x up with
  | Some r =>
      match r with Some v => Some v | None => Dyadic.ziv (DyadicAtan.ev_atan2 y x) up 1 end
  | None => None
  end = Some v).
{ destruct (DyadicAtan.fast_acc_atan2_dir false y x up) as [[w|]|] eqn:A; cbv beta iota.
  - eexists; reflexivity.
  - apply ziv_some. intros n Hn. exact (ev_atan2_some y x n Hn Fy Fx Y0 X0).
  - exfalso. exact (AccAtan2.fast_acc_atan2_dir_some false y x up A). }
destruct (gt x zero) eqn:Gx; cbv iota; [|exact Hf].
destruct (tiny_quotient_some y x Fy Fx (proj1 (atn_gt_zero x Fx) Gx)) as (q & Eq).
rewrite Eq. cbv iota.
destruct q as [q|]; cbv iota; [eexists; reflexivity | exact Hf].
Qed.

(** Where stage 0 does not take [y] and [x], [atan2_dir_rest_some]; where
    it does, they are finite and not 0, and its result or, where its
    rounding test fails, those of the stages after it
    ([AccAtan2.fast_acc_atan2_dir2_some]) or of [ziv]. *)
Theorem atan2_dir_some : forall y x up, exists v, DyadicAtan.atan2_dir y x up = Some v.
Proof.
intros y x up. unfold DyadicAtan.atan2_dir, DyadicAtan.atan2_dir_with.
destruct (DyadicAtan.fast_atan2_dir0 false y x up) as [[r|]|] eqn:E; cbv iota;
  [eexists; reflexivity | | apply atan2_dir_rest_some].
destruct (FastAtan2Row.fast_atan2_dir0_correct false y x up None E) as (Fy & Fx & Y0 & X0 & _).
destruct (DyadicAtan.fast_acc_atan2_dir2 false y x up) as [[w|]|] eqn:A; cbv beta iota.
- eexists; reflexivity.
- apply ziv_some. intros n Hn. exact (ev_atan2_some y x n Hn Fy Fx Y0 X0).
- exfalso. exact (AccAtan2.fast_acc_atan2_dir2_some false y x up A).
Qed.

(** The accurate stage to nearest, and the loop where it declines, at
    finite [y <> 0] and [x <> 0]. *)
Local Lemma acc_ziv_atan2_near_some :
  forall y x,
  is_finite y = true -> is_finite x = true -> (B2R y <> 0)%R -> (B2R x <> 0)%R ->
  exists v, DyadicAtan.acc_ziv_atan2_near_with Dyadic.ziv_near y x = Some v.
Proof.
intros y x Fy Fx Y0 X0. unfold DyadicAtan.acc_ziv_atan2_near_with.
destruct (DyadicAtan.acc_atan2_near y x) as [[w|]|] eqn:A; cbv beta iota.
- eexists; reflexivity.
- apply ziv_near_some. intros n Hn. exact (ev_atan2_some y x n Hn Fy Fx Y0 X0).
- exfalso. exact (AccAtan2.acc_atan2_near_some y x A).
Qed.

(** As [atan2_dir_rest_some], with the rules of [midpoint_quotient] and
    [tiny_quotient] at [x > 0], and [atan2_fast_near_with] for the
    others. *)
Lemma atan2_near_rest_some :
  forall y x, exists v, DyadicAtan.atan2_near_rest_with Dyadic.ziv_near y x = Some v.
Proof.
intros y x. unfold DyadicAtan.atan2_near_rest_with.
destruct (is_nan y || is_nan x) eqn:N; cbv iota; [eexists; reflexivity|].
apply Bool.orb_false_iff in N as [Ny Nx].
destruct (eq y zero) eqn:Ey0; cbv iota.
{ destruct (negb (Bsign x)); cbv iota; [eexists; reflexivity | as_pi_rule pi_times_near_some]. }
destruct (eq y infinity || eq y DyadicExp.neg_infinity) eqn:Yi; cbv iota zeta.
{ destruct (eq x infinity); cbv iota; [as_pi_rule pi_times_near_some|].
  destruct (eq x DyadicExp.neg_infinity); cbv iota; as_pi_rule pi_times_near_some. }
destruct (eq x infinity) eqn:Xi; cbv iota; [eexists; reflexivity|].
destruct (eq x DyadicExp.neg_infinity) eqn:Xn; cbv iota; [as_pi_rule pi_times_near_some|].
destruct (eq x zero) eqn:Ex0; cbv iota; [as_pi_rule pi_times_near_some|].
apply Bool.orb_false_iff in Yi as [Yi Yn].
pose proof (as_finite y Ny Yi Yn) as Fy.
pose proof (as_finite x Nx Xi Xn) as Fx.
pose proof (proj2 (atn_eq_zero y Fy) Ey0) as Y0.
pose proof (proj2 (atn_eq_zero x Fx) Ex0) as X0.
assert (Hf : exists v, DyadicAtan.atan2_fast_near_with Dyadic.ziv_near y x = Some v).
{ assert (Z : exists v, Dyadic.ziv_near (DyadicAtan.ev_atan2 y x) 1 = Some v)
    by (apply ziv_near_some; intros n Hn; exact (ev_atan2_some y x n Hn Fy Fx Y0 X0)).
  unfold DyadicAtan.atan2_fast_near_with.
  destruct (DyadicAtan.fast_atan2_near1 false y x) as [[w|]|]; cbv beta iota;
    [eexists; reflexivity | exact Z |].
  destruct (DyadicAtan.fast_atan2_near2 false y x) as [w|]; cbv beta iota;
    [eexists; reflexivity | exact (acc_ziv_atan2_near_some y x Fy Fx Y0 X0)]. }
destruct (gt x zero) eqn:Gx; cbv iota; [|exact Hf].
pose proof (proj1 (atn_gt_zero x Fx) Gx) as Px.
destruct (midpoint_quotient_some y x Fy Fx Px) as (mq & Emq).
rewrite Emq. cbv iota.
destruct mq as [f|]; cbv iota; [eexists; reflexivity|].
destruct (tiny_quotient_some y x Fy Fx Px) as (q & Eq).
rewrite Eq. cbv iota.
destruct q as [q|]; cbv iota; [|exact Hf].
destruct (lt (fabs q) DyadicExp.tiny_near); cbv iota; [eexists; reflexivity | exact Hf].
Qed.

(** As [atan2_dir_some], with the second stage inline. *)
Theorem atan2_near_some : forall y x, exists v, DyadicAtan.atan2_near y x = Some v.
Proof.
intros y x. unfold DyadicAtan.atan2_near, DyadicAtan.atan2_near_with.
destruct (DyadicAtan.fast_atan2_near0 false y x) as [[r|]|] eqn:E; cbv iota;
  [eexists; reflexivity | | apply atan2_near_rest_some].
destruct (FastAtan2Row.fast_atan2_near0_correct false y x None E) as (Fy & Fx & Y0 & X0 & _).
destruct (DyadicAtan.fast_atan2_near2 false y x) as [w|]; cbv beta iota;
  [eexists; reflexivity | exact (acc_ziv_atan2_near_some y x Fy Fx Y0 X0)].
Qed.
