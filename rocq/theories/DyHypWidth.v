(** * Widths of the enclosures of cosh, sinh and tanh in the dyadic kernel

    [ev_cosh] of [DyadicExp] in [Model.v] is [(e + 1/e)/2] for [e] from
    [exp_encl]; [ev_sinh] and [ev_tanh] take [e^t] or [e^-2t] from
    [exp_encl] for [t = |x| > 1], and otherwise [1 - e^-t] or
    [1 - e^-2t] from [expm1_neg], with no cancellation near 0
    ([ev_cosh_correct], [ev_sinh_correct] and [ev_tanh_correct] of
    [DyHyp.v]). By [exp_encl_width] of [DyExpWidth.v], [cosh]'s
    enclosure at level [n] is at most [2^(22 - dprec n)] wide relative
    to [cosh t] ([ev_cosh_width]). [expm1_neg] counts the series' terms
    for arguments up to [ln 2], not 1 or 2, so by [expm1_neg_width_1]
    and [expm1_neg_width_2] of [DyExpCoreWidth.v] the bounds for [sinh]
    and [tanh] are [2^(97 - dprec n)] and [2^(278 - dprec n)] relative
    to the result ([ev_sinh_width], [ev_tanh_width]). These bound the
    model's enclosures; they say nothing of which level passes a
    rounding test. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Limbs Elementary ExpReal DyRound DyConv DyOps DyDriver
  DyGrow DyExpCore DyExpRules DyHypRules DySinhTiny DyTanhTiny DyExp FastHyp DyHyp
  DyWidth DyWidthMore DyExpCoreWidth DyExpWidth.

Open Scope Z_scope.

(** ** The arithmetic of the bounds

    Each lemma below takes the bounds that the operations' lemmas of
    [DyWidth.v] give, as plain reals, and sums them. [e] is [eps n],
    which is at most [2^-63], and [r] a power of two [2^(c - dprec n)]
    at least [1024 e]: the products that [lra] cannot see are taken one
    by one with [Rmult_le_compat]. [1024 / 1023 * V] bounds the inverse
    of a divisor's lower bound that is at least [1023 / 1024] of the
    real [/ V] it holds ([hw_div]). *)

Local Open Scope R_scope.

(** [cosh t = (X + Y) / 2] for [X = e^t] and [Y = e^-t]: [e] is at most
    [3 r X] wide, [1 / e] at most [3.006 r Y + 2.002 e Y], and the sum
    adds at most [2 (2 X + 2 Y) e]. *)
Lemma hw_cosh_real :
  forall X Y r e we ae wr ar ws,
  0 < X -> 0 < Y -> X * Y = 1 -> 0 < e -> 1024 * e <= r -> r <= / 1099511627776 ->
  0 <= we <= 3 * r * X -> 0 <= ae <= X + we ->
  wr <= 1024 / 1023 * Y * (1024 / 1023 * Y * we + 2 * e) ->
  0 <= ar <= 1024 / 1023 * Y * (1 + e) ->
  ws <= we + wr + 2 * (ae + ar) * e ->
  ws <= 4 * r * (X + Y).
Proof.
intros X Y r e we ae wr ar ws X0 Y0 XY E0 Er Rs Hwe Hae Hwr Har Hws.
assert (P1 : r * X <= / 1099511627776 * X) by (apply Rmult_le_compat_r; lra).
assert (Ae : ae <= 2 * X) by lra.
assert (P2 : Y * we <= Y * (3 * r * X)) by (apply Rmult_le_compat_l; lra).
assert (P3 : r * (X * Y) = r) by (rewrite XY; ring).
assert (P4 : Y * (Y * we) <= Y * (3 * r)) by (apply Rmult_le_compat_l; lra).
assert (P5 : Y * e <= Y * / 1099511627776) by (apply Rmult_le_compat_l; lra).
assert (Ar : ar <= 2 * Y) by lra.
assert (P6 : ae * e <= 2 * X * e) by (apply Rmult_le_compat_r; lra).
assert (P7 : ar * e <= 2 * Y * e) by (apply Rmult_le_compat_r; lra).
assert (P8 : X * e <= X * (r / 1024)) by (apply Rmult_le_compat_l; lra).
assert (P9 : Y * e <= Y * (r / 1024)) by (apply Rmult_le_compat_l; lra).
assert (N1 : 0 <= r * X) by (apply Rmult_le_pos; lra).
assert (N2 : 0 <= r * Y) by (apply Rmult_le_pos; lra).
lra.
Qed.

(** [2 sinh t = X - Y] for [t > 1], so [X > 2] and [Y < 1/2]: the
    difference is at most [3.8 r X] wide, and [X - Y >= 3 X / 4]. *)
Lemma hw_sinh_big_real :
  forall X Y r e we ae wr ar wd,
  2 < X -> 0 < Y -> X * Y = 1 -> 0 < e -> 1024 * e <= r -> r <= / 1099511627776 ->
  0 <= we <= 3 * r * X -> 0 <= ae <= X + we ->
  wr <= 1024 / 1023 * Y * (1024 / 1023 * Y * we + 2 * e) ->
  0 <= ar <= 1024 / 1023 * Y * (1 + e) ->
  wd <= we + wr + 2 * (ae + ar) * e ->
  0 <= X - Y /\ wd <= (X - Y) * (512 * r).
Proof.
intros X Y r e we ae wr ar wd X2 Y0 XY E0 Er Rs Hwe Hae Hwr Har Hwd.
assert (Y2 : Y < / 2) by nra.
assert (P1 : r * X <= / 1099511627776 * X) by (apply Rmult_le_compat_r; lra).
assert (Ae : ae <= 2 * X) by lra.
assert (P2 : Y * we <= Y * (3 * r * X)) by (apply Rmult_le_compat_l; lra).
assert (P3 : r * (X * Y) = r) by (rewrite XY; ring).
assert (P4 : Y * (Y * we) <= / 2 * (3 * r))
  by (apply Rmult_le_compat; [lra | apply Rmult_le_pos | lra | lra]; lra).
assert (P5 : Y * e <= / 2 * e) by (apply Rmult_le_compat_r; lra).
assert (Ar : ar <= 1) by lra.
assert (P6 : ae * e <= 2 * X * e) by (apply Rmult_le_compat_r; lra).
assert (P7 : ar * e <= 1 * e) by (apply Rmult_le_compat_r; lra).
assert (P8 : X * e <= X * (r / 1024)) by (apply Rmult_le_compat_l; lra).
assert (P10 : r * Y <= r * / 2) by (apply Rmult_le_compat_l; lra).
assert (P12 : r * 2 <= r * X) by (apply Rmult_le_compat_l; lra).
assert (N1 : 0 <= r * X) by (apply Rmult_le_pos; lra).
assert (N2 : 0 <= r * Y) by (apply Rmult_le_pos; lra).
split; lra.
Qed.

(** [u = 1 - Z] for [Z = e^-2t <= 1/3]: [u] is at most [r + 4 e] wide,
    so at most [R (1 - Z)] for [R >= 1024 r], and at most
    [(1 - Z) 2^-20]. *)
Lemma hw_tanh_big_real :
  forall Z r e R we ae wu,
  0 < Z <= / 3 -> 0 < e -> 1024 * e <= r -> r <= / 1099511627776 -> 1024 * r <= R ->
  0 <= we <= 3 * r * Z -> 0 <= ae <= Z + we ->
  wu <= we + 2 * (1 + ae) * e ->
  wu <= R * (1 - Z) /\ wu <= (1 - Z) / 1048576.
Proof.
intros Z r e R we ae wu HZ E0 Er Rs RR Hwe Hae Hwu.
assert (P1 : r * Z <= r * / 3) by (apply Rmult_le_compat_l; lra).
assert (P2 : ae * e <= 1 * e) by (apply Rmult_le_compat_r; lra).
assert (P3 : R * Z <= R * / 3) by (apply Rmult_le_compat_l; lra).
split; lra.
Qed.

(** The numerator [u (2 - u)] of [ev_sinh] for [U = 1 - e^-t <= 2/3]
    and [u] at most [r U] and [U 2^-20] wide: [U^2 <= U (2 - U) / 2],
    so the product is at most [1.52 r U (2 - U)] wide, and its bounds
    have magnitude at most [1.01 U (2 - U)]. *)
Lemma hw_sinh_num :
  forall U r e wu au wa aa wn an,
  0 <= U <= 2 / 3 -> 0 < e -> 1024 * e <= r -> e <= / 1099511627776 ->
  0 <= wu <= r * U -> wu <= U / 1048576 ->
  0 <= au <= U + wu -> 0 <= wa <= wu + 2 * (2 + au) * e -> 0 <= aa <= 2 - U + wa ->
  wn <= wu * aa + au * wa + 2 * (au * aa) * e -> an <= au * aa * (1 + e) ->
  wn <= 2 * r * (U * (2 - U)) /\ an <= 3 / 2 * (U * (2 - U)).
Proof.
intros U r e wu au wa aa wn an HU E0 Er Es Hwu Hwk Hau Hwa Haa Hwn Han.
assert (Au : au <= 1048577 / 1048576 * U) by lra.
assert (Ae : au * e <= 1 * e) by (apply Rmult_le_compat_r; lra).
assert (Wa1 : wa <= r * U + 6 * e) by lra.
assert (Aa : aa <= (2 - U) * (513 / 512)) by lra.
assert (T1 : wu * aa <= (r * U) * ((2 - U) * (513 / 512))) by (apply Rmult_le_compat; lra).
assert (T2 : au * wa <= (1048577 / 1048576 * U) * (r * U + 6 * e))
  by (apply Rmult_le_compat; lra).
assert (RU : 0 <= r * U) by (apply Rmult_le_pos; lra).
assert (UU : r * U * U <= r * U * ((2 - U) / 2)) by (apply Rmult_le_compat_l; lra).
assert (EU : e * U * 1 <= e * U * (2 - U))
  by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
assert (T3 : au * aa <= (1048577 / 1048576 * U) * ((2 - U) * (513 / 512)))
  by (apply Rmult_le_compat; lra).
assert (T3e : au * aa * e <= (1048577 / 1048576 * U) * ((2 - U) * (513 / 512)) * e)
  by (apply Rmult_le_compat_r; lra).
assert (N0 : 0 <= U * (2 - U)) by (apply Rmult_le_pos; lra).
assert (EN : e * (U * (2 - U)) <= r / 1024 * (U * (2 - U))) by (apply Rmult_le_compat_r; lra).
assert (EN' : e * (U * (2 - U)) <= / 1099511627776 * (U * (2 - U)))
  by (apply Rmult_le_compat_r; lra).
split; lra.
Qed.

(** The quotient [u (2 - u) / (2 (1 - u))] of [ev_sinh], [V] the inverse
    of [2 (1 - U)]: the divisor is at most [2.5 r] wide relative to
    itself, as [U <= 2 (1 - U)], so the quotient is at most
    [5.77 r U (2 - U) V] wide. *)
Lemma hw_sinh_quot :
  forall U r e V wu au wn an wb ws,
  0 <= U <= 2 / 3 -> 0 < e -> 1024 * e <= r -> 0 < V -> (1 - U) * 2 * V = 1 ->
  0 <= wu <= r * U -> 0 <= au <= 1 -> 0 <= wb <= wu + 2 * (1 + au) * e ->
  0 <= wn <= 2 * r * (U * (2 - U)) -> 0 <= an <= 3 / 2 * (U * (2 - U)) ->
  ws <= 1024 / 1023 * V * (wn + 1024 / 1023 * V * (an * (wb * 2)) + 2 * an * e) ->
  ws <= U * (2 - U) * V * (8 * r).
Proof.
intros U r e V wu au wn an wb ws HU E0 Er V0 HV Hwu Hau Hwb Hwn Han Hws.
assert (Ae : au * e <= 1 * e) by (apply Rmult_le_compat_r; lra).
assert (RU : r * U <= r * (2 / 3)) by (apply Rmult_le_compat_l; lra).
assert (W1 : wb * 2 <= 5 * r * (1 - U)) by lra.
assert (W2 : V * (wb * 2) <= V * (5 * r * (1 - U))) by (apply Rmult_le_compat_l; lra).
assert (W3 : V * (5 * r * (1 - U)) = 5 / 2 * r).
{ replace (V * (5 * r * (1 - U))) with (5 / 2 * r * ((1 - U) * 2 * V)) by field.
  rewrite HV. ring. }
assert (W4 : an * (V * (wb * 2)) <= 3 / 2 * (U * (2 - U)) * (5 / 2 * r)).
{ apply Rmult_le_compat; [lra | apply Rmult_le_pos; lra | lra | lra]. }
assert (W5 : an * e <= 3 / 2 * (U * (2 - U)) * (r / 1024)) by (apply Rmult_le_compat; lra).
assert (I : wn + 1024 / 1023 * V * (an * (wb * 2)) + 2 * an * e
            <= 1023 / 1024 * 8 * r * (U * (2 - U))) by lra.
assert (F : V * (wn + 1024 / 1023 * V * (an * (wb * 2)) + 2 * an * e)
            <= V * (1023 / 1024 * 8 * r * (U * (2 - U)))) by (apply Rmult_le_compat_l; lra).
lra.
Qed.

(** The divisor [2 (1 - u)] of [ev_sinh] is at most [1/1024] of
    [2 (1 - U)] wide. *)
Lemma hw_wb_small :
  forall U e wu au wb,
  0 <= U <= 2 / 3 -> 0 < e -> e <= / 1099511627776 -> 0 <= wu <= U / 1048576 ->
  0 <= au <= U + wu -> wb <= wu + 2 * (1 + au) * e -> wb * 2 <= (1 - U) * 2 / 1024.
Proof.
intros U e wu au wb HU E0 Es Hwu Hau Hwb.
assert (Ae : au * e <= 1 * e) by (apply Rmult_le_compat_r; lra).
lra.
Qed.

(** The divisor [2 - u] of [ev_tanh] is at most [1/1024] of [2 - U]
    wide. *)
Lemma hw_wd_small :
  forall U e wu au wd,
  0 <= U <= 1 -> 0 < e -> e <= / 1099511627776 -> 0 <= wu <= U / 1048576 ->
  0 <= au <= U + wu -> wd <= wu + 2 * (2 + au) * e -> wd <= (2 - U) / 1024.
Proof.
intros U e wu au wd HU E0 Es Hwu Hau Hwd.
assert (Ae : au * e <= 2 * e) by (apply Rmult_le_compat_r; lra).
lra.
Qed.

(** The quotient [u / (2 - u)] of [ev_tanh], [V] the inverse of
    [2 - U <= 2]: at most [2.02 r U V] wide. *)
Lemma hw_tanh_quot :
  forall U r e V wu au wd wr,
  0 <= U <= 1 -> 0 < e -> 1024 * e <= r -> 0 < V -> (2 - U) * V = 1 ->
  0 <= wu <= r * U -> wu <= U / 1048576 -> 0 <= au <= U + wu ->
  0 <= wd <= wu + 2 * (2 + au) * e ->
  wr <= 1024 / 1023 * V * (wu + 1024 / 1023 * V * (au * wd) + 2 * au * e) ->
  wr <= U * V * (4 * r).
Proof.
intros U r e V wu au wd wr HU E0 Er V0 HV Hwu Hwk Hau Hwd Hwr.
assert (V1 : V <= 1) by nra.
assert (Au : au <= 1048577 / 1048576 * U) by lra.
assert (Ae : au * e <= 2 * e) by (apply Rmult_le_compat_r; lra).
assert (Wd : wd <= r * U + 8 * e) by lra.
assert (P1 : au * wd <= (1048577 / 1048576 * U) * (r * U + 8 * e))
  by (apply Rmult_le_compat; lra).
assert (P2 : r * U * U <= r * U * 1) by (apply Rmult_le_compat_l; [apply Rmult_le_pos|]; lra).
assert (P3 : e * U <= r / 1024 * U) by (apply Rmult_le_compat_r; lra).
assert (P4 : V * (au * wd) <= 1 * (au * wd))
  by (apply Rmult_le_compat_r; [apply Rmult_le_pos|]; lra).
assert (P5 : au * e <= 1048577 / 1048576 * U * e) by (apply Rmult_le_compat_r; lra).
assert (I : wu + 1024 / 1023 * V * (au * wd) + 2 * au * e <= 1023 / 1024 * 4 * r * U) by lra.
assert (F : V * (wu + 1024 / 1023 * V * (au * wd) + 2 * au * e)
            <= V * (1023 / 1024 * 4 * r * U)) by (apply Rmult_le_compat_l; lra).
lra.
Qed.

Lemma hw_exp_le : forall x y, x <= y -> exp x <= exp y.
Proof.
intros x y H. destruct (Rle_lt_or_eq_dec x y H) as [H'|H'].
- left. apply exp_increasing, H'.
- rewrite H'. apply Rle_refl.
Qed.

(** [U = 1 - e^-y] is in [[0, 2/3]] for [0 <= y <= 1], as [e <= 3]. *)
Lemma hw_u_bounds : forall y, 0 <= y <= 1 -> 0 <= 1 - exp (- y) <= 2 / 3.
Proof.
intros y Hy. rewrite exp_Ropp.
pose proof (hw_exp_le 0 y ltac:(lra)) as E1. rewrite exp_0 in E1.
assert (E3 : exp y <= 3) by (apply Rle_trans with (exp 1); [apply hw_exp_le; lra | apply exp_le_3]).
assert (I1 : / exp y <= / 1) by (apply Rinv_le_contravar; lra).
assert (I3 : / 3 <= / exp y) by (apply Rinv_le_contravar; lra).
rewrite Rinv_1 in I1. lra.
Qed.

(** [U = 1 - e^-y] is in [[0, 1]] for [y >= 0]. *)
Lemma hw_u2_bounds : forall y, 0 <= y -> 0 <= 1 - exp (- y) <= 1.
Proof.
intros y Hy. pose proof (exp_pos (- y)).
pose proof (hw_exp_le (- y) 0 ltac:(lra)) as E. rewrite exp_0 in E. lra.
Qed.

Lemma hw_exp_gt : forall y, 1 < y -> 2 < exp y.
Proof. intros y Hy. pose proof (exp_ineq1 y ltac:(lra)). lra. Qed.

(** [sinh] and [tanh] are odd. *)
Lemma hw_abs_sinh : forall y, Rabs (sinh y) = Rabs (sinh (Rabs y)).
Proof.
intros y. destruct (Rle_or_lt 0 y) as [H|H].
- rewrite (Rabs_pos_eq y H). reflexivity.
- rewrite (Rabs_left y H).
  replace (sinh (- y)) with (- sinh y) by (unfold sinh; rewrite Ropp_involutive; field).
  rewrite Rabs_Ropp. reflexivity.
Qed.

Lemma hw_abs_tanh : forall y, Rabs (tanh y) = Rabs (tanh (Rabs y)).
Proof.
intros y. destruct (Rle_or_lt 0 y) as [H|H].
- rewrite (Rabs_pos_eq y H). reflexivity.
- rewrite (Rabs_left y H), tanh_odd, Rabs_Ropp. reflexivity.
Qed.

Local Close Scope R_scope.

(** ** Helpers *)

Lemma hw_shift :
  forall n a b k,
  a = b + k -> bpow radix2 (a - dprec n) = (bpow radix2 k * bpow radix2 (b - dprec n))%R.
Proof. intros n a b k H. rewrite <- bpow_plus. f_equal. lia. Qed.

Lemma hw_bpow_ge :
  forall n a b k,
  a = b + k -> 10 <= k -> (1024 * bpow radix2 (b - dprec n) <= bpow radix2 (a - dprec n))%R.
Proof.
intros n a b k H Hk. rewrite (hw_shift n a b k H).
apply Rmult_le_compat_r; [apply bpow_ge_0|].
change 1024%R with (bpow radix2 10). apply bpow_le. exact Hk.
Qed.

Lemma hw_rho : forall n c, 11 <= c -> (1024 * eps n <= bpow radix2 (c - dprec n))%R.
Proof. intros n c Hc. unfold eps. apply (hw_bpow_ge n c 1 (c - 1)); lia. Qed.

Lemma hw_small :
  forall n c, level_ok n -> c <= 20 -> (bpow radix2 (c - dprec n) <= / 1099511627776)%R.
Proof.
intros n c Hn Hc. pose proof (dprec_bounds n Hn).
apply Rle_trans with (bpow radix2 (-40)); [apply bpow_le; lia|].
change (bpow radix2 (-40)) with (/ 1099511627776)%R. apply Rle_refl.
Qed.

Lemma hw_eps : forall n, level_ok n -> (eps n <= / 1099511627776)%R.
Proof. intros n Hn. unfold eps. apply hw_small; [exact Hn | lia]. Qed.

(** [2^-40 U <= 2^-20 U], for the second bound of [expm1_neg_width_1]
    and [expm1_neg_width_2]. *)
Lemma hw_pow40 :
  forall w U, (0 <= U)%R -> (w <= bpow radix2 (-40) * U)%R -> (w <= U / 1048576)%R.
Proof.
intros w U HU H.
assert (bpow radix2 (-40) * U <= / 1048576 * U)%R.
{ apply Rmult_le_compat_r; [exact HU|].
  apply Rle_trans with (bpow radix2 (-20)); [apply bpow_le; lia|].
  change (bpow radix2 (-20)) with (/ 1048576)%R. apply Rle_refl. }
lra.
Qed.

(** An enclosure of [r] at most [d] wide has bounds of magnitude at most
    [|r| + d]. *)
Lemma hw_amax_has :
  forall n a r d, encl_ok n a -> encl_has a r -> (wid a <= d)%R -> (amax a <= Rabs r + d)%R.
Proof.
intros n a r d Oa Ha Wa. unfold encl_has in Ha. unfold wid, lo_R, hi_R in Wa.
pose proof (Rle_abs r) as R1. pose proof (Rle_abs (- r)) as R2. rewrite Rabs_Ropp in R2.
apply (amax_le n); [exact Oa | unfold lo_R; lra | unfold hi_R; lra].
Qed.

(** The point of a literal [x >= 0]. *)
Lemma hw_point :
  forall n x o,
  level_ok n -> (0 <= B2R x)%R -> Dyadic.encl_point n x = Some o ->
  encl_ok n o /\ encl_le (2 ^ 13) o /\ encl_small o /\ wid o = 0%R /\ amax o = B2R x /\
  encl_has o (B2R x).
Proof.
intros n x o Hn Hx E.
destruct (point_step n _ o Hn E) as (O & L & _ & _ & F).
destruct (point_has n _ o Hn E) as (_ & _ & H).
split; [exact O|]. split; [exact L|]. split; [eapply encl_le_small; [|exact L]; lia|].
split; [exact (encl_point_width n _ o Hn F E)|].
split; [|exact H].
rewrite (encl_point_amax n _ o Hn F E). apply Rabs_pos_eq, Hx.
Qed.

(** If [t > 1.0] holds for a finite [t], then [t > 1]. *)
Lemma hw_gt_one :
  forall t : f64, is_finite t = true -> gt t DyadicExp.one = true -> (1 < B2R t)%R.
Proof.
intros t F G. unfold gt in G. rewrite Bltb_correct in G; [|reflexivity|exact F].
rewrite dexp_one_R in G. destruct (Rlt_bool_spec 1 (B2R t)) as [L|L]; [exact L | discriminate G].
Qed.

(** A quotient by an enclosure [b] of [B > 0] at most [B / 1024] wide:
    [1 / lo b <= 1024 / (1023 B)] in [encl_div_width] and
    [encl_div_amax]. *)
Lemma hw_div :
  forall n a b c B V,
  level_ok n -> encl_ok n a -> encl_ok n b -> encl_small a -> encl_small b ->
  (0 < B)%R -> (B * V = 1)%R -> encl_has b B -> (wid b <= B / 1024)%R ->
  Dyadic.encl_div n a b = Some c ->
  (wid c <=
   1024 / 1023 * V * (wid a + 1024 / 1023 * V * (amax a * wid b) + 2 * amax a * eps n))%R /\
  (amax c <= 1024 / 1023 * V * amax a * (1 + eps n))%R.
Proof.
intros n a b c B V Hn Oa Ob Sa Sb HB HV Hb Wb E.
assert (Lb : (1023 / 1024 * B <= lo_R b)%R).
{ unfold encl_has in Hb. unfold wid, lo_R, hi_R in *. lra. }
assert (L0 : (0 < lo_R b)%R) by lra.
assert (V0 : (0 < V)%R) by nra.
pose proof (encl_div_width n a b c Hn Oa Ob Sa Sb L0 E) as W.
pose proof (encl_div_amax n a b c Hn Oa Ob Sa Sb L0 E) as M.
assert (Q : (/ lo_R b <= 1024 / 1023 * V)%R).
{ apply (Rmult_le_reg_r (lo_R b)); [exact L0|].
  rewrite Rinv_l by lra.
  assert (P : (V * (1023 / 1024 * B) <= V * lo_R b)%R) by (apply Rmult_le_compat_l; lra).
  lra. }
assert (Q0 : (0 < / lo_R b)%R) by (apply Rinv_0_lt_compat; exact L0).
pose proof (wid_nonneg n a Oa) as Wa0. pose proof (wid_nonneg n b Ob) as Wb0.
pose proof (amax_nonneg a) as Aa0. pose proof (eps_pos n) as Ep.
unfold Rdiv in W, M. rewrite Rinv_mult in W.
set (q := (/ lo_R b)%R) in W, M, Q, Q0.
assert (P1 : (wid a * q <= wid a * (1024 / 1023 * V))%R) by (apply Rmult_le_compat_l; lra).
assert (P2 : (amax a * wid b * (q * q) <=
              amax a * wid b * ((1024 / 1023 * V) * (1024 / 1023 * V)))%R).
{ apply Rmult_le_compat_l; [apply Rmult_le_pos; lra|]. apply Rmult_le_compat; lra. }
assert (P3 : (amax a * q * eps n <= amax a * (1024 / 1023 * V) * eps n)%R).
{ apply Rmult_le_compat_r; [lra|]. apply Rmult_le_compat_l; lra. }
assert (P4 : (amax a * q * (1 + eps n) <= amax a * (1024 / 1023 * V) * (1 + eps n))%R).
{ apply Rmult_le_compat_r; [lra|]. apply Rmult_le_compat_l; lra. }
split; lra.
Qed.

(** ** The widths *)

(** [(e + 1/e) / 2] with [e] at most [3 2^(20 - dprec n) e^t] wide
    ([exp_encl_width]). *)
Theorem ev_cosh_width :
  forall t n a,
  level_ok n -> is_finite t = true -> DyadicExp.ev_cosh t n = Some a ->
  (wid a <= Rabs (cosh (B2R t)) * bpow radix2 (22 - dprec n))%R.
Proof.
intros t n a Hn Ft H. unfold DyadicExp.ev_cosh in H.
destruct (DyadicExp.exp_encl n t) as [e|] eqn:Ee; [|discriminate H].
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate H].
destruct (Dyadic.encl_div n one_e e) as [r|] eqn:Er; [|discriminate H].
destruct (Dyadic.encl_add n e r) as [s|] eqn:Es; [|discriminate H].
cbv beta iota in H.
destruct (exp_encl_correct n t e Hn Ee) as (Oe & Le & He).
pose proof (exp_encl_width n t e Hn Ee) as We.
destruct (hw_point n _ one_e Hn ltac:(rewrite dexp_one_R; lra) E1)
  as (O1 & L1 & S1 & W1 & M1 & _).
rewrite dexp_one_R in M1.
destruct (div_step n one_e e r _ _ Hn O1 Oe L1 Le ltac:(lia) ltac:(lia) Er) as (Or & Lr & _).
destruct (add_step n e r s _ _ Hn Oe Or Le Lr ltac:(lia) ltac:(lia) Es) as (Os & Ls & _).
assert (Se : encl_small e) by (eapply encl_le_small; [|exact Le]; lia).
assert (Sr : encl_small r) by (eapply encl_le_small; [|exact Lr]; lia).
assert (Ss : encl_small s) by (eapply encl_le_small; [|exact Ls]; lia).
rewrite (encl_shl_width n s (-1) a Hn Os Ss ltac:(lia) H), hyp_half.
pose proof (eps_pos n) as Eps.
pose proof (hw_rho n 20 ltac:(lia)) as Rr.
pose proof (hw_small n 20 Hn ltac:(lia)) as Rs.
set (r0 := bpow radix2 (20 - dprec n)) in *.
set (X := exp (B2R t)) in *.
set (Y := exp (- B2R t)).
assert (X0 : (0 < X)%R) by apply exp_pos.
assert (Y0 : (0 < Y)%R) by apply exp_pos.
assert (XY : (X * Y = 1)%R) by (unfold X, Y; rewrite <- exp_plus, Rplus_opp_r; apply exp_0).
pose proof (wid_nonneg n e Oe) as We0.
assert (We' : (wid e <= X / 1024)%R).
{ assert (r0 * X <= / 1099511627776 * X)%R by (apply Rmult_le_compat_r; lra). lra. }
destruct (hw_div n one_e e r X Y Hn O1 Oe S1 Se X0 XY He We' Er) as (Wr & Mr).
rewrite W1, M1 in Wr. rewrite M1 in Mr.
pose proof (hw_amax_has n e X (wid e) Oe He (Rle_refl _)) as Me.
rewrite (Rabs_pos_eq X) in Me by lra.
pose proof (encl_add_width_amax n e r s Hn Oe Or Se Sr Es) as Ws.
pose proof (amax_nonneg e) as Ae0. pose proof (amax_nonneg r) as Ar0.
pose proof (hw_cosh_real X Y r0 (eps n) (wid e) (amax e) (wid r) (amax r) (wid s)
  X0 Y0 XY Eps Rr Rs ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) Ws) as F.
rewrite (hw_shift n 22 20 2 eq_refl). change (bpow radix2 2) with 4%R. fold r0.
replace (cosh (B2R t)) with ((X + Y) / 2)%R by reflexivity.
rewrite Rabs_pos_eq by lra.
lra.
Qed.

(** For [t = |x| > 1], [(e - 1/e) / 2], at most [3.8 2^(20 - dprec n) e^t]
    wide, where [sinh t >= 3 e^t / 8]; for [t <= 1],
    [u (2 - u) / (2 (1 - u))] with [u] at most [2^(94 - dprec n)] wide
    relative to [U = 1 - e^-t] ([expm1_neg_width_1]), at most [5.8] times
    that relative to [sinh t]; then [|sinh x| = sinh |x|]. *)
Theorem ev_sinh_width :
  forall x n a,
  level_ok n -> is_finite x = true -> DyadicExp.ev_sinh x n = Some a ->
  (wid a <= Rabs (sinh (B2R x)) * bpow radix2 (97 - dprec n))%R.
Proof.
intros x n a Hn Fx H. unfold DyadicExp.ev_sinh in H.
set (t := fabs x) in H.
assert (Ht : B2R t = Rabs (B2R x)) by apply hyp_fabs.
assert (Ft : is_finite t = true) by (unfold t, fabs; rewrite is_finite_Babs; exact Fx).
assert (Ht0 : (0 <= B2R t)%R) by (rewrite Ht; apply Rabs_pos).
pose proof (eps_pos n) as Eps. pose proof (hw_eps n Hn) as Es.
destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate H].
destruct (hw_point n _ one_e Hn ltac:(rewrite dexp_one_R; lra) E1)
  as (O1 & L1 & S1 & W1 & M1 & H1).
rewrite dexp_one_R in M1, H1.
(* [s] holds [sinh |x|], at most [2^(97 - dprec n)] wide relative to it. *)
assert (S : forall s,
  (if gt t DyadicExp.one then
     let* e := DyadicExp.exp_encl n t in
     let* r := Dyadic.encl_div n one_e e in
     let* d := Dyadic.encl_sub n e r in
     Dyadic.encl_shl n d (-1)
   else
     let* pt := Dyadic.encl_point n t in
     let* u := DyadicExp.expm1_neg n pt in
     let* two_e := Dyadic.encl_point n DyadicExp.two in
     let* a := Dyadic.encl_sub n two_e u in
     let* num := Dyadic.encl_mul n u a in
     let* b := Dyadic.encl_sub n one_e u in
     let* den := Dyadic.encl_shl n b 1 in
     Dyadic.encl_div n num den) = Some s ->
  encl_ok n s /\ encl_le (2 ^ 50) s /\
  (wid s <= sinh (B2R t) * bpow radix2 (97 - dprec n))%R).
{ intros s Hs. destruct (gt t DyadicExp.one) eqn:G.
  - pose proof (hw_gt_one t Ft G) as Gt.
    destruct (DyadicExp.exp_encl n t) as [e|] eqn:Ee; [|discriminate Hs].
    destruct (Dyadic.encl_div n one_e e) as [r|] eqn:Er; [|discriminate Hs].
    destruct (Dyadic.encl_sub n e r) as [d|] eqn:Ed; [|discriminate Hs].
    cbv beta iota in Hs.
    destruct (exp_encl_correct n t e Hn Ee) as (Oe & Le & He).
    pose proof (exp_encl_width n t e Hn Ee) as We.
    destruct (div_step n one_e e r _ _ Hn O1 Oe L1 Le ltac:(lia) ltac:(lia) Er)
      as (Or & Lr & _).
    destruct (sub_step n e r d _ _ Hn Oe Or Le Lr ltac:(lia) ltac:(lia) Ed) as (Od & Ld & _).
    destruct (shl_step n d (-1) s _ Hn Od Ld ltac:(lia) ltac:(lia) Hs) as (Os & Ls & _).
    assert (Se : encl_small e) by (eapply encl_le_small; [|exact Le]; lia).
    assert (Sr : encl_small r) by (eapply encl_le_small; [|exact Lr]; lia).
    assert (Sd : encl_small d) by (eapply encl_le_small; [|exact Ld]; lia).
    split; [exact Os|]. split; [eapply encl_le_mono; [|exact Ls]; lia|].
    rewrite (encl_shl_width n d (-1) s Hn Od Sd ltac:(lia) Hs), hyp_half.
    pose proof (hw_rho n 20 ltac:(lia)) as Rr.
    pose proof (hw_small n 20 Hn ltac:(lia)) as Rs.
    pose proof (hw_bpow_ge n 97 20 77 eq_refl ltac:(lia)) as B.
    set (r0 := bpow radix2 (20 - dprec n)) in *.
    set (X := exp (B2R t)) in *.
    set (Y := exp (- B2R t)).
    assert (X2 : (2 < X)%R) by (apply hw_exp_gt; exact Gt).
    assert (Y0 : (0 < Y)%R) by apply exp_pos.
    assert (XY : (X * Y = 1)%R) by (unfold X, Y; rewrite <- exp_plus, Rplus_opp_r; apply exp_0).
    pose proof (wid_nonneg n e Oe) as We0.
    assert (We' : (wid e <= X / 1024)%R).
    { assert (r0 * X <= / 1099511627776 * X)%R by (apply Rmult_le_compat_r; lra). lra. }
    destruct (hw_div n one_e e r X Y Hn O1 Oe S1 Se ltac:(lra) XY He We' Er) as (Wr & Mr).
    rewrite W1, M1 in Wr. rewrite M1 in Mr.
    pose proof (hw_amax_has n e X (wid e) Oe He (Rle_refl _)) as Me.
    rewrite (Rabs_pos_eq X) in Me by lra.
    pose proof (encl_sub_width_amax n e r d Hn Oe Or Se Sr Ed) as Wd.
    pose proof (amax_nonneg e) as Ae0. pose proof (amax_nonneg r) as Ar0.
    destruct (hw_sinh_big_real X Y r0 (eps n) (wid e) (amax e) (wid r) (amax r) (wid d)
      X2 Y0 XY Eps Rr Rs ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) Wd) as (XmY & F).
    replace (sinh (B2R t)) with ((X - Y) / 2)%R by reflexivity.
    assert (P : ((X - Y) * (1024 * r0) <= (X - Y) * bpow radix2 (97 - dprec n))%R)
      by (apply Rmult_le_compat_l; lra).
    assert (P0 : (0 <= (X - Y) * r0)%R) by (apply Rmult_le_pos; lra).
    lra.
  - pose proof (hyp_gt_one t G) as Ht1.
    destruct (Dyadic.encl_point n t) as [pt|] eqn:Ep; [|discriminate Hs].
    destruct (DyadicExp.expm1_neg n pt) as [u|] eqn:Eu; [|discriminate Hs].
    destruct (Dyadic.encl_point n DyadicExp.two) as [two_e|] eqn:E2; [|discriminate Hs].
    destruct (Dyadic.encl_sub n two_e u) as [a'|] eqn:Ea; [|discriminate Hs].
    destruct (Dyadic.encl_mul n u a') as [num|] eqn:En; [|discriminate Hs].
    destruct (Dyadic.encl_sub n one_e u) as [b|] eqn:Eb; [|discriminate Hs].
    destruct (Dyadic.encl_shl n b 1) as [den|] eqn:Ed; [|discriminate Hs].
    cbv beta iota in Hs.
    destruct (point_step n t pt Hn Ep) as (Op & Lp & Llo & _ & _).
    destruct (point_has n t pt Hn Ep) as (_ & _ & Hp).
    destruct (expm1_neg_correct n pt u (2 ^ 13) (B2R t) Hn Op Lp ltac:(lia) Hp ltac:(lra) Eu)
      as (Ou & Lu & Hu).
    destruct (expm1_neg_width_1 n pt u (2 ^ 13) Hn Op Lp ltac:(lia)
      (encl_point_width n t pt Hn Ft Ep) ltac:(rewrite Llo; lra) Eu) as (Wu1 & Wu2).
    rewrite Llo in Wu1, Wu2.
    destruct (hw_point n _ two_e Hn ltac:(rewrite dexp_two_R; lra) E2)
      as (O2 & L2 & S2 & W2 & M2 & H2).
    rewrite dexp_two_R in M2, H2.
    destruct (sub_step n two_e u a' _ _ Hn O2 Ou L2 Lu ltac:(lia) ltac:(lia) Ea)
      as (Oa & La & Ha).
    destruct (mul_step n u a' num _ _ Hn Ou Oa Lu La ltac:(lia) ltac:(lia) En)
      as (On & Ln & _).
    destruct (sub_step n one_e u b _ _ Hn O1 Ou L1 Lu ltac:(lia) ltac:(lia) Eb)
      as (Ob & Lb & Hb).
    destruct (shl_step n b 1 den _ Hn Ob Lb ltac:(lia) ltac:(lia) Ed) as (Od & Ld & Hd).
    destruct (div_step n num den s _ _ Hn On Od Ln Ld ltac:(lia) ltac:(lia) Hs)
      as (Os & Ls & _).
    split; [exact Os|]. split; [eapply encl_le_mono; [|exact Ls]; lia|].
    assert (Su : encl_small u) by (eapply encl_le_small; [|exact Lu]; lia).
    assert (Sa : encl_small a') by (eapply encl_le_small; [|exact La]; lia).
    assert (Sn : encl_small num) by (eapply encl_le_small; [|exact Ln]; lia).
    assert (Sb : encl_small b) by (eapply encl_le_small; [|exact Lb]; lia).
    assert (Sd : encl_small den) by (eapply encl_le_small; [|exact Ld]; lia).
    pose proof (hw_u_bounds (B2R t) ltac:(lra)) as U0.
    pose proof (hw_rho n 94 ltac:(lia)) as Rr.
    set (rho := bpow radix2 (94 - dprec n)) in *.
    set (U := (1 - exp (- B2R t))%R) in *.
    pose proof (hw_pow40 (wid u) U ltac:(lra) Wu2) as Wu3.
    specialize (Ha _ _ H2 Hu). specialize (Hb _ _ H1 Hu).
    specialize (Hd _ Hb). rewrite hyp_two in Hd.
    pose proof (encl_sub_width_amax n two_e u a' Hn O2 Ou S2 Su Ea) as Wa.
    pose proof (encl_mul_width n u a' num Hn Ou Oa Su Sa En) as Wn.
    pose proof (encl_mul_amax n u a' num Hn Ou Oa Su Sa En) as Mn.
    pose proof (encl_sub_width_amax n one_e u b Hn O1 Ou S1 Su Eb) as Wb.
    pose proof (encl_shl_width n b 1 den Hn Ob Sb ltac:(lia) Ed) as Wden.
    rewrite hyp_two in Wden. rewrite W2, M2 in Wa. rewrite W1, M1 in Wb.
    pose proof (wid_nonneg n u Ou) as Wu0. pose proof (wid_nonneg n a' Oa) as Wa0.
    pose proof (wid_nonneg n num On) as Wn0. pose proof (wid_nonneg n b Ob) as Wb0.
    pose proof (amax_nonneg u) as Au0. pose proof (amax_nonneg a') as Aa0.
    pose proof (amax_nonneg num) as An0.
    pose proof (hw_amax_has n u U (wid u) Ou Hu (Rle_refl _)) as Mu.
    rewrite (Rabs_pos_eq U) in Mu by lra.
    pose proof (hw_amax_has n a' (2 - U) (wid a') Oa Ha (Rle_refl _)) as Ma.
    rewrite (Rabs_pos_eq (2 - U)) in Ma by lra.
    destruct (hw_sinh_num U rho (eps n) (wid u) (amax u) (wid a') (amax a') (wid num) (amax num)
      U0 Eps Rr Es ltac:(lra) Wu3 ltac:(lra) ltac:(lra) ltac:(lra) Wn Mn) as (Nw & Na).
    assert (Wd' : (wid den <= (1 - U) * 2 / 1024)%R).
    { rewrite Wden. apply (hw_wb_small U (eps n) (wid u) (amax u)); lra. }
    set (V := (/ ((1 - U) * 2))%R).
    assert (HV : ((1 - U) * 2 * V = 1)%R) by (unfold V; apply Rinv_r; lra).
    assert (V0 : (0 < V)%R) by (unfold V; apply Rinv_0_lt_compat; lra).
    destruct (hw_div n num den s ((1 - U) * 2) V Hn On Od Sn Sd ltac:(lra) HV Hd Wd' Hs)
      as (Ws & _).
    rewrite Wden in Ws.
    pose proof (hw_sinh_quot U rho (eps n) V (wid u) (amax u) (wid num) (amax num) (wid b) (wid s)
      U0 Eps Rr V0 HV ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) Ws) as F.
    replace (sinh (B2R t)) with (U * (2 - U) * V)%R.
    2: { unfold V, U, sinh. rewrite exp_Ropp. pose proof (exp_pos (B2R t)). field. lra. }
    rewrite (hw_shift n 97 94 3 eq_refl). change (bpow radix2 3) with 8%R. fold rho.
    exact F. }
destruct (if gt t DyadicExp.one then _ else _) as [s|] eqn:Es' in H; [|discriminate H].
cbv beta iota in H. injection H as <-.
destruct (S s Es') as (Os & Ls & Ws).
assert (Wa : wid (if lt x zero then Dyadic.encl_neg n s else s) = wid s).
{ destruct (lt x zero); [|reflexivity].
  apply (encl_neg_width n s Hn Os). eapply encl_le_small; [|exact Ls]; lia. }
rewrite Wa, hw_abs_sinh, <- Ht.
apply Rle_trans with (1 := Ws).
apply Rmult_le_compat_r; [apply bpow_ge_0 | apply Rle_abs].
Qed.

(** [u / (2 - u)] for [u] an enclosure of [U = 1 - e^-2t], from
    [exp_encl] for [t = |x| > 1] and from [expm1_neg] at [2 t] otherwise,
    in both cases at most [2^(276 - dprec n) U] wide; the quotient is
    at most [2.02] times that relative to [tanh t]; then
    [|tanh x| = tanh |x|]. *)
Theorem ev_tanh_width :
  forall x n a,
  level_ok n -> is_finite x = true -> DyadicExp.ev_tanh x n = Some a ->
  (wid a <= Rabs (tanh (B2R x)) * bpow radix2 (278 - dprec n))%R.
Proof.
intros x n a Hn Fx H. unfold DyadicExp.ev_tanh in H.
set (t := fabs x) in H.
assert (Ht : B2R t = Rabs (B2R x)) by apply hyp_fabs.
assert (Ft : is_finite t = true) by (unfold t, fabs; rewrite is_finite_Babs; exact Fx).
assert (Ht0 : (0 <= B2R t)%R) by (rewrite Ht; apply Rabs_pos).
pose proof (eps_pos n) as Eps. pose proof (hw_eps n Hn) as Es.
pose proof (hw_u2_bounds (2 * B2R t) ltac:(lra)) as U0.
(* [u] holds [U = 1 - e^-2|x|], at most [2^(276 - dprec n) U] and [2^-20 U] wide. *)
assert (UU : forall u,
  (if gt t DyadicExp.one then
     let* one_e := Dyadic.encl_point n DyadicExp.one in
     let* e := DyadicExp.exp_encl n (mul DyadicExp.m_two t) in
     Dyadic.encl_sub n one_e e
   else
     let* p := Dyadic.encl_point n (mul DyadicExp.two t) in
     DyadicExp.expm1_neg n p) = Some u ->
  encl_ok n u /\ encl_le (2 ^ 49) u /\ encl_has u (1 - exp (- (2 * B2R t))) /\
  (wid u <= bpow radix2 (276 - dprec n) * (1 - exp (- (2 * B2R t))))%R /\
  (wid u <= (1 - exp (- (2 * B2R t))) / 1048576)%R).
{ intros u Hu. destruct (gt t DyadicExp.one) eqn:G.
  - pose proof (hw_gt_one t Ft G) as Gt.
    destruct (Dyadic.encl_point n DyadicExp.one) as [one_e|] eqn:E1; [|discriminate Hu].
    destruct (DyadicExp.exp_encl n (mul DyadicExp.m_two t)) as [e|] eqn:Ee; [|discriminate Hu].
    cbv beta iota in Hu.
    destruct (hw_point n _ one_e Hn ltac:(rewrite dexp_one_R; lra) E1)
      as (O1 & L1 & S1 & W1 & M1 & H1).
    rewrite dexp_one_R in M1, H1.
    destruct (exp_encl_correct n _ e Hn Ee) as (Oe & Le & He).
    pose proof (exp_encl_width n _ e Hn Ee) as We.
    pose proof (hyp_mul_two DyadicExp.m_two t (or_intror hyp_m_two_R)
      (hyp_exp_encl_finite n _ e Hn Ee)) as Bm.
    rewrite hyp_m_two_R in Bm.
    replace (-2 * B2R t)%R with (- (2 * B2R t))%R in Bm by ring.
    rewrite Bm in He, We.
    destruct (sub_step n one_e e u _ _ Hn O1 Oe L1 Le ltac:(lia) ltac:(lia) Hu)
      as (Ou & Lu & Hu').
    assert (Se : encl_small e) by (eapply encl_le_small; [|exact Le]; lia).
    pose proof (encl_sub_width_amax n one_e e u Hn O1 Oe S1 Se Hu) as Wu.
    rewrite W1, M1 in Wu.
    split; [exact Ou|]. split; [eapply encl_le_mono; [|exact Lu]; lia|].
    split; [exact (Hu' _ _ H1 He)|].
    pose proof (hw_rho n 20 ltac:(lia)) as Rr.
    pose proof (hw_small n 20 Hn ltac:(lia)) as Rs.
    pose proof (hw_bpow_ge n 276 20 256 eq_refl ltac:(lia)) as RR.
    (* [e^2t > 1 + 2t > 3]. *)
    assert (Z3 : (0 < exp (- (2 * B2R t)) <= / 3)%R).
    { split; [apply exp_pos|]. rewrite exp_Ropp. apply Rinv_le_contravar; [lra|].
      pose proof (exp_ineq1 (2 * B2R t) ltac:(lra)). lra. }
    set (Z := exp (- (2 * B2R t))) in *.
    pose proof (wid_nonneg n e Oe) as We0. pose proof (amax_nonneg e) as Ae0.
    pose proof (hw_amax_has n e Z (wid e) Oe He (Rle_refl _)) as Me.
    rewrite (Rabs_pos_eq Z) in Me by lra.
    exact (hw_tanh_big_real Z (bpow radix2 (20 - dprec n)) (eps n) _ (wid e) (amax e) (wid u)
      Z3 Eps Rr Rs RR ltac:(lra) ltac:(lra) ltac:(lra)).
  - pose proof (hyp_gt_one t G) as Ht1.
    destruct (Dyadic.encl_point n (mul DyadicExp.two t)) as [p|] eqn:Ep; [|discriminate Hu].
    cbv beta iota in Hu.
    destruct (point_step n _ p Hn Ep) as (Op & Lp & Llo & _ & Fp).
    destruct (point_has n _ p Hn Ep) as (_ & _ & Hp).
    pose proof (hyp_mul_two DyadicExp.two t (or_introl dexp_two_R) Fp) as Bm.
    rewrite dexp_two_R in Bm. rewrite Bm in Llo, Hp.
    destruct (expm1_neg_correct n p u (2 ^ 13) (2 * B2R t) Hn Op Lp ltac:(lia) Hp ltac:(lra) Hu)
      as (Ou & Lu & Hu').
    destruct (expm1_neg_width_2 n p u (2 ^ 13) Hn Op Lp ltac:(lia)
      (encl_point_width n _ p Hn Fp Ep) ltac:(rewrite Llo; lra) Hu) as (Wu1 & Wu2).
    rewrite Llo in Wu1, Wu2.
    split; [exact Ou|]. split; [eapply encl_le_mono; [|exact Lu]; lia|].
    split; [exact Hu'|]. split; [exact Wu1|].
    apply hw_pow40; [lra | exact Wu2]. }
destruct (if gt t DyadicExp.one then _ else _) as [u|] eqn:Eu in H; [|discriminate H].
cbv beta iota in H.
destruct (UU u Eu) as (Ou & Lu & Hu & Wu1 & Wu2).
destruct (Dyadic.encl_point n DyadicExp.two) as [two_e|] eqn:E2; [|discriminate H].
destruct (Dyadic.encl_sub n two_e u) as [d|] eqn:Ed; [|discriminate H].
destruct (Dyadic.encl_div n u d) as [r|] eqn:Er; [|discriminate H].
cbv beta iota in H. injection H as <-.
destruct (hw_point n _ two_e Hn ltac:(rewrite dexp_two_R; lra) E2)
  as (O2 & L2 & S2 & W2 & M2 & H2).
rewrite dexp_two_R in M2, H2.
destruct (sub_step n two_e u d _ _ Hn O2 Ou L2 Lu ltac:(lia) ltac:(lia) Ed) as (Od & Ld & Hd).
destruct (div_step n u d r _ _ Hn Ou Od Lu Ld ltac:(lia) ltac:(lia) Er) as (Or & Lr & _).
assert (Su : encl_small u) by (eapply encl_le_small; [|exact Lu]; lia).
assert (Sd : encl_small d) by (eapply encl_le_small; [|exact Ld]; lia).
assert (Sr : encl_small r) by (eapply encl_le_small; [|exact Lr]; lia).
specialize (Hd _ _ H2 Hu).
pose proof (encl_sub_width_amax n two_e u d Hn O2 Ou S2 Su Ed) as Wd.
rewrite W2, M2 in Wd.
pose proof (hw_rho n 276 ltac:(lia)) as Rr.
set (rho := bpow radix2 (276 - dprec n)) in *.
set (U := (1 - exp (- (2 * B2R t)))%R) in *.
pose proof (wid_nonneg n u Ou) as Wu0. pose proof (wid_nonneg n d Od) as Wd0.
pose proof (amax_nonneg u) as Au0.
pose proof (hw_amax_has n u U (wid u) Ou Hu (Rle_refl _)) as Mu.
rewrite (Rabs_pos_eq U) in Mu by lra.
assert (Wd' : (wid d <= (2 - U) / 1024)%R)
  by (apply (hw_wd_small U (eps n) (wid u) (amax u)); lra).
set (V := (/ (2 - U))%R).
assert (HV : ((2 - U) * V = 1)%R) by (unfold V; apply Rinv_r; lra).
assert (V0 : (0 < V)%R) by (unfold V; apply Rinv_0_lt_compat; lra).
destruct (hw_div n u d r (2 - U) V Hn Ou Od Su Sd ltac:(lra) HV Hd Wd' Er) as (Wr & _).
pose proof (hw_tanh_quot U rho (eps n) V (wid u) (amax u) (wid d) (wid r)
  U0 Eps Rr V0 HV ltac:(lra) Wu2 ltac:(lra) ltac:(lra) Wr) as F.
(* [r] holds [tanh |x| = U / (2 - U)]. *)
assert (Th : tanh (B2R t) = (U * V)%R).
{ unfold V, U. rewrite tanh_eq, exp_Ropp. pose proof (exp_pos (2 * B2R t)). field. lra. }
assert (Wa : wid (if lt x zero then Dyadic.encl_neg n r else r) = wid r).
{ destruct (lt x zero); [exact (encl_neg_width n r Hn Or Sr) | reflexivity]. }
rewrite Wa, hw_abs_tanh, <- Ht.
rewrite (hw_shift n 278 276 2 eq_refl). change (bpow radix2 2) with 4%R. fold rho.
apply Rle_trans with (tanh (B2R t) * (4 * rho))%R.
- rewrite Th. exact F.
- assert (R0 : (0 <= rho)%R) by (unfold rho; apply bpow_ge_0).
  apply Rmult_le_compat_r; [lra | apply Rle_abs].
Qed.
