(** * The last step of stage 0 of atan2

    [DyadicAtan.row_octant] adds the constant of the octant, and
    [DyadicAtan.row_round_dir] and [DyadicAtan.row_round_near] round the
    pair where its error leaves no doubt. For a pair within [row_err v] of
    [v], [row_octant_correct] gives a pair [(h, l)] within [175/128 2^-64
    h] of [v], [π/2 - v], [π - v] or [π/2 + v] ([pair_ok]).
    [row_round_dir_correct] and [row_round_near_correct] prove the two
    rounding tests for every such pair, and [row_signed_dir] and
    [row_signed_near] do so with the sign of [y] put back. The tests
    compare with [h row_test], relative to [h], so that nothing is scaled
    by a power of 2, and hold because [row_test], 3/2 2^-64, is above
    175/128 2^-64 by more than the rounding of the product. *)

From Stdlib Require Import ZArith Reals Lra Lia List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fushimi Require Import Model Mpfr Encoding TwoSum DyDriver NearF64 FastRound
  FastAtanTables AtanRowSpec.
From Fushimi Require StepUp DyPown NearCells DyExpRules FastExpErr CancelLanes SqrtSlow.

Open Scope R_scope.

Local Notation G := (generic_format radix2 fexp64).
Local Notation succ64 := (succ radix2 fexp64).
Local Notation pred64 := (pred radix2 fexp64).

(** ** The statements' terms *)

(** The value of the octant for [v = atan (n / d)], by [(swap, neg)]. *)
Definition oct_val (swap neg : bool) (v : R) : R :=
  if swap then (if neg then PI / 2 + v else PI / 2 - v) else (if neg then PI - v else v).

(** What the rounding tests ask of the pair [(h, l)] for a value [f]. *)
Definition pair_ok (f : R) (h l : f64) : Prop :=
  is_finite h = true /\ is_finite l = true /\ B2R h = RN (B2R h + B2R l) /\
  bpow radix2 (-29) <= B2R h <= 4 /\
  Rabs (f - (B2R h + B2R l)) <= 175 / 128 * bpow radix2 (-64) * B2R h.

(** Closes a linear goal, as [close] of [FastAtanAsm.v]: [2^-1075] stays an
    atom. *)
Local Ltac close :=
  pose proof (bpow_gt_0 radix2 (-1075));
  assert (bpow radix2 (-1075) <= bpow radix2 (-200)) by (apply bpow_le; lia);
  repeat match goal with H : Rabs _ <= _ |- _ => apply Rabs_le_inv in H end;
  try apply Rabs_le;
  let w := fresh "w" in
  set (w := bpow radix2 (-1075)) in *; clearbody w;
  cbn [bpow radix_val radix2] in *; lra.

(** The value of a literal [from_bits b]. *)
Local Ltac lit_B2R :=
  match goal with |- B2R ?l = _ =>
    rewrite <- (SF2R_B2SF _ _ l);
    let s := eval vm_compute in (B2SF l) in
    replace (B2SF l) with s by (vm_compute; reflexivity);
    cbn [SF2R SpecFloat.cond_Zopp]; unfold F2R; cbn [Fnum Fexp]; rewrite ?opp_IZR end.

(** ** The parts that the two tests share *)

Lemma row_test_correct :
  is_finite DyadicAtan.row_test = true /\ B2R DyadicAtan.row_test = 3 / 2 * bpow radix2 (-64).
Proof.
split; [vm_compute; reflexivity |].
unfold DyadicAtan.row_test. lit_B2R. cbn [bpow radix_val radix2]. lra.
Qed.

(** [t = RN(h row_test)] is above the error of the pair by [2^-72 h], and at
    most [2^-62 h]; [|l| <= 2^-52 h]. *)
Lemma test_facts :
  forall f h l, pair_ok f h l ->
  is_finite (mul h DyadicAtan.row_test) = true /\
  175 / 128 * bpow radix2 (-64) * B2R h + bpow radix2 (-72) * B2R h
    <= B2R (mul h DyadicAtan.row_test) <= bpow radix2 (-62) * B2R h /\
  Rabs (B2R l) <= bpow radix2 (-52) * B2R h.
Proof.
intros f h l (Fh & Fl & Hrn & (Hh1 & Hh2) & Hf).
destruct row_test_correct as (Fc & Ec).
assert (P0 : 0 < B2R h) by (pose proof (bpow_gt_0 radix2 (-29)); lra).
assert (Hp : Rabs (B2R h * B2R DyadicAtan.row_test) <= bpow radix2 (-63) * B2R h)
  by (rewrite Ec; clear Hrn; close).
destruct (FastExpErr.mul_k h _ (bpow radix2 (-63) * B2R h) Fh Fc Hp) as (Ft & _ & Ht);
  [close |].
rewrite Ec in Ht. clear Hp.
split; [exact Ft |]. split; [clear Hrn; close |].
pose proof (FastExpErr.rn_err (B2R h + B2R l)) as Hr. rewrite <- Hrn in Hr.
replace (B2R h - (B2R h + B2R l)) with (- B2R l) in Hr by ring.
rewrite Rabs_Ropp in Hr.
pose proof (Rabs_triang (B2R h) (B2R l)) as T. rewrite (Rabs_pos_eq (B2R h)) in T by lra.
clear Hrn Hf Ht Ec. set (a := Rabs (B2R l)) in *. clearbody a.
set (q := Rabs (B2R h + B2R l)) in *. clearbody q. close.
Qed.

(** ** The nearest test *)

(** [h + RN(l - t) <= f <= h + RN(l + t)], so where both round to [r], so
    does [f], as [RN] is monotone: no case on the binade of [h], on a tie or
    on [l = 0]. *)
Theorem row_round_near_correct :
  forall f h l v, pair_ok f h l ->
  DyadicAtan.row_round_near h l = Some v -> near_round f v.
Proof.
intros f h l v Hp Hv.
destruct (test_facts f h l Hp) as (Ft & Ht & Hl).
destruct Hp as (Fh & Fl & _ & Hh & Hf).
unfold DyadicAtan.row_round_near in Hv. cbv zeta in Hv.
set (t := mul h DyadicAtan.row_test) in *.
destruct (FastExpErr.add_k l t (bpow radix2 (-51) * B2R h) Fl Ft) as (Fa & _ & Ha); [close .. |].
destruct (FastExpErr.sub_k l t (bpow radix2 (-51) * B2R h) Fl Ft) as (Fb & _ & Hb); [close .. |].
set (a := add l t) in *. set (b := sub l t) in *.
assert (HB : B2R h + B2R b <= f <= B2R h + B2R a) by (split; close).
destruct (FastExpErr.add_k h a 5 Fh Fa) as (Fr & Er & _); [close | lra |].
destruct (FastExpErr.add_k h b 5 Fh Fb) as (Fs & Es & _); [close | lra |].
destruct (eq (add h a) (add h b)) eqn:E; [| discriminate].
injection Hv as <-.
unfold eq in E. rewrite Beqb_correct in E by assumption.
revert E; case Req_bool_spec; [intros E _ | discriminate].
(* The two roundings enclose that of [f]. *)
assert (Hr : RN f = B2R (add h a)).
{ apply Rle_antisym.
  - rewrite Er. apply round_le; [typeclasses eauto .. | lra].
  - rewrite E, Es. apply round_le; [typeclasses eauto .. | lra]. }
assert (Hf0 : bpow radix2 (-30) <= f <= 5) by (split; close).
unfold near_round.
destruct (Rle_dec _ _) as [HO | _].
{ exfalso. rewrite Rabs_pos_eq in HO by (pose proof (bpow_gt_0 radix2 (-30)); lra).
  assert (5 < bpow radix2 1024 - bpow radix2 970) by (cbn [bpow radix_val radix2]; lra). lra. }
split; [exact Fr |]. split; [symmetry; exact Hr |].
intros _ H0. exfalso. rewrite <- Hr in H0.
assert (H1 : bpow radix2 (-30) <= RN f).
{ apply round_ge_generic; [typeclasses eauto .. | apply generic_format_bpow; cbn; lia | lra]. }
pose proof (bpow_gt_0 radix2 (-30)). lra.
Qed.

(** ** The directed test *)

(** [FastRound.bits_succ] asks for [h < 2], and the octants give up to 4. *)
Lemma bits_succ_4 :
  forall h, is_finite h = true -> 0 < B2R h <= 4 ->
  is_finite (from_bits (to_bits h + 1)) = true /\
  B2R (from_bits (to_bits h + 1)) = succ64 (B2R h).
Proof.
intros h Fh Hh.
destruct (to_bits_finite h Fh) as (c & Hc & Hb).
assert (Sh : Bsign h = false).
{ rewrite StepUp.Bsign_B2R by (assumption || lra). apply Rlt_bool_false. lra. }
destruct (from_bits_finite (Bsign h) c Hc) as (_ & _ & Hx).
rewrite <- Hb, from_to_bits, Sh in Hx. cbv beta iota in Hx.
rewrite Hb, Sh. cbn [sign_bit]. rewrite Z.add_0_l.
destruct (magnitude_bounds c (proj1 Hc)) as (_ & Hge).
assert (H2 : bpow radix2 3 <= bpow radix2 1023) by (apply bpow_le; lia).
change (bpow radix2 3) with 8 in H2.
assert (Hc2 : (c + 1 < 2047 * 2^52)%Z).
{ destruct (Z_lt_le_dec (c / 2^52) 2046) as [Hl|Hl]; [zlia|].
  exfalso.
  assert (H3 : bpow radix2 1023 <= bpow radix2 (c / 2^52 - 1023)) by (apply bpow_le; lia).
  specialize (Hge ltac:(lia)). lra. }
destruct (from_bits_finite false (c + 1)) as (F1 & _ & R1); [lia|].
cbn [sign_bit] in F1, R1. rewrite Z.add_0_l in F1, R1. cbv beta iota in R1.
split; [exact F1|].
rewrite R1, Hx. apply magnitude_succ. lia.
Qed.

(** [FastRound.low_bounds] for [h >= 2^-29]: [l] is at most half the gap
    to each neighbour of [h], and the gaps are at least [2^-53 h] above and
    [2^-54 h] below, also at a power of 2. *)
Lemma low_bounds_rel :
  forall h l : f64, B2R h = RN (B2R h + B2R l) -> bpow radix2 (-29) <= B2R h ->
  B2R l <= (succ64 (B2R h) - B2R h) / 2 /\
  - B2R l <= (B2R h - pred64 (B2R h)) / 2 /\
  bpow radix2 (-53) * B2R h <= succ64 (B2R h) - B2R h /\
  bpow radix2 (-54) * B2R h <= B2R h - pred64 (B2R h).
Proof.
intros h l Hrn Hh.
pose proof (bpow_gt_0 radix2 (-29)) as P0.
assert (Fx : G (B2R h)) by apply generic_format_B2R.
pose proof (round_N_pt radix2 fexp64 (fun z => negb (Z.even z)) (B2R h + B2R l)) as HN.
rewrite <- Hrn in HN. destruct HN as (_ & HN).
assert (Fs : G (succ64 (B2R h))) by (apply (generic_format_succ radix2 fexp64); exact Fx).
assert (Fp : G (pred64 (B2R h))) by (apply (generic_format_pred radix2 fexp64); exact Fx).
pose proof (HN _ Fs) as N1. pose proof (HN _ Fp) as N2.
pose proof (succ_gt_id radix2 fexp64 (B2R h) ltac:(lra)) as S1.
pose proof (pred_lt_id radix2 fexp64 (B2R h) ltac:(lra)) as P1.
split; [|split; [|split]].
- revert N1. unfold Rabs. destruct (Rcase_abs _); destruct (Rcase_abs _); intros; lra.
- revert N2. unfold Rabs. destruct (Rcase_abs _); destruct (Rcase_abs _); intros; lra.
- rewrite succ_eq_pos by lra.
  pose proof (ulp_FLT_gt radix2 (-1074) 53 (B2R h)) as U.
  rewrite Rabs_pos_eq in U by lra. change (- (53))%Z with (-53)%Z in U. lra.
- (* [h / 2 <= pred h], and the gap is the ulp of [pred h]. *)
  assert (E1 : bpow radix2 (-1) = / 2) by (cbn [bpow radix_val radix2]; lra).
  assert (B : bpow radix2 (-1022) <= bpow radix2 (-29) * / 2).
  { rewrite <- E1, <- bpow_plus. apply bpow_le. lia. }
  assert (Fd : G (B2R h * bpow radix2 (-1))).
  { apply SqrtSlow.format_scale; [exact Fx | |];
      rewrite ?E1, Rabs_pos_eq by lra; lra. }
  assert (Hd : B2R h * bpow radix2 (-1) <= pred64 (B2R h)).
  { apply (pred_ge_gt radix2 fexp64); [exact Fd | exact Fx | rewrite E1; lra]. }
  rewrite E1 in Hd.
  pose proof (pred_plus_ulp radix2 fexp64 (B2R h) ltac:(lra) Fx) as Hu.
  pose proof (ulp_FLT_gt radix2 (-1074) 53 (pred64 (B2R h))) as U.
  rewrite Rabs_pos_eq in U by lra. change (- (53))%Z with (-53)%Z in U.
  assert (E54 : bpow radix2 (-54) = / 2 * bpow radix2 (-53))
    by (rewrite <- E1, <- bpow_plus; reflexivity).
  assert (Hm : / 2 * B2R h * bpow radix2 (-53) <= pred64 (B2R h) * bpow radix2 (-53)).
  { apply Rmult_le_compat_r; [apply bpow_ge_0 | lra]. }
  rewrite E54. lra.
Qed.

(** Where [|l| > t], [f] is strictly between [h] and its neighbour on the side
    of [l]. *)
Theorem row_round_dir_correct :
  forall f h l up v, pair_ok f h l ->
  DyadicAtan.row_round_dir h l up = Some v -> rounds up f v.
Proof.
intros f h l up v Hp Hv.
destruct (test_facts f h l Hp) as (Ft & Ht & _).
destruct Hp as (Fh & Fl & Hrn & Hh & Hf).
destruct (low_bounds_rel h l Hrn (proj1 Hh)) as (U1 & U2 & Gs & Gp).
assert (Fx : G (B2R h)) by apply generic_format_B2R.
assert (P0 : 0 < B2R h) by (pose proof (bpow_gt_0 radix2 (-29)); lra).
clear Hrn.
unfold DyadicAtan.row_round_dir in Hv. set (t := mul h DyadicAtan.row_test) in *.
set (E := 175 / 128 * bpow radix2 (-64) * B2R h) in *.
assert (HE : 0 < E /\ E < bpow radix2 (-54) * B2R h / 2 /\
  bpow radix2 (-54) * B2R h <= bpow radix2 (-53) * B2R h /\ 0 < bpow radix2 (-72) * B2R h)
  by (unfold E; clear -P0; cbn [bpow radix_val radix2]; lra).
clearbody E. apply Rabs_le_inv in Hf.
destruct (dir_step_cases l t Ft ltac:(lra)) as [(A & B & C) | [(A & _ & B & C) | (A & _)]];
  rewrite A in Hv; [| | discriminate]; injection Hv as Hv; rewrite C in Hv.
- (* [l > t]: [h < f < succ h]. *)
  pose proof (gt_true l t Fl Ft B) as L1.
  destruct (bits_succ_4 h Fh ltac:(lra)) as (Fs & Rs).
  assert (Hb : B2R h < f < B2R (from_bits (to_bits h + 1))) by (rewrite Rs; lra).
  pose proof (DyExpRules.rnd_bracket _ _ up f Fh Fs Rs Hb) as H.
  subst v. destruct up; cbn [Z.b2z].
  + rewrite Z.sub_0_r. exact H.
  + rewrite Z.sub_0_r, Z.add_0_r, from_to_bits. exact H.
- (* [l < -t]: [pred h < f < h]. *)
  assert (Fo : is_finite (opp t) = true) by (unfold opp; rewrite is_finite_Bopp; exact Ft).
  pose proof (DyExpRules.lt_R l (opp t) Fl Fo B) as L1.
  unfold opp in L1. rewrite B2R_Bopp in L1.
  destruct (bits_pred h Fh P0) as (Fp & Rp).
  assert (Hs : B2R h = succ radix2 (SpecFloat.fexp 53 1024) (B2R (from_bits (to_bits h - 1)))).
  { change (SpecFloat.fexp 53 1024) with fexp64.
    rewrite Rp, (succ_pred radix2 fexp64) by exact Fx. reflexivity. }
  assert (Hb : B2R (from_bits (to_bits h - 1)) < f < B2R h) by (rewrite Rp; lra).
  pose proof (DyExpRules.rnd_bracket _ _ up f Fp Fh Hs Hb) as H.
  subst v. destruct up; cbn [Z.b2z].
  + rewrite Z.add_simpl_r, from_to_bits. exact H.
  + rewrite Z.add_0_r. exact H.
Qed.

(** ** The pair in every octant *)

(** Adding [k π/2], for [k = 1] or [2], as [FastAtanAsm.pio2_add_wide]
    does for [f = 1/2] or [1], but with the pair of the constant given. *)
Lemma row_add_correct :
  forall k (P Pl rh rl : f64), (k = 1 \/ k = 2) ->
  is_finite P = true -> is_finite Pl = true ->
  B2R P = k * (884279719003555 / 562949953421312) ->
  Rabs (B2R Pl) <= bpow radix2 (-52) ->
  Rabs (B2R P + B2R Pl - k * (PI / 2)) <= bpow radix2 (-106) ->
  is_finite rh = true -> is_finite rl = true ->
  Rabs (B2R rh) <= 81 / 100 -> Rabs (B2R rl) <= bpow radix2 (-53) ->
  let '(s, s0) := Fast.fast_two_sum P rh in
  let '(h, l) := Fast.fast_two_sum s (add (add s0 Pl) rl) in
  is_finite h = true /\ is_finite l = true /\ B2R h = RN (B2R h + B2R l) /\
  Rabs (B2R h + B2R l - (k * (PI / 2) + (B2R rh + B2R rl))) <= bpow radix2 (-101).
Proof.
intros k P Pl rh rl Hk FP FPl EP HPl HPi Frh Frl Hrh Hrl.
cbv beta iota zeta delta [Fast.fast_two_sum].
assert (HP : 3 / 2 <= B2R P <= 16 / 5) by (destruct Hk; subst k; lra).
destruct (FastExpErr.add_k P rh 5 FP Frh) as (Fs & Es & Hs); [clear HPi; close | lra |].
set (s := add P rh) in *.
destruct (CancelLanes.fast_two_sum P rh s FP Frh) as (Fs0 & Es0); [| exact Fs | exact Es |].
{ rewrite (Rabs_pos_eq (B2R P)) by lra. lra. }
set (s0 := add rh (sub P s)) in *.
destruct (FastExpErr.add_k s0 Pl (8 * bpow radix2 (-53)) Fs0 FPl) as (Fa1 & _ & Ha1);
  [clear HPi; close | close |].
set (a1 := add s0 Pl) in *.
destruct (FastExpErr.add_k a1 rl (10 * bpow radix2 (-53)) Fa1 Frl) as (Fv & _ & Hv);
  [clear HPi; close | close |].
set (v := add a1 rl) in *.
destruct (FastExpErr.add_k s v 6 Fs Fv) as (Fh & Eh & _); [clear HPi; close | lra |].
set (h := add s v) in *.
destruct (CancelLanes.fast_two_sum s v h Fs Fv) as (Fl & El); [| exact Fh | exact Eh |].
{ rewrite (Rabs_pos_eq (B2R s)) by (clear HPi; close). clear HPi. close. }
rewrite El.
split; [exact Fh |]. split; [exact Fl |].
split; [replace (B2R h + (B2R s + B2R v - B2R h)) with (B2R s + B2R v) by ring; exact Eh |].
clear Es Eh El Hk EP HP.
set (q := k * (PI / 2)) in *. clearbody q.
close.
Qed.

(** The entry of [ROW_BASE] that [row_octant] adds. *)
Lemma row_base_nth :
  forall swap neg,
  nth (Z.to_nat (Z.b2z swap + 2 * Z.b2z neg)) DyadicAtan.ROW_BASE (0, 0)%Z =
  if swap then DyadicAtan.PIO2
  else if neg then (0x400921fb54442d18, 0x3ca1a62633145c07)%Z else (0, 0)%Z.
Proof. intros [|] [|]; reflexivity. Qed.

(** The third entry of [ROW_BASE] is 2 [PIO2]. *)
Lemma row_pi_correct :
  let P := from_bits 0x400921fb54442d18 in
  let Pl := from_bits 0x3ca1a62633145c07 in
  is_finite P = true /\ is_finite Pl = true /\
  B2R P = 2 * (884279719003555 / 562949953421312) /\
  Rabs (B2R Pl) <= bpow radix2 (-52) /\
  Rabs (B2R P + B2R Pl - 2 * (PI / 2)) <= bpow radix2 (-106).
Proof.
cbv zeta.
destruct fast_pio2_correct as (_ & _ & E & Hl & Hp).
assert (E1 : B2R (from_bits 0x400921fb54442d18) = 2 * (884279719003555 / 562949953421312)).
{ lit_B2R. cbn [bpow radix_val radix2]. lra. }
assert (E2 : B2R (from_bits 0x3ca1a62633145c07) = 2 * B2R (from_bits (snd DyadicAtan.PIO2))).
{ assert (E3 : B2R (from_bits (snd DyadicAtan.PIO2)) = IZR 4967757600021511 * bpow radix2 (-106)).
  { cbn [snd DyadicAtan.PIO2]. lit_B2R. reflexivity. }
  rewrite E3. lit_B2R. cbn [bpow radix_val radix2]. lra. }
rewrite E in Hp.
split; [vm_compute; reflexivity |]. split; [vm_compute; reflexivity |].
split; [exact E1 |]. rewrite E1, E2.
set (x := B2R (from_bits (snd DyadicAtan.PIO2))) in *. clearbody x. clear E E1 E2.
split; close.
Qed.

(** The end of the three octants that add: [E] is the error of [rh + rl]. *)
Lemma pair_ok_big :
  forall f E h l, is_finite h = true -> is_finite l = true -> B2R h = RN (B2R h + B2R l) ->
  77 / 100 <= f <= 16 / 5 -> 0 <= E <= 2 * bpow radix2 (-64) ->
  Rabs (f - (B2R h + B2R l)) <= E + bpow radix2 (-101) ->
  E + bpow radix2 (-100) <= 175 / 128 * bpow radix2 (-64) * f ->
  pair_ok f h l.
Proof.
intros f E h l Fh Fl Hrn Hf HE He H.
pose proof (FastExpErr.rn_err (B2R h + B2R l)) as Hr. rewrite <- Hrn in Hr.
assert (Hp : 0 < B2R h + B2R l) by (clear Hr Hrn H; close).
rewrite (Rabs_pos_eq (B2R h + B2R l)) in Hr by lra.
split; [exact Fh |]. split; [exact Fl |]. split; [exact Hrn |]. clear Hrn.
split; [split; close | close].
Qed.

(** The pair [(h, l)] of [row_octant]: within [175/128 2^-64 h] of the
    octant's value. The largest error is that of [π/2 - v], [21/16 v / (π/2
    - v) <= 1.3623] at [v = 4/5], in units of [2^-64 h]. *)
Theorem row_octant_correct :
  forall swap neg rh rl v h l,
  is_finite rh = true -> is_finite rl = true -> B2R rh = RN (B2R rh + B2R rl) ->
  bpow radix2 (-28) <= v <= 4 / 5 ->
  Rabs (B2R rh + B2R rl - v) <= row_err * v ->
  DyadicAtan.row_octant swap neg rh rl = (h, l) ->
  pair_ok (oct_val swap neg v) h l.
Proof.
intros swap neg rh rl v h l Frh Frl Hrn (Hv1 & Hv2) Hz E.
pose proof (bpow_gt_0 radix2 (-28)) as P28.
(* [|rl| <= 2^-53 |rh + rl| + 2^-1075]. *)
pose proof (FastExpErr.rn_err (B2R rh + B2R rl)) as Hr. rewrite <- Hrn in Hr.
replace (B2R rh - (B2R rh + B2R rl)) with (- B2R rl) in Hr by ring.
rewrite Rabs_Ropp in Hr.
unfold row_err in Hz.
assert (Hz1 : 0 < B2R rh + B2R rl) by (clear Hr Hrn; close).
rewrite (Rabs_pos_eq (B2R rh + B2R rl)) in Hr by lra.
assert (Hrl : Rabs (B2R rl) <= bpow radix2 (-53)) by (clear Hrn; close).
assert (Hrh : Rabs (B2R rh) <= 81 / 100) by (clear Hrn; close).
destruct fast_pio2_correct as (FP & FPl & EP & HPl & HPi).
assert (HPl' : Rabs (B2R (from_bits (snd DyadicAtan.PIO2))) <= bpow radix2 (-52))
  by (apply Rle_trans with (1 := HPl); apply bpow_le; lia).
assert (HPi' : Rabs (B2R (from_bits (fst DyadicAtan.PIO2)) +
  B2R (from_bits (snd DyadicAtan.PIO2)) - 1 * (PI / 2)) <= bpow radix2 (-106)).
{ rewrite Rmult_1_l. apply Rle_trans with (1 := HPi). apply bpow_le. lia. }
assert (EP' : B2R (from_bits (fst DyadicAtan.PIO2)) = 1 * (884279719003555 / 562949953421312))
  by (rewrite Rmult_1_l; exact EP).
assert (HB : 157 / 100 <= PI / 2 <= 158 / 100) by (rewrite EP in HPi; clear -HPl HPi; close).
destruct row_pi_correct as (FQ & FQl & EQ & HQl & HQi).
assert (Fo : is_finite (opp rh) = true) by (unfold opp; rewrite is_finite_Bopp; exact Frh).
assert (Fol : is_finite (opp rl) = true) by (unfold opp; rewrite is_finite_Bopp; exact Frl).
assert (Eo : B2R (opp rh) = - B2R rh) by (unfold opp; apply B2R_Bopp).
assert (Eol : B2R (opp rl) = - B2R rl) by (unfold opp; apply B2R_Bopp).
unfold DyadicAtan.row_octant in E.
rewrite row_base_nth in E.
destruct swap, neg; cbn [xorb DyadicAtan.PIO2] in E; unfold oct_val.
- (* [π/2 + v]. *)
  pose proof (row_add_correct 1 _ _ rh rl (or_introl eq_refl) FP FPl EP' HPl' HPi' Frh Frl
    Hrh Hrl) as H.
  cbn [fst snd DyadicAtan.PIO2] in H. revert E H.
  destruct (Fast.fast_two_sum _ rh) as (s, s0).
  destruct (Fast.fast_two_sum s _) as (h', l'). intros E (Fh & Fl & Hh & He).
  injection E as <- <-. clear Hrn HPi HPi' HQi Hr.
  apply (pair_ok_big _ (21 / 16 * bpow radix2 (-64) * v)); try assumption;
    [lra | split; close | clear Hh; close | close].
- (* [π/2 - v]: the largest error. *)
  pose proof (row_add_correct 1 _ _ (opp rh) (opp rl) (or_introl eq_refl) FP FPl EP' HPl' HPi'
    Fo Fol ltac:(rewrite Eo, Rabs_Ropp; exact Hrh) ltac:(rewrite Eol, Rabs_Ropp; exact Hrl)) as H.
  rewrite Eo, Eol in H.
  cbn [fst snd DyadicAtan.PIO2] in H. revert E H.
  destruct (Fast.fast_two_sum _ (opp rh)) as (s, s0).
  destruct (Fast.fast_two_sum s _) as (h', l'). intros E (Fh & Fl & Hh & He).
  injection E as <- <-. clear Hrn HPi HPi' HQi Hr.
  apply (pair_ok_big _ (21 / 16 * bpow radix2 (-64) * v)); try assumption;
    [lra | split; close | clear Hh; close | close].
- (* [π - v]. *)
  pose proof (row_add_correct 2 _ _ (opp rh) (opp rl) (or_intror eq_refl) FQ FQl EQ HQl HQi
    Fo Fol ltac:(rewrite Eo, Rabs_Ropp; exact Hrh) ltac:(rewrite Eol, Rabs_Ropp; exact Hrl)) as H.
  rewrite Eo, Eol in H. revert E H.
  destruct (Fast.fast_two_sum _ (opp rh)) as (s, s0).
  destruct (Fast.fast_two_sum s _) as (h', l'). intros E (Fh & Fl & Hh & He).
  injection E as <- <-. clear Hrn HPi HPi' HQi Hr.
  apply (pair_ok_big _ (21 / 16 * bpow radix2 (-64) * v)); try assumption;
    [lra | split; close | clear Hh; close | close].
- (* [v] itself: [0 + rh] and the sums with 0 are exact, and [h = rh], [l =
     rl]. *)
  clear FP FPl EP HPl HPi HPl' HPi' EP' HB FQ FQl EQ HQl HQi Fo Fol Eo Eol.
  revert E. cbv beta iota zeta delta [Fast.fast_two_sum].
  assert (Z0 : is_finite (from_bits 0) = true /\ B2R (from_bits 0) = 0)
    by (split; vm_compute; reflexivity).
  destruct Z0 as (F0 & E0). set (z := from_bits 0) in *. clearbody z.
  assert (Gh : RN (B2R rh) = B2R rh)
    by (apply round_generic; [typeclasses eauto | apply generic_format_B2R]).
  assert (Gl : RN (B2R rl) = B2R rl)
    by (apply round_generic; [typeclasses eauto | apply generic_format_B2R]).
  assert (G0 : RN 0 = 0) by (apply round_0; typeclasses eauto).
  destruct (FastExpErr.add_k z rh 1 F0 Frh) as (Fs & Es & _); [rewrite E0, Rplus_0_l; lra | lra |].
  rewrite E0, Rplus_0_l, Gh in Es. set (s := add z rh) in *. clearbody s.
  destruct (FastExpErr.sub_k z s 1 F0 Fs) as (Fd & Ed & _);
    [rewrite E0, Es, Rminus_0_l, Rabs_Ropp; lra | lra |].
  rewrite E0, Es, Rminus_0_l, round_NE_opp, Gh in Ed. set (d := sub z s) in *. clearbody d.
  destruct (FastExpErr.add_k rh d 1 Frh Fd) as (Fe & Ee & _);
    [rewrite Ed, Rplus_opp_r, Rabs_R0; lra | lra |].
  rewrite Ed, Rplus_opp_r, G0 in Ee. set (e := add rh d) in *. clearbody e.
  destruct (FastExpErr.add_k e z 1 Fe F0) as (Fg & Eg & _);
    [rewrite Ee, E0, Rplus_0_l, Rabs_R0; lra | lra |].
  rewrite Ee, E0, Rplus_0_l, G0 in Eg. set (g := add e z) in *. clearbody g.
  destruct (FastExpErr.add_k g rl 1 Fg Frl) as (Fv & Ev & _);
    [rewrite Eg, Rplus_0_l; clear Hrn; close | lra |].
  rewrite Eg, Rplus_0_l, Gl in Ev. set (w := add g rl) in *. clearbody w.
  destruct (FastExpErr.add_k s w 1 Fs Fv) as (Fh & Eh & _);
    [rewrite Es, Ev; clear Hrn; close | lra |].
  destruct (CancelLanes.fast_two_sum s w (add s w) Fs Fv) as (Fl & El); [| exact Fh | exact Eh |].
  { rewrite Es, Ev, (Rabs_pos_eq (B2R rh)); clear Hrn; close. }
  rewrite Es, Ev in Eh, El. rewrite <- Hrn in Eh. rewrite Eh in El.
  replace (B2R rh + B2R rl - B2R rh) with (B2R rl) in El by ring.
  intros E. injection E as <- <-. unfold pair_ok. rewrite Eh, El.
  split; [exact Fh |]. split; [exact Fl |]. split; [exact Hrn |]. clear Hrn.
  split; [split; close | close].
Qed.

(** ** The sign of [y] *)

(** The two tests with the direction and the negation taken from the sign
    of [y], as in [fast_atan2_dir0] and [fast_atan2_near0]:
    [Fast.xor_sign r y] negates [r] where the sign bit of [y] is set
    ([Encoding.xor_sign_eq]), which is where [y < 0], as [y] is finite and
    not 0 ([Encoding.Bsign_lt_zero]). *)
Lemma row_signed_dir :
  forall f h l (y : f64) up v,
  is_finite y = true -> B2R y <> 0 -> pair_ok f h l ->
  match DyadicAtan.row_round_dir h l (xorb up (lt y zero)) with
  | Some r => Some (Fast.xor_sign r y)
  | None => None
  end = Some v ->
  rounds up (if lt y zero then - f else f) v.
Proof.
intros f h l y up v Fy Hy Hp H.
destruct (DyadicAtan.row_round_dir h l (xorb up (lt y zero))) as [r |] eqn:E; [| discriminate H].
injection H as <-.
pose proof (row_round_dir_correct f h l _ r Hp E) as Hr.
rewrite Encoding.xor_sign_eq, (Encoding.Bsign_lt_zero y Fy Hy).
destruct (lt y zero).
- rewrite Bool.xorb_true_r in Hr. apply DyPown.rounds_odd. rewrite Ropp_involutive. exact Hr.
- rewrite Bool.xorb_false_r in Hr. exact Hr.
Qed.

Lemma row_signed_near :
  forall f h l (y : f64) v,
  is_finite y = true -> B2R y <> 0 -> pair_ok f h l ->
  match DyadicAtan.row_round_near h l with
  | Some r => Some (Fast.xor_sign r y)
  | None => None
  end = Some v ->
  near_round (if lt y zero then - f else f) v.
Proof.
intros f h l y v Fy Hy Hp H.
destruct (DyadicAtan.row_round_near h l) as [r |] eqn:E; [| discriminate H].
injection H as <-.
pose proof (row_round_near_correct f h l r Hp E) as Hr.
rewrite Encoding.xor_sign_eq, (Encoding.Bsign_lt_zero y Fy Hy).
destruct (lt y zero); [exact (NearCells.near_opp f r Hr) | exact Hr].
Qed.
