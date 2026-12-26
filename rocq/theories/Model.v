(** * A model of the parts of the Rust code that are proved here

    Each definition in [Generic] transcribes the function of the same name
    in [src/simd/generic.rs], line by line, so that the two can be compared
    side by side. The section on intervals at the end, with the one on
    MPFR before it, does the same for the operations of intervals and
    decorated intervals that it lists, the elementary functions among
    them, with the parts of the Rust code outside [generic.rs] that they
    use, for each place in [src/interval.rs],
    [src/interval/dec_interval.rs], [src/constants.rs], [src/set_op.rs]
    and [src/bytes.rs] that makes a [DecInterval], for each place in those
    files and in [src/parse.rs] that makes an [Interval] other than by an
    operation that is not proved here, for the step of the grammar of
    [src/parse.rs] that decorates an interval literal, and for the
    functions of [src/format/digits.rs] that round the bounds that
    [src/format.rs] prints to their digits. The sections [Limbs], [NatLimbs]
    and [Dyadic] do the same for the loops on limbs of [src/limbs.rs], for
    the operations of [Nat] in [src/nat.rs] that those functions of
    [src/parse.rs] and [src/format/digits.rs] call, and for the dyadic
    kernel of [src/dyadic.rs]. The sections [DyadicConsts], [Fast], [Wide],
    [DyadicExp], [DyadicLog], [DyadicAtan] and [DyadicTrig] do the same for
    the tables and functions of [src/dyadic/consts.rs] that give the
    kernel ln 2, ln 10 and π, for the rounding tests of the fast paths in
    [src/dyadic/fast.rs], for the wide integer products of the accurate
    phases in [src/dyadic/wide.rs], and for the kernel's exponential and
    hyperbolic functions in [src/dyadic/exp.rs], with the tables of its fast path in
    [src/dyadic/exp/tables.rs], logarithms and inverse hyperbolic functions in
    [src/dyadic/log.rs], inverse trigonometric functions in
    [src/dyadic/atan.rs] and trigonometric functions in
    [src/dyadic/trig.rs]. This file has to be checked against the Rust
    code, and so do the headers of [ComCommon.v] and [Valid.v], which argue
    from the Rust code that the library makes every [DecInterval] and every
    [Interval] at the places and by the operations transcribed here.
    [Ieee1788.v] and [Elementary.v] are the only files that have to be
    checked against IEEE 1788, [Mpfr.v] has to be checked against the MPFR
    manual, and [Contract.v] has to be checked by reading too: it states
    what the theorems stated for a record [p : point], such as
    [exp_correct_point], assume of its fields. The other files prove
    properties of the definitions in this file, [Ieee1788.v],
    [Elementary.v], [Mpfr.v] and [Contract.v].

    Rust's [f64] is Flocq's IEEE 754 binary64 type, and its [+], [-], [*]
    and [/] are Flocq's [Bplus], [Bminus], [Bmult] and [Bdiv] rounded to
    nearest, ties to even, which is the default rounding mode that
    [generic.rs] relies on. [f64::mul_add] and [f64::sqrt] are Flocq's
    [Bfma] and [Bsqrt] in the same mode, [f64::floor], [f64::ceil],
    [f64::round] and [f64::trunc] are Flocq's [Bnearbyint] toward -inf,
    toward +inf, to nearest with ties away from zero, and toward zero, and
    [f64::abs] is Flocq's [Babs]. Flocq has no remainder, so [%] of [f64]s
    is [frem] below. A const generic parameter, such as [FMA], is an
    ordinary argument. The functions of the dyadic kernel on the way from
    its entries to [two_prod_err], in the sections from [Fast] to
    [DyadicRoot], take a const generic [FMA] and pass it on, and the
    signatures in the comments of those sections leave it out. Unless its
    comment says otherwise, a definition there with an argument [fma]
    takes it for [FMA], and one without, of a function that takes [FMA],
    transcribes it with [false] for [FMA], as the section [Driver] of
    [DyadicExp] explains.

    NaN payloads and signs are not modelled: all NaNs are the same value, so
    [opp] keeps a NaN as it is where Rust's unary [-] flips its sign bit,
    and [to_bits] gives every NaN the bits of one of them. The functions
    modelled here only look at the exponent field of a NaN, which is all
    ones for every NaN, except [add_odd]. It reads the lowest bit of [s],
    which for a NaN is part of the payload, and returns a NaN for a NaN [s]
    whatever that bit is: [e] is then NaN too, so [b + 1] is taken, and
    adding 1 to an even pattern changes only its lowest bit.

    Integers are [Z]. In the slow path, every integer operation that panics
    in a debug build when its result does not fit its type returns [None]
    then, and so does a shift by a negative amount or by at least the width
    of the type. A release build would wrap around instead, so a theorem
    that a function returns [Some] covers both kinds of build. A division
    by zero, which panics in both, returns [None] too. Shifting bits out to
    the left does not panic in Rust, so [shl] drops them. Arithmetic on the
    fields of a bit pattern, in [exponent] and [decompose], cannot overflow
    and is not checked.

    Rocq functions must terminate, so a Rust function that calls itself,
    [sqrt1_rd_impl] and [sqrt1_ru_impl], takes the number of nested calls
    it may make, and returns [None] if it would make more. If it returns
    [Some r] for any number, the Rust function returns [r]. A loop whose
    number of steps no slice bounds, such as the [while] of [knuth_step],
    takes fuel in the same way. *)

From Stdlib Require Import ZArith Rdefinitions List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Flocq Require IEEE754.Binary IEEE754.Bits.
From Fushimi Require ModelTrigTable.
From Fushimi Require ModelAsinTable.
From Fushimi Require ModelAccAtanTable.
From Fushimi Require ModelAtanRowTable.
From Fushimi Require ModelPowTable.

Open Scope Z_scope.
Open Scope bool_scope.
Open Scope list_scope.

#[global] Instance prec_gt_0_53 : Prec_gt_0 53 := eq_refl.
#[global] Instance prec_lt_emax_53_1024 : Prec_lt_emax 53 1024 := eq_refl.

(** [f64], with 53 bits of precision (including the implicit bit) and
    the infinities at exponent 1024. *)
Definition f64 := binary_float 53 1024.

(** [x + y] and [x - y]. *)
Definition add (x y : f64) : f64 := Bplus mode_NE x y.
Definition sub (x y : f64) : f64 := Bminus mode_NE x y.

(** [x > y] and [x < y], which are false if either is NaN. *)
Definition gt (x y : f64) : bool := Bltb y x.
Definition lt (x y : f64) : bool := Bltb x y.

(** [x >= y] and [x <= y], which are false if either is NaN, and true for
    [0.0 >= -0.0] and [0.0 <= -0.0]. *)
Definition ge (x y : f64) : bool := Bleb y x.
Definition le (x y : f64) : bool := Bleb x y.

(** [x == y], which is false if either is NaN, and true for [0.0 == -0.0]. *)
Definition eq (x y : f64) : bool := Beqb x y.

(** [x * y] and [-x]. *)
Definition mul (x y : f64) : f64 := Bmult mode_NE x y.
Definition opp (x : f64) : f64 := Bopp x.

(** [x.mul_add(y, z)], i.e. [x * y + z] with a single rounding to nearest,
    ties to even. *)
Definition mul_add (x y z : f64) : f64 := Bfma mode_NE x y z.

(** [x / y]. *)
Definition div (x y : f64) : f64 := Bdiv mode_NE x y.

(** [x.sqrt()]. Not [sqrt], which is the square root of a real in Stdlib. *)
Definition fsqrt (x : f64) : f64 := Bsqrt mode_NE x.

(** [x.floor()] and [x.ceil()]: [x] rounded to an integer toward -inf and
    toward +inf, IEEE 754's roundToIntegralTowardNegative and
    roundToIntegralTowardPositive. A zero result has the sign of [x]. *)
Definition ffloor (x : f64) : f64 := Bnearbyint mode_DN x.
Definition fceil (x : f64) : f64 := Bnearbyint mode_UP x.

(** [x.round()] and [x.trunc()]: [x] rounded to the nearest integer with
    ties away from zero, and toward zero, IEEE 754's
    roundToIntegralTiesToAway and roundToIntegralTowardZero. A zero result
    has the sign of [x]. *)
Definition fround (x : f64) : f64 := Bnearbyint mode_NA x.
Definition ftrunc (x : f64) : f64 := Bnearbyint mode_ZR x.

(** [x.abs()], which clears the sign bit. *)
Definition fabs (x : f64) : f64 := Babs x.

(** [x.copysign(y)]: [x] with the sign bit of [y]. The model has no sign
    for a NaN [y] and takes it as positive, which is right only for some
    NaNs; [round_ties_even1] and [DyadicAtan], the only callers, never
    pass a NaN [y]. *)
Definition copysign (x y : f64) : f64 :=
  if Bool.eqb (Bsign x) (Bsign y) then x else opp x.

(** [0.0]. *)
Definition zero : f64 := B754_zero false.

(** [k as f64] for a [u64] [k], which rounds to nearest, ties to even. *)
Definition of_u64 (k : Z) : f64 :=
  binary_normalize 53 1024 _ _ mode_NE k 0 false.

(** [x % y], which is C's [fmod] (LLVM's [frem]): [x - n * y] for [n] the
    integer [x / y] rounded toward zero, computed exactly, as that value is
    always an [f64]. It has the sign of [x], also when it is zero; it is NaN
    if [x] is NaN or an infinity or [y] is NaN or a zero, and [x] if [x] is
    finite and [y] an infinity. For finite [x] and [y], [Z.rem] takes the
    remainder of the significands brought to the smaller exponent [e]; it
    has the sign of the dividend, and [y]'s sign does not matter. *)
Definition frem (x y : f64) : f64 :=
  match x, y with
  | B754_nan, _ | _, B754_nan | B754_infinity _, _ | _, B754_zero _ => B754_nan
  | B754_zero s, _ => B754_zero s
  | B754_finite _ _ _ _, B754_infinity _ => x
  | B754_finite sx mx ex _, B754_finite _ my ey _ =>
      let e := Z.min ex ey in
      let r := Z.rem (cond_Zopp sx (Zpos mx) * 2 ^ (ex - e)) (Zpos my * 2 ^ (ey - e)) in
      binary_normalize 53 1024 _ _ mode_NE r e sx
  end.

(** [x.rem_euclid(y)] of [f64], which the standard library defines as
    [let r = x % y; if r < 0.0 { r + y.abs() } else { r }]. *)
Definition rem_euclid (x y : f64) : f64 :=
  let r := frem x y in
  if lt r zero then add r (fabs y) else r.

(** [x.to_bits()] and [f64::from_bits(b)]. The bit patterns are integers
    instead of [u64], so an addition to one cannot wrap around;
    [Encoding.step_up_no_wrap] shows that those in [step_up] stay in range
    anyway for finite floats, and [Encoding.step_up_if_no_wrap] that those in
    [step_up_if] do for every float. *)
Definition to_bits (x : f64) : Z :=
  Bits.bits_of_b64 (Binary.BSN2B 53 1024 Bits.default_nan_pl64 x).
Definition from_bits (b : Z) : f64 := Binary.B2BSN 53 1024 (Bits.b64_of_bits b).

(** [f64::INFINITY] and [f64::MIN], i.e. [-MAX]. *)
Definition infinity : f64 := from_bits 0x7ff0000000000000.
Definition min_f64 : f64 := from_bits 0xffefffffffffffff.

(** [0.5]. *)
Definition half : f64 := from_bits 0x3fe0000000000000.

(** ** Integers *)

Notation "'let*' p ':=' e1 'in' e2" :=
  (match e1 with Some p => e2 | None => None end)
  (at level 200, p pattern, e1 at level 100, right associativity).

(** The result [z] of an arithmetic operation on unsigned or signed
    integers of [w] bits (e.g. [u128] or [i32]), unless it overflows. *)
Definition checked_u (w z : Z) : option Z :=
  if (0 <=? z) && (z <? 2^w) then Some z else None.
Definition checked_i (w z : Z) : option Z :=
  if (- 2^(w - 1) <=? z) && (z <? 2^(w - 1)) then Some z else None.

(** [a << s] and [a >> s] for an unsigned integer [a] of [w] bits. *)
Definition shl (w a s : Z) : option Z :=
  if (0 <=? s) && (s <? w) then Some (Z.shiftl a s mod 2^w) else None.
Definition shr (w a s : Z) : option Z :=
  if (0 <=? s) && (s <? w) then Some (Z.shiftr a s) else None.

(** [a.leading_zeros()] for an unsigned integer [a] of [w] bits. *)
Definition leading_zeros (w a : Z) : Z :=
  if a =? 0 then w else w - 1 - Z.log2 a.

(** [a.trailing_zeros()] for an unsigned integer [a] of [w] bits, where
    [Z.land a (- a)] is the lowest bit of [a] that is set. *)
Definition trailing_zeros (w a : Z) : Z :=
  if a =? 0 then w else Z.log2 (Z.land a (- a)).

(** [a.ilog10()] for an unsigned integer [a], which panics for [a = 0]:
    the largest [k] with [10 ^ k <= a], one less than the number of
    decimal digits of [a], [Zdigits radix10 a]. *)
Definition radix10 : radix := Build_radix 10 eq_refl.
Definition ilog10 (a : Z) : option Z :=
  if a =? 0 then None else Some (Zdigits radix10 a - 1).

(** [a / b] and [a % b] for unsigned integers [a] and [b]. The quotient
    rounds toward zero, which for [a, b >= 0] is the floor that [Z.div]
    computes. *)
Definition div_u (a b : Z) : option Z := if b =? 0 then None else Some (a / b).
Definition rem_u (a b : Z) : option Z := if b =? 0 then None else Some (a mod b).

Module Generic.

(** [fn exponent(x: f64) -> i32] *)
Definition exponent (x : f64) : Z :=
  Z.land (Z.shiftr (to_bits x) 52) 0x7ff - 1023.

(** [fn step_up(x: f64) -> f64] *)
Definition step_up (x : f64) : f64 :=
  let b := to_bits x in
  from_bits (if gt x zero then b + 1 else if lt x zero then b - 1 else 1).

(** [fn step_up_if(x: f64, up: bool) -> f64]. [up as u64] is 1 or 0, and
    [b >> 63] of a [u64] is [Z.shiftr] of a nonnegative integer. *)
Definition step_up_if (x : f64) (up : bool) : f64 :=
  let b := to_bits x in
  let u := if up then 1 else 0 in
  from_bits (b - 2 * Z.land u (Z.shiftr b 63) + u).

(** [fn step_down(x: f64) -> f64] *)
Definition step_down (x : f64) : f64 := opp (step_up (opp x)).

(** [fn two_sum_err(x: f64, y: f64, s: f64) -> f64] *)
Definition two_sum_err (x y s : f64) : f64 :=
  let a := sub s y in
  let b := sub s a in
  add (sub x a) (sub y b).

(** [fn split(x: f64) -> (f64, f64)] *)
Definition split (x : f64) : f64 * f64 :=
  (* [const C: f64 = 134217729.0], i.e. [2^27 + 1], which [of_u64] rounds
     to nearest as the literal is. *)
  let c := of_u64 134217729 in
  let t := mul c x in
  let hi := sub t (sub t x) in
  (hi, sub x hi).

(** [fn two_prod_err<const FMA: bool>(x: f64, y: f64, p: f64) -> f64] *)
Definition two_prod_err (fma : bool) (x y p : f64) : f64 :=
  if fma then mul_add x y (opp p)
  else
    let '(xh, xl) := split x in
    let '(yh, yl) := split y in
    add (add (add (sub (mul xh yh) p) (mul xh yl)) (mul xl yh)) (mul xl yl).

(** [fn two_prod_is_exact<const FMA: bool>(x: f64, y: f64, p: f64) -> bool] *)
Definition two_prod_is_exact (fma : bool) (x y p : f64) : bool :=
  let ep := exponent p in
  if fma then (-968 <=? ep) && (ep <=? 1023)
  else
    (-968 <=? ep) && (ep <=? 1022)
    && (exponent x <=? 995) && (exponent y <=? 995).

(** [fn is_finite(x: f64) -> bool] *)
Definition is_finite (x : f64) : bool := exponent x <? 1024.

(** [fn add_odd(x: f64, y: f64) -> f64] *)
Definition add_odd (x y : f64) : f64 :=
  let s := add x y in
  let e := two_sum_err x y s in
  (* [e != 0.0], which is true if [e] is NaN. *)
  if negb (eq e zero) && (Z.land (to_bits s) 1 =? 0) then
    let b := to_bits s in
    (* [(e > 0.0) == (s > 0.0)] *)
    let toward_larger_magnitude := Bool.eqb (gt e zero) (gt s zero) in
    from_bits (if toward_larger_magnitude then b + 1 else b - 1)
  else s.

(** [pub(super) fn mul_add1_rn_emulated(u1: f64, u2: f64, c: f64) -> f64] *)
Definition mul_add1_rn_emulated (u1 u2 c : f64) : f64 :=
  let t1 := add c u1 in
  let t2 := two_sum_err c u1 t1 in
  add t1 (add_odd t2 u2).

(** [fn add1_ru_fast(x: f64, y: f64) -> (f64, bool)] *)
Definition add1_ru_fast (x y : f64) : f64 * bool :=
  let s := add x y in
  let e := two_sum_err x y s in
  let finite := is_finite x && is_finite y in
  let ok :=
    negb finite
    || ((exponent x <=? 1022) && (exponent y <=? 1022) && is_finite s) in
  let r := if finite && gt e zero then step_up s else s in
  (r, ok).

(** [fn mul1_ru_fast<const FMA: bool>(x: f64, y: f64) -> (f64, bool)] *)
Definition mul1_ru_fast (fma : bool) (x y : f64) : f64 * bool :=
  let p := mul x y in
  let e := two_prod_err fma x y p in
  let special := negb (is_finite x && is_finite y) || eq x zero || eq y zero in
  let ok := special || two_prod_is_exact fma x y p in
  let r :=
    if negb fma then step_up_if p (negb special && gt e zero)
    else if negb special && gt e zero then step_up p else p in
  (r, ok).

(** [fn div1_ru_fast<const FMA: bool>(x: f64, y: f64) -> (f64, bool)] *)
Definition div1_ru_fast (fma : bool) (x y : f64) : f64 * bool :=
  let q := div x y in
  let special := negb (is_finite x && is_finite y) || eq x zero || eq y zero in
  let exact :=
    (-1022 <=? exponent q) && (exponent q <=? 1023) && (-967 <=? exponent x) in
  let '(r, ok) :=
    if fma then (mul_add (opp q) y x, special || exact)
    else
      let p := mul q y in
      let dekker :=
        (exponent q <=? 995) && (exponent y <=? 995) && (exponent x <=? 1021) in
      (sub (sub x p) (two_prod_err false q y p), special || (exact && dekker)) in
  (* [r != 0.0 && (r > 0.0) == (y > 0.0)] *)
  let up := negb (eq r zero) && Bool.eqb (gt r zero) (gt y zero) in
  let res := if negb special && up then step_up q else q in
  (res, ok).

(** [fn mul_add1_special(a: f64, b: f64, c: f64) -> f64], which comes after
    the fast paths in [generic.rs], but has to be defined before its use in
    [mul_add1_ru_fast] here. *)
Definition mul_add1_special (a b c : f64) : f64 :=
  if is_finite a && is_finite b && negb (is_finite c) then c
  else add (mul a b) c.

(** [fn mul_add1_ru_fast<const FMA: bool>(a: f64, b: f64, c: f64) -> (f64, bool)] *)
Definition mul_add1_ru_fast (fma : bool) (a b c : f64) : f64 * bool :=
  let u1 := mul a b in
  let u2 := two_prod_err fma a b u1 in
  let r1 := if fma then mul_add a b c else mul_add1_rn_emulated u1 u2 c in
  let alpha1 := add c u2 in
  let alpha2 := two_sum_err c u2 alpha1 in
  let beta1 := add u1 alpha1 in
  let beta2 := two_sum_err u1 alpha1 beta1 in
  let gamma := add (sub beta1 r1) beta2 in
  let err := add gamma alpha2 in
  let special :=
    negb (is_finite a && is_finite b && is_finite c) || eq a zero || eq b zero in
  let not_tiny (x : f64) (e_min : Z) := eq x zero || (e_min <=? exponent x) in
  let ok :=
    special
    || (two_prod_is_exact fma a b u1
        && (exponent u1 <=? 1021)
        && (exponent c <=? 1021)
        && is_finite r1
        && not_tiny r1 (-1022)
        && not_tiny alpha1 (-1021)
        && not_tiny beta1 (-1020)) in
  let r :=
    if special then mul_add1_special a b c
    else if gt err zero then step_up r1
    else r1 in
  (r, ok).

(** [fn sqrt1_fast<const FMA: bool>(x: f64) -> (f64, f64, bool)] *)
Definition sqrt1_fast (fma : bool) (x : f64) : f64 * f64 * bool :=
  let s := fsqrt x in
  let ex := exponent x in
  let '(r, ok) :=
    if fma then (mul_add (opp s) s x, (-966 <=? ex) && (ex <=? 1023))
    else
      let p := mul s s in
      (sub (sub x p) (two_prod_err false s s p), (-966 <=? ex) && (ex <=? 1021)) in
  (s, r, ok).

(** [fn decompose(x: f64) -> (bool, u64, i32)] *)
Definition decompose (x : f64) : bool * Z * Z :=
  let b := to_bits x in
  let biased := Z.land (Z.shiftr b 52) 0x7ff in
  let frac := Z.land b (Z.shiftl 1 52 - 1) in
  if biased =? 0 then (negb (Z.shiftr b 63 =? 0), frac, -1074)
  else (negb (Z.shiftr b 63 =? 0), Z.lor frac (Z.shiftl 1 52), biased - 1075).

(** [fn pow2(e: i32) -> f64] *)
Definition pow2 (e : Z) : option f64 :=
  if -1022 <=? e then
    let* t := checked_i 32 (e + 1023) in
    (* [(e + 1023) as u64] *)
    let* b := shl 64 (t mod 2^64) 52 in
    Some (from_bits b)
  else
    let* t := checked_i 32 (e + 1074) in
    let* b := shl 64 1 t in
    Some (from_bits b).

(** [fn round_up_exact(neg: bool, m: u128, e: i32, sticky: bool) -> f64] *)
Definition round_up_exact (neg : bool) (m e : Z) (sticky : bool) : option f64 :=
  (* [m.leading_zeros() as i32]: at most 128, so the cast keeps it. *)
  let* top := checked_i 32 (127 - leading_zeros 128 m) in
  let* lead := checked_i 32 (e + top) in
  let* lead52 := checked_i 32 (lead - 52) in
  let lsb := Z.max lead52 (-1074) in
  let* shift := checked_i 32 (lsb - e) in
  let* (kept, lost) :=
    if shift <=? 0 then
      let* ns := checked_i 32 (- shift) in
      let* k := shl 128 m ns in
      Some (k, sticky)
    else if 128 <=? shift then Some (0, true)
    else
      let* k := shr 128 m shift in
      let* p := shl 128 1 shift in
      let* mask := checked_u 128 (p - 1) in
      Some (k, sticky || negb (Z.land m mask =? 0)) in
  let* kept := if lost && negb neg then checked_u 128 (kept + 1) else Some kept in
  (* [kept as u64] *)
  let kept := kept mod 2^64 in
  (* [kept.leading_zeros() as i32]: at most 64, so the cast keeps it. *)
  let* bits := checked_i 32 (64 - leading_zeros 64 kept) in
  (* [lsb + bits] is only evaluated if [kept != 0]. *)
  let* overflow :=
    if negb (kept =? 0) then
      let* t := checked_i 32 (lsb + bits) in
      Some (1024 <? t)
    else Some false in
  if overflow then Some (if neg then min_f64 else infinity)
  else
    let* p := pow2 lsb in
    let mag := mul (of_u64 kept) p in
    Some (if neg then opp mag else mag).

(** [fn sum_round_up(sx: bool, mx: u128, ex: i32, sy: bool, my: u128, ey: i32) -> f64] *)
Definition sum_round_up (sx : bool) (mx ex : Z) (sy : bool) (my ey : Z) : option f64 :=
  let norm m e :=
    let* sh := checked_u 32 (leading_zeros 128 m - 2) in
    let* m' := shl 128 m sh in
    (* [sh as i32]: at most 126, so the cast keeps it. *)
    let* e' := checked_i 32 (e - sh) in
    Some (m', e') in
  let* (mx, ex) := norm mx ex in
  let* (my, ey) := norm my ey in
  (* [match (ex, mx).cmp(&(ey, my))], which compares lexicographically. *)
  let '((sx, mx, ex), (sy, my, ey)) :=
    if (ex <? ey) || ((ex =? ey) && (mx <? my))
    then ((sy, my, ey), (sx, mx, ex))
    else ((sx, mx, ex), (sy, my, ey)) in
  let* ed := checked_i 32 (ex - ey) in
  (* [(ex - ey) as u32] *)
  let d := ed mod 2^32 in
  let* (y, sticky) :=
    if 128 <=? d then Some (0, true)
    else
      let* yd := shr 128 my d in
      let* p := shl 128 1 d in
      let* mask := checked_u 128 (p - 1) in
      Some (yd, negb (Z.land my mask =? 0)) in
  let* m :=
    if Bool.eqb sx sy then checked_u 128 (mx + y)
    else
      let* t := checked_u 128 (mx - y) in
      (* [sticky as u128] *)
      checked_u 128 (t - Z.b2z sticky) in
  if m =? 0 then
    (* [debug_assert!(!sticky)] panics in a debug build. *)
    if sticky then None else Some zero
  else round_up_exact sx m ex sticky.

(** [pub(super) fn add1_ru_slow(x: f64, y: f64) -> f64] *)
Definition add1_ru_slow (x y : f64) : option f64 :=
  if negb (is_finite x && is_finite y) || eq x zero || eq y zero then
    Some (add x y)
  else
    let '(sx, mx, ex) := decompose x in
    let '(sy, my, ey) := decompose y in
    (* [mx as u128] and [my as u128] keep the values. *)
    sum_round_up sx mx ex sy my ey.

(** [pub(super) fn mul1_ru_slow(x: f64, y: f64) -> f64] *)
Definition mul1_ru_slow (x y : f64) : option f64 :=
  if negb (is_finite x && is_finite y) || eq x zero || eq y zero then
    Some (mul x y)
  else
    let '(sx, mx, ex) := decompose x in
    let '(sy, my, ey) := decompose y in
    (* [mx as u128] and [my as u128] keep the values. *)
    let* m := checked_u 128 (mx * my) in
    let* e := checked_i 32 (ex + ey) in
    (* [sx != sy] *)
    round_up_exact (negb (Bool.eqb sx sy)) m e false.

(** [fn mul1_ru_tiny<const FMA: bool>(x: f64, y: f64) -> f64] *)
Definition mul1_ru_tiny (fma : bool) (x y : f64) : option f64 :=
  (* The [const]s, as in [sqrt1_slow]. *)
  let two_pow_64 := of_u64 (2^64) in
  let two_pow_128 := mul two_pow_64 two_pow_64 in
  let two_pow_m128 := div (of_u64 1) two_pow_128 in
  let p := mul x y in
  let special := negb (is_finite x && is_finite y) || eq x zero || eq y zero in
  if special || (-968 <=? exponent p) then mul1_ru_slow x y
  else if eq p zero then
    (* [p.is_sign_negative()] is [Bsign p], as [p] is not NaN here: [x] and
       [y] are finite. *)
    Some (if Bsign p then p else from_bits 1)
  else
    let '(rs, ok) := mul1_ru_fast fma (mul x two_pow_128) y in
    (* [debug_assert!(ok)] panics in a debug build. *)
    if negb ok then None
    else
      let q := mul rs two_pow_m128 in
      Some (if lt (mul q two_pow_128) rs then step_up q else q).

(** [pub(super) fn div1_ru_slow(x: f64, y: f64) -> f64] *)
Definition div1_ru_slow (x y : f64) : option f64 :=
  if negb (is_finite x && is_finite y) || eq x zero || eq y zero then
    Some (div x y)
  else
    let '(sx, mx, ex) := decompose x in
    let '(sy, my, ey) := decompose y in
    (* [my.leading_zeros()] and [mx.leading_zeros()] are [u32]s. [as i32]
       keeps them, as they are at most 64. *)
    let* sh := checked_u 32 (leading_zeros 64 my - 11) in
    let* ny := shl 64 my sh in
    let* t := checked_i 32 (leading_zeros 64 my - 11) in
    let* ey := checked_i 32 (ey - t) in
    let* t := checked_u 32 (leading_zeros 64 mx + 64) in
    let* sh := checked_u 32 (t - 1) in
    (* [mx as u128] keeps the value. *)
    let* nx := shl 128 mx sh in
    let* t := checked_i 32 (leading_zeros 64 mx + 64) in
    let* t := checked_i 32 (t - 1) in
    let* ex := checked_i 32 (ex - t) in
    (* [NonZeroU128::new(ny as u128)] is [None] exactly if [ny = 0] ([ny as
       u128] keeps the value), and its [else] returns [x / y]. [nx / d] and
       [nx % d] divide by a [NonZeroU128], which cannot panic. *)
    if ny =? 0 then Some (div x y) else
    let q := nx / ny in
    let rem := nx mod ny in
    let* e := checked_i 32 (ex - ey) in
    (* [sx != sy] and [rem != 0] *)
    round_up_exact (negb (Bool.eqb sx sy)) q e (negb (rem =? 0)).

(** [pub(super) fn mul_add1_ru_slow(a: f64, b: f64, c: f64) -> f64] *)
Definition mul_add1_ru_slow (a b c : f64) : option f64 :=
  if negb (is_finite a && is_finite b && is_finite c) || eq a zero || eq b zero then
    Some (mul_add1_special a b c)
  else if eq c zero then mul1_ru_slow a b
  else
    let '(sa, ma, ea) := decompose a in
    let '(sb, mb, eb) := decompose b in
    let '(sc, mc, ec) := decompose c in
    (* [ma as u128], [mb as u128] and [mc as u128] keep the values. *)
    let* m := checked_u 128 (ma * mb) in
    let* e := checked_i 32 (ea + eb) in
    (* [sa != sb] *)
    sum_round_up (negb (Bool.eqb sa sb)) m e sc mc ec.

(** [fn sqrt1_slow(x: f64, f: fn(f64) -> f64) -> f64], where [f] returns an
    [option], as the functions passed for it do here. *)
Definition sqrt1_slow (x : f64) (f : f64 -> option f64) : option f64 :=
  (* The [const]s are evaluated at compile time, rounded to nearest as at
     run time. [18446744073709551616.0] is [2^64], which a literal rounds
     to nearest like [of_u64] does, though it is not a [u64]. *)
  let two_pow_64 := of_u64 (2^64) in
  let two_pow_m64 := div (of_u64 1) two_pow_64 in
  let two_pow_128 := mul two_pow_64 two_pow_64 in
  let two_pow_m128 := div (of_u64 1) two_pow_128 in
  if gt x zero && is_finite x then
    if exponent x <? 0 then
      let* s := f (mul x two_pow_128) in
      Some (mul s two_pow_m64)
    else
      let* s := f (mul x two_pow_m128) in
      Some (mul s two_pow_64)
  else Some (fsqrt x).

(** [fn max1(x: f64, y: f64) -> f64] and [fn min1(x: f64, y: f64) -> f64],
    where [f64::is_nan] is Flocq's [is_nan]. [to_bits] gives the bit
    patterns of [x] and [y] where they are zeros. *)
Definition max1 (x y : f64) : f64 :=
  if is_nan x then y
  else if is_nan y then x
  else if eq x zero && eq y zero then from_bits (Z.land (to_bits x) (to_bits y))
  else if gt x y then x
  else y.

(** [fn maximum1(x: f64, y: f64) -> f64], where [f64::NAN] is the NaN of
    the model. *)
Definition maximum1 (x y : f64) : f64 :=
  if is_nan x || is_nan y then B754_nan else max1 x y.

Definition min1 (x y : f64) : f64 :=
  if is_nan x then y
  else if is_nan y then x
  else if eq x zero && eq y zero then from_bits (Z.lor (to_bits x) (to_bits y))
  else if lt x y then x
  else y.

(** [fn minimum1(x: f64, y: f64) -> f64] *)
Definition minimum1 (x y : f64) : f64 :=
  if is_nan x || is_nan y then B754_nan else min1 x y.

(** [fn round_ties_even1(x: f64) -> f64] *)
Definition round_ties_even1 (x : f64) : f64 :=
  (* [4503599627370496.0] is [2^52]. *)
  let two_pow_52 := of_u64 (2^52) in
  if lt (fabs x) two_pow_52 then
    copysign (sub (add (fabs x) two_pow_52) two_pow_52) x
  else x.

(** [F64X2], i.e. [[f64; 2]], with [x[0]] as [fst x] and [x[1]] as [snd x]. *)
Definition F64X2 : Type := f64 * f64.

(** [fn lanewise2(x: F64X2, y: F64X2, fast: impl Fn(f64, f64) -> (f64, bool),
    slow: impl Fn(f64, f64) -> f64) -> F64X2] *)
Definition lanewise2 (x y : F64X2) (fast : f64 -> f64 -> f64 * bool)
    (slow : f64 -> f64 -> option f64) : option F64X2 :=
  let '(r0, ok0) := fast (fst x) (fst y) in
  let '(r1, ok1) := fast (snd x) (snd y) in
  if ok0 && ok1 then Some (r0, r1)
  else
    let* a := if ok0 then Some r0 else slow (fst x) (fst y) in
    let* b := if ok1 then Some r1 else slow (snd x) (snd y) in
    Some (a, b).

(** [pub(crate) fn add_ru(x: F64X2, y: F64X2) -> F64X2], whose
    [let [x0, x1] = x] and [let [y0, y1] = y] give the lanes that it passes
    to [lanewise2] as [[x0, x1]] and [[y0, y1]], i.e. [(fst x, snd x)] and
    [(fst y, snd y)]. *)
Definition add_ru (x y : F64X2) : option F64X2 :=
  lanewise2 (fst x, snd x) (fst y, snd y) add1_ru_fast add1_ru_slow.

(** [pub(super) fn mul_ru_impl<const FMA: bool>(x: F64X2, y: F64X2) -> F64X2] *)
Definition mul_ru_impl (fma : bool) (x y : F64X2) : option F64X2 :=
  lanewise2 x y (mul1_ru_fast fma) (mul1_ru_tiny fma).

(** [pub(crate) fn mul_ru(x: F64X2, y: F64X2) -> F64X2], which calls
    [mul_ru_impl::<HAS_FMA>]. [HAS_FMA] depends on the target, so it is an
    argument. As the build's backend on x86-64, it is instead
    [pub(crate) extern "sysv64-unwind" fn mul_ru(x: F64X2, y: F64X2) -> F64X2],
    with the same body: the ABI [sysv64] passes the vectors in registers,
    which does not change what the function computes. There the method
    [mul_ru] of [Baseline] calls a copy with Rust's ABI,
    [pub(crate) fn mul_ru_rust_abi(x: F64X2, y: F64X2) -> F64X2], which
    this definition transcribes too: its body,
    [lanewise2(x, y, mul1_ru_fast::<HAS_FMA>, |a, b| mul1_ru_tiny::<HAS_FMA>(a, b))],
    is that of [mul_ru] with [mul_ru_impl] inlined, up to eta. *)
Definition mul_ru (has_fma : bool) (x y : F64X2) : option F64X2 :=
  mul_ru_impl has_fma x y.

(** [pub(crate) fn neg(x: F64X2) -> F64X2] *)
Definition neg (x : F64X2) : F64X2 := (opp (fst x), opp (snd x)).

(** [pub(crate) fn neg0(x: F64X2) -> F64X2] *)
Definition neg0 (x : F64X2) : F64X2 := (opp (fst x), snd x).

(** [pub(crate) fn ceil(x: F64X2) -> F64X2] *)
Definition ceil (x : F64X2) : F64X2 := (fceil (fst x), fceil (snd x)).

(** [pub(crate) fn floor(x: F64X2) -> F64X2] *)
Definition floor (x : F64X2) : F64X2 := (ffloor (fst x), ffloor (snd x)).

(** [pub(crate) fn round(x: F64X2) -> F64X2] *)
Definition round (x : F64X2) : F64X2 := (fround (fst x), fround (snd x)).

(** [pub(crate) fn round_ties_even(x: F64X2) -> F64X2] *)
Definition round_ties_even (x : F64X2) : F64X2 :=
  (round_ties_even1 (fst x), round_ties_even1 (snd x)).

(** [pub(crate) fn trunc(x: F64X2) -> F64X2] *)
Definition trunc (x : F64X2) : F64X2 := (ftrunc (fst x), ftrunc (snd x)).

(** [pub(crate) fn max(x: F64X2, y: F64X2) -> F64X2],
    [pub(crate) fn maximum(x: F64X2, y: F64X2) -> F64X2],
    [pub(crate) fn min(x: F64X2, y: F64X2) -> F64X2] and
    [pub(crate) fn minimum(x: F64X2, y: F64X2) -> F64X2] *)
Definition max (x y : F64X2) : F64X2 :=
  (max1 (fst x) (fst y), max1 (snd x) (snd y)).
Definition maximum (x y : F64X2) : F64X2 :=
  (maximum1 (fst x) (fst y), maximum1 (snd x) (snd y)).
Definition min (x y : F64X2) : F64X2 :=
  (min1 (fst x) (fst y), min1 (snd x) (snd y)).
Definition minimum (x y : F64X2) : F64X2 :=
  (minimum1 (fst x) (fst y), minimum1 (snd x) (snd y)).

(** [pub(crate) fn shuffle02(x: F64X2, y: F64X2) -> F64X2],
    [pub(crate) fn shuffle03(x: F64X2, y: F64X2) -> F64X2],
    [pub(crate) fn shuffle13(x: F64X2, y: F64X2) -> F64X2] and
    [pub(crate) fn swap(x: F64X2) -> F64X2] *)
Definition shuffle02 (x y : F64X2) : F64X2 := (fst x, fst y).
Definition shuffle03 (x y : F64X2) : F64X2 := (fst x, snd y).
Definition shuffle13 (x y : F64X2) : F64X2 := (snd x, snd y).
Definition swap (x : F64X2) : F64X2 := (snd x, fst x).

(** [pub(crate) fn add_rn(x: F64X2, y: F64X2) -> F64X2],
    [pub(crate) fn sub_rn(x: F64X2, y: F64X2) -> F64X2] and
    [pub(crate) fn hadd_rn(x: F64X2, y: F64X2) -> F64X2] *)
Definition add_rn (x y : F64X2) : F64X2 := (add (fst x) (fst y), add (snd x) (snd y)).
Definition sub_rn (x y : F64X2) : F64X2 := (sub (fst x) (fst y), sub (snd x) (snd y)).
Definition hadd_rn (x y : F64X2) : F64X2 := (add (fst x) (snd x), add (fst y) (snd y)).

(** [pub(crate) fn extract(x: F64X2) -> [f64; 2]], with the array as a
    pair. *)
Definition extract (x : F64X2) : f64 * f64 := x.

(** [pub(crate) fn sub_ru(x: F64X2, y: F64X2) -> F64X2] *)
Definition sub_ru (x y : F64X2) : option F64X2 := add_ru x (neg y).

(** [pub(crate) fn sub1_ru(x: f64, y: f64) -> f64] *)
Definition sub1_ru (x y : f64) : option f64 :=
  let '(r, ok) := add1_ru_fast x (opp y) in
  if ok then Some r else add1_ru_slow x (opp y).

(** [pub(super) fn div_ru_impl<const FMA: bool>(x: F64X2, y: F64X2) -> F64X2] *)
Definition div_ru_impl (fma : bool) (x y : F64X2) : option F64X2 :=
  lanewise2 x y (div1_ru_fast fma) div1_ru_slow.

(** [pub(crate) fn div_ru(x: F64X2, y: F64X2) -> F64X2], which calls
    [div_ru_impl::<HAS_FMA>]. As the build's backend on x86-64, it is instead
    [pub(crate) extern "sysv64-unwind" fn div_ru(x: F64X2, y: F64X2) -> F64X2],
    with the same body: as for [mul_ru], the ABI does not change what the
    function computes. There the method [div_ru] of [Baseline] calls a copy
    with Rust's ABI, [pub(crate) fn div_ru_rust_abi(x: F64X2, y: F64X2) ->
    F64X2], which this definition transcribes too: its body,
    [lanewise2(x, y, div1_ru_fast::<HAS_FMA>, |a, b| div1_ru_slow(a, b))],
    is that of [div_ru] with [div_ru_impl] inlined, up to eta. *)
Definition div_ru (has_fma : bool) (x y : F64X2) : option F64X2 :=
  div_ru_impl has_fma x y.

(** [pub(super) fn mul_add_ru_impl<const FMA: bool>(x: F64X2, y: F64X2, z: F64X2) -> F64X2] *)
Definition mul_add_ru_impl (fma : bool) (x y z : F64X2) : option F64X2 :=
  let '(r0, ok0) := mul_add1_ru_fast fma (fst x) (fst y) (fst z) in
  let '(r1, ok1) := mul_add1_ru_fast fma (snd x) (snd y) (snd z) in
  if ok0 && ok1 then Some (r0, r1)
  else
    let* a := if ok0 then Some r0 else mul_add1_ru_slow (fst x) (fst y) (fst z) in
    let* b := if ok1 then Some r1 else mul_add1_ru_slow (snd x) (snd y) (snd z) in
    Some (a, b).

(** [pub(crate) fn mul_add_ru(x: F64X2, y: F64X2, z: F64X2) -> F64X2], which
    calls [mul_add_ru_impl::<HAS_FMA>]. As the build's backend on x86-64, it
    also has a copy with the ABI [sysv64],
    [pub(crate) extern "sysv64-unwind" fn mul_add_ru_sysv64(x: F64X2, y: F64X2, z: F64X2) -> F64X2],
    with the same body, which this definition transcribes too: as for
    [mul_ru], the ABI does not change what the function computes. There
    the method [mul_add_ru] of [Baseline] calls that copy, and that of
    [CrateBaseline] calls [mul_add_ru]. *)
Definition mul_add_ru (has_fma : bool) (x y z : F64X2) : option F64X2 :=
  mul_add_ru_impl has_fma x y z.

(** [pub(super) fn sqrt1_rd_impl<const FMA: bool>(x: f64) -> f64], which may
    call itself [n] times through [sqrt1_slow]. *)
Fixpoint sqrt1_rd_impl (n : nat) (fma : bool) (x : f64) : option f64 :=
  let '(s, r, ok) := sqrt1_fast fma x in
  if ok then Some (if lt r zero then step_down s else s)
  else
    match n with
    | O => None
    | S n => sqrt1_slow x (sqrt1_rd_impl n fma)
    end.

(** [pub(super) fn sqrt1_ru_impl<const FMA: bool>(x: f64) -> f64], which may
    call itself [n] times through [sqrt1_slow]. *)
Fixpoint sqrt1_ru_impl (n : nat) (fma : bool) (x : f64) : option f64 :=
  let '(s, r, ok) := sqrt1_fast fma x in
  if ok then Some (if gt r zero then step_up s else s)
  else
    match n with
    | O => None
    | S n => sqrt1_slow x (sqrt1_ru_impl n fma)
    end.

(** [pub(crate) fn sqrt1_rd(x: f64) -> f64] and
    [pub(crate) fn sqrt1_ru(x: f64) -> f64], which call [sqrt1_rd_impl::<HAS_FMA>]
    and [sqrt1_ru_impl::<HAS_FMA>]. They allow one nested call, as
    [sqrt1_slow] scales [x] into the range of the fast path. *)
Definition sqrt1_rd (has_fma : bool) (x : f64) : option f64 :=
  sqrt1_rd_impl 1 has_fma x.
Definition sqrt1_ru (has_fma : bool) (x : f64) : option f64 :=
  sqrt1_ru_impl 1 has_fma x.

(** [pub(crate) fn sqrt_rd_ru(x: F64X2) -> F64X2] *)
Definition sqrt_rd_ru (has_fma : bool) (x : F64X2) : option F64X2 :=
  let* a := sqrt1_rd has_fma (fst x) in
  let* b := sqrt1_ru has_fma (snd x) in
  Some (a, b).

(** ** Masks

    A comparison of two [F64X2]s returns a mask, an [F64X2] with every bit
    of a lane set where the comparison holds and clear where it does not.
    A lane with every bit set is a NaN, which [to_bits] gives the bits of
    another NaN, so the model keeps the bit patterns of the lanes of a mask
    instead. *)

(** [fn mask(b: bool) -> f64], as its bit pattern. *)
Definition mask (b : bool) : Z := if b then 2^64 - 1 else 0.

(** [pub(crate) fn splat(x: f64) -> F64X2] *)
Definition splat (x : f64) : F64X2 := (x, x).

(** [pub(crate) fn constant(x: f64, y: f64) -> F64X2] *)
Definition constant (x y : f64) : F64X2 := (x, y).

(** [pub(crate) fn ge(x: F64X2, y: F64X2) -> F64X2],
    [pub(crate) fn gt(x: F64X2, y: F64X2) -> F64X2],
    [pub(crate) fn le(x: F64X2, y: F64X2) -> F64X2] and
    [pub(crate) fn lt(x: F64X2, y: F64X2) -> F64X2], whose results are
    masks. [ge], [gt], [le] and [lt] in the bodies are the comparisons of
    floats at the top of this file, as a [Definition] cannot call
    itself. *)
Definition ge (x y : F64X2) : Z * Z :=
  (mask (ge (fst x) (fst y)), mask (ge (snd x) (snd y))).
Definition gt (x y : F64X2) : Z * Z :=
  (mask (gt (fst x) (fst y)), mask (gt (snd x) (snd y))).
Definition le (x y : F64X2) : Z * Z :=
  (mask (le (fst x) (fst y)), mask (le (snd x) (snd y))).
Definition lt (x y : F64X2) : Z * Z :=
  (mask (lt (fst x) (fst y)), mask (lt (snd x) (snd y))).

(** [pub(crate) fn eq(x: F64X2, y: F64X2) -> F64X2], whose result is a
    mask, with [eq] in the body the comparison of floats at the top of this
    file, as for [ge] above. *)
Definition eq (x y : F64X2) : Z * Z :=
  (mask (eq (fst x) (fst y)), mask (eq (snd x) (snd y))).

(** [pub(crate) fn bitmask(x: F64X2) -> u32] for a mask [x]: the sign bits
    of its lanes. *)
Definition bitmask (x : Z * Z) : Z :=
  Z.lor (Z.shiftr (fst x) 63) (Z.shiftl (Z.shiftr (snd x) 63) 1).

(** [pub(crate) fn all(x: F64X2) -> bool] for a mask [x] *)
Definition all (x : Z * Z) : bool := bitmask x =? 3.

(** [pub(crate) fn and(x: F64X2, y: F64X2) -> F64X2] for a mask [y], and
    [pub(crate) fn or(x: F64X2, y: F64X2) -> F64X2]. [to_bits] gives the bit
    pattern of a lane of [x] or [y] only if it is not NaN. [Interval::sign],
    their only caller, passes no NaN: it calls [and] on [1.0] and [-1.0],
    and [or] on the results, whose lanes are [1.0], [-1.0] or [0.0]. *)
Definition and (x : F64X2) (y : Z * Z) : F64X2 :=
  (from_bits (Z.land (to_bits (fst x)) (fst y)),
   from_bits (Z.land (to_bits (snd x)) (snd y))).
Definition or (x y : F64X2) : F64X2 :=
  (from_bits (Z.lor (to_bits (fst x)) (to_bits (fst y))),
   from_bits (Z.lor (to_bits (snd x)) (to_bits (snd y)))).

End Generic.

(** ** Limbs

    The loops of [src/limbs.rs], which [Nat] and the dyadic kernel share.
    A slice of limbs is a [list Z], the least significant limb first,
    holding [val]. A function that writes [out: &mut [u64]] returns its
    new contents, and takes [out.len()] as a [nat] if it reads nothing
    else of [out]. [x.get(i).copied().unwrap_or(0)] is [limb x i], and so
    is [x[i]] for an [i] in bounds: the bounds checks of slices and the
    [usize] arithmetic on lengths and bit counts are not modelled, as
    every range and index is in bounds for the lengths that the callers
    pass. [Ordering] is [comparison]. *)
Module Limbs.

Fixpoint val (x : list Z) : Z :=
  match x with nil => 0 | a :: x' => a + 2 ^ 64 * val x' end.

Definition limb (x : list Z) (i : nat) : Z := nth i x 0.

(** [out[i..i + w.len()] = w] *)
Definition update (out : list Z) (i : nat) (w : list Z) : list Z :=
  firstn i out ++ w ++ skipn (i + length w) out.

(** [a.overflowing_add(b)] and [a.overflowing_sub(b)] of [u64]s *)
Definition ovf_add (a b : Z) : Z * bool := ((a + b) mod 2 ^ 64, 2 ^ 64 <=? a + b).
Definition ovf_sub (a b : Z) : Z * bool := ((a - b) mod 2 ^ 64, a <? b).

(** [x.iter().rposition(|&l| l != 0)] *)
Fixpoint rposition_nonzero (x : list Z) : option nat :=
  match x with
  | nil => None
  | a :: x' =>
      match rposition_nonzero x' with
      | Some i => Some (S i)
      | None => if a =? 0 then None else Some O
      end
  end.

(** [fn bit_len(x: &[u64]) -> u64] *)
Definition bit_len (x : list Z) : Z :=
  match rposition_nonzero x with
  | None => 0
  | Some i => 64 * Z.of_nat i + 64 - leading_zeros 64 (limb x i)
  end.

(** [fn cmp(x: &[u64], y: &[u64]) -> Ordering]: [for i in (0..k).rev()] *)
Fixpoint cmp_from (x y : list Z) (k : nat) : comparison :=
  match k with
  | O => Eq
  | S i =>
      let a := limb x i in
      let b := limb y i in
      if negb (a =? b) then Z.compare a b else cmp_from x y i
  end.

Definition cmp (x y : list Z) : comparison :=
  cmp_from x y (Nat.max (length x) (length y)).

(** [fn add_assign(x: &mut [u64], y: &[u64]) -> bool], where [hd 0] and
    [tl] walk [y] as [limb y i] does. *)
Fixpoint add_assign_from (x y : list Z) (carry : bool) : list Z * bool :=
  match x with
  | nil => (nil, carry)
  | a :: x' =>
      let (t, c1) := ovf_add a (hd 0 y) in
      let (t, c2) := ovf_add t (Z.b2z carry) in
      let (r, c) := add_assign_from x' (tl y) (c1 || c2) in
      (t :: r, c)
  end.

Definition add_assign (x y : list Z) : list Z * bool := add_assign_from x y false.

(** [fn sub_assign(x: &mut [u64], y: &[u64], borrow: bool) -> bool] *)
Fixpoint sub_assign (x y : list Z) (borrow : bool) : list Z * bool :=
  match x with
  | nil => (nil, borrow)
  | a :: x' =>
      let (t, b1) := ovf_sub a (hd 0 y) in
      let (t, b2) := ovf_sub t (Z.b2z borrow) in
      let (r, b) := sub_assign x' (tl y) (b1 || b2) in
      (t :: r, b)
  end.

(** [fn mul_add_limb(x: &mut [u64], m: u64, a: u64) -> u64]. The [u128]
    product and sum are checked as one, as each of them is at most their
    final sum. *)
Fixpoint mul_add_limb (x : list Z) (m carry : Z) : option (list Z * Z) :=
  match x with
  | nil => Some (nil, carry)
  | l :: x' =>
      let* t := checked_u 128 (l * m + carry) in
      (* [t as u64] and [(t >> 64) as u64] *)
      let* (r, c) := mul_add_limb x' m (Z.shiftr t 64 mod 2 ^ 64) in
      Some (t mod 2 ^ 64 :: r, c)
  end.

(** [fn mul_add_row(row: &mut [u64], y: &[u64], a: u64) -> u64]:
    [row.iter_mut().zip(y)] stops at the shorter of the two, and the
    carry is a [u128], returned as a [u64]. *)
Fixpoint mul_add_row_from (row y : list Z) (a carry : Z) : option (list Z * Z) :=
  match row, y with
  | o :: row', b :: y' =>
      let* t := checked_u 128 (a * b + o + carry) in
      let* (r, c) := mul_add_row_from row' y' a (Z.shiftr t 64) in
      Some (t mod 2 ^ 64 :: r, c)
  | _, _ => Some (row, carry)
  end.

Definition mul_add_row (row y : list Z) (a : Z) : option (list Z * Z) :=
  let* (r, c) := mul_add_row_from row y a 0 in Some (r, c mod 2 ^ 64).

(** [fn mul_into(out: &mut [u64], x: &[u64], y: &[u64])] for
    [n = out.len()]: [out.fill(0)], then the row of each limb [x[i]]. *)
Fixpoint mul_into_from (out x y : list Z) (i : nat) : option (list Z) :=
  match x with
  | nil => Some out
  | a :: x' =>
      let row := firstn (length y) (skipn i out) in
      let* (row', top) := mul_add_row row y a in
      mul_into_from (update out i (row' ++ top :: nil)) x' y (S i)
  end.

Definition mul_into (n : nat) (x y : list Z) : option (list Z) :=
  mul_into_from (repeat 0 n) x y 0.

(** [fn shl_into(out: &mut [u64], x: &[u64], sh: u64)] for
    [n = out.len()], where
    [usize::try_from(sh / 64).unwrap_or(usize::MAX).min(out.len())] is
    [Nat.min (Z.to_nat (sh / 64)) n] on any target, and the [u128] shift
    is by [sh % 64 < 64] bits. The Rust skips the fill of the [j] zero
    limbs when [j = 0], where [repeat 0 0] is [nil]. *)
Fixpoint shl_limbs (k : nat) (x : list Z) (s carry : Z) : list Z :=
  match k with
  | O => nil
  | S k' =>
      let t := Z.shiftl (hd 0 x) s mod 2 ^ 128 in
      Z.lor (t mod 2 ^ 64) carry :: shl_limbs k' (tl x) s (Z.shiftr t 64 mod 2 ^ 64)
  end.

Definition shl_into (n : nat) (x : list Z) (sh : Z) : list Z :=
  let j := Nat.min (Z.to_nat (sh / 64)) n in
  repeat 0 j ++ shl_limbs (n - j) x (sh mod 64) 0.

(** [fn shr_into(out: &mut [u64], x: &[u64], sh: u64)] for
    [n = out.len()], where [x.get(j..).unwrap_or(&[])] is [skipn j x]. *)
Definition shr_into (n : nat) (x : list Z) (sh : Z) : list Z :=
  let x' := skipn (Z.to_nat (sh / 64)) x in
  map (fun i =>
         Z.shiftr (Z.lor (Z.shiftl (limb x' (S i)) 64 mod 2 ^ 128) (limb x' i)) (sh mod 64)
         mod 2 ^ 64)
    (seq 0 n).

(** [fn div_rem_limb(q: &mut [u64], x: &[u64], d: u64) -> u64] for
    [q.len() == x.len()], from the top limb down: the tail first. *)
Fixpoint div_rem_limb_from (x : list Z) (d : Z) : option (list Z * Z) :=
  match x with
  | nil => Some (nil, 0)
  | a :: x' =>
      let* (qs, r) := div_rem_limb_from x' d in
      let t := Z.lor (Z.shiftl r 64 mod 2 ^ 128) a in
      let* q := div_u t d in
      let* r' := rem_u t d in
      Some (q mod 2 ^ 64 :: qs, r')
  end.

Definition div_rem_limb (x : list Z) (d : Z) : option (list Z * Z) :=
  let* (q, r) := div_rem_limb_from x d in Some (q, r mod 2 ^ 64).

(** The loop of D3 in [knuth_step], with fuel: [KnuthStep.v] proves that the
    condition is tested at most 3 times, so [None], out of fuel, does not
    happen. [rhat < B &&] short-circuits: the product is computed only
    for [rhat < 2^64]. *)
Fixpoint knuth_qhat (fuel : nat) (qhat rhat v1 v2 w2 : Z) : option Z :=
  match fuel with
  | O => None
  | S f =>
      if rhat <? 2 ^ 64 then
        let* p := checked_u 128 (qhat * v2) in
        if Z.lor (Z.shiftl rhat 64 mod 2 ^ 128) w2 <? p then
          let* q' := checked_u 128 (qhat - 1) in
          let* r' := checked_u 128 (rhat + v1) in
          knuth_qhat f q' r' v1 v2 w2
        else Some qhat
      else Some qhat
  end.

(** The loop of D4 in [knuth_step]: [w[..n] -= qhat * v]. *)
Fixpoint knuth_submul (w v : list Z) (qhat mc : Z) (borrow : bool)
  : option (list Z * Z * bool) :=
  match w, v with
  | x :: w', y :: v' =>
      let* p := checked_u 128 (qhat * y + mc) in
      let (t, b1) := ovf_sub x (p mod 2 ^ 64) in
      let (t, b2) := ovf_sub t (Z.b2z borrow) in
      let* (r, mc', b') := knuth_submul w' v' qhat (Z.shiftr p 64) (b1 || b2) in
      Some (t :: r, mc', b')
  | _, _ => Some (w, mc, borrow)
  end.

(** [fn knuth_step(w: &mut [u64], v: &[u64]) -> u64] *)
Definition knuth_step (w v : list Z) : option (Z * list Z) :=
  let n := length v in
  let v1 := limb v (n - 1) in
  let v2 := limb v (n - 2) in
  let top := Z.lor (Z.shiftl (limb w n) 64 mod 2 ^ 128) (limb w (n - 1)) in
  let* t := div_u top v1 in
  let qhat := Z.min t (2 ^ 64 - 1) in
  let* qv1 := checked_u 128 (qhat * v1) in
  let* rhat := checked_u 128 (top - qv1) in
  let* qhat := knuth_qhat 3 qhat rhat v1 v2 (limb w (n - 2)) in
  let* (lo, mc, borrow) := knuth_submul (firstn n w) v qhat 0 false in
  let (t, b1) := ovf_sub (limb w n) (mc mod 2 ^ 64) in
  let (t, b2) := ovf_sub t (Z.b2z borrow) in
  if b1 || b2 then
    let* qhat := checked_u 128 (qhat - 1) in
    let (lo', c) := add_assign lo v in
    Some (qhat mod 2 ^ 64, lo' ++ (t + Z.b2z c) mod 2 ^ 64 :: nil)
  else Some (qhat mod 2 ^ 64, lo ++ t :: nil).

(** D2 and D7 of [div_rem_knuth]: step [j] works on [u[j..=j + n]], and
    [q[j]] is consed, so that the list is the least significant first. *)
Fixpoint knuth_loop (k : nat) (u v acc : list Z) : option (list Z * list Z) :=
  match k with
  | O => Some (acc, u)
  | S j =>
      let* (qj, w') := knuth_step (firstn (S (length v)) (skipn j u)) v in
      knuth_loop j (update u j w') v (qj :: acc)
  end.

(** [fn div_rem_knuth(q, r, x: &[u64], d: &[u64], scratch)], returning
    [q] and [r] *)
Definition div_rem_knuth (x d : list Z) : option (list Z * list Z) :=
  let n := length d in
  let s := leading_zeros 64 (limb d (n - 1)) in
  let v := firstn n (shl_into (S n) d s) in
  let u := shl_into (S (length x)) x s in
  let* (q, u') := knuth_loop (S (length x - n)) u v nil in
  Some (q, shr_into n (firstn n u') s).

(** [d.iter().take_while(|&&l| l == 0).count()] *)
Fixpoint zeros_low (d : list Z) : nat :=
  match d with nil => O | a :: d' => if a =? 0 then S (zeros_low d') else O end.

(** [fn div_rem(q, r, x: &[u64], d: &[u64], scratch)], returning [q] and
    [r], for the [q.len() == x.len()] and [r.len() == d.len()] that every
    caller passes. [expect] is [None]. Where [x >= d], the Rust zeroes
    [q[k..]], for [k = s1.len() - d1.len() + 1], and [r[n..]], the
    [repeat 0] terms, and copies [s0], each only when it is not empty. *)
Definition div_rem (x d : list Z) : option (list Z * list Z) :=
  let* n0 := rposition_nonzero d in
  let n := S n0 in
  match cmp x d with
  | Lt => Some (repeat 0 (length x), map (limb x) (seq 0 (length d)))
  | _ =>
      let j := zeros_low d in
      let s0 := firstn j x in
      let s1 := skipn j x in
      let d1 := firstn (n - j) (skipn j d) in
      match d1 with
      | c :: nil =>
          let* (q1, r1) := div_rem_limb s1 c in
          Some (q1 ++ repeat 0 (length x - length s1),
                s0 ++ r1 :: repeat 0 (length d - j - 1))
      | _ =>
          let* (q1, r1) := div_rem_knuth s1 d1 in
          Some (q1 ++ repeat 0 (length x - (length s1 - length d1 + 1)),
                s0 ++ r1 ++ repeat 0 (length d - n))
      end
  end.

End Limbs.

(** ** Nat

    The operations of [Nat] in [src/nat.rs], with the functions of that
    file that they call. A [Nat] is its limbs, with no zero limb at the
    top. A [&str] or a [&[u8]] is the list of its bytes, as [Z]s, and so is
    a [String]: [s.as_bytes()] is [s], and [s.split_at(k)] is
    [(firstn k s, skipn k s)]. *)
Module NatLimbs.

(** [fn from_limbs(v: Vec<u64>) -> Nat]: the zero limbs at the top go. *)
Fixpoint from_limbs (v : list Z) : list Z :=
  match v with
  | nil => nil
  | a :: v' =>
      match from_limbs v' with
      | nil => if a =? 0 then nil else a :: nil
      | t => a :: t
      end
  end.

(** [Nat::from_u64(x)] *)
Definition from_u64 (x : Z) : list Z := from_limbs (x :: nil).

(** [n.is_zero()] *)
Definition is_zero (n : list Z) : bool := match n with nil => true | _ => false end.

(** [n.bits()] *)
Definition bits (n : list Z) : Z := Limbs.bit_len n.

(** [n.low_u128()]: [limb(0) | limb(1) << 64] *)
Definition low_u128 (n : list Z) : Z :=
  Z.lor (Limbs.limb n 0) (Z.shiftl (Limbs.limb n 1) 64 mod 2 ^ 128).

(** [fn mul_add_u64(&mut self, m: u64, a: u64)] *)
Definition mul_add_u64 (n : list Z) (m a : Z) : option (list Z) :=
  let* (n', c) := Limbs.mul_add_limb n m a in
  Some (if c =? 0 then n' else n' ++ c :: nil).

Fixpoint pow5_loop (k : nat) (p : list Z) : option (list Z) :=
  match k with
  | O => Some p
  | S k' => let* p' := mul_add_u64 p (5 ^ 27) 0 in pow5_loop k' p'
  end.

(** [Nat::pow5(k)], where [Vec::with_capacity] only reserves memory. *)
Definition pow5 (k : Z) : option (list Z) :=
  pow5_loop (Z.to_nat (k / 27)) (5 ^ (k mod 27) :: nil).

(** [n.div_rem(&d)] *)
Definition div_rem (a d : list Z) : option (list Z * list Z) :=
  if is_zero d then None else
  let* (q, r) := Limbs.div_rem a d in
  Some (from_limbs q, from_limbs r).

(** [&x + &y] *)
Definition add (x y : list Z) : list Z :=
  let '(a, b) := if (length y <=? length x)%nat then (x, y) else (y, x) in
  from_limbs (fst (Limbs.add_assign (a ++ 0 :: nil) b)).

(** [&x * &y] *)
Definition mul (x y : list Z) : option (list Z) :=
  let* out := Limbs.mul_into (length x + length y) x y in Some (from_limbs out).

(** [&x << k], where [usize::try_from(k / 64).unwrap()] holds on 64-bit
    targets. On a 32-bit target it panics if [k / 64] is at least
    [2 ^ 32], which is not modelled. *)
Definition shl (x : list Z) (k : Z) : list Z :=
  if is_zero x then nil
  else from_limbs (Limbs.shl_into (Z.to_nat (k / 64) + length x + 1) x k).

(** [&x >> k], where [usize::try_from(k / 64).unwrap_or(usize::MAX)] and
    [saturating_sub] are [Z.to_nat (k / 64)] and the subtraction of
    [nat]s, which gives the same length on any target, as [x] has fewer
    than [2 ^ 32] limbs. *)
Definition shr (x : list Z) (k : Z) : list Z :=
  from_limbs (Limbs.shr_into (length x - Z.to_nat (k / 64)) x k).

(** [x.cmp(&y)] of [impl Ord for Nat], which is [limbs::cmp] of the limbs,
    and through which [PartialOrd] compares, e.g. [x >= y] as whether it is
    not [Less]. *)
Definition cmp (x y : list Z) : comparison := Limbs.cmp x y.

(** [&x - &y] of [impl Sub]: [assert!(self >= rhs)] is [None] where
    [cmp x y] is [Lt], and the borrow that [limbs::sub_assign] returns is
    dropped. *)
Definition sub (x y : list Z) : option (list Z) :=
  match cmp x y with
  | Lt => None
  | _ => Some (from_limbs (fst (Limbs.sub_assign x y false)))
  end.

(** [char::from(c).to_digit(radix)] of a byte [c], for
    [2 <= radix <= 36]: the digits 0 to 9, then the letters a to z, and A
    to Z, for 10 to 35, and [None] for any other byte or for a digit that
    is not below [radix]. *)
Definition to_digit (c radix : Z) : option Z :=
  let* d :=
    if (48 <=? c) && (c <=? 57) then Some (c - 48)
    else if (97 <=? c) && (c <=? 122) then Some (c - 87)
    else if (65 <=? c) && (c <=? 90) then Some (c - 55)
    else None in
  if d <? radix then Some d else None.

(** [fn digits(s: &[u8], radix: u32) -> u64]: the [fold], where
    [to_digit(radix).unwrap()] is [None] for a byte that is not a digit,
    and [n * radix + d] is checked as one, as the product is at most the
    sum. *)
Fixpoint digits_from (s : list Z) (radix n : Z) : option Z :=
  match s with
  | nil => Some n
  | c :: s' =>
      let* d := to_digit c radix in
      let* n' := checked_u 64 (n * radix + d) in
      digits_from s' radix n'
  end.

Definition digits (s : list Z) (radix : Z) : option Z := digits_from s radix 0.

(** [s.chunks_exact(k)] for [k > 0]: the pieces of [k] bytes from the
    front, without the [length s mod k] bytes left at the end. *)
Fixpoint take_chunks (j k : nat) (s : list Z) : list (list Z) :=
  match j with
  | O => nil
  | S j' => firstn k s :: take_chunks j' k (skipn k s)
  end.

Definition chunks_exact (k : nat) (s : list Z) : list (list Z) :=
  take_chunks (length s / k) k s.

(** [s.rchunks(k)] for [k > 0]: the pieces of [k] bytes from the end, the
    last of which is the first [length s mod k] bytes if that is not 0. *)
Fixpoint take_rchunks (j k : nat) (s : list Z) : list (list Z) :=
  match j with
  | O => nil
  | S j' => skipn (length s - k) s :: take_rchunks j' k (firstn (length s - k) s)
  end.

Definition rchunks (k : nat) (s : list Z) : list (list Z) :=
  take_rchunks ((length s + k - 1) / k) k s.

(** [.map(f).collect()] into a [Vec], which is [None] if [f] is [None]
    for any piece. *)
Fixpoint map_some (f : list Z -> option Z) (l : list (list Z)) : option (list Z) :=
  match l with
  | nil => Some nil
  | c :: l' => let* v := f c in let* vs := map_some f l' in Some (v :: vs)
  end.

(** [fn from_hex(s: &str) -> Nat] *)
Definition from_hex (s : list Z) : option (list Z) :=
  let* v := map_some (fun c => digits c 16) (rchunks 16 s) in Some (from_limbs v).

(** [const TEN19: u64], [const TEN38: u128] and [const DEC_CUTOFF: usize] *)
Definition TEN19 : Z := 10 ^ 19.
Definition TEN38 : Z := 10 ^ 38.
Definition DEC_CUTOFF : nat := 1000.

(** [fn push_u128(x: &mut Vec<u64>, c: u128)], returning the new [x] *)
Definition push_u128 (x : list Z) (c : Z) : list Z :=
  let x1 := if c =? 0 then x else x ++ c mod 2 ^ 64 :: nil in
  if Z.shiftr c 64 =? 0 then x1 else x1 ++ Z.shiftr c 64 mod 2 ^ 64 :: nil.

(** [fn dec_u128(s: &[u8]) -> u128], where [saturating_sub] is the
    subtraction of [nat]s, and the [u128] product and sum are checked as
    one. *)
Definition dec_u128 (s : list Z) : option Z :=
  let k := (length s - 19)%nat in
  let* h := digits (firstn k s) 10 in
  let* l := digits (skipn k s) 10 in
  checked_u 128 (h * TEN19 + l).

(** [fn mul_add_u128(x: &mut [u64], m: u128, c: u128) -> u128], returning
    the new [x] and the carry, with [m as u64] and [(m >> 64) as u64] as
    [m0] and [m1]. Each [u128] product is checked as one with the sums
    that follow it, as it is at most their final sum. *)
Fixpoint mul_add_u128_from (x : list Z) (m0 m1 c : Z) : option (list Z * Z) :=
  match x with
  | nil => Some (nil, c)
  | l :: x' =>
      let* t := checked_u 128 (l * m0 + c mod 2 ^ 64) in
      let* c' := checked_u 128 (l * m1 + Z.shiftr c 64 + Z.shiftr t 64) in
      let* (r, c'') := mul_add_u128_from x' m0 m1 c' in
      Some (t mod 2 ^ 64 :: r, c'')
  end.

Definition mul_add_u128 (x : list Z) (m c : Z) : option (list Z * Z) :=
  mul_add_u128_from x (m mod 2 ^ 64) (Z.shiftr m 64 mod 2 ^ 64) c.

(** The [for] loop of [dec_chunks], over the chunks of 38 digits. *)
Fixpoint dec_chunks_loop (cs : list (list Z)) (x : list Z) : option (list Z) :=
  match cs with
  | nil => Some x
  | c :: cs' =>
      let* d := dec_u128 c in
      let* (x', carry) := mul_add_u128 x TEN38 d in
      dec_chunks_loop cs' (push_u128 x' carry)
  end.

(** [fn dec_chunks(s: &[u8], cap: usize) -> Vec<u64>], where
    [Vec::with_capacity(cap)] only reserves memory, so that [cap], and the
    [dec_limbs] that [from_dec] passes as it, are not modelled. *)
Definition dec_chunks (s : list Z) : option (list Z) :=
  let k := (length s mod 38)%nat in
  let* h := dec_u128 (firstn k s) in
  dec_chunks_loop (chunks_exact 38 (skipn k s)) (push_u128 nil h).

(** The [for] loop of [from_dec], over the chunks of 19 digits. *)
Fixpoint from_dec_loop (cs : list (list Z)) (n : list Z) : option (list Z) :=
  match cs with
  | nil => Some n
  | c :: cs' =>
      let* d := digits c 10 in
      let* n' := mul_add_u64 n TEN19 d in
      from_dec_loop cs' n'
  end.

(** [fn from_dec(s: &str) -> Nat], where [saturating_sub] is the
    subtraction of [nat]s and [a.div_ceil(19)] is [(a + 18) / 19]. *)
Definition from_dec (s : list Z) : option (list Z) :=
  if (length s <=? 19)%nat then
    let* d := digits s 10 in Some (push_u128 nil d)
  else
    let rest := ((length s - DEC_CUTOFF + 18) / 19 * 19)%nat in
    let k := (length s - rest)%nat in
    let* x := dec_chunks (firstn k s) in
    from_dec_loop (chunks_exact 19 (skipn k s)) x.

(** [const V: u64] of [div_ten19], by its formula. *)
Definition div_ten19_V : Z := ((2 ^ 128 - 1) / TEN19 - 2 ^ 64) mod 2 ^ 64.

(** [fn div_ten19(u1: u64, u0: u64) -> (u64, u64)], where the [u128]
    product [V * u1] is checked as one with the sum, [<< 64] of a [u128] is
    [Z.shiftl] mod [2 ^ 128], [as u64] keeps the low 64 bits,
    [wrapping_add], [wrapping_sub] and [wrapping_mul] of [u64]s are mod
    [2 ^ 64], and [q1 += 1] and [r -= d] are checked. *)
Definition div_ten19 (u1 u0 : Z) : option (Z * Z) :=
  let* q := checked_u 128 (div_ten19_V * u1 + Z.lor (Z.shiftl u1 64 mod 2 ^ 128) u0) in
  let q1 := (Z.shiftr q 64 mod 2 ^ 64 + 1) mod 2 ^ 64 in
  let r := (u0 - (q1 * TEN19) mod 2 ^ 64) mod 2 ^ 64 in
  let '(q1, r) :=
    if q mod 2 ^ 64 <? r then ((q1 - 1) mod 2 ^ 64, (r + TEN19) mod 2 ^ 64)
    else (q1, r) in
  if TEN19 <=? r then
    let* q1' := checked_u 64 (q1 + 1) in
    let* r' := checked_u 64 (r - TEN19) in
    Some (q1', r')
  else Some (q1, r).

(** [fn div_rem_ten19(x: &mut Vec<u64>) -> u64], returning the new [x]
    and the remainder: [div_ten19] from the top limb down, the tail first,
    then [pop] of a zero limb at the top. *)
Fixpoint div_rem_ten19_from (x : list Z) : option (list Z * Z) :=
  match x with
  | nil => Some (nil, 0)
  | l :: x' =>
      let* (qs, r) := div_rem_ten19_from x' in
      let* (q, r') := div_ten19 r l in
      Some (q :: qs, r')
  end.

Definition div_rem_ten19 (x : list Z) : option (list Z * Z) :=
  let* (q, r) := div_rem_ten19_from x in
  Some (match q with nil => nil | _ => if last q 0 =? 0 then removelast q else q end, r).

(** [DEC_PAIRS[i]] for [i < 100]: the value that the [const] block gives
    it, the two ASCII digits of [i]. *)
Definition dec_pair (i : Z) : list Z := 48 + i / 10 :: 48 + i mod 10 :: nil.

(** [k] passes of the [for] loop of [write_digits] over
    [out.rchunks_exact_mut(2)]: the last [2 k] bytes of [out], and the [c]
    that they leave. *)
Fixpoint write_pairs (k : nat) (c : Z) : list Z * Z :=
  match k with
  | O => (nil, c)
  | S k' => let (w, c') := write_pairs k' (c / 100) in (w ++ dec_pair (c mod 100), c')
  end.

(** [fn write_digits(out: &mut [u8], c: u64)] for [n = out.len()],
    returning the new [out]: [into_remainder] is the first byte if [n] is
    odd, [debug_assert!(c < 10)] is [None] where it fails, and
    [b'0' + c as u8] is checked. *)
Definition write_digits (n : nat) (c : Z) : option (list Z) :=
  let (w, c') := write_pairs (n / 2) c in
  if (n mod 2 =? 1)%nat then
    if c' <? 10 then let* b := checked_u 8 (48 + c' mod 2 ^ 8) in Some (b :: w) else None
  else Some w.

(** [fn top_digits(c: u64) -> ([u8; 20], usize)], where [as usize] keeps
    the value. *)
Definition top_digits (c : Z) : option (list Z * nat) :=
  let* l := ilog10 (Z.lor c 1) in
  let n := Z.to_nat (l + 1) in
  let* w := write_digits n c in
  Some (repeat 0 (20 - n) ++ w, n).

(** The [while] loop of [to_dec], with fuel: [NatToDec.v] proves that
    the [2 * length x] that [to_dec] gives is enough. The remainders are
    consed, so that the list holds them in the order of
    [chunks.iter().rev()], the top one first, and [x[0]] is
    [Limbs.limb x 0]. *)
Fixpoint to_dec_loop (fuel : nat) (x chunks : list Z) : option (Z * list Z) :=
  match fuel with
  | O => None
  | S f =>
      if (1 <? length x)%nat then
        let* (x', c) := div_rem_ten19 x in to_dec_loop f x' (c :: chunks)
      else Some (Limbs.limb x 0, chunks)
  end.

(** The [for] loop of [to_dec] over the chunks, from the top one down,
    which appends the 19 digits of each to [s]. *)
Fixpoint to_dec_chunks (cs s : list Z) : option (list Z) :=
  match cs with
  | nil => Some s
  | c :: cs' => let* d := write_digits 19 c in to_dec_chunks cs' (s ++ d)
  end.

(** [String::from_utf8(s).unwrap()] for bytes [s] that are all ASCII,
    which is [s]. It is [None] for any other [s], also where the Rust
    accepts it, so that [Some t] means that the Rust returns [t]. *)
Definition from_utf8 (s : list Z) : option (list Z) :=
  if forallb (fun b => b <? 128) s then Some s else None.

(** [fn to_dec(&self) -> String], where [String::from("0")] is the byte
    of the digit 0, and [Vec::with_capacity] only reserves memory. *)
Definition to_dec (x : list Z) : option (list Z) :=
  match x with
  | nil => Some (48 :: nil)
  | _ =>
      let* (top, chunks) :=
        match x with
        | l :: nil => Some (l, nil)
        | _ => to_dec_loop (2 * length x) x nil
        end in
      let* (t, n) := top_digits top in
      let* s := to_dec_chunks chunks (skipn (20 - n) t) in
      from_utf8 s
  end.

(** The limbs of a [Nat] that holds [z >= 0]: the only list of limbs with
    no zero limb at the top that holds it ([NatOps.v]). *)
Fixpoint to_limbs_fuel (f : nat) (z : Z) : list Z :=
  match f with
  | O => nil
  | S f' => if z =? 0 then nil else z mod 2 ^ 64 :: to_limbs_fuel f' (z / 2 ^ 64)
  end.

Definition to_limbs (z : Z) : list Z := to_limbs_fuel (Z.to_nat (Z.log2 z + 1)) z.

(** The operations above on the [Z]s that [Nat]s hold. *)
Definition mul_z (a b : Z) : option Z :=
  let* l := mul (to_limbs a) (to_limbs b) in Some (Limbs.val l).
Definition shl_z (a s : Z) : Z := Limbs.val (shl (to_limbs a) s).
Definition shr_z (a s : Z) : Z := Limbs.val (shr (to_limbs a) s).
Definition div_rem_z (a b : Z) : option (Z * Z) :=
  let* (q, r) := div_rem (to_limbs a) (to_limbs b) in Some (Limbs.val q, Limbs.val r).
Definition bits_z (a : Z) : Z := bits (to_limbs a).
Definition is_zero_z (a : Z) : bool := is_zero (to_limbs a).
Definition low_u128_z (a : Z) : Z := low_u128 (to_limbs a).
Definition pow5_z (k : Z) : option Z := let* l := pow5 k in Some (Limbs.val l).
Definition add_z (a b : Z) : Z := Limbs.val (add (to_limbs a) (to_limbs b)).
Definition from_u64_z (x : Z) : Z := Limbs.val (from_u64 x).
Definition cmp_z (a b : Z) : comparison := cmp (to_limbs a) (to_limbs b).
Definition sub_z (a b : Z) : option Z :=
  let* l := sub (to_limbs a) (to_limbs b) in Some (Limbs.val l).

End NatLimbs.

(** ** The dyadic kernel

    The functions of [src/dyadic.rs], for [N] the [nat] [n]. [with_buf]
    is not modelled, nor is the [scratch] of [Limbs.div_rem]: each
    function, here and in [src/limbs.rs], writes every limb of the scratch
    that it reads before it reads it, so the contents of the scratch do
    not matter. *)
Module Dyadic.

(** [struct Dyadic<N> { neg: bool, exp: i64, m: [u64; N] }] and
    [struct Encl<N> { lo, hi }] *)
Record dyadic : Type := { dy_neg : bool; dy_exp : Z; dy_m : list Z }.
Record encl : Type := { en_lo : dyadic; en_hi : dyadic }.

(** The value [(-1)^neg * m * 2^exp] that the comment of [Dyadic] gives. *)
Definition dy_R (x : dyadic) : R :=
  let v := Rmult (IZR (Limbs.val (dy_m x))) (bpow radix2 (dy_exp x)) in
  if dy_neg x then Ropp v else v.

(** [Dyadic::ZERO] *)
Definition dy_zero (n : nat) : dyadic := {| dy_neg := false; dy_exp := 0; dy_m := repeat 0 n |}.

(** [fn low_bits_nonzero(x: &[u64], k: u64) -> bool], where
    [x.get(..j).unwrap_or(x)] is [firstn j x]. *)
Definition low_bits_nonzero (x : list Z) (k : Z) : bool :=
  existsb (fun l => negb (l =? 0)) (firstn (Z.to_nat (k / 64)) x)
  || negb (Z.land (Limbs.limb x (Z.to_nat (k / 64))) (Z.shiftl 1 (k mod 64) - 1) =? 0).

(** [fn round<N>(neg: bool, x: &[u64], e: i64, sticky: bool, up: bool)],
    where [sh] is computed without a check, as it cannot overflow, nor can
    [j + N + 1], for [j = (sh / 64) as usize], which is [Z.to_nat (sh / 64)].
    [x.get(j..j + N + 1)] is [Some (firstn (n + 1) (skipn j x))] if
    [j + n + 1 <= length x], and [None] otherwise. [DyRound.v] proves it,
    with [shr_into_window] of [Limbs.v] for the window. *)
Definition round (n : nat) (neg : bool) (x : list Z) (e : Z) (sticky up : bool)
  : option dyadic :=
  let l := Limbs.bit_len x in
  if l =? 0 then Some (dy_zero n) else
  let sh := l - 64 * Z.of_nat n in
  let m :=
    if 0 <=? sh then
      let j := Z.to_nat (sh / 64) in
      if (j + n + 1 <=? length x)%nat then Limbs.shr_into n (firstn (n + 1) (skipn j x)) (sh mod 64)
      else Limbs.shr_into n x sh
    else Limbs.shl_into n x (- sh) in
  let* exp := checked_i 64 (e + sh) in
  let dropped := sticky || ((0 <? sh) && low_bits_nonzero x sh) in
  if dropped && negb (Bool.eqb up neg) then
    let (m', c) := Limbs.add_assign m (1 :: nil) in
    if c then
      let* exp' := checked_i 64 (exp + 1) in
      Some {| dy_neg := neg; dy_exp := exp'; dy_m := Limbs.update m' (n - 1) (2 ^ 63 :: nil) |}
    else Some {| dy_neg := neg; dy_exp := exp; dy_m := m' |}
  else Some {| dy_neg := neg; dy_exp := exp; dy_m := m |}.

(** [Dyadic::from_f64(x)], where [assert!(x.is_finite())] is [None], and the
    exponent [e - i64::from(lz) - 64 * (N as i64 - 1)] is computed without a
    check, as it cannot overflow. *)
Definition from_f64 (n : nat) (x : f64) : option dyadic :=
  if negb (is_finite x) then None else
  let bits := to_bits x in
  let neg := negb (Z.shiftr bits 63 =? 0) in
  let be := Z.land (Z.shiftr bits 52) 0x7ff in
  let f := Z.land bits (Z.shiftl 1 52 - 1) in
  let '(m, e) := if be =? 0 then (f, -1074) else (Z.lor f (Z.shiftl 1 52), be - 1075) in
  if m =? 0 then Some (dy_zero n) else
  let lz := leading_zeros 64 m in
  let* top := shl 64 m lz in
  Some {| dy_neg := neg; dy_exp := e - lz - 64 * (Z.of_nat n - 1);
          dy_m := Limbs.update (repeat 0 n) (n - 1) (top :: nil) |}.

(** [x.is_zero()], [x.neg()] and [x.shl(k)] *)
Definition is_zero (n : nat) (x : dyadic) : bool := Limbs.limb (dy_m x) (n - 1) =? 0.

Definition neg (n : nat) (x : dyadic) : dyadic :=
  if is_zero n x then x
  else {| dy_neg := negb (dy_neg x); dy_exp := dy_exp x; dy_m := dy_m x |}.

Definition shl (n : nat) (x : dyadic) (k : Z) : option dyadic :=
  if is_zero n x then Some x else
  let* e := checked_i 64 (dy_exp x + k) in
  Some {| dy_neg := dy_neg x; dy_exp := e; dy_m := dy_m x |}.

(** [x.cmp_abs(&y)] *)
Definition cmp_abs (n : nat) (x y : dyadic) : comparison :=
  match is_zero n x, is_zero n y with
  | true, true => Eq
  | true, false => Lt
  | false, true => Gt
  | false, false =>
      match Z.compare (dy_exp x) (dy_exp y) with
      | Eq => Limbs.cmp (dy_m x) (dy_m y)
      | o => o
      end
  end.

(** [a.add(&b, up)] and [a.sub(&b, up)] *)
Definition add (n : nat) (a b : dyadic) (up : bool) : option dyadic :=
  if is_zero n b then Some a else
  if is_zero n a then Some b else
  let '(x, y) := match cmp_abs n a b with Lt => (b, a) | _ => (a, b) end in
  (* [x.exp.wrapping_sub(y.exp) as u64] *)
  let d := (dy_exp x - dy_exp y) mod 2 ^ 64 in
  let* e := checked_i 64 (dy_exp x - 64) in
  let w := 0 :: dy_m x ++ 0 :: nil in
  let '(wy, sticky) :=
    if d <=? 64 then (Limbs.shl_into (S n) (dy_m y) (64 - d), false)
    else (Limbs.shr_into (S n) (dy_m y) (d - 64), low_bits_nonzero (dy_m y) (d - 64)) in
  let w' :=
    if Bool.eqb (dy_neg x) (dy_neg y) then fst (Limbs.add_assign w wy)
    else fst (Limbs.sub_assign w wy sticky) in
  round n (dy_neg x) w' e sticky up.

Definition sub (n : nat) (a b : dyadic) (up : bool) : option dyadic := add n a (neg n b) up.

(** [a.mul(&b, up)] *)
Definition mul (n : nat) (a b : dyadic) (up : bool) : option dyadic :=
  if is_zero n a || is_zero n b then Some (dy_zero n) else
  let* e := checked_i 64 (dy_exp a + dy_exp b) in
  let* w := Limbs.mul_into (2 * n) (dy_m a) (dy_m b) in
  round n (negb (Bool.eqb (dy_neg a) (dy_neg b))) w e false up.

(** [a.mul_u64(k, up)] *)
Definition mul_u64 (n : nat) (a : dyadic) (k : Z) (up : bool) : option dyadic :=
  if is_zero n a || (k =? 0) then Some (dy_zero n) else
  let* (m', c) := Limbs.mul_add_limb (dy_m a) k 0 in
  round n (dy_neg a) (m' ++ c :: nil) (dy_exp a) false up.

(** [a.div_u64(k, up)] *)
Definition div_u64 (n : nat) (a : dyadic) (k : Z) (up : bool) : option dyadic :=
  if k =? 0 then None else
  if is_zero n a then Some (dy_zero n) else
  let* e := checked_i 64 (dy_exp a - 64) in
  let* (q, r) := Limbs.div_rem_limb (0 :: dy_m a) k in
  round n (dy_neg a) q e (negb (r =? 0)) up.

(** [a.div(&b, up)] *)
Definition div (n : nat) (a b : dyadic) (up : bool) : option dyadic :=
  if is_zero n b then None else
  if is_zero n a then Some (dy_zero n) else
  let* e1 := checked_i 64 (dy_exp a - dy_exp b) in
  let* e := checked_i 64 (e1 - 64 * Z.of_nat n) in
  let* (q, r) := Limbs.div_rem (repeat 0 n ++ dy_m a) (dy_m b) in
  round n (negb (Bool.eqb (dy_neg a) (dy_neg b))) q e (existsb (fun l => negb (l =? 0)) r) up.

(** The [loop] of [fn isqrt(s, x, scratch)], with fuel ([DyIsqrt.v] proves
    that the fuel of [isqrt] is enough). [s] and [y] have [n + 1] limbs. *)
Fixpoint isqrt_loop (fuel : nat) (n : nat) (x s : list Z) (first : bool) : option (list Z) :=
  match fuel with
  | O => None
  | S f =>
      let* (q, _) := Limbs.div_rem x s in
      let q' := fst (Limbs.add_assign q s) in
      let y := Limbs.shr_into (S n) q' 1 in
      if negb first && negb (match Limbs.cmp y s with Lt => true | _ => false end) then Some s
      else isqrt_loop f n x y false
  end.

(** [fn isqrt(s, x, scratch)], returning [s], where [l - 63] and [k - 21]
    are checked, [!((1 << 11) - 1)] is [2 ^ 64 - 2 ^ 11] and [u as f64] is
    [of_u64]. *)
Definition isqrt (n : nat) (x : list Z) : option (list Z) :=
  let* l63 := checked_u 64 (Limbs.bit_len x - 63) in
  let k := l63 / 2 in
  let t := Limbs.shr_into 1 x (2 * k) in
  let u := Z.land (Limbs.limb t 0) (2 ^ 64 - 2 ^ 11) in
  let c :=
    Z.lor (Z.land (to_bits (fsqrt (of_u64 u))) (Z.shiftl 1 52 - 1)) (Z.shiftl 1 52) in
  let* k21 := checked_u 64 (k - 21) in
  isqrt_loop (Z.to_nat (Limbs.val x) + 2) n x (Limbs.shl_into (S n) (c :: nil) k21) true.

(** [a.sqrt(up)], where [exp.rem_euclid(2)] and [exp.div_euclid(2)] are
    [exp mod 2] and [exp / 2], and the [i64] subtraction, which cannot
    overflow, is checked. *)
Definition sqrt (n : nat) (a : dyadic) (up : bool) : option dyadic :=
  if is_zero n a then Some (dy_zero n) else
  if dy_neg a then None else
  let* e := checked_i 64 (dy_exp a / 2 - 32 * Z.of_nat n) in
  let x := Limbs.shl_into (2 * n + 1) (dy_m a) (64 * Z.of_nat n + dy_exp a mod 2) in
  let* s := isqrt n x in
  let* sq := Limbs.mul_into (2 * n + 2) s s in
  round n false s e (match Limbs.cmp sq x with Eq => false | _ => true end) up.

(** [x.round_up(neg)], where [(b - 128) as i32] keeps the low 32 bits. *)
Definition round_up (n : nat) (x : dyadic) (neg : bool) : option f64 :=
  let* b := checked_i 128 (dy_exp x + 64 * Z.of_nat n) in
  if 1025 <=? b then Some (if neg then min_f64 else infinity) else
  if b <=? -1074 then Some (if neg then B754_zero true else from_bits 1) else
  let lo := if (2 <=? n)%nat then Limbs.limb (dy_m x) (n - 2) else 0 in
  let q := Z.lor (Z.shiftl (Limbs.limb (dy_m x) (n - 1)) 64 mod 2 ^ 128) lo in
  let sticky := existsb (fun l => negb (l =? 0)) (firstn (n - 2) (dy_m x)) in
  let* b128 := checked_i 128 (b - 128) in
  Generic.round_up_exact neg q ((b128 + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31) sticky.

(** [x.to_f64(up)] *)
Definition to_f64 (n : nat) (x : dyadic) (up : bool) : option f64 :=
  if is_zero n x then Some zero
  else if up then round_up n x (dy_neg x)
  else let* r := round_up n x (negb (dy_neg x)) in Some (opp r).

(** [x.round_near()], where [(lsb - (b - 128)) as u32] and [lsb as i32]
    are [lsb - (b - 128)] and [lsb], as [b] is in [-1074, 1024] there,
    [kept % 2 == 1] is [kept mod 2 =? 1], and [kept + 1], which stays at
    or below 2 ^ 53, is computed without a check. [DyConvNear.v]
    proves it. *)
Definition round_near (n : nat) (x : dyadic) : option f64 :=
  let* b := checked_i 128 (dy_exp x + 64 * Z.of_nat n) in
  if 1025 <=? b then Some infinity else
  if b <=? -1075 then Some zero else
  let lo := if (2 <=? n)%nat then Limbs.limb (dy_m x) (n - 2) else 0 in
  let q := Z.lor (Z.shiftl (Limbs.limb (dy_m x) (n - 1)) 64 mod 2 ^ 128) lo in
  let sticky := existsb (fun l => negb (l =? 0)) (firstn (n - 2) (dy_m x)) in
  let lsb := Z.max (b - 53) (-1074) in
  let s := lsb - (b - 128) in
  let '(kept, rest) := if s =? 128 then (0, q) else (Z.shiftr q s, Z.land q (Z.shiftl 1 s - 1)) in
  let half := Z.shiftl 1 (s - 1) in
  let kept' :=
    if (half <? rest) || ((rest =? half) && (sticky || (kept mod 2 =? 1))) then kept + 1
    else kept in
  if kept' =? 0 then Some zero else Generic.round_up_exact false kept' lsb false.

(** [x.to_f64_near()] *)
Definition to_f64_near (n : nat) (x : dyadic) : option f64 :=
  if is_zero n x then Some zero
  else if dy_neg x then let* r := round_near n x in Some (opp r)
  else round_near n x.

(** [x.cmp(&y)] of [impl Ord for Dyadic<N>] *)
Definition sign (n : nat) (x : dyadic) : Z :=
  if is_zero n x then 0 else if dy_neg x then -1 else 1.

Definition cmp (n : nat) (x y : dyadic) : comparison :=
  match Z.compare (sign n x) (sign n y) with
  | Eq => if dy_neg x then cmp_abs n y x else cmp_abs n x y
  | o => o
  end.

(** [x.min(y)] and [x.max(y)] of [Ord]: [min] keeps [x] unless [x > y],
    and [max] takes [y] unless [x > y]. *)
Definition dmin (n : nat) (x y : dyadic) : dyadic := match cmp n x y with Gt => y | _ => x end.
Definition dmax (n : nat) (x y : dyadic) : dyadic := match cmp n x y with Gt => x | _ => y end.

(** The functions of [impl Encl<N>]: [Encl::point(x)], [a.neg()], ... *)
Definition encl_point (n : nat) (x : f64) : option encl :=
  let* d := from_f64 n x in Some {| en_lo := d; en_hi := d |}.

Definition encl_neg (n : nat) (a : encl) : encl :=
  {| en_lo := neg n (en_hi a); en_hi := neg n (en_lo a) |}.

Definition encl_add (n : nat) (a b : encl) : option encl :=
  let* lo := add n (en_lo a) (en_lo b) false in
  let* hi := add n (en_hi a) (en_hi b) true in
  Some {| en_lo := lo; en_hi := hi |}.

Definition encl_sub (n : nat) (a b : encl) : option encl :=
  let* lo := sub n (en_lo a) (en_hi b) false in
  let* hi := sub n (en_hi a) (en_lo b) true in
  Some {| en_lo := lo; en_hi := hi |}.

(** [a.mul(&b)]: two products if neither lower bound is negative, and
    otherwise [x.min(y)] chains in the order of the Rust code. *)
Definition encl_mul (n : nat) (a b : encl) : option encl :=
  let '(x, y, c, d) := (en_lo a, en_hi a, en_lo b, en_hi b) in
  if negb (dy_neg x) && negb (dy_neg c) then
    let* lo := mul n x c false in
    let* hi := mul n y d true in
    Some {| en_lo := lo; en_hi := hi |}
  else
  let* xc := mul n x c false in let* xd := mul n x d false in
  let* yc := mul n y c false in let* yd := mul n y d false in
  let* xc' := mul n x c true in let* xd' := mul n x d true in
  let* yc' := mul n y c true in let* yd' := mul n y d true in
  Some {| en_lo := dmin n (dmin n (dmin n xc xd) yc) yd;
          en_hi := dmax n (dmax n (dmax n xc' xd') yc') yd' |}.

(** [a.div(&b)], where the [assert!] is [None]: two quotients if the lower
    bound of the divisor is not negative, and otherwise [x.min(y)] chains
    in the order of the Rust code. *)
Definition encl_div (n : nat) (a b : encl) : option encl :=
  let '(x, y, c, d) := (en_lo a, en_hi a, en_lo b, en_hi b) in
  if negb ((match cmp n c (dy_zero n) with Gt => true | _ => false end)
           || (match cmp n d (dy_zero n) with Lt => true | _ => false end)) then None else
  if negb (dy_neg c) then
    let* lo := div n x (if dy_neg x then c else d) false in
    let* hi := div n y (if dy_neg y then d else c) true in
    Some {| en_lo := lo; en_hi := hi |}
  else
  let* xc := div n x c false in let* xd := div n x d false in
  let* yc := div n y c false in let* yd := div n y d false in
  let* xc' := div n x c true in let* xd' := div n x d true in
  let* yc' := div n y c true in let* yd' := div n y d true in
  Some {| en_lo := dmin n (dmin n (dmin n xc xd) yc) yd;
          en_hi := dmax n (dmax n (dmax n xc' xd') yc') yd' |}.

Definition encl_sqrt (n : nat) (a : encl) : option encl :=
  let* lo := sqrt n (dmax n (en_lo a) (dy_zero n)) false in
  let* hi := sqrt n (en_hi a) true in
  Some {| en_lo := lo; en_hi := hi |}.

Definition encl_mul_u64 (n : nat) (a : encl) (k : Z) : option encl :=
  let* lo := mul_u64 n (en_lo a) k false in
  let* hi := mul_u64 n (en_hi a) k true in
  Some {| en_lo := lo; en_hi := hi |}.

Definition encl_div_u64 (n : nat) (a : encl) (k : Z) : option encl :=
  let* lo := div_u64 n (en_lo a) k false in
  let* hi := div_u64 n (en_hi a) k true in
  Some {| en_lo := lo; en_hi := hi |}.

Definition encl_shl (n : nat) (a : encl) (k : Z) : option encl :=
  let* lo := shl n (en_lo a) k in
  let* hi := shl n (en_hi a) k in
  Some {| en_lo := lo; en_hi := hi |}.

(** [fn round_bounds<N, E>(f: &E, up: bool) -> (f64, f64)], for [ev n] the
    [f.eval::<N>()] of [N = n], [None] where it panics. *)
Definition round_bounds (ev : nat -> option encl) (n : nat) (up : bool) : option (f64 * f64) :=
  let* x := ev n in
  let* lo := to_f64 n (en_lo x) up in
  let* hi := to_f64 n (en_hi x) up in
  Some (lo, hi).

(** [fn ziv_at<N, E>(f: &E, up: bool) -> Option<f64>] *)
Definition ziv_at (ev : nat -> option encl) (n : nat) (up : bool) : option (option f64) :=
  let* (lo, hi) := round_bounds ev n up in
  Some (if eq lo hi then Some lo else None).

(** [fn ziv_cap<E>(f: &E, up: bool) -> f64], where [!up] is [negb up]. *)
Definition ziv_cap (ev : nat -> option encl) (up : bool) : option f64 :=
  let* (lo, hi) := round_bounds ev 64 up in
  Some (if eq lo hi || negb up then lo else hi).

(** The levels [levels] of [fn ziv]'s [try_levels!]: [Some (Some x)] at the
    first that passes, [Some None] if none does, [None] where one panics. *)
Fixpoint ziv_levels (ev : nat -> option encl) (up : bool) (start : nat) (levels : list nat)
  : option (option f64) :=
  match levels with
  | nil => Some None
  | n :: ls =>
      if (start <=? n)%nat then
        let* r := ziv_at ev n up in
        match r with Some x => Some (Some x) | None => ziv_levels ev up start ls end
      else ziv_levels ev up start ls
  end.

(** [fn ziv<E>(f: &E, up: bool, start: usize) -> f64]. The statements of
    [fn ziv] under [#[cfg(test)]], which record the levels that it uses in
    [ZIV_LEVEL], are not transcribed: only the tests compile them, and they
    change no result. *)
Definition ziv (ev : nat -> option encl) (up : bool) (start : nat) : option f64 :=
  let* r := ziv_levels ev up start (1 :: 2 :: 4 :: 8 :: 16 :: 32 :: nil)%nat in
  match r with Some x => Some x | None => ziv_cap ev up end.

(** The same, rounded to nearest: [fn round_bounds_near<N, E>(f: &E) ->
    (f64, f64)], [fn ziv_near_at], [fn ziv_near_cap] and [fn ziv_near],
    where [lo.to_bits() & 1] is [Z.land (to_bits lo) 1].
    [DyDriverNear.v] proves them. *)
Definition round_bounds_near (ev : nat -> option encl) (n : nat) : option (f64 * f64) :=
  let* x := ev n in
  let* lo := to_f64_near n (en_lo x) in
  let* hi := to_f64_near n (en_hi x) in
  Some (lo, hi).

Definition ziv_near_at (ev : nat -> option encl) (n : nat) : option (option f64) :=
  let* (lo, hi) := round_bounds_near ev n in
  Some (if to_bits lo =? to_bits hi then Some lo else None).

Definition ziv_near_cap (ev : nat -> option encl) : option f64 :=
  let* (lo, hi) := round_bounds_near ev 64 in
  Some (if (to_bits lo =? to_bits hi) || (Z.land (to_bits lo) 1 =? 0) then lo else hi).

Fixpoint ziv_near_levels (ev : nat -> option encl) (start : nat) (levels : list nat)
  : option (option f64) :=
  match levels with
  | nil => Some None
  | n :: ls =>
      if (start <=? n)%nat then
        let* r := ziv_near_at ev n in
        match r with Some x => Some (Some x) | None => ziv_near_levels ev start ls end
      else ziv_near_levels ev start ls
  end.

(** As [ziv], the statements under [#[cfg(test)]] are not transcribed. *)
Definition ziv_near (ev : nat -> option encl) (start : nat) : option f64 :=
  let* r := ziv_near_levels ev start (1 :: 2 :: 4 :: 8 :: 16 :: 32 :: nil)%nat in
  match r with Some x => Some x | None => ziv_near_cap ev end.

End Dyadic.

(** ** ln 2, ln 10 and π for the dyadic kernel

    The tables and [split] of [src/dyadic/consts.rs]. [DyConst.v] proves
    the bounds that the comments of [ln2] and [ln10] state, and
    [DyConstPi.v] that of [pi]. *)
Module DyadicConsts.

Import ListNotations.

(** [const LN2: [u64; 66]], floor(ln 2 * 2^4224), the least significant
    limb first. *)
Definition LN2 : list Z := [
  0xc0b1b31d8a0e23fa; 0x85db6ab03a49bd0d; 0x175eb4afc8daadd8; 0xf07afff3a892374e;
  0x8f6826250dea891e; 0xcecb72f19c38339d; 0x5f6f7cebac9f45ae; 0x6c472096e76115c0;
  0x972cd18bfbbd9d42; 0x0ab111bbbd67c724; 0x473826fda0c238b9; 0x61c1696dd24aaebd;
  0x156e0c292413d5e3; 0x95184460dc4e7487; 0xd7622658901e646a; 0xef2f0ce2d7373958;
  0x2ac5b61cc4e9207c; 0x57339ba2beba7d05; 0x0060e49908391a0c; 0x621363196af50302;
  0x05c128d53d0bd2f9; 0x36e02b20cee886b9; 0x0bbb16faf3d949f2; 0x422183edc9942109;
  0x5e9222b88c66d3c5; 0x61affd446b1ca3cf; 0x268a5c1f9538b982; 0x8d6f5177fbcf0755;
  0xa17293d1228a4ef9; 0x44a02554731cdc8e; 0x96d4e6d330af889b; 0x5570b6c68f969834;
  0x7598a1951ae273ee; 0x4d162db3b365853d; 0x5f50b5185064c18b; 0x078f735d1b2db31b;
  0xae313cdb6c606cb1; 0x955d5179b1e17b9d; 0x0c480a5417350d2c; 0x074db6015cfe7aa3;
  0x6a9c7f8a5e148e82; 0x25669b333564a337; 0x4c1a1e0bd1d6095d; 0xcccc4e659393514c;
  0xc943e732b479cd33; 0x17460775db8990e5; 0x7d2e23de1400b396; 0xee569d6dfc1efa15;
  0x610d30f88fe551a2; 0x07f4ca11fb5bfb90; 0xda2d97c50f3fd5c6; 0x655fa1872f20e3a2;
  0xf5dfa6bd38303248; 0x72ce87b19d6548ca; 0x256fa0ec7657f74b; 0xb9ea9bc3b136603b;
  0x1acbda11317c387e; 0x3e96ca16224ae8c5; 0x27573b291169b825; 0xed2eae35c1382144;
  0x559552fb4afa1b10; 0xe7b876206debac98; 0x8a0d175b8baafa2b; 0x40f343267298b62d;
  0xc9e3b39803f2f6af; 0xb17217f7d1cf79ab].

(** [const LN10: [u64; 66]], floor(ln 10 * 2^4222), the least significant
    limb first. *)
Definition LN10 : list Z := [
  0xfa9d8c598c574502; 0xfb5f06c358ac8f70; 0x8e668aeaba83c7f8; 0xb81c4a5b53d49ea6;
  0x48a93f5f5e3b6eb4; 0xa2d6fe91388e9e3e; 0x4b40ed7a56c6cdcd; 0xc4b83301006bf062;
  0x1be5a9a967fddc57; 0xff3065c40cfceec8; 0x89bf752fb5dfb353; 0x6a36ceccb2d5ae5b;
  0xbc1261c8b3e4daad; 0xdf3ccbb3189da49d; 0xd006f8b4be145a2a; 0x99d6d20ea2defd2b;
  0xb6524dc18c167e86; 0xed69b13dc1a03730; 0xf42c58def8a3c52d; 0xf6ff363db00b6b33;
  0xa0d9c260794a976f; 0x421ef5e0b00410a0; 0xdef85a05eb56323a; 0x8fcd08324a7b32a6;
  0x0a62d18e478f7bd5; 0x4d5e843f20642b97; 0x1f1d366c20663834; 0xbc64ea806e198566;
  0xaa6604a5324ec3dc; 0xb5e4b1c8c0e5a10a; 0x3b70fcda2d732d47; 0x0942617819127a6e;
  0x3982a78ca45ddfc8; 0xef99c8e5f6974f36; 0x4cb0466d61ba648e; 0xad6bfbffd821ba0a;
  0xe38a5700ffde2db1; 0xf77e37604e943960; 0xa949eaaadf69e8a5; 0xe88047f17b0d9b50;
  0x3848c8d25faf1bca; 0x3dfd3c51748e6d6e; 0xaf88486ea9b7401e; 0xf47fa96deb271060;
  0x45765cde268339db; 0xe40bf3cc1e14126a; 0xdb1d28ea57d4fdc0; 0xa47ecb26978c5d4f;
  0x9cd5b42e6a271619; 0xe2478fcaad3aee98; 0x469ea58e9305e981; 0x5b08b057d5ede20f;
  0x8e93368d44789c4f; 0xca67b35b23605085; 0x5161bb49d219c7bb; 0xef66ceb04ab3c6fa;
  0x765aa6c3b0d831fb; 0x782cf8a28a8c911e; 0xfb8f788402e516d6; 0x2c622418410be2da;
  0xcc70cbc02c5f0d68; 0x962f02d7b1a8105c; 0x83c61e8201f02d72; 0xe28fecf9da5df90e;
  0xea56d62b82d30a28; 0x935d8dddaaa8ac16].

(** [fn split<N>(t: &[u64; 66], e: i64, z: u32) -> (Dyadic<N>, Encl<N>)]:
    [m] is [t[66 - N..]] with [m[0] &= u64::MAX << z], and [w] the limbs
    [t[..67 - N]] with [w[66 - N] &= (1 << z) - 1], followed by the zero
    limb [w[67 - N]] that [limbs::add_assign(&mut w[..68 - N], &[1])]
    carries into. *)
Definition split (n : nat) (t : list Z) (e : Z) (z : Z) : option (Dyadic.dyadic * Dyadic.encl) :=
  let top := skipn (66 - n) t in
  let m := Limbs.update top 0 (Z.land (Limbs.limb top 0) (Z.shiftl (2 ^ 64 - 1) z mod 2 ^ 64) :: nil) in
  let h := {| Dyadic.dy_neg := false; Dyadic.dy_exp := e + 64 * Z.of_nat (66 - n); Dyadic.dy_m := m |} in
  let w0 := firstn (67 - n) t in
  let w := Limbs.update w0 (66 - n) (Z.land (Limbs.limb w0 (66 - n)) (Z.shiftl 1 z - 1) :: nil) in
  let* lo := Dyadic.round n false w e false false in
  let w' := fst (Limbs.add_assign (w ++ 0 :: nil) (1 :: nil)) in
  let* hi := Dyadic.round n false w' e false true in
  Some (h, {| Dyadic.en_lo := lo; Dyadic.en_hi := hi |}).

(** [fn ln2<N>()] and [fn ln10<N>()] *)
Definition ln2 (n : nat) : option (Dyadic.dyadic * Dyadic.encl) := split n LN2 (-4224) 12.
Definition ln10 (n : nat) : option (Dyadic.dyadic * Dyadic.encl) := split n LN10 (-4222) 53.

(** [const PI: [u64; 66]], floor(π * 2^4222), the least significant limb
    first. *)
Definition PI : list Z := [
  0xf8ff9406ad9e530e; 0xc9751e763dba37bd; 0xc1d4dcb2602646de; 0x36c3fab4d27c7026;
  0x4df435c934028492; 0x86ffb7dc90a6c08f; 0x93b4ea988d8fddc1; 0xd0069127d5b05aa9;
  0xb81bdd762170481c; 0x1f612970cee2d7af; 0x233ba186515be7ed; 0x99b2964fa090c3a2;
  0x287c59474e6bc05d; 0x2e8efc141fbecaa6; 0xdbbbc2db04de8ef9; 0x2583e9ca2ad44ce8;
  0x1a946834b6150bda; 0x99c327186af4e23c; 0x88719a10bdba5b26; 0x1a723c12a787e6d7;
  0x4b82d120a9210801; 0x43db5bfce0fd108e; 0x08e24fa074e5ab31; 0x770988c0bad946e2;
  0xbbe117577a615d6c; 0x521f2b18177b200c; 0xd87602733ec86a64; 0xf12ffa06d98a0864;
  0xcee3d2261ad2ee6b; 0x1e8c94e04a25619d; 0xabf5ae8cdb0933d7; 0xb3970f85a6e1e4c7;
  0x8aea71575d060c7d; 0xecfb850458dbef0a; 0xa85521abdf1cba64; 0xad33170d04507a33;
  0x15728e5a8aaac42d; 0x15d2261898fa0510; 0x3995497cea956ae5; 0xde2bcbf695581718;
  0xb5c55df06f4c52c9; 0x9b2783a2ec07a28f; 0xe39e772c180e8603; 0x32905e462e36ce3b;
  0xf1746c08ca18217c; 0x670c354e4abc9804; 0x9ed529077096966d; 0x1c62f356208552bb;
  0x83655d23dca3ad96; 0x69163fa8fd24cf5f; 0x98da48361c55d39a; 0xc2007cb8a163bf05;
  0x49286651ece45b3d; 0xae9f24117c4b1fe6; 0xee386bfb5a899fa5; 0x0bff5cb6f406b7ed;
  0xf44c42e9a637ed6b; 0xe485b576625e7ec6; 0x4fe1356d6d51c245; 0x302b0a6df25f1437;
  0xef9519b3cd3a431b; 0x514a08798e3404dd; 0x020bbea63b139b22; 0x29024e088a67cc74;
  0xc4c6628b80dc1cd1; 0xc90fdaa22168c234].

(** [fn pi<N>() -> Encl<N>]: [m] is [PI[66 - N..]], and the mantissa of
    [hi] is [m] after [m[0] += 1], a [u64] addition, which cannot
    overflow, as no limb of [PI] is [u64::MAX], computed without a
    check. *)
Definition pi (n : nat) : option Dyadic.encl :=
  let m := skipn (66 - n) PI in
  let lo :=
    {| Dyadic.dy_neg := false; Dyadic.dy_exp := -4222 + 64 * Z.of_nat (66 - n); Dyadic.dy_m := m |} in
  let m := Limbs.update m 0 (Limbs.limb m 0 + 1 :: nil) in
  let hi := {| Dyadic.dy_neg := false; Dyadic.dy_exp := Dyadic.dy_exp lo; Dyadic.dy_m := m |} in
  Some {| Dyadic.en_lo := lo; Dyadic.en_hi := hi |}.

End DyadicConsts.

(** ** The rounding tests of the fast paths

    The functions of [src/dyadic/fast.rs] except its tests and the
    test-only switch and counter ([set_fast_path], [fast_counts]), which
    only the tests compile and which change no result. The functions
    never panic, so their [option] is Rust's [Option]. [FastRound.v]
    proves [round_dir] and [round_near], [FastRoundErr.v] [two_sum],
    [normalize], [round_dir_err] and [round_near_err], [FastDiv.v]
    [dd_div], [FastDdSqrt.v] [dd_sqrt], [FastRoundSub.v] [round_dir_sub]
    and [round_near_sub], and [FastRoundWide.v] [round_dir_wide] and
    [round_near_wide]. *)
Module Fast.

(** [ERR], [NEAR1] and [NEAR0]: 2^-68, 2^-53 - 2^-68 and 2^-54 - 2^-68,
    and the literal [1.0]. *)
Definition err : f64 := from_bits 0x3bb0000000000000.
Definition near1 : f64 := from_bits 0x3c9fffc000000000.
Definition near0 : f64 := from_bits 0x3c8fff8000000000.
Definition one : f64 := from_bits 0x3ff0000000000000.

(** [pub(crate) fn fast_two_sum(a: f64, b: f64) -> (f64, f64)] *)
Definition fast_two_sum (a b : f64) : f64 * f64 :=
  let s := add a b in
  (s, add b (sub a s)).

(** [pub(crate) fn scale(r: f64, e: i64) -> f64], where
    [(e + 1023) as u64] is [(e + 1023) mod 2^64], and [<< 52] drops the
    bits above 64. *)
Definition scale (r : f64) (e : Z) : f64 :=
  mul r (from_bits (Z.shiftl ((e + 1023) mod 2^64) 52 mod 2^64)).

(** [pub(crate) fn round_dir(h: f64, l: f64, e: i64, up: bool) ->
    Option<f64>], where [up as u64] is [Z.b2z up], [l.to_bits() >> 63]
    is [Z.shiftr (to_bits l) 63], and the sum [h.to_bits() + up as u64 -
    (l.to_bits() >> 63)] is the same sum of integers: it stays within
    [u64] for the [h] between 1/2 and 2 that the fast paths pass, which
    [FastRound.round_dir_correct] assumes. [FastRound.round_dir_eq]
    shows that it is the test by the comparisons [l > ERR] and
    [l < -ERR]. *)
Definition round_dir (h l : f64) (e : Z) (up : bool) : option f64 :=
  if gt (fabs l) err
  then Some (scale (from_bits (to_bits h + Z.b2z up - Z.shiftr (to_bits l) 63)) e)
  else None.

(** [pub(crate) fn round_near(h: f64, l: f64, e: i64) -> Option<f64>] *)
Definition round_near (h l : f64) (e : Z) : option f64 :=
  let above := if ge h one then near1 else near0 in
  let below := if gt h one then near1 else near0 in
  if lt l above && gt l (opp below) then Some (scale h e) else None.

(** [GAP1] and [GAP0]: 2^-53 and 2^-54, and the literal [2.0]. *)
Definition gap1 : f64 := from_bits 0x3ca0000000000000.
Definition gap0 : f64 := from_bits 0x3c90000000000000.
Definition two : f64 := from_bits 0x4000000000000000.

(** [pub(crate) fn two_sum(a: f64, b: f64) -> (f64, f64)] *)
Definition two_sum (a b : f64) : f64 * f64 :=
  let s := add a b in
  let a1 := sub s b in
  let b1 := sub s a1 in
  (s, add (sub a a1) (sub b b1)).

(** [pub(crate) fn normalize(h: f64, l: f64) -> (f64, f64, i64)], where
    [(h.to_bits() >> 52) as i64] is [Z.shiftr (to_bits h) 52]. *)
Definition normalize (h l : f64) : f64 * f64 * Z :=
  let k := Z.shiftr (to_bits h) 52 - 1023 in
  (scale h (- k), scale l (- k), k).

(** [pub(crate) fn dd_div(nh: f64, nl: f64, dh: f64, dl: f64) -> (f64,
    f64)], where [fma] is [FMA], as in [DyadicExp.fast_exp]. *)
Definition dd_div (fma : bool) (nh nl dh dl : f64) : f64 * f64 :=
  let qh := div nh dh in
  let p := mul qh dh in
  let pe := Generic.two_prod_err fma qh dh p in
  let r := sub (add (sub (sub nh p) pe) nl) (mul qh dl) in
  fast_two_sum qh (div r dh).

(** [pub(crate) fn round_dir_err(h: f64, l: f64, e: i64, err: f64, up:
    bool) -> Option<f64>], where the sum of the bits is as in
    [round_dir], for an [h] between 1/2 and 2, which the function
    checks. [FastRoundErr.round_dir_err_eq] shows that, for a finite [err
    >= 0], it is the test by the comparisons [l > err] and [l < -err]. *)
Definition round_dir_err (h l : f64) (e : Z) (err : f64) (up : bool) : option f64 :=
  if gt h half && lt h two && gt (fabs l) err
  then Some (scale (from_bits (to_bits h + Z.b2z up - Z.shiftr (to_bits l) 63)) e)
  else None.

(** [pub(crate) fn round_near_err(h: f64, l: f64, e: i64, err: f64) ->
    Option<f64>] *)
Definition round_near_err (h l : f64) (e : Z) (err : f64) : option f64 :=
  let above := if ge h one then sub gap1 err else sub gap0 err in
  let below := if gt h one then sub gap1 err else sub gap0 err in
  if gt h half && lt h two && lt l above && gt l (opp below) then Some (scale h e) else None.

(** [SUB_ERR], [SUB_NEAR] and [SUB_FAR]: 2^-67, 2^-53 - 2^-67 and 2^-53 +
    2^-67. *)
Definition sub_err : f64 := from_bits 0x3bc0000000000000.
Definition sub_near : f64 := from_bits 0x3c9fff8000000000.
Definition sub_far : f64 := from_bits 0x3ca0004000000000.

(** [fn sub_unit(e: i64) -> f64], where [(1 - e) as u64] is
    [(1 - e) mod 2^64], and [<< 52] drops the bits above 64. *)
Definition sub_unit (e : Z) : f64 := from_bits (Z.shiftl ((1 - e) mod 2^64) 52 mod 2^64).

(** [fn round_dir_sub(h: f64, l: f64, e: i64, up: bool) -> Option<f64>],
    where [up as u64] is [Z.b2z up], [u.to_bits() >> 63] is [Z.shiftr
    (to_bits u) 63], and the sums of bits [s.to_bits() + up as u64 -
    (u.to_bits() >> 63)] and [r.to_bits() - c.to_bits()] are the same
    sums of integers: they stay within [u64] for the [h] and [e] that
    [FastRoundSub.round_dir_sub_correct] assumes. As in [round_dir], the
    step from [s] by the sign bit of [u] is the one that the comparisons
    [u > b] and [u < -b] choose, for the [b > 0] here
    ([FastRound.dir_step_cases]). *)
Definition round_dir_sub (h l : f64) (e : Z) (up : bool) : option f64 :=
  let c := sub_unit e in
  let '(s, t) := fast_two_sum c h in
  let u := add t l in
  let b := mul c sub_err in
  let r := if ge s (mul two c) then None
    else if gt (fabs u) b
    then Some (from_bits (to_bits s + Z.b2z up - Z.shiftr (to_bits u) 63))
    else None in
  match r with Some r => Some (from_bits (to_bits r - to_bits c)) | None => None end.

(** [fn round_near_sub(h: f64, l: f64, e: i64) -> Option<f64>], where
    [s.to_bits() + 1], [s.to_bits() - 1] and [r.to_bits() - c.to_bits()]
    are [to_bits s + 1], [to_bits s - 1] and [to_bits r - to_bits c]:
    they stay within [u64] for the [h] and [e] that
    [FastRoundSub.round_near_sub_correct] assumes. *)
Definition round_near_sub (h l : f64) (e : Z) : option f64 :=
  let c := sub_unit e in
  let '(s, t) := fast_two_sum c h in
  let u := add t l in
  let b := mul c sub_near in
  let r := if ge s (mul two c) then None
    else if lt u b && gt u (opp b) then Some s
    else if gt u (mul c sub_far) then Some (from_bits (to_bits s + 1))
    else if lt u (opp (mul c sub_far)) then Some (from_bits (to_bits s - 1))
    else None in
  match r with Some r => Some (from_bits (to_bits r - to_bits c)) | None => None end.

(** [pub(crate) fn round_dir_wide(h: f64, l: f64, e: i64, up: bool) ->
    Option<f64>] and [pub(crate) fn round_near_wide(h: f64, l: f64, e:
    i64) -> Option<f64>]. [FastRoundSub.v] proves [round_dir_sub] and
    [round_near_sub], and [FastRoundWide.v] these two. *)
Definition round_dir_wide (h l : f64) (e : Z) (up : bool) : option f64 :=
  if (1023 <? e)%Z then None
  else if (e <? -1022)%Z || ((e =? -1022)%Z && le h one) then round_dir_sub h l e up
  else round_dir h l e up.
Definition round_near_wide (h l : f64) (e : Z) : option f64 :=
  if (1023 <? e)%Z then None
  else if (e <? -1022)%Z || ((e =? -1022)%Z && le h one) then round_near_sub h l e
  else round_near h l e.

(** [fn round_dir_sub_err(h: f64, l: f64, e: i64, err: f64, up: bool) ->
    Option<f64>], where [r] is the bits of the result, [s.to_bits() &
    ((1 << 52) - 1)] is [Z.land (to_bits s) (Z.shiftl 1 52 - 1)], [up as
    u64] and [u.to_bits() >> 63] are as in [round_dir_sub], and the sum
    [(s.to_bits() & ((1 << 52) - 1)) + up as u64 - (u.to_bits() >> 63)]
    is the same sum of integers: it stays within [u64] for the arguments
    that [FastRoundWideErr.round_dir_sub_err_correct] assumes. As in
    [round_dir_sub], the step by the sign bit of [u] is the one that the
    comparisons [u > b] and [u < -b] choose. *)
Definition round_dir_sub_err (h l : f64) (e : Z) (err : f64) (up : bool) : option f64 :=
  let c := sub_unit e in
  let '(s, t) := fast_two_sum c h in
  let u := add t l in
  let b := mul c (mul two err) in
  let r := if ge s (mul two c) then None
    else if gt (fabs u) b
    then Some (Z.land (to_bits s) (Z.shiftl 1 52 - 1) + Z.b2z up - Z.shiftr (to_bits u) 63)
    else None in
  match r with Some r => Some (from_bits r) | None => None end.

(** [fn round_near_sub_err(h: f64, l: f64, e: i64, err: f64) ->
    Option<f64>], with the bits as in [round_near_sub]. *)
Definition round_near_sub_err (h l : f64) (e : Z) (err : f64) : option f64 :=
  let c := sub_unit e in
  let '(s, t) := fast_two_sum c h in
  let u := add t l in
  let b := mul c (sub gap1 (mul two err)) in
  let r := if ge s (mul two c) then None
    else if lt u b && gt u (opp b) then Some s
    else if gt u (mul c (add gap1 (mul two err))) then Some (from_bits (to_bits s + 1))
    else if lt u (opp (mul c (add gap1 (mul two err)))) then Some (from_bits (to_bits s - 1))
    else None in
  match r with Some r => Some (from_bits (to_bits r - to_bits c)) | None => None end.

(** [pub(crate) fn round_dir_wide_err(h: f64, l: f64, e: i64, err: f64,
    up: bool) -> Option<f64>] and [pub(crate) fn round_near_wide_err(h:
    f64, l: f64, e: i64, err: f64) -> Option<f64>].
    [FastRoundWideErr.v] proves the four. *)
Definition round_dir_wide_err (h l : f64) (e : Z) (err : f64) (up : bool) : option f64 :=
  if (1023 <? e)%Z then None
  else if (e <? -1022)%Z || ((e =? -1022)%Z && le h one) then round_dir_sub_err h l e err up
  else round_dir_err h l e err up.
Definition round_near_wide_err (h l : f64) (e : Z) (err : f64) : option f64 :=
  if (1023 <? e)%Z then None
  else if (e <? -1022)%Z || ((e =? -1022)%Z && le h one) then round_near_sub_err h l e err
  else round_near_err h l e err.

(** [pub(crate) fn xor_sign(r: f64, s: f64) -> f64], where [1 << 63] is
    [Z.shiftl 1 63], and [^] and [&] of [u64]s are [Z.lxor] and [Z.land]
    of the nonnegative integers. [Encoding.xor_sign_eq] shows that it is
    [opp r] where [Bsign s] and [r] otherwise. *)
Definition xor_sign (r s : f64) : f64 :=
  from_bits (Z.lxor (to_bits r) (Z.land (to_bits s) (Z.shiftl 1 63))).

(** [pub(crate) fn round_dir_signed(h: f64, l: f64, e: i64, up: bool) ->
    Option<f64>] and [pub(crate) fn round_near_signed(h: f64, l: f64, e:
    i64) -> Option<f64>], with the bits as in [round_dir], where
    [h.is_sign_negative()] is [Bsign h], as [h] is not NaN here, [a != b]
    of [bool]s is [xorb a b], [(l.to_bits() ^ b) >> 63] is [Z.shiftr
    (Z.lxor (to_bits l) (to_bits h)) 63], and [h.abs()] is [fabs h].
    [FastSign.v] proves them. *)
Definition round_dir_signed (h l : f64) (e : Z) (up : bool) : option f64 :=
  if gt (fabs l) err
  then Some (scale (from_bits (to_bits h + Z.b2z (xorb up (Bsign h))
                               - Z.shiftr (Z.lxor (to_bits l) (to_bits h)) 63)) e)
  else None.
Definition round_near_signed (h l : f64) (e : Z) : option f64 :=
  let t := fabs h in
  let m := xor_sign l h in
  let above := if ge t one then near1 else near0 in
  let below := if gt t one then near1 else near0 in
  if lt m above && gt m (opp below) then Some (scale h e) else None.

(** [pub(crate) fn round_dir_signed_branch(h: f64, l: f64, e: i64, up:
    bool) -> Option<f64>] and [pub(crate) fn round_near_signed_branch(h:
    f64, l: f64, e: i64) -> Option<f64>], where [.map(|r| -r)] is the
    [match]. [FastSign.v] proves them. *)
Definition round_dir_signed_branch (h l : f64) (e : Z) (up : bool) : option f64 :=
  if lt h zero then
    match round_dir (opp h) (opp l) e (negb up) with Some r => Some (opp r) | None => None end
  else round_dir h l e up.
Definition round_near_signed_branch (h l : f64) (e : Z) : option f64 :=
  if lt h zero then
    match round_near (opp h) (opp l) e with Some r => Some (opp r) | None => None end
  else round_near h l e.

(** [pub(crate) fn dd_sqrt(ah: f64, al: f64) -> (f64, f64)], where
    [ah.sqrt()] is [fsqrt ah] and [fma] is [FMA], as in [dd_div].
    [FastDdSqrt.v] proves it. *)
Definition dd_sqrt (fma : bool) (ah al : f64) : f64 * f64 :=
  let s := fsqrt ah in
  let p := mul s s in
  let pe := Generic.two_prod_err fma s s p in
  let c := div (add (sub (sub ah p) pe) al) (mul two s) in
  fast_two_sum s c.

End Fast.

(** ** The wide integer products of the dyadic kernel

    The functions of [src/dyadic/wide.rs], which the accurate phases of
    [src/dyadic/pow/acc.rs], [src/dyadic/atan/acc.rs] and
    [src/dyadic/atan/acc_atan2.rs] share: the
    product of two [u128]s as its high and low 128 bits, that product or
    a 256-bit number shifted right and rounded down and up, and bounds on
    a magnitude made signed. The [u128]s, [i128]s and [i64]s are [Z]s,
    and the operations that cannot overflow are computed without a check.
    [AccPowArith.v] proves them. *)
Module Wide.

(** [M64]. *)
Definition m64 : Z := 2 ^ 64 - 1.

(** [fn mul_wide(a: u128, b: u128) -> (u128, u128)], where [mid << 64],
    which drops the bits of [mid] from 2 ^ 64 up, is
    [Z.shiftl mid 64 mod 2 ^ 128]. *)
Definition mul_wide (a b : Z) : Z * Z :=
  let a0 := Z.land a m64 in
  let a1 := Z.shiftr a 64 in
  let b0 := Z.land b m64 in
  let b1 := Z.shiftr b 64 in
  let p00 := a0 * b0 in
  let p01 := a0 * b1 in
  let p10 := a1 * b0 in
  let p11 := a1 * b1 in
  let mid := Z.shiftr p00 64 + Z.land p01 m64 + Z.land p10 m64 in
  (p11 + Z.shiftr p01 64 + Z.shiftr p10 64 + Z.shiftr mid 64,
   Z.lor (Z.shiftl mid 64 mod 2 ^ 128) (Z.land p00 m64)).

(** [fn shr_dn((hi, lo): (u128, u128), s: i64) -> Option<u128>], where
    the [<<]s of [u128]s, which drop the bits from 2 ^ 128 up, are
    [mod 2 ^ 128], and the [&&], whose right side is not evaluated where
    its left is false, is [&&] of [bool]s. *)
Definition shr_dn (p : Z * Z) (s : Z) : option Z :=
  let '(hi, lo) := p in
  if 256 <=? s then Some 0
  else if 128 <=? s then Some (Z.shiftr hi (s - 128))
  else if 0 <? s then
    if negb (Z.shiftr hi s =? 0) then None
    else Some (Z.lor (Z.shiftl hi (128 - s) mod 2 ^ 128) (Z.shiftr lo s))
  else if negb (hi =? 0) then None
  else if s =? 0 then Some lo
  else if (-128 <? s) && (Z.shiftr lo (128 + s) =? 0) then Some (Z.shiftl lo (- s) mod 2 ^ 128)
  else if lo =? 0 then Some 0
  else None.

(** [fn shr_up((hi, lo): (u128, u128), s: i64) -> Option<u128>], where
    [q.checked_add(..)] is [checked_u 128]. *)
Definition shr_up (p : Z * Z) (s : Z) : option Z :=
  let '(hi, lo) := p in
  let* q := shr_dn (hi, lo) s in
  let dropped :=
    if 256 <=? s then negb (Z.lor hi lo =? 0)
    else if 128 <=? s then negb (lo =? 0) || negb (Z.land hi (Z.shiftl 1 (s - 128) - 1) =? 0)
    else if 0 <? s then negb (Z.land lo (Z.shiftl 1 s - 1) =? 0)
    else false in
  checked_u 128 (q + (if dropped then 1 else 0)).

(** [fn mul_dn(a: u128, b: u128, s: u32) -> u128] and [fn mul_up(a: u128,
    b: u128, s: u32) -> u128], as [shr_dn] for [0 < s < 128]. *)
Definition mul_dn (a b s : Z) : Z :=
  let '(hi, lo) := mul_wide a b in
  Z.lor (Z.shiftl hi (128 - s) mod 2 ^ 128) (Z.shiftr lo s).

Definition mul_up (a b s : Z) : Z :=
  let '(hi, lo) := mul_wide a b in
  Z.lor (Z.shiftl hi (128 - s) mod 2 ^ 128) (Z.shiftr lo s)
  + (if Z.land lo (Z.shiftl 1 s - 1) =? 0 then 0 else 1).

(** [fn signed(neg: bool, lo: u128, hi: u128) -> Option<(i128, i128)>],
    where [i128::try_from(..).ok()] is [checked_i 128]. *)
Definition signed (neg : bool) (lo hi : Z) : option (Z * Z) :=
  let* lo := checked_i 128 lo in
  let* hi := checked_i 128 hi in
  Some (if neg then (- hi, - lo) else (lo, hi)).

End Wide.

(** ** The exponential and hyperbolic functions of the dyadic kernel

    The functions of [src/dyadic/exp.rs]: [exp_dir x up] is [exp(x, up)],
    and the same for [exp2], [exp10], [sinh], [cosh] and [tanh], with
    [None] where the Rust function panics: an [assert!] of this file or
    any operation of the kernel that panics. The [Eval]s are the
    functions [ev_exp x] and the others of a level [n]. [DyExpCore.v],
    [DyExp.v] and [DyHyp.v] prove them, with the rules before the loop
    proved in [DyExpRules.v], [DyHypRules.v], [DySinhTiny.v] and
    [DyTanhTiny.v], [DyExpPoint.v] and [DyExpExact.v] show that they
    return the result at every finite argument at which it is an [f64]
    (for [sinh] and [cosh], under the hypothesis [exp_not_quadratic] of
    [ExpQuadratic.v]), and [DyPoint.v] makes a [point] of them with
    [DyDriver.ziv_strict] for [ziv] (the section [Driver] below). *)
Module DyadicExp.

(** The [f64] literals of the file, written with [from_bits]: [1.0],
    [2.0], [-1.0], [-2.0], [f64::NEG_INFINITY], [f64::MAX], [1.0 +
    f64::EPSILON], [1.0 - f64::EPSILON / 2.0], [f64::from_bits(1)], and
    [std::f64::consts::LOG2_E] and [LOG2_10]. *)
Definition one : f64 := from_bits 0x3ff0000000000000.
Definition two : f64 := from_bits 0x4000000000000000.
Definition m_one : f64 := from_bits 0xbff0000000000000.
Definition m_two : f64 := from_bits 0xc000000000000000.
Definition neg_infinity : f64 := from_bits 0xfff0000000000000.
Definition max_f64 : f64 := from_bits 0x7fefffffffffffff.
Definition one_plus_ulp : f64 := from_bits 0x3ff0000000000001.
Definition one_minus_ulp : f64 := from_bits 0x3fefffffffffffff.
Definition min_pos : f64 := from_bits 1.
Definition log2_e : f64 := from_bits 0x3ff71547652b82fe.
Definition log2_10 : f64 := from_bits 0x400a934f0979a371.

(** [TINY_HYP], [TINY_EXP] and [TINY_EXP10]: 2^-26, 2^-54 and 2^-56. *)
Definition tiny_hyp : f64 := from_bits 0x3e50000000000000.
Definition tiny_exp : f64 := from_bits 0x3c90000000000000.
Definition tiny_exp10 : f64 := from_bits 0x3c70000000000000.

(** [TINY_NEAR]: 2^-27. *)
Definition tiny_near : f64 := from_bits 0x3e40000000000000.

(** [POW10[k]], the literal [1e<k>], which is 10^k rounded to nearest. *)
Definition pow10 (k : Z) : f64 := binary_normalize 53 1024 _ _ mode_NE (10 ^ k) 0 false.

(** [c as i64], which saturates, and is 0 for NaN. *)
Definition to_i64 (c : f64) : Z :=
  match c with
  | B754_infinity s => if s then - 2 ^ 63 else 2 ^ 63 - 1
  | _ => Z.max (- 2 ^ 63) (Z.min (2 ^ 63 - 1) (Btrunc c))
  end.

(** [v as i32] of a [u64] [v], which keeps its low 32 bits, read in
    two's complement. *)
Definition low_i32 (v : Z) : Z :=
  let w := v mod 2 ^ 32 in if w <? 2 ^ 31 then w else w - 2 ^ 32.

(** [fn params<N>() -> (i64, u64)]: (j, K) *)
Definition params (n : nat) : Z * Z :=
  if Nat.eqb n 1 then (4, 11) else
  if Nat.eqb n 2 then (8, 13) else
  if Nat.eqb n 4 then (12, 18) else
  if Nat.eqb n 8 then (16, 27) else
  if Nat.eqb n 16 then (16, 50) else
  if Nat.eqb n 32 then (16, 95) else (16, 182).

(** The loop of [fn series<N>(s, k)], for [i] from [k] down to 2. *)
Fixpoint series_loop (n : nat) (one_e s : Dyadic.encl) (i : nat) (t : Dyadic.encl)
  : option Dyadic.encl :=
  match i with
  | O | S O => Some t
  | S i' =>
      let* q := Dyadic.encl_mul n s t in
      let* q' := Dyadic.encl_div_u64 n q (Z.of_nat i) in
      let* t' := Dyadic.encl_sub n one_e q' in
      series_loop n one_e s i' t'
  end.

(** [fn series<N>(s: &Encl<N>, k: u64) -> Encl<N>] *)
Definition series (n : nat) (s : Dyadic.encl) (k : Z) : option Dyadic.encl :=
  let* one_e := Dyadic.encl_point n one in
  let* hi := Dyadic.from_f64 n one in
  let* t := series_loop n one_e s (Z.to_nat k) {| Dyadic.en_lo := Dyadic.dy_zero n; Dyadic.en_hi := hi |} in
  Dyadic.encl_mul n s t.

(** The loop [for _ in 0..j { e = e.mul(&e) }] of [exp_neg]. *)
Fixpoint square_loop (n : nat) (j : nat) (e : Dyadic.encl) : option Dyadic.encl :=
  match j with
  | O => Some e
  | S j' => let* e' := Dyadic.encl_mul n e e in square_loop n j' e'
  end.

(** [fn exp_neg<N>(y: &Encl<N>) -> Encl<N>] *)
Definition exp_neg (n : nat) (y : Dyadic.encl) : option Dyadic.encl :=
  let '(j, k) := params n in
  let* one_e := Dyadic.encl_point n one in
  let* s := Dyadic.encl_shl n y (- j) in
  let* u := series n s k in
  let* e := Dyadic.encl_sub n one_e u in
  square_loop n (Z.to_nat j) e.

(** The loop [for _ in 0..j { u = u.mul(&two.sub(&u)) }] of [expm1_neg]. *)
Fixpoint double_loop (n : nat) (two_e : Dyadic.encl) (j : nat) (u : Dyadic.encl)
  : option Dyadic.encl :=
  match j with
  | O => Some u
  | S j' =>
      let* d := Dyadic.encl_sub n two_e u in
      let* u' := Dyadic.encl_mul n u d in
      double_loop n two_e j' u'
  end.

(** [fn expm1_neg<N>(y: &Encl<N>) -> Encl<N>] *)
Definition expm1_neg (n : nat) (y : Dyadic.encl) : option Dyadic.encl :=
  let '(j, k) := params n in
  let* two_e := Dyadic.encl_point n two in
  let* s := Dyadic.encl_shl n y (- j) in
  let* u := series n s k in
  double_loop n two_e (Z.to_nat j) u.

(** [fn to_k(c: f64) -> i64], where the [assert!] is [None]. *)
Definition to_k (c : f64) : option Z :=
  let k := to_i64 c in
  if Z.abs k <=? 2048 then Some k else None.

(** [fn mul_int<N>(a: &Encl<N>, k: i64) -> Encl<N>] *)
Definition mul_int (n : nat) (a : Dyadic.encl) (k : Z) : option Dyadic.encl :=
  let* p := Dyadic.encl_mul_u64 n a (Z.abs k) in
  Some (if k <? 0 then Dyadic.encl_neg n p else p).

(** [fn mul_f64<N>(a: &Encl<N>, x: f64) -> Encl<N>] *)
Definition mul_f64 (n : nat) (a : Dyadic.encl) (x : f64) : option Dyadic.encl :=
  let* px := Dyadic.encl_point n (fabs x) in
  let* p := Dyadic.encl_mul n px a in
  Some (if lt x zero then Dyadic.encl_neg n p else p).

(** [x < y] and [x > y] of [PartialOrd], which compares with [x.cmp(&y)],
    so that [x >= y] is [negb (dy_lt n x y)] and [x <= y] is [negb (dy_gt
    n x y)]. *)
Definition dy_lt (n : nat) (x y : Dyadic.dyadic) : bool :=
  match Dyadic.cmp n x y with Lt => true | _ => false end.
Definition dy_gt (n : nat) (x y : Dyadic.dyadic) : bool :=
  match Dyadic.cmp n x y with Gt => true | _ => false end.

(** [fn scaled<N>(y, k, h, l) -> Encl<N>], where [k + 1], which cannot
    overflow, as [|k| <= 2 ^ 14], is computed without a check, and the
    [assert!] is [None]. *)
Definition scaled (n : nat) (y : Dyadic.encl) (k : Z) (h : Dyadic.dyadic) (l : Dyadic.encl)
  : option Dyadic.encl :=
  let* (y', k') :=
    if dy_lt n (Dyadic.en_lo y) (Dyadic.dy_zero n) then
      let* y1 := Dyadic.encl_add n y {| Dyadic.en_lo := h; Dyadic.en_hi := h |} in
      let* y2 := Dyadic.encl_add n y1 l in
      Some (y2, k + 1)
    else Some (y, k) in
  let* two_d := Dyadic.from_f64 n two in
  if dy_lt n (Dyadic.en_lo y') (Dyadic.dy_zero n) || dy_gt n (Dyadic.en_hi y') two_d then None else
  let* e := exp_neg n y' in
  Dyadic.encl_shl n e k'.

(** [fn exp_encl<N>(x: f64) -> Encl<N>] *)
Definition exp_encl (n : nat) (x : f64) : option Dyadic.encl :=
  let* k := to_k (fceil (mul x log2_e)) in
  let* (h, l) := DyadicConsts.ln2 n in
  let* a := mul_int n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} k in
  let* px := Dyadic.encl_point n x in
  let* b := Dyadic.encl_sub n a px in
  let* c := mul_int n l k in
  let* y := Dyadic.encl_add n b c in
  scaled n y k h l.

(** The [eval::<N>()] of [Exp(x)], [Exp2(x)], [Exp10(x)], [Cosh(t)],
    [Sinh(x)] and [Tanh(x)]. *)
Definition ev_exp (x : f64) (n : nat) : option Dyadic.encl := exp_encl n x.

Definition ev_exp2 (x : f64) (n : nat) : option Dyadic.encl :=
  let c := fceil x in
  let* m := to_k c in
  let* (h, l) := DyadicConsts.ln2 n in
  let* ln2 := Dyadic.encl_add n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} l in
  let* pc := Dyadic.encl_point n c in
  let* px := Dyadic.encl_point n x in
  let* g := Dyadic.encl_sub n pc px in
  let* y := Dyadic.encl_mul n g ln2 in
  scaled n y m h l.

Definition ev_exp10 (x : f64) (n : nat) : option Dyadic.encl :=
  let* k := to_k (fceil (mul x log2_10)) in
  let* (h2, l2) := DyadicConsts.ln2 n in
  let* (h10, l10) := DyadicConsts.ln10 n in
  let* a := mul_int n {| Dyadic.en_lo := h2; Dyadic.en_hi := h2 |} k in
  let* b := mul_f64 n {| Dyadic.en_lo := h10; Dyadic.en_hi := h10 |} x in
  let* ab := Dyadic.encl_sub n a b in
  let* c := mul_int n l2 k in
  let* d := mul_f64 n l10 x in
  let* cd := Dyadic.encl_sub n c d in
  let* y := Dyadic.encl_add n ab cd in
  scaled n y k h2 l2.

Definition ev_cosh (t : f64) (n : nat) : option Dyadic.encl :=
  let* e := exp_encl n t in
  let* one_e := Dyadic.encl_point n one in
  let* r := Dyadic.encl_div n one_e e in
  let* s := Dyadic.encl_add n e r in
  Dyadic.encl_shl n s (-1).

Definition ev_sinh (x : f64) (n : nat) : option Dyadic.encl :=
  let t := fabs x in
  let* one_e := Dyadic.encl_point n one in
  let* s :=
    if gt t one then
      let* e := exp_encl n t in
      let* r := Dyadic.encl_div n one_e e in
      let* d := Dyadic.encl_sub n e r in
      Dyadic.encl_shl n d (-1)
    else
      let* pt := Dyadic.encl_point n t in
      let* u := expm1_neg n pt in
      let* two_e := Dyadic.encl_point n two in
      let* a := Dyadic.encl_sub n two_e u in
      let* num := Dyadic.encl_mul n u a in
      let* b := Dyadic.encl_sub n one_e u in
      let* den := Dyadic.encl_shl n b 1 in
      Dyadic.encl_div n num den in
  Some (if lt x zero then Dyadic.encl_neg n s else s).

Definition ev_tanh (x : f64) (n : nat) : option Dyadic.encl :=
  let t := fabs x in
  let* u :=
    if gt t one then
      let* one_e := Dyadic.encl_point n one in
      let* e := exp_encl n (mul m_two t) in
      Dyadic.encl_sub n one_e e
    else
      let* p := Dyadic.encl_point n (mul two t) in
      expm1_neg n p in
  let* two_e := Dyadic.encl_point n two in
  let* d := Dyadic.encl_sub n two_e u in
  let* r := Dyadic.encl_div n u d in
  Some (if lt x zero then Dyadic.encl_neg n r else r).

(** [fn overflow(up: bool) -> f64] and [fn underflow(up: bool) -> f64] *)
Definition overflow (up : bool) : f64 := if up then infinity else max_f64.
Definition underflow (up : bool) : f64 := if up then min_pos else zero.

(** [fn near_one(x: f64, up: bool) -> f64], as [near_one::<false>]. *)
Definition near_one (x : f64) (up : bool) : f64 :=
  if eq x zero then one
  else if gt x zero then (if up then one_plus_ulp else one)
  else if up then one else one_minus_ulp.

(** [fn near_one(x: f64, up: bool) -> f64] with [true] for [FMA], that is
    [near_one::<true>]. [DyExpRules.near_one_fma_eq] shows that it is
    [near_one] at every finite [x], and every [x] at which the definitions
    below call [near_one] for a [near_one::<FMA>] is finite, as its
    magnitude is below a threshold, so they call [near_one] for both. *)
Definition near_one_fma (x : f64) (up : bool) : f64 :=
  if up then (if gt x zero then one_plus_ulp else one)
  else if lt x zero then one_minus_ulp else one.

(** [fn away(x: f64, up: bool) -> f64] and [fn toward_zero(x: f64, up:
    bool) -> f64] *)
Definition away (x : f64) (up : bool) : f64 :=
  if eq x zero || negb (Bool.eqb (gt x zero) up) then x else from_bits (to_bits x + 1).
Definition toward_zero (x : f64) (up : bool) : f64 :=
  if eq x zero || Bool.eqb (gt x zero) up then x else from_bits (to_bits x - 1).

(** ** The fast path

    The constants of [fn fast_exp], as the bits of [f64]s: [C1], [C2],
    [INV], [P3], [P4], [LN2] and [LN10], with [c[0]] and [c[1]] of a
    [[u64; 2]] its [fst] and [snd], and [SHIFTER], 1.5 * 2^52. *)
Import ListNotations.

Definition C1 : Z := 0x3f262e42fec00000.
Definition C2 : Z := 0x3d3d1cf79abc9e3b.
Definition INV : Z := 0x40b71547652b82fe.
Definition P3 : Z := 0x3fc5555555555555.
Definition P4 : Z := 0x3fa5555555555555.
Definition LN2 : Z * Z := (0x3fe62e42fefa39ef, 0x3c7abc9e3b39803f).
Definition LN10 : Z * Z := (0x40026bb1bbb55516, 0xbcaf48ad494ea3e9).
Definition shifter : f64 := from_bits 0x4338000000000000.

(** [LN2_64] and [LN2_4], the constants of [fn fast_exp_edge], as [LN2]. *)
Definition LN2_64 : Z * Z := (0x40462e42fefa39f0, 0xbcf950d871319ff0).
Definition LN2_4 : Z * Z := (0x40062e42fefa3a00, 0xbd00ca86c3898d00).

(** [T1] and [T2] of [src/dyadic/exp/tables.rs], 2^(i/4096) and 2^(j/64)
    in double-double, and [T[i]] read with [f64::from_bits], for [i] in
    [0, 63], where the index cannot be out of bounds. *)
Definition T1 : list (Z * Z) := [
  (0x3ff0000000000000, 0x0000000000000000);
  (0x3ff000b175effdc7, 0x3c9ae8e38c59c72a);
  (0x3ff00162f3904052, 0xbc57b5d0d58ea8f4);
  (0x3ff0021478e11ce6, 0x3c94115cb6b16a8e);
  (0x3ff002c605e2e8cf, 0xbc8d7c96f201bb2f);
  (0x3ff003779a95f959, 0x3c984711d4c35e9f);
  (0x3ff0042936faa3d8, 0xbc80484245243777);
  (0x3ff004dadb113da0, 0xbc94b237da2025f9);
  (0x3ff0058c86da1c0a, 0xbc75e00e62d6b30d);
  (0x3ff0063e3a559473, 0x3c9a1d6cedbb9481);
  (0x3ff006eff583fc3d, 0xbc94acf197a00142);
  (0x3ff007a1b865a8ca, 0xbc6eaf2ea42391a5);
  (0x3ff0085382faef83, 0x3c7da93f90835f75);
  (0x3ff00905554425d4, 0xbc86a79084ab093c);
  (0x3ff009b72f41a12b, 0x3c986364f8fbe8f8);
  (0x3ff00a6910f3b6fd, 0xbc882e8e14e3110e);
  (0x3ff00b1afa5abcbf, 0xbc84f6b2a7609f71);
  (0x3ff00bcceb7707ec, 0xbc7e1a258ea8f71b);
  (0x3ff00c7ee448ee02, 0x3c74362ca5bc26f1);
  (0x3ff00d30e4d0c483, 0x3c9095a56c919d02);
  (0x3ff00de2ed0ee0f5, 0xbc6406ac4e81a645);
  (0x3ff00e94fd0398e0, 0x3c9b5a6902767e09);
  (0x3ff00f4714af41d3, 0xbc991b2060859321);
  (0x3ff00ff93412315c, 0x3c8427068ab22306);
  (0x3ff010ab5b2cbd11, 0x3c9c1d0660524e08);
  (0x3ff0115d89ff3a8b, 0xbc9e7bdfb3204be8);
  (0x3ff0120fc089ff63, 0x3c8843aa8b9cbbc6);
  (0x3ff012c1fecd613b, 0xbc734104ee7edae9);
  (0x3ff0137444c9b5b5, 0xbc72b6aeb6176892);
  (0x3ff01426927f5278, 0x3c7a8cd33b8a1bb3);
  (0x3ff014d8e7ee8d2f, 0x3c72edc08e5da99a);
  (0x3ff0158b4517bb88, 0x3c857ba2dc7e0c73);
  (0x3ff0163da9fb3335, 0x3c9b61299ab8cdb7);
  (0x3ff016f0169949ed, 0xbc990565902c5f44);
  (0x3ff017a28af25567, 0x3c870fc41c5c2d53);
  (0x3ff018550706ab62, 0x3c94b9a6e145d76c);
  (0x3ff019078ad6a19f, 0xbc7008eff5142bf9);
  (0x3ff019ba16628de2, 0xbc977669f033c7de);
  (0x3ff01a6ca9aac5f3, 0xbc909bb78eeead0a);
  (0x3ff01b1f44af9f9e, 0x3c9371231477ece5);
  (0x3ff01bd1e77170b4, 0x3c75e7626621eb5b);
  (0x3ff01c8491f08f08, 0xbc9bc72b100828a5);
  (0x3ff01d37442d5070, 0xbc6ce39cbbab8bbe);
  (0x3ff01de9fe280ac8, 0x3c816996709da2e2);
  (0x3ff01e9cbfe113ef, 0xbc8c11f5239bf535);
  (0x3ff01f4f8958c1c6, 0x3c8e1d4eb5edc6b3);
  (0x3ff020025a8f6a35, 0xbc9afb99946ee3f0);
  (0x3ff020b533856324, 0xbc98f06d8a148a32);
  (0x3ff02168143b0281, 0xbc82bf310fc54eb6);
  (0x3ff0221afcb09e3e, 0xbc9c95a035eb4175);
  (0x3ff022cdece68c4f, 0xbc9491793e46834d);
  (0x3ff02380e4dd22ad, 0xbc73e8d0d9c49091);
  (0x3ff02433e494b755, 0xbc9314aa16278aa3);
  (0x3ff024e6ec0da046, 0x3c848daf888e9651);
  (0x3ff02599fb483385, 0x3c856dc8046821f4);
  (0x3ff0264d1244c719, 0x3c945b42356b9d47);
  (0x3ff027003103b10e, 0xbc7082ef51b61d7e);
  (0x3ff027b357854772, 0x3c72106ed0920a34);
  (0x3ff0286685c9e059, 0xbc9fd4cf26ea5d0f);
  (0x3ff02919bbd1d1d8, 0xbc909f8775e78084);
  (0x3ff029ccf99d720a, 0x3c564cbba902ca27);
  (0x3ff02a803f2d170d, 0x3c94383ef231d207);
  (0x3ff02b338c811703, 0x3c94a47a505b3a47);
  (0x3ff02be6e199c811, 0x3c9e47120223467f)].

Definition T2 : list (Z * Z) := [
  (0x3ff0000000000000, 0x0000000000000000);
  (0x3ff02c9a3e778061, 0xbc719083535b085d);
  (0x3ff059b0d3158574, 0x3c8d73e2a475b465);
  (0x3ff0874518759bc8, 0x3c6186be4bb284ff);
  (0x3ff0b5586cf9890f, 0x3c98a62e4adc610b);
  (0x3ff0e3ec32d3d1a2, 0x3c403a1727c57b53);
  (0x3ff11301d0125b51, 0xbc96c51039449b3a);
  (0x3ff1429aaea92de0, 0xbc932fbf9af1369e);
  (0x3ff172b83c7d517b, 0xbc819041b9d78a76);
  (0x3ff1a35beb6fcb75, 0x3c8e5b4c7b4968e4);
  (0x3ff1d4873168b9aa, 0x3c9e016e00a2643c);
  (0x3ff2063b88628cd6, 0x3c8dc775814a8495);
  (0x3ff2387a6e756238, 0x3c99b07eb6c70573);
  (0x3ff26b4565e27cdd, 0x3c82bd339940e9d9);
  (0x3ff29e9df51fdee1, 0x3c8612e8afad1255);
  (0x3ff2d285a6e4030b, 0x3c90024754db41d5);
  (0x3ff306fe0a31b715, 0x3c86f46ad23182e4);
  (0x3ff33c08b26416ff, 0x3c932721843659a6);
  (0x3ff371a7373aa9cb, 0xbc963aeabf42eae2);
  (0x3ff3a7db34e59ff7, 0xbc75e436d661f5e3);
  (0x3ff3dea64c123422, 0x3c8ada0911f09ebc);
  (0x3ff4160a21f72e2a, 0xbc5ef3691c309278);
  (0x3ff44e086061892d, 0x3c489b7a04ef80d0);
  (0x3ff486a2b5c13cd0, 0x3c73c1a3b69062f0);
  (0x3ff4bfdad5362a27, 0x3c7d4397afec42e2);
  (0x3ff4f9b2769d2ca7, 0xbc94b309d25957e3);
  (0x3ff5342b569d4f82, 0xbc807abe1db13cad);
  (0x3ff56f4736b527da, 0x3c99bb2c011d93ad);
  (0x3ff5ab07dd485429, 0x3c96324c054647ad);
  (0x3ff5e76f15ad2148, 0x3c9ba6f93080e65e);
  (0x3ff6247eb03a5585, 0xbc9383c17e40b497);
  (0x3ff6623882552225, 0xbc9bb60987591c34);
  (0x3ff6a09e667f3bcd, 0xbc9bdd3413b26456);
  (0x3ff6dfb23c651a2f, 0xbc6bbe3a683c88ab);
  (0x3ff71f75e8ec5f74, 0xbc816e4786887a99);
  (0x3ff75feb564267c9, 0xbc90245957316dd3);
  (0x3ff7a11473eb0187, 0xbc841577ee04992f);
  (0x3ff7e2f336cf4e62, 0x3c705d02ba15797e);
  (0x3ff82589994cce13, 0xbc9d4c1dd41532d8);
  (0x3ff868d99b4492ed, 0xbc9fc6f89bd4f6ba);
  (0x3ff8ace5422aa0db, 0x3c96e9f156864b27);
  (0x3ff8f1ae99157736, 0x3c85cc13a2e3976c);
  (0x3ff93737b0cdc5e5, 0xbc675fc781b57ebc);
  (0x3ff97d829fde4e50, 0xbc9d185b7c1b85d1);
  (0x3ff9c49182a3f090, 0x3c7c7c46b071f2be);
  (0x3ffa0c667b5de565, 0xbc9359495d1cd533);
  (0x3ffa5503b23e255d, 0xbc9d2f6edb8d41e1);
  (0x3ffa9e6b5579fdbf, 0x3c90fac90ef7fd31);
  (0x3ffae89f995ad3ad, 0x3c97a1cd345dcc81);
  (0x3ffb33a2b84f15fb, 0xbc62805e3084d708);
  (0x3ffb7f76f2fb5e47, 0xbc75584f7e54ac3b);
  (0x3ffbcc1e904bc1d2, 0x3c823dd07a2d9e84);
  (0x3ffc199bdd85529c, 0x3c811065895048dd);
  (0x3ffc67f12e57d14b, 0x3c92884dff483cad);
  (0x3ffcb720dcef9069, 0x3c7503cbd1e949db);
  (0x3ffd072d4a07897c, 0xbc9cbc3743797a9c);
  (0x3ffd5818dcfba487, 0x3c82ed02d75b3707);
  (0x3ffda9e603db3285, 0x3c9c2300696db532);
  (0x3ffdfc97337b9b5f, 0xbc91a5cd4f184b5c);
  (0x3ffe502ee78b3ff6, 0x3c839e8980a9cc8f);
  (0x3ffea4afa2a490da, 0xbc9e9c23179c2893);
  (0x3ffefa1bee615a27, 0x3c9dc7f486a4b6b0);
  (0x3fff50765b6e4540, 0x3c99d3e12dd8a18b);
  (0x3fffa7c1819e90d8, 0x3c874853f3a5931e)].

Definition tbl (t : list (Z * Z)) (i : Z) : f64 * f64 :=
  let '(h, l) := nth (Z.to_nat i) t (0, 0) in (from_bits h, from_bits l).

(** [pub(super) fn fast_exp(zh: f64, zl: f64) -> Option<(f64, f64, i64)>], where
    [(-707.0..=709.0).contains(&zh)] is [-707.0 <= zh && zh <= 709.0],
    [ks.to_bits() as i32 as i64] is [low_i32 (to_bits ks)], [k & 63] and
    [(k >> 6) & 63] are [Z.land] and [Z.shiftr] of the integer [k], [k >>
    12] is [Z.shiftr k 12], and [fma] is [FMA] (see the section
    [Driver]). It never panics, so its [option] is Rust's [Option].
    [FastExpReduce.v] and [FastExpCore.v] prove it. *)
Definition fast_exp (fma : bool) (zh zl : f64) : option (f64 * f64 * Z) :=
  if negb (le (from_bits 0xc086180000000000) (* -707.0 *) zh
           && le zh (from_bits 0x4086280000000000) (* 709.0 *)) then None
  else
    let '(c1, c2) := (from_bits C1, from_bits C2) in
    let ks := add (mul zh (from_bits INV)) shifter in
    let kf := sub ks shifter in
    let k := low_i32 (to_bits ks) in
    let rh := sub zh (mul kf c1) in
    let rl := sub zl (mul kf c2) in
    let rr := add rh rl in
    let q := mul (mul rr rr) (add half (mul rr (add (from_bits P3) (mul rr (from_bits P4))))) in
    let '(s, t) := Fast.fast_two_sum one rh in
    let pl := add (add t rl) q in
    let '(a1h, a1l) := tbl T1 (Z.land k 63) in
    let '(a2h, a2l) := tbl T2 (Z.land (Z.shiftr k 6) 63) in
    let th := mul a1h a2h in
    let tl := add (Generic.two_prod_err fma a1h a2h th) (add (mul a1h a2l) (mul a1l a2h)) in
    let ph := mul s th in
    let low := add (Generic.two_prod_err fma s th ph) (add (mul s tl) (mul pl th)) in
    let '(h, l) := Fast.fast_two_sum ph low in
    Some (h, l, Z.shiftr k 12).

(** [fn fast_exp_by(x: f64, c: [u64; 2]) -> Option<(f64, f64, i64)>] *)
Definition fast_exp_by (fma : bool) (x : f64) (c : Z * Z) : option (f64 * f64 * Z) :=
  let '(ch, cl) := (from_bits (fst c), from_bits (snd c)) in
  let zh := mul x ch in
  let zl := add (Generic.two_prod_err fma x ch zh) (mul x cl) in
  fast_exp fma zh zl.

(** [fn fast_exp_edge(zh: f64, zl: f64) -> Option<(f64, f64, i64)>],
    where [?] is a [match]. [FastExpEdge.v] proves it. *)
Definition fast_exp_edge (fma : bool) (zh zl : f64) : option (f64 * f64 * Z) :=
  if lt zh zero then
    match fast_exp fma (add zh (from_bits (fst LN2_64))) (add zl (from_bits (snd LN2_64))) with
    | Some (h, l, e) => Some (h, l, e - 64)
    | None => None
    end
  else
    match fast_exp fma (sub zh (from_bits (fst LN2_4))) (sub zl (from_bits (snd LN2_4))) with
    | Some (h, l, e) => Some (h, l, e + 4)
    | None => None
    end.

(** [fn fast_exp_by_edge(x: f64, c: [u64; 2]) -> Option<(f64, f64, i64)>].
    [FastExpByEdge.v] proves it. *)
Definition fast_exp_by_edge (fma : bool) (x : f64) (c : Z * Z) : option (f64 * f64 * Z) :=
  let '(ch, cl) := (from_bits (fst c), from_bits (snd c)) in
  let zh := mul x ch in
  let zl := add (Generic.two_prod_err fma x ch zh) (mul x cl) in
  fast_exp_edge fma zh zl.

(** [fn fast_exp_dir(x: f64, up: bool) -> Option<f64>], the same for
    [exp2] and [exp10], and [fn fast_exp_near(x: f64) -> Option<f64>] and
    the others, where [?] is a [match]. [FastExp.v] proves them. *)
Definition fast_exp_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_exp fma x zero with
  | Some (h, l, e) => Fast.round_dir h l e up
  | None =>
    match fast_exp_edge fma x zero with
    | Some (h, l, e) => Fast.round_dir_wide h l e up
    | None => None
    end
  end.
Definition fast_exp2_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_exp_by fma x LN2 with
  | Some (h, l, e) => Fast.round_dir h l e up
  | None =>
    match fast_exp_by_edge fma x LN2 with
    | Some (h, l, e) => Fast.round_dir_wide h l e up
    | None => None
    end
  end.
Definition fast_exp10_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_exp_by fma x LN10 with
  | Some (h, l, e) => Fast.round_dir h l e up
  | None =>
    match fast_exp_by_edge fma x LN10 with
    | Some (h, l, e) => Fast.round_dir_wide h l e up
    | None => None
    end
  end.
Definition fast_exp_near (fma : bool) (x : f64) : option f64 :=
  match fast_exp fma x zero with
  | Some (h, l, e) => Fast.round_near h l e
  | None =>
    match fast_exp_edge fma x zero with
    | Some (h, l, e) => Fast.round_near_wide h l e
    | None => None
    end
  end.
Definition fast_exp2_near (fma : bool) (x : f64) : option f64 :=
  match fast_exp_by fma x LN2 with
  | Some (h, l, e) => Fast.round_near h l e
  | None =>
    match fast_exp_by_edge fma x LN2 with
    | Some (h, l, e) => Fast.round_near_wide h l e
    | None => None
    end
  end.
Definition fast_exp10_near (fma : bool) (x : f64) : option f64 :=
  match fast_exp_by fma x LN10 with
  | Some (h, l, e) => Fast.round_near h l e
  | None =>
    match fast_exp_by_edge fma x LN10 with
    | Some (h, l, e) => Fast.round_near_wide h l e
    | None => None
    end
  end.

(** [SH3], [SH5] to [SH15] and [CH4] to [CH12]: the coefficients of the
    Taylor polynomials of the fast paths of [sinh], [cosh] and [tanh], as
    the bits of [f64]s, with [c[0]] and [c[1]] of a [[u64; 2]] its [fst]
    and [snd]. [DyadicLog.fast_acosh_near1] takes [SH3] too
    ([FastAhypNear1Poly.v]). *)
Definition SH3 : Z * Z := (0x3fc5555555555555, 0x3c65555555555555).
Definition SH5 : Z := 0x3f81111111111111.
Definition SH7 : Z := 0x3f2a01a01a01a01a.
Definition SH9 : Z := 0x3ec71de3a556c734.
Definition SH11 : Z := 0x3e5ae64567f544e4.
Definition SH13 : Z := 0x3de6124613a86d09.
Definition SH15 : Z := 0x3d6ae7f3e733b81f.
Definition CH4 : Z := 0x3fa5555555555555.
Definition CH6 : Z := 0x3f56c16c16c16c17.
Definition CH8 : Z := 0x3efa01a01a01a01a.
Definition CH10 : Z := 0x3e927e4fb7789f5c.
Definition CH12 : Z := 0x3e21eed8eff8d898.

(** [ERR63], [ERR67] and [ERR68]: 2^-63, 2^-67 and 2^-68. *)
Definition err63 : f64 := from_bits 0x3c00000000000000.
Definition err67 : f64 := from_bits 0x3bc0000000000000.
Definition err68 : f64 := from_bits 0x3bb0000000000000.

(** [fn two_pow(e: i64) -> f64], where [(e + 1023) as u64] is [(e + 1023)
    mod 2^64], and [<< 52] drops the bits above 64. *)
Definition two_pow (e : Z) : f64 := from_bits (Z.shiftl ((e + 1023) mod 2^64) 52 mod 2^64).

(** [fn fast_sinh_poly(t: f64) -> (f64, f64)], where [fma] is [FMA],
    as in [fast_exp]. [FastHypPoly.v] proves it. *)
Definition fast_sinh_poly (fma : bool) (t : f64) : f64 * f64 :=
  let uh := mul t t in
  let ul := Generic.two_prod_err fma t t uh in
  let a := add (from_bits SH5) (mul uh (add (from_bits SH7) (mul uh (add (from_bits SH9)
             (mul uh (add (from_bits SH11) (mul uh (add (from_bits SH13)
             (mul uh (from_bits SH15)))))))))) in
  let '(bh, b0) := Fast.fast_two_sum (from_bits (fst SH3)) (mul uh a) in
  let bl := add b0 (from_bits (snd SH3)) in
  let t3h := mul t uh in
  let t3l := add (Generic.two_prod_err fma t uh t3h) (mul t ul) in
  let ch := mul t3h bh in
  let cl := add (Generic.two_prod_err fma t3h bh ch) (add (mul t3h bl) (mul t3l bh)) in
  let '(sh, s0) := Fast.fast_two_sum t ch in
  Fast.fast_two_sum sh (add s0 cl).

(** [fn fast_cosh_poly(t: f64) -> (f64, f64)]. [FastCoshPoly.v] proves
    it. *)
Definition fast_cosh_poly (fma : bool) (t : f64) : f64 * f64 :=
  let uh := mul t t in
  let ul := Generic.two_prod_err fma t t uh in
  let a := add (from_bits CH4) (mul uh (add (from_bits CH6) (mul uh (add (from_bits CH8)
             (mul uh (add (from_bits CH10) (mul uh (from_bits CH12)))))))) in
  let v := mul (mul uh uh) a in
  let '(mh, m0) := Fast.fast_two_sum (mul uh half) v in
  let '(ch, c0) := Fast.fast_two_sum one mh in
  (ch, add c0 (add m0 (mul ul half))).

(** [fn fast_sinh_pos(t: f64) -> Option<(f64, f64, i64, f64)>], where [?]
    is a [match], and the literals [0.25] and [26.0] are written with
    [from_bits]. [FastHypPos.v] proves it for [t >= 2^-27], which the
    rules for a tiny [|x|] of [sinh_dir_with] and [sinh_near_with] leave. *)
Definition fast_sinh_pos (fma : bool) (t : f64) : option (f64 * f64 * Z * f64) :=
  if lt t (from_bits 0x3fd0000000000000) (* 0.25 *) then
    let '(sh, sl) := fast_sinh_poly fma t in
    let '(h, l, k) := Fast.normalize sh sl in
    Some (h, l, k, err63)
  else
    match fast_exp fma t zero with
    | None =>
      match fast_exp_edge fma t zero with
      | Some (h, l, e) => if (1024 <? e)%Z then None else Some (h, l, e - 1, err68)
      | None => None
      end
    | Some (h, l, e) =>
      if ge t (from_bits 0x403a000000000000) (* 26.0 *) then Some (h, l, e - 1, err68)
      else
        let '(wh, wl) := Fast.dd_div fma (two_pow (-2 * e)) zero h l in
        let '(s, s0) := Fast.two_sum h (opp wh) in
        let '(h', l') := Fast.two_sum s (sub (add s0 l) wl) in
        Some (h', l', e - 1, err67)
    end.

(** [fn fast_cosh_pos(t: f64) -> Option<(f64, f64, i64, f64)>].
    [FastCoshPos.v] proves it. *)
Definition fast_cosh_pos (fma : bool) (t : f64) : option (f64 * f64 * Z * f64) :=
  match fast_exp fma t zero with
  | None =>
    match fast_exp_edge fma t zero with
    | Some (h, l, e) => if (1024 <? e)%Z then None else Some (h, l, e - 1, err68)
    | None => None
    end
  | Some (h, l, e) =>
    if ge t (from_bits 0x403a000000000000) (* 26.0 *) then Some (h, l, e - 1, err68)
    else
      let '(wh, wl) := Fast.dd_div fma (two_pow (-2 * e)) zero h l in
      let '(s, s0) := Fast.two_sum h wh in
      let '(h', l') := Fast.fast_two_sum s (add (add s0 l) wl) in
      if ge h' two then Some (mul h' half, mul l' half, e, err67)
      else Some (h', l', e - 1, err67)
  end.

(** [fn fast_tanh_pos(t: f64) -> Option<(f64, f64, i64, f64)>], where
    [-2.0 * t] is [mul m_two t], and the literal [0.125] is written with
    [from_bits]. [FastTanhPos.v] proves it for [t >= 2^-27], which the
    rules for a tiny [|x|] of [tanh_dir_with] and [tanh_near_with] leave. *)
Definition fast_tanh_pos (fma : bool) (t : f64) : option (f64 * f64 * Z * f64) :=
  if lt t (from_bits 0x3fc0000000000000) (* 0.125 *) then
    let '(sh, sl) := fast_sinh_poly fma t in
    let '(ch, cl) := fast_cosh_poly fma t in
    let '(qh, ql) := Fast.dd_div fma sh sl ch cl in
    let '(h, l, k) := Fast.normalize qh ql in
    Some (h, l, k, err63)
  else
    match fast_exp fma (mul m_two t) zero with
    | None => None
    | Some (h, l, e) =>
      let p := two_pow e in
      let '(wh, wl) := (mul h p, mul l p) in
      let '(dh, d0) := Fast.fast_two_sum one wh in
      let '(nh, n0) := Fast.fast_two_sum one (opp wh) in
      let '(qh, ql) := Fast.dd_div fma nh (sub n0 wl) dh (add d0 wl) in
      let '(h', l', k) := Fast.normalize qh ql in
      Some (h', l', k, two_pow (-67 - k))
    end.

(** [fn fast_sinh_dir(x: f64, up: bool) -> Option<f64>], the same for
    [cosh] and [tanh], and [fn fast_sinh_near(x: f64) -> Option<f64>] and
    the others, where [x.abs()] is [fabs x], and [up != x.is_sign_negative()]
    is [xorb up (Bsign x)], as [x] is not NaN here. [FastHyp.v] proves
    them. *)
Definition fast_sinh_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_sinh_pos fma (fabs x) with
  | Some (h, l, e, err) =>
    match Fast.round_dir_err h l e err (xorb up (Bsign x)) with
    | Some r => Some (Fast.xor_sign r x)
    | None => None
    end
  | None => None
  end.
Definition fast_cosh_dir (fma : bool) (t : f64) (up : bool) : option f64 :=
  match fast_cosh_pos fma t with
  | Some (h, l, e, err) => Fast.round_dir_err h l e err up
  | None => None
  end.
Definition fast_tanh_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_tanh_pos fma (fabs x) with
  | Some (h, l, e, err) =>
    match Fast.round_dir_err h l e err (xorb up (Bsign x)) with
    | Some r => Some (Fast.xor_sign r x)
    | None => None
    end
  | None => None
  end.
Definition fast_sinh_near (fma : bool) (x : f64) : option f64 :=
  match fast_sinh_pos fma (fabs x) with
  | Some (h, l, e, err) =>
    match Fast.round_near_err h l e err with
    | Some r => Some (Fast.xor_sign r x)
    | None => None
    end
  | None => None
  end.
Definition fast_cosh_near (fma : bool) (t : f64) : option f64 :=
  match fast_cosh_pos fma t with
  | Some (h, l, e, err) => Fast.round_near_err h l e err
  | None => None
  end.
Definition fast_tanh_near (fma : bool) (x : f64) : option f64 :=
  match fast_tanh_pos fma (fabs x) with
  | Some (h, l, e, err) =>
    match Fast.round_near_err h l e err with
    | Some r => Some (Fast.xor_sign r x)
    | None => None
    end
  | None => None
  end.

(** [k as f64] for an [i64] [k], which rounds to nearest, ties to even,
    as [DyadicLog.of_i64] below. *)
Definition of_i64 (k : Z) : f64 := binary_normalize 53 1024 _ _ mode_NE k 0 false.

(** [START_SMALL]: 2^-30. *)
Definition start_small : f64 := from_bits 0x3e10000000000000.

(** The first levels of [ziv] and [ziv_near]: [fn exp_start(x: f64) ->
    usize], [fn exp2_start(x: f64) -> usize] and [fn exp10_start(x: f64)
    -> usize], and [fn hyp_start(t: f64) -> usize], [fn sinh_start(x:
    f64) -> usize] and [fn tanh_start(t: f64) -> usize]. The proofs
    need of them only that [exp2_start x] is at most 64, in
    [DyExpExact.exp2_dir_exact_with]: the drivers' theorems hold at
    every start. *)
Definition exp_start (x : f64) : nat :=
  if ge (fabs x) start_small && gt x (from_bits 0xc086a80000000000) (* -725.0 *)
     && lt x (from_bits 0x40862e3d70a3d70a) (* 709.78 *) then 2 else 1.
Definition exp2_start (x : f64) : nat :=
  if ge (fabs x) start_small && gt x (from_bits 0xc08ff00000000000) (* -1022.0 *)
     && lt x (from_bits 0x408fffeb851eb852) (* 1023.99 *) then 2 else 1.
Definition exp10_start (x : f64) : nat :=
  if ge (fabs x) start_small && gt x (from_bits 0xc073f00000000000) (* -319.0 *)
     && lt x (from_bits 0x4073440000000000) (* 308.25 *) then 2 else 1.
Definition hyp_start (t : f64) : nat :=
  if lt t (from_bits 0x408633c28f5c28f6) (* 710.47 *) then 2 else 1.
Definition sinh_start (x : f64) : nat := hyp_start (fabs x).
Definition tanh_start (t : f64) : nat :=
  if lt t (from_bits 0x4030000000000000) (* 16.0 *) then 2 else 1.

(** The functions of the file with [ziv] a parameter: [exp_dir_with ziv] is
    [exp] with [ziv] for [Dyadic.ziv], and [exp_dir] after the section is
    [exp_dir_with Dyadic.ziv]. The proofs also apply them to a [ziv] that
    returns only where a rounding test passes ([DyDriver.ziv_strict]).

    [exp], [exp2], [exp10], [sinh], [cosh] and [tanh] try the fast path
    before [ziv], and their forms rounded to nearest before [ziv_near].
    The fast path takes [FMA] as the argument [fma]. Each entry of the
    file, such as [exp_dir], [cosh_dir] and [exp_near_entry], is defined
    by the macro [level_entry!] of [src/dyadic/level.rs] from its body, a
    function such as [exp_dir_with] that takes [FMA]. The definitions
    below transcribe the bodies; those for [exp], [exp2], [exp10],
    [sinh], [tanh] and [cosh], and for [exp_near], [exp2_near],
    [exp10_near] and [cosh_near], first transcribe their test for a tiny
    [|x|], and then the other tests of the body of the entry, such as
    [exp_near_entry] for [exp_near]. The functions make that test before
    they call their entry where [TINY_IN_CALLER], which is
    [!cfg!(fushimi_kernel_dispatch)], is true, and the body makes it as its
    first test where it is false, so that the order of the tests is the
    same in both builds. [cosh] and [cosh_near] make it on [t = x.abs()],
    and pass their entries, [cosh_dir] and [cosh_near_abs],
    [abs_or_x(t, x)], which is [t] where [TINY_IN_CALLER] is true and [x]
    where it is false: the body takes its argument as [t] in the first
    case and its [abs()] in the second, so it has [t = x.abs()] in both
    builds.
    The entry runs its body with [FMA] equal to [HAS_FMA], which depends
    on the target, or, in a build with [cfg(fushimi_kernel_dispatch)] (see
    [build.rs]), with [true] in a copy compiled with the target feature
    [fma] on a CPU that has [fma], and with [false] on any other. The
    functions below pass [false]:
    [FastExp.fast_exp_dir_fma], [FastHyp.fast_sinh_dir_fma],
    [DyExpRules.near_one_fma_eq] and the others show that [true] gives the
    same result at every argument that reaches it. *)
Section Driver.
Variable ziv : (nat -> option Dyadic.encl) -> bool -> nat -> option f64.

(** [pub(crate) fn exp(x: f64, up: bool) -> f64], which returns
    [near_one(x, up)] if [TINY_IN_CALLER && x.abs() < TINY_EXP] and
    otherwise calls [exp_dir::<true>(x)] if [up] and [exp_dir::<false>(x)]
    otherwise. The body of [fn exp_dir<const UP: bool>(x: f64) -> f64]
    first returns [near_one(x, UP)] if
    [!TINY_IN_CALLER && x.abs() < TINY_EXP], and then makes the other
    tests. So in both builds (see above) this is the test
    [x.abs() < TINY_EXP] followed by the other tests of that body, with
    [up] for [UP]. *)
Definition exp_dir_with (x : f64) (up : bool) : option f64 :=
  if lt (fabs x) tiny_exp then Some (near_one x up)
  else if lt x (from_bits 0x4086300000000000) (* 710.0 *)
          && gt x (from_bits 0xc087500000000000) (* -746.0 *) then
    match fast_exp_dir false x up with
    | Some r => Some r
    | None => ziv (ev_exp x) up (exp_start x)
    end
  else if is_nan x || eq x infinity then Some x
  else if eq x neg_infinity then Some zero
  else if ge x (from_bits 0x4086300000000000) (* 710.0 *) then Some (overflow up)
  else Some (underflow up).

(** [fn exp2_dir_slow<const UP: bool>(f: &Exp2) -> f64], with [up] for
    [UP] and [x] for the [f.0] of [f = &Exp2(x)]: the rule for the
    integers from -1022 to 1023, where [(x as i64) as f64] is
    [of_i64 (to_i64 x)], and otherwise [ziv]. Its test bounds the
    integers by -1022 only, as [exp2_dir_with] calls it only at
    [-1075 <= x < 1024]. [DyExp.v] and [DyExpExact.exp2_dir_exact_with]
    prove it with [exp2_dir_with]. *)
Definition exp2_dir_slow (x : f64) (up : bool) : option f64 :=
  if ge x (from_bits 0xc08ff00000000000) (* -1022.0 *) && eq (of_i64 (to_i64 x)) x then
    Some (two_pow (to_i64 x))
  else ziv (ev_exp2 x) up (exp2_start x).

(** [pub(crate) fn exp2(x: f64, up: bool) -> f64], with [exp2_dir] as
    [exp_dir] in [exp], where [(-1075.0..1024.0).contains(&x)] is
    [-1075.0 <= x && x < 1024.0]. The body calls
    [exp2_dir_slow::<UP>(&Exp2(x))] where the fast path returns
    [None]. *)
Definition exp2_dir_with (x : f64) (up : bool) : option f64 :=
  if lt (fabs x) tiny_exp then Some (near_one x up)
  else if le (from_bits 0xc090cc0000000000) (* -1075.0 *) x
          && lt x (from_bits 0x4090000000000000) (* 1024.0 *) then
    match fast_exp2_dir false x up with
    | Some r => Some r
    | None => exp2_dir_slow x up
    end
  else if is_nan x || eq x infinity then Some x
  else if eq x neg_infinity then Some zero
  else if ge x (from_bits 0x4090000000000000) (* 1024.0 *) then Some (overflow up)
  else Some (underflow up).

(** [pub(crate) fn exp10(x: f64, up: bool) -> f64], with [TINY_EXP10] as
    [TINY_EXP] and [exp10_dir] as [exp_dir] in [exp], where
    [(1.0..=22.0).contains(&x)] is [1.0 <= x && x <= 22.0], and
    [x as usize], for such an integer [x], is [to_i64 x]. The rule for
    the integers from 1 to 22 comes after the fast path, where it returns
    [None]. *)
Definition exp10_dir_with (x : f64) (up : bool) : option f64 :=
  if lt (fabs x) tiny_exp10 then Some (near_one x up)
  else if lt x (from_bits 0x4073500000000000) (* 309.0 *)
          && gt x (from_bits 0xc074400000000000) (* -324.0 *) then
    match fast_exp10_dir false x up with
    | Some r => Some r
    | None =>
        if le one x && le x (from_bits 0x4036000000000000) (* 22.0 *) && eq x (ffloor x) then
          Some (pow10 (to_i64 x))
        else ziv (ev_exp10 x) up (exp10_start x)
    end
  else if is_nan x || eq x infinity then Some x
  else if eq x neg_infinity then Some zero
  else if ge x (from_bits 0x4073500000000000) (* 309.0 *) then Some (overflow up)
  else Some (underflow up).

(** [pub(crate) fn sinh(x: f64, up: bool) -> f64], which returns
    [away(x, up)] if [TINY_IN_CALLER && x.abs() < TINY_HYP] and otherwise
    calls [sinh_dir::<true>(x)] if [up] and [sinh_dir::<false>(x)]
    otherwise. The body of [fn sinh_dir<const UP: bool>(x: f64) -> f64]
    first returns [away(x, UP)] if
    [!TINY_IN_CALLER && x.abs() < TINY_HYP], and then makes the other
    tests. So in both builds (see above) this is the test
    [x.abs() < TINY_HYP] followed by the other tests of that body, with
    [up] for [UP], where [x.is_infinite()] is
    [x == f64::INFINITY || x == f64::NEG_INFINITY]. *)
Definition sinh_dir_with (x : f64) (up : bool) : option f64 :=
  if lt (fabs x) tiny_hyp then Some (away x up)
  else if lt (fabs x) (from_bits 0x4086380000000000) (* 711.0 *) then
    match fast_sinh_dir false x up with
    | Some r => Some r
    | None => ziv (ev_sinh x) up (sinh_start x)
    end
  else if is_nan x || (eq x infinity || eq x neg_infinity) then Some x
  else if ge x (from_bits 0x4086380000000000) (* 711.0 *) then Some (overflow up)
  else Some (opp (overflow (negb up))).

(** [fn cosh_big(t: f64, up: bool) -> f64] *)
Definition cosh_big (t : f64) (up : bool) : f64 :=
  if is_nan t || eq t infinity then t else overflow up.

(** The result of the rule for a tiny [t = x.abs()] in
    [pub(crate) fn cosh(x: f64, up: bool) -> f64] where [TINY_IN_CALLER]
    is true:
    [if up && t >= f64::from_bits(1) { 1.0 + f64::EPSILON } else { 1.0 }].
    [cosh_dir_with] has [near_one t up] in its place, the result of that
    rule in the body of [cosh_dir] where [TINY_IN_CALLER] is false;
    [DyHyp.cosh_tiny_near_one] shows that the two are equal wherever
    [t < TINY_HYP]. *)
Definition cosh_tiny (t : f64) (up : bool) : f64 :=
  if up && ge t min_pos then one_plus_ulp else one.

(** [pub(crate) fn cosh(x: f64, up: bool) -> f64], which returns
    [cosh_tiny t up] if [TINY_IN_CALLER && t < TINY_HYP] for
    [t = x.abs()], and otherwise calls [cosh_dir::<true>(abs_or_x(t, x))]
    if [up] and [cosh_dir::<false>(abs_or_x(t, x))] otherwise. The body
    of [fn cosh_dir<const UP: bool>(t: f64) -> f64], whose argument is
    named [a], takes [t] to be [a] if [TINY_IN_CALLER] and [a.abs()]
    otherwise, first returns [near_one(t, UP)] if
    [!TINY_IN_CALLER && t < TINY_HYP], and then makes the other tests.
    So in both builds (see above) this is the test
    [t < TINY_HYP] followed by the other tests of that body, with [up]
    for [UP], and with [near_one t up] for the [cosh_tiny t up] of
    [cosh], which [DyHyp.cosh_tiny_near_one] shows is the same. *)
Definition cosh_dir_with (x : f64) (up : bool) : option f64 :=
  let t := fabs x in
  if lt t tiny_hyp then Some (near_one t up)
  else if lt t (from_bits 0x4086380000000000) (* 711.0 *) then
    match fast_cosh_dir false t up with
    | Some r => Some r
    | None => ziv (ev_cosh t) up (hyp_start t)
    end
  else Some (cosh_big t up).

(** [pub(crate) fn tanh(x: f64, up: bool) -> f64], which returns
    [toward_zero(x, up)] if [TINY_IN_CALLER && x.abs() < TINY_HYP] and
    otherwise calls [tanh_dir::<true>(x)] if [up] and
    [tanh_dir::<false>(x)] otherwise. The body of
    [fn tanh_dir<const UP: bool>(x: f64) -> f64] first returns
    [toward_zero(x, UP)] if [!TINY_IN_CALLER && x.abs() < TINY_HYP], and
    then makes the other tests. So in both builds (see above) this is the
    test [x.abs() < TINY_HYP] followed by the other tests of that body,
    with [up] for [UP], where the last [else if UP { a } else { b }] is
    [Some (if up then a else b)]. *)
Definition tanh_dir_with (x : f64) (up : bool) : option f64 :=
  if lt (fabs x) tiny_hyp then Some (toward_zero x up)
  else if lt (fabs x) (from_bits 0x4033000000000000) (* 19.0 *) then
    match fast_tanh_dir false x up with
    | Some r => Some r
    | None => ziv (ev_tanh x) up (tanh_start (fabs x))
    end
  else if is_nan x then Some x
  else if eq x infinity then Some one
  else if eq x neg_infinity then Some m_one
  else if ge x (from_bits 0x4033000000000000) (* 19.0 *) then
    Some (if up then one else one_minus_ulp)
  else Some (if up then opp one_minus_ulp else m_one).

End Driver.

Definition exp_dir := exp_dir_with Dyadic.ziv.
Definition exp2_dir := exp2_dir_with Dyadic.ziv.
Definition exp10_dir := exp10_dir_with Dyadic.ziv.
Definition sinh_dir := sinh_dir_with Dyadic.ziv.
Definition cosh_dir := cosh_dir_with Dyadic.ziv.
Definition tanh_dir := tanh_dir_with Dyadic.ziv.

(** The functions of the file rounded to nearest, with [ziv_near] a
    parameter as [ziv] is in [Driver]: [exp_near_with ziv_near] is
    [exp_near] with [ziv_near] for [Dyadic.ziv_near], and [exp_near] after
    the section is [exp_near_with Dyadic.ziv_near]. [DyExpNear.v] proves
    them, also for a [ziv_near] that returns only where a rounding test
    passes ([DyDriverNear.ziv_near_strict]). *)
Section DriverNear.
Variable ziv_near : (nat -> option Dyadic.encl) -> nat -> option f64.

(** [pub(crate) fn exp_near(x: f64) -> f64], which returns [1.0] if
    [TINY_IN_CALLER && x.abs() < TINY_EXP], and otherwise calls
    [exp_near_entry(x)]. The body of [fn exp_near_entry(x: f64) -> f64]
    first returns [1.0] if [!TINY_IN_CALLER && x.abs() < TINY_EXP], and
    then makes the other tests. So in both builds (see the section
    [Driver]) this is the test [x.abs() < TINY_EXP] followed by the other
    tests of that body. *)
Definition exp_near_with (x : f64) : option f64 :=
  if lt (fabs x) tiny_exp then Some one
  else if lt x (from_bits 0x4086300000000000) (* 710.0 *)
          && gt x (from_bits 0xc087500000000000) (* -746.0 *) then
    match fast_exp_near false x with
    | Some r => Some r
    | None => ziv_near (ev_exp x) (exp_start x)
    end
  else if is_nan x || eq x infinity then Some x
  else if eq x neg_infinity then Some zero
  else if ge x (from_bits 0x4086300000000000) (* 710.0 *) then Some infinity
  else Some zero.

(** [pub(crate) fn exp2_near(x: f64) -> f64], as [exp_near] with
    [exp2_near_entry], with [(-1075.0..1024.0).contains(&x)] as in
    [exp2_dir_with]. *)
Definition exp2_near_with (x : f64) : option f64 :=
  if lt (fabs x) tiny_exp then Some one
  else if le (from_bits 0xc090cc0000000000) (* -1075.0 *) x
          && lt x (from_bits 0x4090000000000000) (* 1024.0 *) then
    match fast_exp2_near false x with
    | Some r => Some r
    | None => ziv_near (ev_exp2 x) (exp2_start x)
    end
  else if is_nan x || eq x infinity then Some x
  else if eq x neg_infinity then Some zero
  else if ge x (from_bits 0x4090000000000000) (* 1024.0 *) then Some infinity
  else Some zero.

(** [pub(crate) fn exp10_near(x: f64) -> f64], as [exp_near] with
    [TINY_EXP10] as [TINY_EXP] and [exp10_near_entry] as
    [exp_near_entry], with [(1.0..=22.0).contains(&x)] and [x as usize]
    as in [exp10_dir_with], where the literal [1e23] is
    [from_bits 0x44b52d02c7e14af6]. The rules for the integers from 1 to
    23 come after the fast path, where it returns [None]. *)
Definition exp10_near_with (x : f64) : option f64 :=
  if lt (fabs x) tiny_exp10 then Some one
  else if lt x (from_bits 0x4073500000000000) (* 309.0 *)
          && gt x (from_bits 0xc074400000000000) (* -324.0 *) then
    match fast_exp10_near false x with
    | Some r => Some r
    | None =>
        if le one x && le x (from_bits 0x4036000000000000) (* 22.0 *) && eq x (ffloor x) then
          Some (pow10 (to_i64 x))
        else if eq x (from_bits 0x4037000000000000) (* 23.0 *) then
          Some (from_bits 0x44b52d02c7e14af6)
        else ziv_near (ev_exp10 x) (exp10_start x)
    end
  else if is_nan x || eq x infinity then Some x
  else if eq x neg_infinity then Some zero
  else if ge x (from_bits 0x4073500000000000) (* 309.0 *) then Some infinity
  else Some zero.

(** [pub(crate) fn sinh_near(x: f64) -> f64], as [sinh_dir_with]. *)
Definition sinh_near_with (x : f64) : option f64 :=
  if lt (fabs x) tiny_near then Some x
  else if lt (fabs x) (from_bits 0x4086380000000000) (* 711.0 *) then
    match fast_sinh_near false x with
    | Some r => Some r
    | None => ziv_near (ev_sinh x) (hyp_start (fabs x))
    end
  else if is_nan x || (eq x infinity || eq x neg_infinity) then Some x
  else if ge x (from_bits 0x4086380000000000) (* 711.0 *) then Some infinity
  else Some neg_infinity.

(** [pub(crate) fn cosh_near(x: f64) -> f64], which returns [1.0] if
    [TINY_IN_CALLER && t < TINY_NEAR] for [t = x.abs()], and otherwise
    calls [cosh_near_abs(abs_or_x(t, x))]. The body of
    [fn cosh_near_abs(t: f64) -> f64] takes [t] as that of [cosh_dir]
    does, first returns [1.0] if [!TINY_IN_CALLER && t < TINY_NEAR], and
    then makes the other tests. So in both builds (see above) this is the
    test [t < TINY_NEAR] followed by the other tests of that body. *)
Definition cosh_near_with (x : f64) : option f64 :=
  let t := fabs x in
  if lt t tiny_near then Some one
  else if lt t (from_bits 0x4086380000000000) (* 711.0 *) then
    match fast_cosh_near false t with
    | Some r => Some r
    | None => ziv_near (ev_cosh t) (hyp_start t)
    end
  else Some (cosh_big t true).

(** [pub(crate) fn tanh_near(x: f64) -> f64] *)
Definition tanh_near_with (x : f64) : option f64 :=
  if lt (fabs x) tiny_near then Some x
  else if lt (fabs x) (from_bits 0x4034000000000000) (* 20.0 *) then
    match fast_tanh_near false x with
    | Some r => Some r
    | None => ziv_near (ev_tanh x) (tanh_start (fabs x))
    end
  else if is_nan x then Some x
  else if ge x (from_bits 0x4034000000000000) (* 20.0 *) then Some one
  else Some m_one.

End DriverNear.

Definition exp_near := exp_near_with Dyadic.ziv_near.
Definition exp2_near := exp2_near_with Dyadic.ziv_near.
Definition exp10_near := exp10_near_with Dyadic.ziv_near.
Definition sinh_near := sinh_near_with Dyadic.ziv_near.
Definition cosh_near := cosh_near_with Dyadic.ziv_near.
Definition tanh_near := tanh_near_with Dyadic.ziv_near.

End DyadicExp.

(** ** The logarithms and inverse hyperbolic functions of the dyadic kernel

    The functions of [src/dyadic/log.rs]: [ln_dir x up] is [ln(x, up)],
    and the same for [log2], [log10], [asinh], [acosh] and [atanh], with
    [None] where the Rust function panics: an [assert!] of this file or
    any operation of the kernel that panics. The [Eval]s are the
    functions [ev_ln x] and the others of a level [n]. The constants and
    functions of [src/dyadic/exp.rs] that they use are those of
    [DyadicExp]. [DyLogCore.v], [DyLog.v] and [DyLogHyp.v] prove them,
    with the rules before the loop proved in [DyLogRules.v] and
    [DyLogTiny.v], [DyLogSeries.v], [DyLogPoint.v] and [DyLogExact.v]
    show that they return the result at every finite argument in the
    domain at which it is an [f64] (for [asinh] and [acosh], under the
    hypothesis [exp_not_quadratic] of [ExpQuadratic.v]), and
    [DyPoint.v] makes a [point] of them with [DyDriver.ziv_strict] for
    [ziv] (the section [Driver] below). *)
Module DyadicLog.

(** The [f64] literals of the file, written with [from_bits]: [0.5],
    [SERIES_MAX] = 0.171875 and [ACOSH_SERIES_MAX] = 1.015625. *)
Definition half : f64 := from_bits 0x3fe0000000000000.
Definition series_max : f64 := from_bits 0x3fc6000000000000.
Definition acosh_series_max : f64 := from_bits 0x3ff0400000000000.

(** [SQRT_HALF], floor(2^64 / √2). *)
Definition sqrt_half : Z := 0xb504f333f9de6484.

(** [fn terms<N>() -> u64] *)
Definition terms (n : nat) : Z := (64 * Z.of_nat n + 10) / 5.

(** The loop [for k in (0..terms::<N>()).rev() { t =
    one.div_u64(2 * k + 1).add(&z.mul(&t)) }] of [atanh_series], for [k]
    from [i - 1] down to 0. *)
Fixpoint series_loop (n : nat) (one_e z : Dyadic.encl) (i : nat) (t : Dyadic.encl)
  : option Dyadic.encl :=
  match i with
  | O => Some t
  | S k =>
      let* q := Dyadic.encl_div_u64 n one_e (2 * Z.of_nat k + 1) in
      let* p := Dyadic.encl_mul n z t in
      let* t' := Dyadic.encl_add n q p in
      series_loop n one_e z k t'
  end.

(** [fn atanh_series<N>(u: &Encl<N>) -> Encl<N>], where the [assert!] is
    [None]. *)
Definition atanh_series (n : nat) (u : Dyadic.encl) : option Dyadic.encl :=
  let* half_d := Dyadic.from_f64 n half in
  if DyadicExp.dy_lt n (Dyadic.en_lo u) (Dyadic.dy_zero n)
     || DyadicExp.dy_gt n (Dyadic.en_hi u) half_d then None else
  let* z := Dyadic.encl_mul n u u in
  let* one_e := Dyadic.encl_point n DyadicExp.one in
  let* two_d := Dyadic.from_f64 n DyadicExp.two in
  let* t :=
    series_loop n one_e z (Z.to_nat (terms n))
      {| Dyadic.en_lo := Dyadic.dy_zero n; Dyadic.en_hi := two_d |} in
  Dyadic.encl_mul n u t.

(** [fn reduce<N>(d: &Dyadic<N>) -> (i64, Encl<N>, bool)], where the
    [assert!]s are [None], the [i128] sum [b], which cannot overflow, is
    computed without a check, and [e as i64], after the check of [e], is
    [e]. *)
Definition reduce (n : nat) (d : Dyadic.dyadic) : option (Z * Dyadic.encl * bool) :=
  if Dyadic.dy_neg d || Dyadic.is_zero n d then None else
  let b := Dyadic.dy_exp d + 64 * Z.of_nat n in
  let e := if sqrt_half <=? Limbs.limb (Dyadic.dy_m d) (n - 1) then b else b - 1 in
  if 2048 <? Z.abs e then None else
  let* m := Dyadic.shl n d (- e) in
  let me := {| Dyadic.en_lo := m; Dyadic.en_hi := m |} in
  let* one_e := Dyadic.encl_point n DyadicExp.one in
  let less := DyadicExp.dy_lt n m (Dyadic.en_lo one_e) in
  let* num := if less then Dyadic.encl_sub n one_e me else Dyadic.encl_sub n me one_e in
  let* den := Dyadic.encl_add n me one_e in
  let* s := Dyadic.encl_div n num den in
  let* a := atanh_series n s in
  let* a2 := Dyadic.encl_shl n a 1 in
  Some (e, a2, less).

(** [fn ln_dy<N>(d: &Dyadic<N>) -> Encl<N>] *)
Definition ln_dy (n : nat) (d : Dyadic.dyadic) : option Dyadic.encl :=
  let* (e, a, less) := reduce n d in
  let* (h, l) := DyadicConsts.ln2 n in
  let* k1 := DyadicExp.mul_int n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} e in
  let* k2 := DyadicExp.mul_int n l e in
  let* k := Dyadic.encl_add n k1 k2 in
  Dyadic.encl_add n k (if less then Dyadic.encl_neg n a else a).

(** [fn ln_encl<N>(a: &Encl<N>) -> Encl<N>] *)
Definition ln_encl (n : nat) (a : Dyadic.encl) : option Dyadic.encl :=
  let* l := ln_dy n (Dyadic.en_lo a) in
  let* w1 := Dyadic.sub n (Dyadic.en_hi a) (Dyadic.en_lo a) true in
  let* w := Dyadic.div n w1 (Dyadic.en_lo a) true in
  let* hi := Dyadic.add n (Dyadic.en_hi l) w true in
  Some {| Dyadic.en_lo := Dyadic.en_lo l; Dyadic.en_hi := hi |}.

(** The [eval::<N>()] of [Ln(x)], [Log2(x)], [Log10(x)], [Asinh(x)],
    [Acosh(x)] and [Atanh(x)]. *)
Definition ev_ln (x : f64) (n : nat) : option Dyadic.encl :=
  let* d := Dyadic.from_f64 n x in
  ln_dy n d.

Definition ev_log2 (x : f64) (n : nat) : option Dyadic.encl :=
  let* d := Dyadic.from_f64 n x in
  let* (e, a, less) := reduce n d in
  let* (h, l) := DyadicConsts.ln2 n in
  let* c := Dyadic.encl_add n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} l in
  let* r := Dyadic.encl_div n a c in
  let* p1 := Dyadic.encl_point n DyadicExp.one in
  let* k := DyadicExp.mul_int n p1 e in
  Dyadic.encl_add n k (if less then Dyadic.encl_neg n r else r).

Definition ev_log10 (x : f64) (n : nat) : option Dyadic.encl :=
  let* (h, l) := DyadicConsts.ln10 n in
  let* d := Dyadic.from_f64 n x in
  let* y := ln_dy n d in
  let* c := Dyadic.encl_add n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} l in
  Dyadic.encl_div n y c.

Definition ev_asinh (x : f64) (n : nat) : option Dyadic.encl :=
  let* t := Dyadic.encl_point n (fabs x) in
  let* one_e := Dyadic.encl_point n DyadicExp.one in
  let* t2 := Dyadic.encl_mul n t t in
  let* c2 := Dyadic.encl_add n one_e t2 in
  let* c := Dyadic.encl_sqrt n c2 in
  let* r :=
    if le (fabs x) series_max then
      let* u := Dyadic.encl_div n t c in
      atanh_series n u
    else
      let* s := Dyadic.encl_add n t c in
      ln_encl n s in
  Some (if lt x zero then Dyadic.encl_neg n r else r).

Definition ev_acosh (x : f64) (n : nat) : option Dyadic.encl :=
  let* px := Dyadic.encl_point n x in
  let* one_e := Dyadic.encl_point n DyadicExp.one in
  let* xm := Dyadic.encl_sub n px one_e in
  let* xp := Dyadic.encl_add n px one_e in
  let* p := Dyadic.encl_mul n xm xp in
  let* r := Dyadic.encl_sqrt n p in
  if le x acosh_series_max then
    let* u := Dyadic.encl_div n r px in
    atanh_series n u
  else
    let* s := Dyadic.encl_add n px r in
    ln_encl n s.

Definition ev_atanh (x : f64) (n : nat) : option Dyadic.encl :=
  let* t := Dyadic.encl_point n (fabs x) in
  let* r :=
    if le (fabs x) series_max then atanh_series n t
    else
      let* one_e := Dyadic.encl_point n DyadicExp.one in
      let* a := Dyadic.encl_add n one_e t in
      let* b := Dyadic.encl_sub n one_e t in
      let* q := Dyadic.encl_div n a b in
      let* l := ln_encl n q in
      Dyadic.encl_shl n l (-1) in
  Some (if lt x zero then Dyadic.encl_neg n r else r).

(** [fn log_rules(x: f64) -> Option<f64>], where [f64::NAN] is the NaN of
    the model. *)
Definition log_rules (x : f64) : option f64 :=
  if is_nan x || eq x infinity then Some x
  else if eq x zero then Some DyadicExp.neg_infinity
  else if lt x zero then Some B754_nan
  else None.

(** ** The fast path

    The constants of the fast path, as the bits of [f64]s: [LN2H],
    [LN2L], [LG2], [ONE], [C2], [C10], [Q3], [Q5], [Q6] and [Q7], with
    [c[0]] and [c[1]] of a [[u64; 2]] its [fst] and [snd]; [TWO52]
    (2^52) and [FRAC]; and the literals [-0.25], [-0.125] and [-0.5]. *)
Import ListNotations.

Definition LN2H : Z := 0x3fe62e42fefa3800.
Definition LN2L : Z := 0x3d2ef35793c76730.
Definition LG2 : Z * Z := (0x3fd34413509f7800, 0x3d1fef311f12b358).
Definition ONE : Z * Z := (0x3ff0000000000000, 0).
Definition C2 : Z * Z := (0x3ff71547652b82fe, 0x3c7777d0ffda0d24).
Definition C10 : Z * Z := (0x3fdbcb7b1526e50e, 0x3c695355baaafad3).
Definition Q3 : Z := 0x3fd5555555555555.
Definition Q5 : Z := 0x3fc999999999999a.
Definition Q6 : Z := 0xbfc5555555555555.
Definition Q7 : Z := 0x3fc2492492492492.

(** [Q3L] and [Q9], the constants of [log1p_poly_acc] below, as the bits
    of [f64]s. *)
Definition Q3L : Z := 0x3c75555555555555.
Definition Q9 : Z := 0x3fbc71c71c71c71c.

Definition two52 : f64 := from_bits 0x4330000000000000.
Definition frac : Z := 0x000fffffffffffff.
Definition neg_quarter : f64 := from_bits 0xbfd0000000000000.
Definition neg_eighth : f64 := from_bits 0xbfc0000000000000.
Definition neg_half : f64 := from_bits 0xbfe0000000000000.

(** [LOG_TABLE] of [src/dyadic/log/tables.rs], [r] and -ln r in
    double-double for [i] in [0, 361], and [LOG_TABLE[i]] read with
    [f64::from_bits], where the index cannot be out of bounds. *)
Definition LOG_TABLE : list (Z * Z * Z) := [
  (0x3ff6993f349cc726, 0xbfd61965cdb02c1e, 0x3c7deb01e24472de);
  (0x3ff68954dd2390ba, 0xbfd5ec433d5c35ae, 0x3c2bdbac5d0228da);
  (0x3ff67980e0bf08c7, 0xbfd5bf406b543db1, 0x3c755f5b44c0df7f);
  (0x3ff669c31075ab40, 0xbfd5925d2b112a59, 0x3c6eb4f4ade67242);
  (0x3ff65a1b3dd13357, 0xbfd565995069514c, 0xbc7eb4aeb71dce60);
  (0x3ff64a893adcd25f, 0xbfd538f4af8f72fc, 0xbc705722aa3e6cea);
  (0x3ff63b0cda236e1c, 0xbfd50c6f1d11b97b, 0xbc1205f60f4fb3a9);
  (0x3ff62ba5eeade65e, 0xbfd4e0086dd8bacc, 0x3c72aa1e447883d3);
  (0x3ff61c544c0161c5, 0xbfd4b3c077267e9a, 0x3c7eda0414ae7af8);
  (0x3ff60d17c61da198, 0xbfd487970e958771, 0x3c7a7b9a30da0b3a);
  (0x3ff5fdf0317b5c6f, 0xbfd45b8c0a17df12, 0xbc7f7e305eaf5a20);
  (0x3ff5eedd630a9fb3, 0xbfd42f9f3ff62641, 0x3c5dfc20b32aeeb8);
  (0x3ff5dfdf303137b6, 0xbfd403d086cea79b, 0xbc6dae890e61064b);
  (0x3ff5d0f56ec91e57, 0xbfd3d81fb5946dbc, 0x3c75a154e9bd1c94);
  (0x3ff5c21ff51ef005, 0xbfd3ac8ca38e5c5d, 0xbc6b843fd41b5821);
  (0x3ff5b35e99f06714, 0xbfd3811728564cb2, 0x3c70249d0381591b);
  (0x3ff5a4b1346add2b, 0xbfd355bf1bd82c8b, 0x3c48e2593c3a036f);
  (0x3ff596179c29d2ce, 0xbfd32a84565120a9, 0x3c7d2fd8ca1453af);
  (0x3ff58791a9357cce, 0xbfd2ff66b04ea9d5, 0x3c75a541e6e2e36c);
  (0x3ff5791f34015792, 0xbfd2d46602adccef, 0x3c7eeee6aa0cadf1);
  (0x3ff56ac0156ac015, 0xbfd2a982269a3dbe, 0xbc4e6aa35e8c481e);
  (0x3ff55c7426b79286, 0xbfd27ebaf58d8c9c, 0xbc723ffa5a12c9b5);
  (0x3ff54e3b4194ce66, 0xbfd25410494e56c8, 0x3c6da7e21101b5ad);
  (0x3ff5401540154015, 0xbfd22981fbef797a, 0xbc6b53ed4fe4c507);
  (0x3ff53201fcb02fb1, 0xbfd1ff0fe7cf47a9, 0x3c6a15d801e7d762);
  (0x3ff5240152401524, 0xbfd1d4b9e796c245, 0xbc7233e2172b6715);
  (0x3ff516131c015161, 0xbfd1aa7fd638d33e, 0xbc6529616f79ff4e);
  (0x3ff508373590ec9c, 0xbfd180618ef18ade, 0x3c47e4369c72b404);
  (0x3ff4fa6d7aeb597c, 0xbfd1565eed455fc2, 0xbc7829024aa2ed78);
  (0x3ff4ecb5c86b3d24, 0xbfd12c77cd00713c, 0xbc71522847de5d12);
  (0x3ff4df0ffac83c01, 0xbfd102ac0a35cc1b, 0xbc594404052f3458);
  (0x3ff4d17bef15cb4e, 0xbfd0d8fb813eb1ef, 0xbc75a21d4fe8d42a);
  (0x3ff4c3f982c20723, 0xbfd0af660eb9e278, 0x3c6440ad727f641b);
  (0x3ff4b68893948d1c, 0xbfd085eb8f8ae799, 0x3c63d8174030ad14);
  (0x3ff4a928ffad5b5c, 0xbfd05c8be0d9635a, 0xbc5a38ef996b0c96);
  (0x3ff49bdaa583b401, 0xbfd03346e0106062, 0x3c79475699c6a38e);
  (0x3ff48e9d63e504d1, 0xbfd00a1c6adda472, 0xbc505a22e785ea23);
  (0x3ff4817119f3d325, 0xbfcfc218be620a5f, 0x3c5be438c2581880);
  (0x3ff47455a726abf2, 0xbfcf702d36777df0, 0xbc58ae998c1dd664);
  (0x3ff4674aeb4717e9, 0xbfcf1e75fadf9bde, 0xbc559b44f8126332);
  (0x3ff45a50c670938f, 0xbfceccf2c8fe920b, 0xbc5217062a6fe69f);
  (0x3ff44d67190f8b43, 0xbfce7ba35eb77e2a, 0xbc6ec7721b26dd59);
  (0x3ff4408dc3e05b22, 0xbfce2a877a6b2c0f, 0x3c66d10f1efcca1b);
  (0x3ff433c4a7ee52b4, 0xbfcdd99edaf6d7e9, 0xbc44cb1c548a6ce6);
  (0x3ff4270ba692bc4d, 0xbfcd88e93fb2f451, 0xbc6f7fb96815e081);
  (0x3ff41a62a173e821, 0xbfcd38666871f467, 0x3c34b38932bc0bed);
  (0x3ff40dc97a843ae8, 0xbfcce816157f1985, 0x3c66ba2099514bdb);
  (0x3ff4014014014014, 0xbfcc97f8079d44ec, 0xbc641a8c6e6c4ee7);
  (0x3ff3f4c65072bf74, 0xbfcc480c0005cccf, 0xbc649abc89ceca67);
  (0x3ff3e85c12a9d651, 0xbfcbf851c067555c, 0x3c5c9302152b2212);
  (0x3ff3dc013dc013dc, 0xbfcba8c90ae4ad19, 0xbc6afe88865b42bd);
  (0x3ff3cfb5b51698eb, 0xbfcb5971a213acd9, 0x3c535f155b885f1f);
  (0x3ff3c3795c553afb, 0xbfcb0a4b48fc1b44, 0x3c56ab87331d9cbf);
  (0x3ff3b74c1769aa5c, 0xbfcabb55c31693ae, 0xbc4a9a875993ea8a);
  (0x3ff3ab2dca869b81, 0xbfca6c90d44b704c, 0x3c667e06f618b545);
  (0x3ff39f1e5a22f36e, 0xbfca1dfc40f1b7f1, 0x3c6ce009e6f018ff);
  (0x3ff3931daaf8f721, 0xbfc9cf97cdce0ec1, 0x3c4e779df58e47dd);
  (0x3ff3872ba2057e04, 0xbfc981634011aa74, 0x3c664c2df743bd5a);
  (0x3ff37b4824872744, 0xbfc9335e5d594985, 0xbc6d8757a8fb3347);
  (0x3ff36f7317fd9212, 0xbfc8e588ebac2dc1, 0xbc5d2acb445001d8);
  (0x3ff363ac622898b1, 0xbfc897e2b17b19a6, 0x3c64f380cbe9dbe8);
  (0x3ff357f3e9078e5b, 0xbfc84a6b759f512d, 0x3c46156fc3047cf8);
  (0x3ff34c4992d87fd9, 0xbfc7fd22ff599d4c, 0x3c55bf457b7d1812);
  (0x3ff340ad461776d3, 0xbfc7b0091651528b, 0xbc510d3e606a318f);
  (0x3ff3351ee97dbfc6, 0xbfc7631d82935a84, 0x3c68dc7c5f3e101c);
  (0x3ff3299e6401329a, 0xbfc716600c914055, 0xbc4855f3b0e0e1cd);
  (0x3ff31e2b9cd37dc2, 0xbfc6c9d07d203fc4, 0x3c1fafd9b2dc9d46);
  (0x3ff312c67b6173ee, 0xbfc67d6e9d785770, 0x3c40185383697ee2);
  (0x3ff3076ee7525c2c, 0xbfc6313a37335d76, 0xbc5cab0de1592fb0);
  (0x3ff2fc24c8874486, 0xbfc5e533144c1718, 0xbc6b8189ade2b075);
  (0x3ff2f0e8071a5703, 0xbfc59958ff1d52f4, 0x3c5e65da72814af4);
  (0x3ff2e5b88b5e3104, 0xbfc54dabc26105d3, 0x3c542346e5e4fa23);
  (0x3ff2da963ddd3cfb, 0xbfc5022b292f6a45, 0xbc40ff9b512dbc1d);
  (0x3ff2cf8107590e67, 0xbfc4b6d6fefe22a5, 0xbc5fcf56e7951abb);
  (0x3ff2c478d0c9c013, 0xbfc46baf0f9f5db8, 0xbc6717c37bdf2e08);
  (0x3ff2b97d835d548e, 0xbfc420b32740fdd6, 0xbc68e9bd2fbbdd69);
  (0x3ff2ae8f087718d0, 0xbfc3d5e3126bc281, 0x3c6e83d7b49da757);
  (0x3ff2a3ad49af0907, 0xbfc38b3e9e027477, 0x3c698a8b82ff1eb3);
  (0x3ff298d830d13780, 0xbfc340c59741142d, 0xbc418413163ccbcf);
  (0x3ff28e0fa7dd35a3, 0xbfc2f677cbbc0a98, 0xbc342160f40d56bb);
  (0x3ff2835399057efd, 0xbfc2ac55095f5c5b, 0x3c62b68636453e34);
  (0x3ff278a3eeaee650, 0xbfc2625d1e6ddf55, 0xbc44e87b0e13f0a5);
  (0x3ff26e009370049c, 0xbfc2188fd9807266, 0xbc6a3015e71fdb2b);
  (0x3ff263697210aa18, 0xbfc1ceed09853755, 0xbc0e3736a838a6b8);
  (0x3ff258de75895121, 0xbfc185747dbecf34, 0x3c51ee90992dcbab);
  (0x3ff24e5f89029305, 0xbfc13c2605c398bf, 0xbc6da26b09af7476);
  (0x3ff243ec97d49eae, 0xbfc0f301717cf0fb, 0x3c6f8835d0d8979f);
  (0x3ff239858d86b11f, 0xbfc0aa06912675d5, 0xbc568a3f37b5ce5a);
  (0x3ff22f2a55ce8fc5, 0xbfc06135354d4b19, 0x3c5575f2fc45ac69);
  (0x3ff224dadc900489, 0xbfc0188d2ecf613e, 0xbc4451cff9dfe3fb);
  (0x3ff21a970ddc5ba7, 0xbfbfa01c9db57ce7, 0xbc31c0b6eb19fd48);
  (0x3ff2105ed5f1e336, 0xbfbf0f70cdd992e4, 0xbc59db09cb07729c);
  (0x3ff20632213b6c6d, 0xbfbe7f1691a32d3a, 0xbc57990e21019877);
  (0x3ff1fc10dc4fce8b, 0xbfbdef0d8d466dbb, 0xbc50efb45962e028);
  (0x3ff1f1faf3f16b64, 0xbfbd5f55659210e1, 0x3c4b19f3d5cb5706);
  (0x3ff1e7f0550db594, 0xbfbccfedbfee13a8, 0xbc332fe71255a574);
  (0x3ff1ddf0ecbcb841, 0xbfbc40d6425a5cb4, 0xbc5987464c3722b2);
  (0x3ff1d3fca840a074, 0xbfbbb20e936d6976, 0xbc1f2ae991c88432);
  (0x3ff1ca13750547fe, 0xbfbb23965a52ff04, 0x3c5e9dd426e0f27b);
  (0x3ff1c035409fc1df, 0xbfba956d3ecade60, 0x3c5cacff4ed42aa4);
  (0x3ff1b661f8cde833, 0xbfba0792e9277cad, 0xbc5fc9b2957205c6);
  (0x3ff1ac998b75eb90, 0xbfb97a07024cbe6e, 0x3c282e641279cfb5);
  (0x3ff1a2dbe6a5e3e4, 0xbfb8ecc933aeb6e2, 0x3c29be67f7aa7546);
  (0x3ff19928f89362b7, 0xbfb85fd927506a46, 0x3c10665c3071db3d);
  (0x3ff18f80af9b06dc, 0xbfb7d33687c293c8, 0x3c50f063e63e7076);
  (0x3ff185e2fa401186, 0xbfb746e100226edb, 0x3c44b70f10e93174);
  (0x3ff17c4fc72bfcb9, 0xbfb6bad83c1883ba, 0xbc5ae60449356c12);
  (0x3ff172c7052e1316, 0xbfb62f1be7d7774a, 0x3c05fb58f1376e6e);
  (0x3ff16948a33b08fa, 0xbfb5a3abb01ade21, 0xbc4e4f357d0bf567);
  (0x3ff15fd4906c96f1, 0xbfb5188742261311, 0xbc3996258b3d8a77);
  (0x3ff1566abc011567, 0xbfb48dae4bc3101d, 0xbc4b90461005f525);
  (0x3ff14d0b155b19ae, 0xbfb403207b414b79, 0xbc5a95502af7fe71);
  (0x3ff143b58c01143b, 0xbfb378dd7f74970f, 0x3c32d70e0535f54f);
  (0x3ff13a6a0f9cf01e, 0xbfb2eee507b402ff, 0x3c4a1228837a052d);
  (0x3ff131288ffbb3b6, 0xbfb26536c3d8c36c, 0x3c5c9fb41d22e910);
  (0x3ff127f0fd0d2295, 0xbfb1dbd2643d1913, 0x3c5fc9a20edb0203);
  (0x3ff11ec346e36092, 0xbfb152b799bb3cd0, 0x3c4e90703082910c);
  (0x3ff1159f5db29606, 0xbfb0c9e615ac4e19, 0x3c50fed164d13b5b);
  (0x3ff10c8531d0952e, 0xbfb0415d89e7444b, 0xbc440b9e3aea6c39);
  (0x3ff10374b3b480aa, 0xbfaf723b517fc51f, 0x3c4c6eab08695901);
  (0x3ff0fa6dd3f67322, 0xbfae624c4a0b5e15, 0x3c4a3a33b3446795);
  (0x3ff0f170834f27fa, 0xbfad52ed6405d87a, 0x3c14a8a6ef59ba39);
  (0x3ff0e87cb297a51e, 0xbfac441e06f72a93, 0x3c445b3d79755aa4);
  (0x3ff0df9252c8e5e6, 0xbfab35dd9b58baa8, 0x3c094985538de795);
  (0x3ff0d6b154fb86f9, 0xbfaa282b8a936174, 0x3c38c077e47149d6);
  (0x3ff0cdd9aa677344, 0xbfa91b073efd7314, 0x3bf4fddb2a56c208);
  (0x3ff0c50b446391f3, 0xbfa80e7023d8ccc8, 0x3c4ab7945fa2720b);
  (0x3ff0bc4614657569, 0xbfa70265a550e77b, 0xbc4e3b80a8c6332f);
  (0x3ff0b38a0c010b39, 0xbfa5f6e73078efc3, 0xbc1affdb6d68f1fb);
  (0x3ff0aad71ce84d16, 0xbfa4ebf43349e26a, 0xbc4fc23106232514);
  (0x3ff0a22d38eaf2bf, 0xbfa3e18c1ca0ae99, 0xbc227edc6f1c907e);
  (0x3ff0998c51f624d5, 0xbfa2d7ae5c3c5bb7, 0xbc415d312cc97c03);
  (0x3ff090f45a1430aa, 0xbfa1ce5a62bc3540, 0x3c4839390333b61e);
  (0x3ff08865436c3cf7, 0xbfa0c58fa19dfaab, 0x3c362b162f225e0b);
  (0x3ff07fdf0041ff7c, 0xbf9f7a9b16782855, 0xbc3c938df3eb88aa);
  (0x3ff0776182f57386, 0xbf9d6b272597981f, 0xbc295e5c8f8f355e);
  (0x3ff06eecbe029155, 0xbf9b5cc258b718e7, 0x3c3791d41005f9a7);
  (0x3ff06680a4010668, 0xbf994f6b99a24473, 0x3bf0693080ae9e8a);
  (0x3ff05e1d27a3ee9c, 0xbf974321d3d006d2, 0xbc3690fe9477840c);
  (0x3ff055c23bb98e2a, 0xbf9537e3f45f354e, 0x3c3b169406d66a7b);
  (0x3ff04d6fd32b0c7b, 0xbf932db0ea132e10, 0x3c3e767bb50221ff);
  (0x3ff04525e0fc2fcb, 0xbf912487a5507f68, 0x3c1804ad31b5f952);
  (0x3ff03ce4584b19a0, 0xbf8e38ce30333100, 0x3c2147b45033e1b4);
  (0x3ff034ab2c50040d, 0xbf8a2a9c6c17044d, 0x3bd35b4d1c8470b4);
  (0x3ff02c7a505cffbf, 0xbf861e77e8b53f9f, 0xbc2a2a0e2a1967ef);
  (0x3ff02451b7ddb2d2, 0xbf82145e939ef1bc, 0xbc247189d3ff66bf);
  (0x3ff01c315657186b, 0xbf7c189cbb0e283f, 0xbc1bb69dea7ecc2c);
  (0x3ff014191f674111, 0xbf740c8a7478788d, 0x3c1e20f8fffe770a);
  (0x3ff00c0906c513cf, 0xbf6809048289860a, 0x3be6958f3f3b017b);
  (0x3ff0000000000000, 0x0000000000000000, 0x0000000000000000);
  (0x3ff0000000000000, 0x0000000000000000, 0x0000000000000000);
  (0x3fefe811f28a186e, 0x3f67f7047d798388, 0xbbe762979b7ec596);
  (0x3fefd831c1cdbed1, 0x3f73f38a60f064c7, 0xbc116c36c8b6bf9d);
  (0x3fefc86155aa1659, 0x3f7be79c70058ebb, 0x3bf9a6c04043f52d);
  (0x3fefb8a096acfacc, 0x3f81ebde2d1997d3, 0x3c18016e479344eb);
  (0x3fefa8ef6d92aca5, 0x3f85e1f703ecbe5f, 0xbc1029e89792d888);
  (0x3fef994dc3455e8d, 0x3f89d61aadc6bd7a, 0x3c10c9ed095b4d7e);
  (0x3fef89bb80dcc421, 0x3f8dc84b191237f6, 0xbc21f0e2d267d812);
  (0x3fef7a388f9da20f, 0x3f90dc4518afcc90, 0xbc359c0189fdfe76);
  (0x3fef6ac4d8f95f7a, 0x3f92d36cefb557d2, 0x3c3f341706c37cca);
  (0x3fef5b60468d989f, 0x3f94c99e04901de4, 0x3c3b977d7d292f97);
  (0x3fef4c0ac223b2bc, 0x3f96bed948d1b7da, 0xbc282c1487ef36eb);
  (0x3fef3cc435b0713c, 0x3f98b31faca9b017, 0x3c2ead236d37b3be);
  (0x3fef2d8c8b538c0f, 0x3f9aa6721ee8359d, 0x3c275c5af493a9e9);
  (0x3fef1e63ad57473c, 0x3f9c98d18d00c805, 0x3c3d7d3b10786d27);
  (0x3fef0f4986300ba6, 0x3f9e8a3ee30cdca3, 0x3c2dc21ac7002cea);
  (0x3fef003e007c00f8, 0x3fa03d5d85e73eef, 0x3c3960ed29ceb076);
  (0x3feef1410702a8bc, 0x3fa13523785971ec, 0xbc38edc7e966c184);
  (0x3feee25284b47a92, 0x3fa22c71bcea83a9, 0xbc49383c03bb87d5);
  (0x3feed37264aa8191, 0x3fa32348c7001692, 0x3c4fe42c7927ca60);
  (0x3feec4a09225fab6, 0x3fa419a9095936bd, 0x3c3067d48ea7376f);
  (0x3feeb5dcf88ff47c, 0x3fa50f92f60f996a, 0xbc453d5b80073e8c);
  (0x3feea7278378ef7a, 0x3fa60506fe98da8a, 0xbc4240ca701b0da1);
  (0x3fee98801e98801f, 0x3fa6fa0593c7b67c, 0xbc0df14e5afb8bfe);
  (0x3fee89e6b5ccf172, 0x3fa7ee8f25cd4181, 0xbc4d08d2e0f46f97);
  (0x3fee7b5b351ae8e7, 0x3fa8e2a4243a1b97, 0xbc347f5ecdb7e497);
  (0x3fee6cdd88ad0b2c, 0x3fa9d644fdffa279, 0xbc43d632dc62533a);
  (0x3fee5e6d9cd3a20c, 0x3faac97221711f8b, 0xbc210fecddd39fd4);
  (0x3fee500b5e044342, 0x3fabbc2bfc44f410, 0x3c4d2dd7d04a1e13);
  (0x3fee41b6b8d97851, 0x3facae72fb95c210, 0xbc352025b1be7e18);
  (0x3fee336f9a126758, 0x3fada0478be39253, 0xbc284e0901faa51c);
  (0x3fee2535ee927cd2, 0x3fae91aa1914f861, 0xbc4801dcc6a75e3b);
  (0x3fee1709a3611655, 0x3faf829b0e783302, 0xbc0c1c0fb0e10dd3);
  (0x3fee08eaa5a92e3a, 0x3fb0398d6b62254c, 0x3c5580d00cc0086c);
  (0x3fedfad8e2b90833, 0x3fb0b194ee0d1663, 0x3c5b13da7b72e5e7);
  (0x3fedecd44801decd, 0x3fb129644402e2af, 0xbc5c5d46a9dcdf76);
  (0x3feddedcc31791da, 0x3fb1a0fba1bf8a54, 0xbc55679cc5247c87);
  (0x3fedd0f241b055b9, 0x3fb2185b3b75a1cc, 0x3c30070cdcfc4d5e);
  (0x3fedc314b1a46384, 0x3fb28f83450eda90, 0x3c2b54232ed12521);
  (0x3fedb54400edaa20, 0x3fb30673f22c8a65, 0x3c48a773c2e94d10);
  (0x3feda7801da7801e, 0x3fb37d2d762831cd, 0xbc54536ffe2b86c3);
  (0x3fed99c8f60e567d, 0x3fb3f3b0041400f4, 0x3c35a566fe76259e);
  (0x3fed8c1e787f6c43, 0x3fb469fbcebb5b6a, 0xbc506c36a39b1a06);
  (0x3fed7e80937882e1, 0x3fb4e01108a35ae9, 0xbc3e20d3a51b6eb1);
  (0x3fed70ef35979370, 0x3fb555efe40b50b1, 0xbc521cde5c772a18);
  (0x3fed636a4d9a84b5, 0x3fb5cb9892ed45ef, 0xbc3cd66c0eb42190);
  (0x3fed55f1ca5ee1fa, 0x3fb6410b46fe7ab0, 0x3c5e0c34272ec18f);
  (0x3fed48859ae192a5, 0x3fb6b64831afe40e, 0x3c5ffb22085b7ee5);
  (0x3fed3b25ae3e929d, 0x3fb72b4f842ea8f8, 0x3c4c9ff9b1169b8e);
  (0x3fed2dd1f3b0ab6d, 0x3fb7a0216f649e14, 0xbbf5e7be70082a30);
  (0x3fed208a5a912e32, 0x3fb814be23f8c033, 0xbc467e257d02037b);
  (0x3fed134ed257ae3a, 0x3fb88925d24fae28, 0x3c53aec111fe6112);
  (0x3fed061f4a99bc6e, 0x3fb8fd58aa8c2111, 0x3c49f21a46d26dff);
  (0x3fecf8fbb30aa36c, 0x3fb97156dc8f63e4, 0xbc2335fb72f6b7e2);
  (0x3fecebe3fb7b2461, 0x3fb9e52097f9c9ad, 0x3c4e2d4b7413ed7d);
  (0x3fecded813d9348e, 0x3fba58b60c2b2320, 0x3c5a28e8d835867e);
  (0x3fecd1d7ec2fbb8e, 0x3fbacc17684332a9, 0xbc3dd05bfd25e3b0);
  (0x3fecc4e374a65243, 0x3fbb3f44db221fd1, 0x3c40ec6f04d74d63);
  (0x3fecb7fa9d810278, 0x3fbbb23e9368e973, 0x3c4be553123a9554);
  (0x3fecab1d5720072b, 0x3fbc2504bf79d716, 0xbc4a97885a91fa8a);
  (0x3fec9e4b91ff8d87, 0x3fbc97978d78e91e, 0x3c545a20b9df18d7);
  (0x3fec91853eb77684, 0x3fbd09f72b4c4822, 0xbc5dfff956399f93);
  (0x3fec84ca4dfb192d, 0x3fbd7c23c69cb343, 0xbc591ba650ee112d);
  (0x3fec781ab099058f, 0x3fbdee1d8cd5ed76, 0x3c5f6358401dcced);
  (0x3fec6b76577ac845, 0x3fbe5fe4ab272a08, 0xbc5cfdd3ff934503);
  (0x3fec5edd33a4aea8, 0x3fbed1794e83780c, 0xbc503749d0483dca);
  (0x3fec524f36358b9e, 0x3fbf42dba3a22ceb, 0x3c3ccd2093f31bad);
  (0x3fec45cc50667d05, 0x3fbfb40bd6ff4e03, 0xbc53e909589497fc);
  (0x3fec3954738ab1b9, 0x3fc012850a6dfcaf, 0x3c5deb7fa406c718);
  (0x3fec2ce7910f3035, 0x3fc04aeb449f66be, 0xbc517346659470a2);
  (0x3fec20859a7a9dc6, 0x3fc08338affa282c, 0xbc6bea6fb83b1db9);
  (0x3fec142e816d065d, 0x3fc0bb6d6247aaa1, 0x3c5a4f33412cbae1);
  (0x3fec07e2379fa4e6, 0x3fc0f3897134b130, 0x3c3a176c2939e6bd);
  (0x3febfba0aee4ac45, 0x3fc12b8cf2518a46, 0xbc6e7d87ebe086ba);
  (0x3febef69d92710ce, 0x3fc16377fb124192, 0xbc21502fa2707aa6);
  (0x3febe33da86a525b, 0x3fc19b4aa0ced13c, 0x3c602d3bd98e9d69);
  (0x3febd71c0eca46e8, 0x3fc1d304f8c352c9, 0xbc629be8a2084b5a);
  (0x3febcb04fe7ae5ba, 0x3fc20aa718102f97, 0xbc64f96f55a034ce);
  (0x3febbef869c81313, 0x3fc2423113ba50e4, 0x3c6630e22c4c81b3);
  (0x3febb2f643156c6a, 0x3fc279a300ab4f7c, 0x3c60d6646a20ffc1);
  (0x3feba6fe7cde152c, 0x3fc2b0fcf3b1a2ef, 0xbc47839eb4c2b4a5);
  (0x3feb9b1109b483fd, 0x3fc2e83f0180d07c, 0xbc5630a138739c4f);
  (0x3feb8f2ddc425086, 0x3fc31f693eb19968, 0xbc53dcb472df68df);
  (0x3feb8354e74801b8, 0x3fc3567bbfc22929, 0x3c684a732343d9a1);
  (0x3feb77861d9cdc98, 0x3fc38d7699164308, 0x3c5e59e39bb706d6);
  (0x3feb6bc1722eb385, 0x3fc3c459def76f70, 0x3c6b1ed6e1a66b2d);
  (0x3feb6006d801b600, 0x3fc3fb25a59528cd, 0xbc5065329c022934);
  (0x3feb5456423040e8, 0x3fc431da01050826, 0xbc6f0f923f8de92b);
  (0x3feb48afa3eaaf37, 0x3fc468770542f13e, 0x3c6580e55ef03f34);
  (0x3feb3d12f0772b33, 0x3fc49efcc6313e6e, 0x3c685982aaa35580);
  (0x3feb31801b31801b, 0x3fc4d56b5798ec04, 0xbc65bd4ad3555276);
  (0x3feb25f7178aec46, 0x3fc50bc2cd29c35d, 0x3c603946dc6a7609);
  (0x3feb1a77d909f3b8, 0x3fc542033a7a85a3, 0x3c688ed855f0e09d);
  (0x3feb0f02534a3328, 0x3fc5782cb3091630, 0xbc6a6a2f288836ae);
  (0x3feb039679fc337f, 0x3fc5ae3f4a3aa47a, 0xbc5cc1fdaae8e653);
  (0x3feaf83440e53dbc, 0x3fc5e43b135bd5e3, 0x3c6866224c79df41);
  (0x3feaecdb9bdf2f54, 0x3fc61a2021a0eeef, 0xbc695c8418646a46);
  (0x3feae18c7ed84ef7, 0x3fc64fee8825fc49, 0x3c6654531109517a);
  (0x3fead646ddd321c2, 0x3fc685a659eefb81, 0x3c3749f7e6f5dd22);
  (0x3feacb0aace640e4, 0x3fc6bb47a9e8033e, 0xbc6c96e0ae6b4c1d);
  (0x3feabfd7e03c2fa6, 0x3fc6f0d28ae56b4a, 0x3c6179266e7b466e);
  (0x3feab4ae6c1331dd, 0x3fc726470fa3f447, 0x3c645e3178b766db);
  (0x3feaa98e44bd22c9, 0x3fc75ba54ac8eeef, 0x3c67717894f7fb0e);
  (0x3fea9e775e9f4c52, 0x3fc790ed4ee26335, 0x3c54d4e7746f585b);
  (0x3fea9369ae323eb4, 0x3fc7c61f2e6736e2, 0x3c6d499c82e3fa39);
  (0x3fea88652801a886, 0x3fc7fb3afbb75414, 0xbc6b248c13aae9cc);
  (0x3fea7d69c0ac2f2f, 0x3fc83040c91bcf30, 0xbc6887233219bcc4);
  (0x3fea72776ce347b2, 0x3fc86530a8c70cc7, 0x3c669969d47c620c);
  (0x3fea678e216b0fe2, 0x3fc89a0aacd4e704, 0x3c6b3da8f5a71f5f);
  (0x3fea5cadd31a27f4, 0x3fc8cecee74ad2d4, 0x3c6ceab7ac896805);
  (0x3fea51d676d98c71, 0x3fc9037d6a1804c2, 0xbc426a0f8dc9a181);
  (0x3fea470801a47080, 0x3fc938164715959d, 0x3c6852b8b8c4ea69);
  (0x3fea3c4268881898, 0x3fc96c999006a6a5, 0xbc68a6344bad3a0a);
  (0x3fea3185a0a3b583, 0x3fc9a10756988594, 0xbc6fddbd32f67a3a);
  (0x3fea26d19f283fbf, 0x3fc9d55fac62d05b, 0xbc3ffc3b5bc284f9);
  (0x3fea1c265958533a, 0x3fca09a2a2e79888, 0x3c60a32beedcc821);
  (0x3fea1183c4880b68, 0x3fca3dd04b93865e, 0xbc5fd9323a74b0aa);
  (0x3fea06e9d61cdfab, 0x3fca71e8b7bdfbbf, 0x3c651910facdd139);
  (0x3fe9fc58838d801a, 0x3fcaa5ebf8a936b0, 0xbc69a6d2a351df62);
  (0x3fe9f1cfc261b292, 0x3fcad9da1f8273c0, 0x3c6586ff81f5f290);
  (0x3fe9e74f8832302a, 0x3fcb0db33d620ff8, 0xbc6ff8e2a8df385f);
  (0x3fe9dcd7caa882ee, 0x3fcb4177634baaaf, 0xbc6a55333f2c1bd3);
  (0x3fe9d2687f7ee3f6, 0x3fcb7526a22e4701, 0x3c0cb9e1523f62a9);
  (0x3fe9c8019c8019c8, 0x3fcba8c10ae46d19, 0x3c6e53ddd3b097ac);
  (0x3fe9bda317875714, 0x3fcbdc46ae344b10, 0x3c698047aca0acf0);
  (0x3fe9b34ce68019b3, 0x3fcc0fb79ccfd5c9, 0x3c6fccc2eb550e3b);
  (0x3fe9a8feff660a06, 0x3fcc4313e754e93d, 0xbc3d8b35282a0a50);
  (0x3fe99eb95844da92, 0x3fcc765b9e4d68d6, 0x3c61e6d2eded87ef);
  (0x3fe9947be73827f8, 0x3fcca98ed22f5f4b, 0x3c607ce6bbec6f2a);
  (0x3fe98a46a26b5931, 0x3fccdcad935d1e5e, 0x3c6b7f2cd96ee374);
  (0x3fe980198019801a, 0x3fcd0fb7f2255e4e, 0x3c55a6fce626b67b);
  (0x3fe975f4768d3a48, 0x3fcd42adfec35d15, 0xbc6e07ec021393f6);
  (0x3fe96bd77c20922c, 0x3fcd758fc95efd4c, 0x3c64aba5f4eaafdb);
  (0x3fe961c2873ce079, 0x3fcda85d620ce4fe, 0x3c59182d98fd7ea4);
  (0x3fe957b58e5aadd6, 0x3fcddb16d8ce9c20, 0x3c5968efb47441bf);
  (0x3fe94db0880194db, 0x3fce0dbc3d92aac9, 0x3c613e0a537e20f5);
  (0x3fe943b36ac82451, 0x3fce404da034b73e, 0xbc661c1344f31f29);
  (0x3fe939be2d53c1b9, 0x3fce72cb107da3bd, 0xbc54b320ab8e46c7);
  (0x3fe92fd0c6588c1a, 0x3fcea5349e23ac0e, 0xbc66167186696831);
  (0x3fe925eb2c993f11, 0x3fced78a58ca82df, 0xbc641643663c128a);
  (0x3fe91c0d56e7162b, 0x3fcf09cc50036ecf, 0x3c470c6ccced9878);
  (0x3fe912373c21b07a, 0x3fcf3bfa934d6769, 0xbc435b211bf1285b);
  (0x3fe90868d336f476, 0x3fcf6e15321531b3, 0x3c6590a762717035);
  (0x3fe8fea21322f417, 0x3fcfa01c3bb57cba, 0x3c623028f143d1ec);
  (0x3fe8f4e2f2efd135, 0x3fcfd20fbf76fdc6, 0x3c6fe469c80c826b);
  (0x3fe8eb2b69b5a22a, 0x3fd001f7e648462b, 0x3c7db40c9abbc22f);
  (0x3fe8e17b6e9a56b2, 0x3fd01ade39139ef7, 0xbc7c033370548252);
  (0x3fe8d7d2f8d19d04, 0x3fd033badfa740e2, 0xbc7207d6f48401a1);
  (0x3fe8ce31ff9cc738, 0x3fd04c8de1841e02, 0xbc79e944b3ae19cf);
  (0x3fe8c4987a4ab0dc, 0x3fd0655746227089, 0x3c54fda4346b4d1c);
  (0x3fe8bb066037a4ce, 0x3fd07e1714f1c842, 0xbc7324f384bd4c50);
  (0x3fe8b17ba8cd4354, 0x3fd096cd555917e6, 0x3c66a40aa1461ddc);
  (0x3fe8a7f84b826867, 0x3fd0af7a0eb6c27a, 0x3c70ea4a2d6d699d);
  (0x3fe89e7c3fdb1246, 0x3fd0c81d4860a868, 0x3c532ff8ba33b45f);
  (0x3fe895077d684836, 0x3fd0e0b709a434a7, 0x3c7dca7862f29b43);
  (0x3fe88b99fbc80189, 0x3fd0f94759c669ab, 0xbc73f7f0818b6577);
  (0x3fe88233b2a50cd4, 0x3fd111ce4003ee4d, 0x3c70a3da52d2526b);
  (0x3fe878d499b6f766, 0x3fd12a4bc3911a95, 0xbc551851cc9628bd);
  (0x3fe86f7ca8c1f4ed, 0x3fd142bfeb9a0475, 0xbc620f494eac33db);
  (0x3fe8662bd796c763, 0x3fd15b2abf428c4e, 0x3c442d92759387c3);
  (0x3fe85ce21e12a71d, 0x3fd1738c45a6698f, 0xbc7a30032c175e8b);
  (0x3fe8539f741f2b24, 0x3fd18be485d93706, 0x3c7a76f3604ab4c2);
  (0x3fe84a63d1b231b8, 0x3fd1a43386e67f43, 0x3c7c5f3963eaa7cf);
  (0x3fe8412f2ecdc90c, 0x3fd1bc794fd1c8cd, 0x3c52e2e116107b7b);
  (0x3fe8380183801838, 0x3fd1d4b5e796a245, 0x3c73de8cbdd6118d);
  (0x3fe82edac7e3485c, 0x3fd1ece95528ae7c, 0xbc786c26d28ee01e);
  (0x3fe825baf41d6dfc, 0x3fd205139f73b05b, 0x3c5f785827829124);
  (0x3fe81ca200607288, 0x3fd21d34cd5b96d5, 0x3c73fb28bada994d);
  (0x3fe8138fe4e9fe1e, 0x3fd2354ce5bc88a3, 0x3c36f9fd599ce4db);
  (0x3fe80a849a03617b, 0x3fd24d5bef6aeff8, 0xbc79980fc9fabdcd);
  (0x3fe8018018018018, 0x3fd26561f133862d, 0x3c630cdf548bd15c);
  (0x3fe7f8825744ba86, 0x3fd27d5ef1db5f36, 0x3c5f5c39a9b06182);
  (0x3fe7ef8b5038d8eb, 0x3fd29552f81ff523, 0xbc4af4471dfc120b);
  (0x3fe7e69afb54f5bb, 0x3fd2ad3e0ab73373, 0xbc75adbb9e530591);
  (0x3fe7ddb1511b689a, 0x3fd2c520304f8260, 0x3c51518685e71f07);
  (0x3fe7d4ce4a19b16e, 0x3fd2dcf96f8fd218, 0xbc752b8e61b1913c);
  (0x3fe7cbf1dee863a6, 0x3fd2f4c9cf17a5c8, 0xbc68ed9168f091a5);
  (0x3fe7c31c082b11a3, 0x3fd30c91557f1ebd, 0xbc5a0a1451754a60);
  (0x3fe7ba4cbe90385a, 0x3fd324500957074b, 0x3c379bdae59d4bff);
  (0x3fe7b183fad12b21, 0x3fd33c05f128dda9, 0x3c6ddc7f1e582cfd);
  (0x3fe7a8c1b5b1ffa1, 0x3fd353b31376dece, 0xbc5f7e6c26d9b4bd);
  (0x3fe7a005e8017a00, 0x3fd36b5776bc1118, 0xbc7a1e958f770385);
  (0x3fe797508a98f92e, 0x3fd382f3216c4efb, 0xbc7a087469fdb292);
  (0x3fe78ea1965c6362, 0x3fd39a8619f4518e, 0x3c630c9b9aa7a4e8);
  (0x3fe785f9043a12bf, 0x3fd3b21066b9bb0f, 0xbc6173022ac1cf80);
  (0x3fe77d56cd2ac228, 0x3fd3c9920e1b2142, 0xbc6cbaacbfa44dc6);
  (0x3fe774baea317a3a, 0x3fd3e10b167017d0, 0xbc734ebabd63901e);
  (0x3fe76c25545b7e72, 0x3fd3f87b86093a88, 0xbc7d354589888a8f);
  (0x3fe7639604c03a79, 0x3fd40fe363303797, 0xbc00c307d1cf05b4);
  (0x3fe75b0cf4812fa0, 0x3fd42742b427d99d, 0x3c718fd47d98aad9);
  (0x3fe7528a1cc9e27c, 0x3fd43e997f2c11c3, 0xbc73b6fcef97f054);
  (0x3fe74a0d76cfc8b0, 0x3fd455e7ca7201ae, 0xbc5b9c99d6512fd2);
  (0x3fe74196fbd236df, 0x3fd46d2d9c280566, 0x3c5a57d9fdd68594);
  (0x3fe73926a51a4ebe, 0x3fd4846afa75bd38, 0xbc7c571bcc6e6ca3);
  (0x3fe730bc6bfaed57, 0x3fd49b9feb7c176a, 0x3c7b658ab60d731c);
  (0x3fe7285849d0996b, 0x3fd4b2cc755559fd, 0xbc64b8f17f4953b4);
  (0x3fe71ffa38017200, 0x3fd4c9f09e152c3b, 0x3c710c78fe91038b);
  (0x3fe717a22ffd1d0c, 0x3fd4e10c6bc8a060, 0xbc6081d3921f3e0d);
  (0x3fe70f502b3cb651, 0x3fd4f81fe4763d01, 0xbc7b521a7f84694b);
  (0x3fe707042342be56, 0x3fd50f2b0e1e0682, 0x3c72c8c47b8d7e11);
  (0x3fe6febe119b0985, 0x3fd5262deeb9887a, 0x3c7b68f76b5ff3e9);
  (0x3fe6f67defdaaf73, 0x3fd53d288c3bdef0, 0xbc6eff5b6fd62a6d);
  (0x3fe6ee43b79ffa44, 0x3fd5541aec91bfa1, 0xbc6255b8e5dd72fe);
  (0x3fe6e60f6292563a, 0x3fd56b0515a18325, 0x3c7d1de2511fe3c0);
  (0x3fe6dde0ea624162, 0x3fd581e70d4b2e0e, 0x3c58e4ed270e3792);
  (0x3fe6d5b848c93b68, 0x3fd598c0d96879e8, 0x3c68d1e4d24b886b);
  (0x3fe6cd957789b589, 0x3fd5af927fccde3f, 0xbc6abfaffe3bcc93);
  (0x3fe6c578706f02ab, 0x3fd5c65c06459981, 0xbc5c00603b99422b);
  (0x3fe6bd612d4d4798, 0x3fd5dd1d7299b9d5, 0xbc623102b9c2d668);
  (0x3fe6b54fa8016b55, 0x3fd5f3d6ca8a25ec, 0xbc672e3cc671541c);
  (0x3fe6ad43da71079e, 0x3fd60a8813d1a5bb, 0x3c2b90f35ea9d552);
  (0x3fe6a53dbe8a5985, 0x3fd621315424eb20, 0xbc604954d0cd1285)].

Definition ltbl (i : Z) : f64 * f64 * f64 :=
  let '(r, h, l) := nth (Z.to_nat i) LOG_TABLE (0, 0, 0) in (from_bits r, from_bits h, from_bits l).

(** [k as f64] for an [i64] [k], which rounds to nearest, ties to even,
    as [DyadicPow.of_i64] below. *)
Definition of_i64 (k : Z) : f64 := binary_normalize 53 1024 _ _ mode_NE k 0 false.

(** [fn log2_pow2(x: f64) -> Option<f64>], where the [&] and [>>] of the
    [u64] [b] are those of the integer [b], which is in [[0, 2^64)],
    [(b >> 52) as i64] is [Z.shiftr b 52], below [2^12], [k as f64] is
    [of_i64 k], and [f.is_power_of_two()] is [Z.land f (f - 1) =? 0], as
    [f] is not 0 there. [DyLog.log2_pow2_spec] proves that, at a finite
    [x > 0], where it returns [Some v], [v] is [log2 x]. *)
Definition log2_pow2 (x : f64) : option f64 :=
  let b := to_bits x in
  let f := Z.land b (Z.shiftl 1 52 - 1) in
  if f =? 0 then Some (of_i64 (Z.shiftr b 52 - 1023))
  else if (b =? f) && (Z.land f (f - 1) =? 0) then Some (of_i64 (trailing_zeros 64 f - 1074))
  else None.

(** [fn ln_split(x: f64) -> (i64, f64, usize)], where the shifts, masks
    and [|] of the [u64] [b] are those of the integer [b], which is in
    [[0, 2^64)], [(j >= 212) as u64] is [c], and the subtractions do not
    wrap, as [j >= 212] where [c = 1]. [FastLogReduce.v] proves it. *)
Definition ln_split (x : f64) : Z * f64 * Z :=
  let '(b, e0) :=
    if Z.ltb (to_bits x) (2 ^ 52) then (to_bits (mul x two52), (-52)%Z) else (to_bits x, 0%Z) in
  let j := Z.land (Z.shiftr b 43) 0x1ff in
  let c := if Z.leb 212 j then 1%Z else 0%Z in
  (e0 + (Z.shiftr b 52 - 1023 + c),
   from_bits (Z.lor (Z.land b frac) (Z.shiftl (1023 - c) 52)),
   if Z.eqb c 1 then Z.shiftr j 1 - 106 else j + 150).

(** [fn log1p_poly(z1: f64, z2: f64) -> (f64, f64)], where [fma] is
    [FMA] (see the section [Driver]). [FastLogPoly.v] proves it. *)
Definition log1p_poly (fma : bool) (z1 z2 : f64) : f64 * f64 :=
  let sh := mul z1 z1 in
  let sl := Generic.two_prod_err fma z1 z1 sh in
  let q :=
    mul (mul z1 sh)
      (add (from_bits Q3)
         (mul z1 (add neg_quarter
            (mul z1 (add (from_bits Q5)
               (mul z1 (add (from_bits Q6) (mul z1 (add (from_bits Q7) (mul z1 neg_eighth)))))))))) in
  let '(ah, al) := Fast.fast_two_sum z1 (mul neg_half sh) in
  (ah, add al (add (sub q (mul half sl)) (mul z2 (sub DyadicExp.one z1)))).

(** [fn ln_core(x: f64) -> (i64, f64, f64)]. [FastLogCore.v] proves it. *)
Definition ln_core (fma : bool) (x : f64) : Z * f64 * f64 :=
  let '(e, m, i) := ln_split x in
  let '(r, th, tl) := ltbl i in
  let p := mul r m in
  let pe := Generic.two_prod_err fma r m p in
  let '(z1, z2) := Fast.fast_two_sum (sub p DyadicExp.one) pe in
  let '(ah, pl) := log1p_poly fma z1 z2 in
  let '(u, v) := Fast.fast_two_sum th ah in
  let '(a_h, a_l) := Fast.fast_two_sum u (add v (add tl pl)) in
  (e, a_h, a_l).

(** [fn normalize(h: f64, l: f64) -> Option<(f64, f64, i64)>], where
    [((1023 - k) as u64) << 52] is [Z.shiftl ((1023 - k) mod 2^64) 52 mod
    2^64], as in [Fast.scale]. [FastLogNorm.v] proves it. *)
Definition normalize (h l : f64) : option (f64 * f64 * Z) :=
  if eq h zero then None
  else
    let k := Z.land (Z.shiftr (to_bits h) 52) 0x7ff - 1023 in
    let s := from_bits (Z.shiftl ((1023 - k) mod 2 ^ 64) 52 mod 2 ^ 64) in
    Some (mul h s, mul l s, k).

(** [fn fast_ln(x: f64) -> Option<(f64, f64, i64)>] and [fn
    fast_log_by(x: f64, c: [u64; 2], d: [u64; 2]) -> Option<(f64, f64,
    i64)>], where [e as f64] is [of_i64 e]. [FastLogLn.v] and
    [FastLogBy.v] prove them. *)
Definition fast_ln (fma : bool) (x : f64) : option (f64 * f64 * Z) :=
  let '(e, a_h, a_l) := ln_core fma x in
  let ef := of_i64 e in
  let '(s, t) := Fast.fast_two_sum (mul ef (from_bits LN2H)) a_h in
  let '(h, l) := Fast.fast_two_sum s (add t (add a_l (mul ef (from_bits LN2L)))) in
  normalize h l.

Definition fast_log_by (fma : bool) (x : f64) (c d : Z * Z) : option (f64 * f64 * Z) :=
  let '(e, a_h, a_l) := ln_core fma x in
  let ef := of_i64 e in
  let '(ch, cl) := (from_bits (fst c), from_bits (snd c)) in
  let '(dh, dl) := (from_bits (fst d), from_bits (snd d)) in
  let ph := mul a_h ch in
  let pl := add (Generic.two_prod_err fma a_h ch ph) (add (mul a_h cl) (mul a_l ch)) in
  let '(s, t) := Fast.fast_two_sum (mul ef dh) ph in
  let '(h, l) := Fast.fast_two_sum s (add t (add pl (mul ef dl))) in
  normalize h l.

(** [fn log1p_poly_acc(z1: f64, z2: f64) -> (f64, f64)], where [fma] is
    [FMA], [-0.5 * sh] is [mul neg_half sh] and [0.5 * sl] is [mul
    half sl]. [FastPowPoly.v] proves it. *)
Definition log1p_poly_acc (fma : bool) (z1 z2 : f64) : f64 * f64 :=
  let sh := mul z1 z1 in
  let sl := Generic.two_prod_err fma z1 z1 sh in
  let ch := mul z1 sh in
  let cl := add (Generic.two_prod_err fma z1 sh ch) (mul z1 sl) in
  let dh := mul ch (from_bits Q3) in
  let dl :=
    add (Generic.two_prod_err fma ch (from_bits Q3) dh)
      (add (mul cl (from_bits Q3)) (mul ch (from_bits Q3L))) in
  let q :=
    mul (mul ch z1)
      (add neg_quarter
         (mul z1 (add (from_bits Q5)
            (mul z1 (add (from_bits Q6)
               (mul z1 (add (from_bits Q7)
                  (mul z1 (add neg_eighth (mul z1 (from_bits Q9))))))))))) in
  let '(ah, al) := Fast.fast_two_sum z1 (mul neg_half sh) in
  let '(bh, bl) := Fast.fast_two_sum ah dh in
  (bh, add q (add (add al bl) (add (sub dl (mul half sl)) (mul z2 (add (sub DyadicExp.one z1) sh))))).

(** [fn ln_core_acc(x: f64) -> (i64, f64, f64)], as [ln_core].
    [FastPowCore.v] proves it. *)
Definition ln_core_acc (fma : bool) (x : f64) : Z * f64 * f64 :=
  let '(e, m, i) := ln_split x in
  let '(r, th, tl) := ltbl i in
  let p := mul r m in
  let pe := Generic.two_prod_err fma r m p in
  let '(z1, z2) := Fast.fast_two_sum (sub p DyadicExp.one) pe in
  let '(ah, pl) := log1p_poly_acc fma z1 z2 in
  let '(u, v) := Fast.fast_two_sum th ah in
  let '(a_h, a_l) := Fast.fast_two_sum u (add v (add tl pl)) in
  (e, a_h, a_l).

(** [pub(super) fn ln_acc(x: f64) -> (f64, f64)], where [e as f64] is
    [of_i64 e], for [DyadicPow.pow_t]. [FastPowLn.v] proves it. *)
Definition ln_acc (fma : bool) (x : f64) : f64 * f64 :=
  let '(e, a_h, a_l) := ln_core_acc fma x in
  let ef := of_i64 e in
  let '(s, t) := Fast.fast_two_sum (mul ef (from_bits LN2H)) a_h in
  Fast.fast_two_sum s (add t (add a_l (mul ef (from_bits LN2L)))).

(** [fn fast_ln_dir(x: f64, up: bool) -> Option<f64>], the same for
    [log2] and [log10], and [fn fast_ln_near(x: f64) -> Option<f64>] and
    the others, where [?] is a [match]. [FastLog.v] proves them. *)
Definition fast_ln_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_ln fma x with Some (h, l, k) => Fast.round_dir_signed h l k up | None => None end.
Definition fast_log2_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_log_by fma x C2 ONE with
  | Some (h, l, k) => Fast.round_dir_signed h l k up
  | None => None
  end.
Definition fast_log10_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_log_by fma x C10 LG2 with
  | Some (h, l, k) => Fast.round_dir_signed h l k up
  | None => None
  end.
Definition fast_ln_near (fma : bool) (x : f64) : option f64 :=
  match fast_ln fma x with Some (h, l, k) => Fast.round_near_signed_branch h l k | None => None end.
Definition fast_log2_near (fma : bool) (x : f64) : option f64 :=
  match fast_log_by fma x C2 ONE with
  | Some (h, l, k) => Fast.round_near_signed_branch h l k
  | None => None
  end.
Definition fast_log10_near (fma : bool) (x : f64) : option f64 :=
  match fast_log_by fma x C10 LG2 with
  | Some (h, l, k) => Fast.round_near_signed_branch h l k
  | None => None
  end.

(** [AHYP_NEAR], [ACOSH_NEAR1] and [AHYP_LARGE]: 2^-8, 1 + 2^-8 and
    2^26, and the literal [0.25]. *)
Definition ahyp_near : f64 := from_bits 0x3f70000000000000.
Definition acosh_near1 : f64 := from_bits 0x3ff0100000000000.
Definition ahyp_large : f64 := from_bits 0x4190000000000000.
Definition quarter : f64 := from_bits 0x3fd0000000000000.

(** [A5] to [A15], the coefficients RN(3/40), RN(-5/112), RN(35/1152),
    RN(-63/2816), RN(231/13312) and RN(-143/10240) of the Taylor series
    of asinh, as the bits of [f64]s, and [ASINH_ODD] and [ATANH_ODD],
    where a Rust [[u64; 4]] is a 4-tuple. *)
Definition A5 : Z := 0x3fb3333333333333.
Definition A7 : Z := 0xbfa6db6db6db6db7.
Definition A9 : Z := 0x3f9f1c71c71c71c7.
Definition A11 : Z := 0xbf96e8ba2e8ba2e9.
Definition A13 : Z := 0x3f91c4ec4ec4ec4f.
Definition A15 : Z := 0xbf8c99999999999a.
Definition ASINH_ODD : Z * Z * Z * Z := (Q6, A5, A7, A9).
Definition ATANH_ODD : Z * Z * Z * Z := (Q3, Q5, Q7, Q9).

(** [fn odd_series(t: f64, c: [u64; 4]) -> (f64, f64, i64)], where
    [c[0]] to [c[3]] are the components of the tuple [c] and
    [normalize_pos] is [Fast.normalize]. [FastAhypOdd.v] proves it. *)
Definition odd_series (t : f64) (c : Z * Z * Z * Z) : f64 * f64 * Z :=
  let '(c0, c1, c2, c3) := c in
  let u := mul t t in
  let p :=
    add (from_bits c0)
      (mul u (add (from_bits c1) (mul u (add (from_bits c2) (mul u (from_bits c3)))))) in
  let '(h, l) := Fast.fast_two_sum t (mul (mul t u) p) in
  Fast.normalize h l.

(** [fn fast_acosh_near1(x: f64) -> Option<(f64, f64, i64)>], where
    [SH3] is [DyadicExp.SH3], [SH3[0]] and [SH3[1]] its [fst] and [snd],
    and [normalize_pos] is [Fast.normalize]. [FastAhypNear1.v] proves
    it, from [FastAhypNear1Poly.v] for [u] and [wl] and
    [FastAhypNear1Sum.v] for [h] and [l]. *)
Definition fast_acosh_near1 (fma : bool) (x : f64) : option (f64 * f64 * Z) :=
  if le x DyadicExp.one then None
  else
    let u := mul half (sub x DyadicExp.one) in
    let '(sh, sl) := Fast.dd_sqrt fma u zero in
    let c3 := from_bits (fst DyadicExp.SH3) in
    let mh := mul u c3 in
    let ml := Generic.two_prod_err fma u c3 mh in
    let r :=
      mul (mul u u)
        (add (from_bits A5)
           (mul u
              (add (from_bits A7)
                 (mul u
                    (add (from_bits A9)
                       (mul u
                          (add (from_bits A11)
                             (mul u (add (from_bits A13) (mul u (from_bits A15))))))))))) in
    let wl := sub r (add ml (mul u (from_bits (snd DyadicExp.SH3)))) in
    let ph := mul sh mh in
    let pe := Generic.two_prod_err fma sh mh ph in
    let '(a, b) := Fast.fast_two_sum sh (opp ph) in
    let '(h, l) :=
      Fast.fast_two_sum a (add b (sub (add sl (mul sh wl)) (add pe (mul sl mh)))) in
    let '(h', l', k) := Fast.normalize h l in
    Some (h', l', k + 1).

(** [fn fast_ln_dd(xh: f64, xl: f64, e0: i64) -> Option<(f64, f64,
    i64)>], where [(e + e0) as f64] is [of_i64 (e + e0)]. [FastLogDd.v]
    proves it. *)
Definition fast_ln_dd (fma : bool) (xh xl : f64) (e0 : Z) : option (f64 * f64 * Z) :=
  let '(e, a_h, a_l) := ln_core fma xh in
  let ef := of_i64 (e + e0) in
  let '(s, t) := Fast.fast_two_sum (mul ef (from_bits LN2H)) a_h in
  let '(h, l) :=
    Fast.fast_two_sum s (add t (add a_l (add (mul ef (from_bits LN2L)) (div xl xh)))) in
  normalize h l.

(** [fn fast_asinh_pos(t: f64)], [fn fast_asinh(x: f64)], [fn
    fast_acosh(x: f64)], [fn fast_atanh_pos(t: f64)] and [fn
    fast_atanh(x: f64)], each [-> Option<(f64, f64, i64)>], where [?] is
    a [match], [x.abs()] is [fabs x], [-h] is [opp h], [0.25 / t] is
    [div quarter t] and [-0.25 / x] is [div neg_quarter x].
    [FastAhypAsinh.v], [FastAhypAcosh.v], [FastAhypAtanh.v] and
    [FastAhyp.v] prove them. *)
Definition fast_asinh_pos (fma : bool) (t : f64) : option (f64 * f64 * Z) :=
  if ge t ahyp_large then fast_ln_dd fma t (div quarter t) 1
  else
    let ph := mul t t in
    let pl := Generic.two_prod_err fma t t ph in
    let '(ah, al) := Fast.two_sum DyadicExp.one ph in
    let '(ch, cl) := Fast.dd_sqrt fma ah (add al pl) in
    let '(xh, xl) := Fast.fast_two_sum ch t in
    fast_ln_dd fma xh (add xl cl) 0.

Definition fast_asinh (fma : bool) (x : f64) : option (f64 * f64 * Z) :=
  match fast_asinh_pos fma (fabs x) with
  | Some (h, l, k) => Some (if lt x zero then (opp h, opp l, k) else (h, l, k))
  | None => None
  end.

Definition fast_acosh (fma : bool) (x : f64) : option (f64 * f64 * Z) :=
  if ge x ahyp_large then fast_ln_dd fma x (div neg_quarter x) 1
  else
    let ph := mul x x in
    let pl := Generic.two_prod_err fma x x ph in
    let '(ah, al) := Fast.fast_two_sum (sub ph DyadicExp.one) pl in
    let '(rh, rl) := Fast.dd_sqrt fma ah al in
    let '(xh, xl) := Fast.fast_two_sum x rh in
    fast_ln_dd fma xh (add xl rl) 0.

Definition fast_atanh_pos (fma : bool) (t : f64) : option (f64 * f64 * Z) :=
  let '(dh, dl) := Fast.fast_two_sum DyadicExp.one (opp t) in
  let '(nh, nl) := Fast.fast_two_sum DyadicExp.one t in
  let '(dh', dl', j) := Fast.normalize dh dl in
  let '(qh, ql) := Fast.dd_div fma nh nl dh' dl' in
  match fast_ln_dd fma qh ql (- j) with
  | Some (h, l, k) => Some (h, l, k - 1)
  | None => None
  end.

Definition fast_atanh (fma : bool) (x : f64) : option (f64 * f64 * Z) :=
  match fast_atanh_pos fma (fabs x) with
  | Some (h, l, k) => Some (if lt x zero then (opp h, opp l, k) else (h, l, k))
  | None => None
  end.

(** [fn fast_asinh_dir(x: f64, up: bool) -> Option<f64>], the same for
    [acosh] and [atanh], and [fn fast_asinh_near(x: f64) ->
    Option<f64>] and the others, as [fast_ln_dir] and [DyadicExp]'s
    [fast_sinh_dir], where [x.abs()] is [fabs x], [ERR67] is
    [DyadicExp.err67], [up != x.is_sign_negative()] is [xorb up (Bsign x)],
    as [x] is not NaN here, and an early [return] is the [if]. [FastAhyp.v]
    proves them. *)
Definition fast_asinh_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  let t := fabs x in
  if lt t ahyp_near then
    let '(h, l, k) := odd_series t ASINH_ODD in
    match Fast.round_dir_err h l k DyadicExp.err67 (xorb up (Bsign x)) with
    | Some r => Some (Fast.xor_sign r x)
    | None => None
    end
  else
    match fast_asinh fma x with
    | Some (h, l, k) => Fast.round_dir_signed_branch h l k up
    | None => None
    end.
Definition fast_acosh_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  if lt x acosh_near1 then
    match fast_acosh_near1 fma x with
    | Some (h, l, k) => Fast.round_dir_err h l k DyadicExp.err67 up
    | None => None
    end
  else
    match fast_acosh fma x with Some (h, l, k) => Fast.round_dir h l k up | None => None end.
Definition fast_atanh_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  let t := fabs x in
  if lt t ahyp_near then
    let '(h, l, k) := odd_series t ATANH_ODD in
    match Fast.round_dir_err h l k DyadicExp.err67 (xorb up (Bsign x)) with
    | Some r => Some (Fast.xor_sign r x)
    | None => None
    end
  else
    match fast_atanh fma x with
    | Some (h, l, k) => Fast.round_dir_signed_branch h l k up
    | None => None
    end.
Definition fast_asinh_near (fma : bool) (x : f64) : option f64 :=
  let t := fabs x in
  if lt t ahyp_near then
    let '(h, l, k) := odd_series t ASINH_ODD in
    match Fast.round_near_err h l k DyadicExp.err67 with
    | Some r => Some (Fast.xor_sign r x)
    | None => None
    end
  else
    match fast_asinh fma x with
    | Some (h, l, k) => Fast.round_near_signed_branch h l k
    | None => None
    end.
Definition fast_acosh_near (fma : bool) (x : f64) : option f64 :=
  if lt x acosh_near1 then
    match fast_acosh_near1 fma x with
    | Some (h, l, k) => Fast.round_near_err h l k DyadicExp.err67
    | None => None
    end
  else
    match fast_acosh fma x with
    | Some (h, l, k) => Fast.round_near_signed_branch h l k
    | None => None
    end.
Definition fast_atanh_near (fma : bool) (x : f64) : option f64 :=
  let t := fabs x in
  if lt t ahyp_near then
    let '(h, l, k) := odd_series t ATANH_ODD in
    match Fast.round_near_err h l k DyadicExp.err67 with
    | Some r => Some (Fast.xor_sign r x)
    | None => None
    end
  else
    match fast_atanh fma x with Some (h, l, k) => Fast.round_near_signed h l k | None => None end.

(** The functions of the file with [ziv] a parameter: [ln_dir_with ziv] is
    [ln] with [ziv] for [Dyadic.ziv], and [ln_dir] after the section is
    [ln_dir_with Dyadic.ziv]. The proofs also apply them to a [ziv] that
    returns only where a rounding test passes ([DyDriver.ziv_strict]).

    [ln], [log2], [log10], [asinh], [acosh] and [atanh] try the fast path
    after their rules and before [ziv], and their forms rounded to nearest
    before [ziv_near]. Where it returns [None], [ln] and [acosh] in both
    directions and to nearest, and [log2] rounded to nearest, return 0 at
    1 before [ziv] or [ziv_near], and [log2] in the directions returns [k]
    at [2^k] ([log2_pow2]): each of them calls a helper there, such as
    [ln_dir_slow], whose guard [if x == 1.0] is the [if] of
    [eq x DyadicExp.one].
    The fast path takes [FMA] as an argument, which the entries of the
    file pick as in [DyadicExp] (the section [Driver]), and the functions
    below pass [false]: [FastLog.fast_ln_dir_fma]
    and the others show that [true] gives the same result at every
    argument that reaches it. *)
Section Driver.
Variable ziv : (nat -> option Dyadic.encl) -> bool -> nat -> option f64.

(** [fn ln_dir_slow<const UP: bool>(f: &Ln) -> f64], with [up] for [UP]
    and [x] for the [f.0] of [f = &Ln(x)]: 0 at 1, and otherwise [ziv].
    [DyLog.v] and [DyLogExact.ln_dir_exact_with] prove it with
    [ln_dir_with]. *)
Definition ln_dir_slow (x : f64) (up : bool) : option f64 :=
  if eq x DyadicExp.one then Some zero else ziv (ev_ln x) up 2.

(** [pub(crate) fn ln(x: f64, up: bool) -> f64], which calls
    [ln_dir::<true>(x)] if [up] and [ln_dir::<false>(x)] otherwise: this
    is the body of [fn ln_dir<const UP: bool>(x: f64) -> f64] with [up]
    for [UP]. The body calls [ln_dir_slow::<UP>(&Ln(x))] where the fast
    path returns [None]. *)
Definition ln_dir_with (x : f64) (up : bool) : option f64 :=
  match log_rules x with
  | Some r => Some r
  | None =>
      match fast_ln_dir false x up with
      | Some r => Some r
      | None => ln_dir_slow x up
      end
  end.

(** [fn log2_dir_slow<const UP: bool>(f: &Log2) -> f64], with [up] for
    [UP] and [x] for the [f.0] of [f = &Log2(x)]: [k] at [2^k]
    ([log2_pow2]), and otherwise [ziv]. [DyLog.v] and
    [DyLogExact.log2_dir_exact_with] prove it with [log2_dir_with]. *)
Definition log2_dir_slow (x : f64) (up : bool) : option f64 :=
  match log2_pow2 x with Some k => Some k | None => ziv (ev_log2 x) up 2 end.

(** [pub(crate) fn log2(x: f64, up: bool) -> f64], with [log2_dir] as
    [ln_dir] in [ln]. The body calls [log2_dir_slow::<UP>(&Log2(x))]
    where the fast path returns [None]. *)
Definition log2_dir_with (x : f64) (up : bool) : option f64 :=
  match log_rules x with
  | Some r => Some r
  | None =>
      match fast_log2_dir false x up with
      | Some r => Some r
      | None => log2_dir_slow x up
      end
  end.

(** [pub(crate) fn log10(x: f64, up: bool) -> f64], with [log10_dir] as
    [ln_dir] in [ln], where [POW10.iter().position(|&p| p == x)] is the
    first [k] of [0, ..., 22] with [eq (DyadicExp.pow10 k) x], and [k as
    f64] is [of_u64 k]. *)
Definition log10_dir_with (x : f64) (up : bool) : option f64 :=
  match log_rules x with
  | Some r => Some r
  | None =>
      match fast_log10_dir false x up with
      | Some r => Some r
      | None =>
          match List.find (fun k => eq (DyadicExp.pow10 (Z.of_nat k)) x) (List.seq 0 23) with
          | Some k => Some (of_u64 (Z.of_nat k))
          | None => ziv (ev_log10 x) up 2
          end
      end
  end.

(** [pub(crate) fn asinh(x: f64, up: bool) -> f64], where [x.is_infinite()]
    is [x == f64::INFINITY || x == f64::NEG_INFINITY]. *)
Definition asinh_dir_with (x : f64) (up : bool) : option f64 :=
  if is_nan x || (eq x infinity || eq x DyadicExp.neg_infinity) then Some x
  else if lt (fabs x) DyadicExp.tiny_hyp then Some (DyadicExp.toward_zero x up)
  else match fast_asinh_dir false x up with Some r => Some r | None => ziv (ev_asinh x) up 2 end.

(** [fn acosh_slow(f: &Acosh, up: bool) -> f64], with [x] for the [f.0]
    of [f = &Acosh(x)]: 0 at 1, and otherwise [ziv]. [DyLogHyp.v] and
    [DyLogExact.acosh_dir_exact_with] prove it with [acosh_dir_with]. *)
Definition acosh_slow (x : f64) (up : bool) : option f64 :=
  if eq x DyadicExp.one then Some zero else ziv (ev_acosh x) up 2.

(** [pub(crate) fn acosh(x: f64, up: bool) -> f64]. The body calls
    [acosh_slow(&Acosh(x), up)] where the fast path returns [None]. *)
Definition acosh_dir_with (x : f64) (up : bool) : option f64 :=
  if is_nan x || eq x infinity then Some x
  else if lt x DyadicExp.one then Some B754_nan
  else
    match fast_acosh_dir false x up with
    | Some r => Some r
    | None => acosh_slow x up
    end.

(** [pub(crate) fn atanh(x: f64, up: bool) -> f64] *)
Definition atanh_dir_with (x : f64) (up : bool) : option f64 :=
  let t := fabs x in
  if is_nan x then Some x
  else if gt t DyadicExp.one then Some B754_nan
  else if eq t DyadicExp.one then Some (if gt x zero then infinity else DyadicExp.neg_infinity)
  else if lt t DyadicExp.tiny_hyp then Some (DyadicExp.away x up)
  else match fast_atanh_dir false x up with Some r => Some r | None => ziv (ev_atanh x) up 2 end.

End Driver.

Definition ln_dir := ln_dir_with Dyadic.ziv.
Definition log2_dir := log2_dir_with Dyadic.ziv.
Definition log10_dir := log10_dir_with Dyadic.ziv.
Definition asinh_dir := asinh_dir_with Dyadic.ziv.
Definition acosh_dir := acosh_dir_with Dyadic.ziv.
Definition atanh_dir := atanh_dir_with Dyadic.ziv.

(** The functions of the file rounded to nearest, with [ziv_near] a
    parameter, as in [DyadicExp]. [DyLogNear.v] proves them. *)
Section DriverNear.
Variable ziv_near : (nat -> option Dyadic.encl) -> nat -> option f64.

(** [fn ln_near_slow(f: &Ln) -> f64], with [x] for the [f.0] of
    [f = &Ln(x)]: 0 at 1, and otherwise [ziv_near]. [DyLogNear.v] proves
    it with [ln_near_with]. *)
Definition ln_near_slow (x : f64) : option f64 :=
  if eq x DyadicExp.one then Some zero else ziv_near (ev_ln x) 2.

(** [pub(crate) fn ln_near(x: f64) -> f64]. The body calls
    [ln_near_slow(&Ln(x))] where the fast path returns [None]. *)
Definition ln_near_with (x : f64) : option f64 :=
  match log_rules x with
  | Some r => Some r
  | None =>
      match fast_ln_near false x with
      | Some r => Some r
      | None => ln_near_slow x
      end
  end.

(** [fn log2_near_slow(f: &Log2) -> f64], with [x] for the [f.0] of
    [f = &Log2(x)]: 0 at 1, and otherwise [ziv_near]. [DyLogNear.v]
    proves it with [log2_near_with]. *)
Definition log2_near_slow (x : f64) : option f64 :=
  if eq x DyadicExp.one then Some zero else ziv_near (ev_log2 x) 2.

(** [pub(crate) fn log2_near(x: f64) -> f64]. The body calls
    [log2_near_slow(&Log2(x))] where the fast path returns [None]. *)
Definition log2_near_with (x : f64) : option f64 :=
  match log_rules x with
  | Some r => Some r
  | None =>
      match fast_log2_near false x with
      | Some r => Some r
      | None => log2_near_slow x
      end
  end.

(** [pub(crate) fn log10_near(x: f64) -> f64], as [log10_dir_with]. *)
Definition log10_near_with (x : f64) : option f64 :=
  match log_rules x with
  | Some r => Some r
  | None =>
      match fast_log10_near false x with
      | Some r => Some r
      | None =>
          match List.find (fun k => eq (DyadicExp.pow10 (Z.of_nat k)) x) (List.seq 0 23) with
          | Some k => Some (of_u64 (Z.of_nat k))
          | None => ziv_near (ev_log10 x) 2
          end
      end
  end.

(** [pub(crate) fn asinh_near(x: f64) -> f64], as [asinh_dir_with]. *)
Definition asinh_near_with (x : f64) : option f64 :=
  if is_nan x || (eq x infinity || eq x DyadicExp.neg_infinity) then Some x
  else if lt (fabs x) DyadicExp.tiny_near then Some x
  else match fast_asinh_near false x with Some r => Some r | None => ziv_near (ev_asinh x) 2 end.

(** [fn acosh_near_slow(f: &Acosh) -> f64], with [x] for the [f.0] of
    [f = &Acosh(x)]: 0 at 1, and otherwise [ziv_near]. [DyLogNear.v]
    proves it with [acosh_near_with]. *)
Definition acosh_near_slow (x : f64) : option f64 :=
  if eq x DyadicExp.one then Some zero else ziv_near (ev_acosh x) 2.

(** [pub(crate) fn acosh_near(x: f64) -> f64]. The body calls
    [acosh_near_slow(&Acosh(x))] where the fast path returns [None]. *)
Definition acosh_near_with (x : f64) : option f64 :=
  if is_nan x || eq x infinity then Some x
  else if lt x DyadicExp.one then Some B754_nan
  else
    match fast_acosh_near false x with
    | Some r => Some r
    | None => acosh_near_slow x
    end.

(** [pub(crate) fn atanh_near(x: f64) -> f64] *)
Definition atanh_near_with (x : f64) : option f64 :=
  let t := fabs x in
  if is_nan x then Some x
  else if gt t DyadicExp.one then Some B754_nan
  else if eq t DyadicExp.one then Some (if gt x zero then infinity else DyadicExp.neg_infinity)
  else if lt t DyadicExp.tiny_near then Some x
  else match fast_atanh_near false x with Some r => Some r | None => ziv_near (ev_atanh x) 2 end.

End DriverNear.

Definition ln_near := ln_near_with Dyadic.ziv_near.
Definition log2_near := log2_near_with Dyadic.ziv_near.
Definition log10_near := log10_near_with Dyadic.ziv_near.
Definition asinh_near := asinh_near_with Dyadic.ziv_near.
Definition acosh_near := acosh_near_with Dyadic.ziv_near.
Definition atanh_near := atanh_near_with Dyadic.ziv_near.

End DyadicLog.

(** ** The inverse trigonometric functions of the dyadic kernel

    The functions of [src/dyadic/atan.rs]: [atan_dir x up] is [atan(x,
    up)], and the same for [asin] and [acos], and [atan2_dir y x up] is
    [atan2(y, x, up)], with [None] where the Rust function panics: an
    [assert!] of this file or any operation of the kernel that panics.
    The [Eval]s are the functions [ev_atan x] and the others of a level
    [n]. The constants and functions of [src/dyadic/exp.rs] that they use
    are those of [DyadicExp], as are the literals [1.0] and
    [f64::NEG_INFINITY], and the literal [0.5] is [DyadicLog.half].
    [DyAtanCore.v], [DyAtan.v] and [DyAsin.v] prove them, with the rules
    before the loop proved in [DyAtanTiny.v], [DyAtanExact.v] shows that
    they return the result at every finite argument in the domain at
    which it is an [f64], and [DyPoint.v] makes a [point] of them with
    [DyDriver.ziv_strict] for [ziv] (the section [Driver] below). *)
Module DyadicAtan.

(** The [f64] literals of the file, written with [from_bits]: [T1] =
    0.4140625, [T2] = 2.4140625, [ASIN_SPLIT] = 0.75, [TINY_ASIN] = 2^-27,
    [HUGE_ATAN] = 2^54, and [0.25] and [0.75]. *)
Definition t1 : f64 := from_bits 0x3fda800000000000.
Definition t2 : f64 := from_bits 0x4003500000000000.
Definition asin_split : f64 := from_bits 0x3fe8000000000000.
Definition tiny_asin : f64 := from_bits 0x3e40000000000000.
Definition huge_atan : f64 := from_bits 0x4350000000000000.
Definition quarter : f64 := from_bits 0x3fd0000000000000.
Definition three_quarters : f64 := from_bits 0x3fe8000000000000.

(** [NO_HALVE] = 2^-3. *)
Definition no_halve : f64 := from_bits 0x3fc0000000000000.

(** [fn terms<N>(z: &Encl<N>) -> u64], where [N == 1] is [Nat.eqb n 1],
    and [-bits - z.hi.exp], which is positive there, and [64 * N as u64
    + 3 + e] and [64 * N as u64 - 1 + e], which are below [2^64], are
    computed without a check. The [u64] [/] is [Z.div], whose
    quotient by 0 is 0 where the Rust panics; the divisor [e] is above 0
    ([DyAtanEnclSome.terms_div_pos]). *)
Definition terms (n : nat) (z : Dyadic.encl) : Z :=
  let cap := if Nat.eqb n 1 then 16 else 14 * Z.of_nat n in
  if Dyadic.is_zero n (Dyadic.en_hi z) then 1
  else if - (64 * Z.of_nat n) <=? Dyadic.dy_exp (Dyadic.en_hi z) then cap
  else
    let e := - (64 * Z.of_nat n) - Dyadic.dy_exp (Dyadic.en_hi z) in
    if Nat.eqb n 1 then Z.min cap ((64 * Z.of_nat n + 3 + e) / e)
    else Z.min cap ((64 * Z.of_nat n - 1 + e) / e).

(** The loop [for k in (0..n).rev() { t =
    one.div_u64(2 * k + 1).sub(&z.mul(&t)) }] of [series], for [k]
    from [i - 1] down to 0. *)
Fixpoint series_loop (n : nat) (one_e z : Dyadic.encl) (i : nat) (t : Dyadic.encl)
  : option Dyadic.encl :=
  match i with
  | O => Some t
  | S k =>
      let* q := Dyadic.encl_div_u64 n one_e (2 * Z.of_nat k + 1) in
      let* p := Dyadic.encl_mul n z t in
      let* t' := Dyadic.encl_sub n q p in
      series_loop n one_e z k t'
  end.

(** [fn series<N>(v: &Encl<N>) -> Encl<N>] *)
Definition series (n : nat) (v : Dyadic.encl) : option Dyadic.encl :=
  let* one_e := Dyadic.encl_point n DyadicExp.one in
  let* z := Dyadic.encl_mul n v v in
  let* one_d := Dyadic.from_f64 n DyadicExp.one in
  let* hi := Dyadic.div_u64 n one_d (2 * terms n z + 1) true in
  let* t :=
    series_loop n one_e z (Z.to_nat (terms n z))
      {| Dyadic.en_lo := Dyadic.dy_zero n; Dyadic.en_hi := hi |} in
  Dyadic.encl_mul n v t.

(** [fn atan_series<N>(u: &Encl<N>) -> Encl<N>] *)
Definition atan_series (n : nat) (u : Dyadic.encl) : option Dyadic.encl :=
  let* h := Dyadic.from_f64 n no_halve in
  if negb (DyadicExp.dy_gt n (Dyadic.en_hi u) h) then series n u
  else
    let* one_e := Dyadic.encl_point n DyadicExp.one in
    let* u2 := Dyadic.encl_mul n u u in
    let* c2 := Dyadic.encl_add n one_e u2 in
    let* c := Dyadic.encl_sqrt n c2 in
    let* d := Dyadic.encl_add n one_e c in
    let* v := Dyadic.encl_div n u d in
    let* s := series n v in
    Dyadic.encl_shl n s 1.

(** [fn atan_encl<N>(w: &Encl<N>) -> Encl<N>], where the [assert!] is
    [None]. *)
Definition atan_encl (n : nat) (w : Dyadic.encl) : option Dyadic.encl :=
  if Dyadic.dy_neg (Dyadic.en_lo w) then None else
  let* one_e := Dyadic.encl_point n DyadicExp.one in
  let* t1_d := Dyadic.from_f64 n t1 in
  if negb (DyadicExp.dy_gt n (Dyadic.en_hi w) t1_d) then atan_series n w
  else if DyadicExp.dy_lt n (Dyadic.en_hi w) (Dyadic.en_hi one_e) then
    let* a := Dyadic.encl_sub n one_e w in
    let* b := Dyadic.encl_add n one_e w in
    let* u := Dyadic.encl_div n a b in
    let* p := DyadicConsts.pi n in
    let* p4 := Dyadic.encl_shl n p (-2) in
    let* s := atan_series n u in
    Dyadic.encl_sub n p4 s
  else
    let* t2_d := Dyadic.from_f64 n t2 in
    if negb (DyadicExp.dy_gt n (Dyadic.en_lo w) t2_d) then
      let* a := Dyadic.encl_sub n w one_e in
      let* b := Dyadic.encl_add n w one_e in
      let* u := Dyadic.encl_div n a b in
      let* p := DyadicConsts.pi n in
      let* p4 := Dyadic.encl_shl n p (-2) in
      let* s := atan_series n u in
      Dyadic.encl_add n p4 s
    else
      let* p := DyadicConsts.pi n in
      let* p2 := Dyadic.encl_shl n p (-1) in
      let* u := Dyadic.encl_div n one_e w in
      let* s := atan_series n u in
      Dyadic.encl_sub n p2 s.

(** [fn asin_parts<N>(t: f64) -> (Encl<N>, bool)] *)
Definition asin_parts (n : nat) (t : f64) : option (Dyadic.encl * bool) :=
  let* x := Dyadic.encl_point n t in
  let* one_e := Dyadic.encl_point n DyadicExp.one in
  let* a := Dyadic.encl_sub n one_e x in
  let* b := Dyadic.encl_add n one_e x in
  let* p := Dyadic.encl_mul n a b in
  let* r := Dyadic.encl_sqrt n p in
  if le t asin_split then
    let* q := Dyadic.encl_div n x r in
    let* s := atan_encl n q in
    Some (s, true)
  else
    let* q := Dyadic.encl_div n r x in
    let* s := atan_encl n q in
    Some (s, false).

(** The [eval::<N>()] of [PiMul(c)], [Atan(x)], [Atan2(y, x)], [Asin(x)]
    and [Acos(x)], where [x.abs()] is [fabs x]. *)
Definition ev_pi (c : f64) (n : nat) : option Dyadic.encl :=
  let* pc := Dyadic.encl_point n c in
  let* p := DyadicConsts.pi n in
  Dyadic.encl_mul n pc p.

Definition ev_atan (x : f64) (n : nat) : option Dyadic.encl :=
  let* t := Dyadic.encl_point n (fabs x) in
  let* r := atan_encl n t in
  Some (if lt x zero then Dyadic.encl_neg n r else r).

Definition ev_atan2 (y x : f64) (n : nat) : option Dyadic.encl :=
  let* a := Dyadic.encl_point n (fabs y) in
  let* b := Dyadic.encl_point n (fabs x) in
  let* r :=
    if le (fabs y) (fabs x) then
      let* q := Dyadic.encl_div n a b in
      let* t := atan_encl n q in
      if gt x zero then Some t
      else
        let* p := DyadicConsts.pi n in
        Dyadic.encl_sub n p t
    else
      let* q := Dyadic.encl_div n b a in
      let* t := atan_encl n q in
      let* p := DyadicConsts.pi n in
      let* h := Dyadic.encl_shl n p (-1) in
      if gt x zero then Dyadic.encl_sub n h t else Dyadic.encl_add n h t in
  Some (if lt y zero then Dyadic.encl_neg n r else r).

Definition ev_asin (x : f64) (n : nat) : option Dyadic.encl :=
  let* (a, below) := asin_parts n (fabs x) in
  let* r :=
    if below then Some a
    else
      let* p := DyadicConsts.pi n in
      let* h := Dyadic.encl_shl n p (-1) in
      Dyadic.encl_sub n h a in
  Some (if lt x zero then Dyadic.encl_neg n r else r).

Definition ev_acos (x : f64) (n : nat) : option Dyadic.encl :=
  let* (a, below) := asin_parts n (fabs x) in
  let* r :=
    if below then
      let* p := DyadicConsts.pi n in
      let* h := Dyadic.encl_shl n p (-1) in
      Dyadic.encl_sub n h a
    else Some a in
  if lt x zero then
    let* p := DyadicConsts.pi n in
    Dyadic.encl_sub n p r
  else Some r.

(** [PI_QUARTER], [PI_HALF], [PI_THREE_QUARTERS] and [PI_ONE], read with
    [f64::from_bits]. [AtanPiConst.pi_bounds_correct] proves what they
    are. *)
Definition PI_QUARTER : Z * Z := (0x3fe921fb54442d18, 0x3fe921fb54442d19).
Definition PI_HALF : Z * Z := (0x3ff921fb54442d18, 0x3ff921fb54442d19).
Definition PI_THREE_QUARTERS : Z * Z := (0x4002d97c7f3321d2, 0x4002d97c7f3321d3).
Definition PI_ONE : Z * Z := (0x400921fb54442d18, 0x400921fb54442d19).

(** [fn pi_bounds(k: f64) -> Option<[u64; 2]>], with the pair [(lo, hi)]
    for [[lo, hi]]. [AtanPiConst.v] proves it. *)
Definition pi_bounds (k : f64) : option (Z * Z) :=
  if eq k quarter then Some PI_QUARTER
  else if eq k DyadicLog.half then Some PI_HALF
  else if eq k three_quarters then Some PI_THREE_QUARTERS
  else if eq k DyadicExp.one then Some PI_ONE
  else None.

(** The fast paths of the file, before the kernel's [ziv]. [ERR70],
    [TWO_M80] and [ASIN_S]: 2^-70, 2^-80 and 181/256. *)
Import ListNotations.

Definition err70 : f64 := from_bits 0x3b90000000000000.
Definition two_m80 : f64 := from_bits 0x3af0000000000000.
Definition asin_s : f64 := from_bits 0x3fe6a00000000000.

(** [PIO2], [A3], [A5], [A7], [A9] and [A11], read with [f64::from_bits]. *)
Definition PIO2 : Z * Z := (0x3ff921fb54442d18, 0x3c91a62633145c07).
Definition A3 : Z * Z := (0x3fd5555555555555, 0x3c75555555555555).
Definition A5 : Z := 0x3fc999999999999a.
Definition A7 : Z := 0x3fc2492492492492.
Definition A9 : Z := 0x3fbc71c71c71c71c.
Definition A11 : Z := 0x3fb745d1745d1746.

(** [ATAN_TABLE] of [src/dyadic/atan/tables.rs], atan(i/64) in
    double-double for [i] in [0, 64], and [ATAN_TABLE[i as usize]] read
    with [f64::from_bits], where the index cannot be out of bounds.
    [FastAtanTables.v] proves it. [FastAtanIndex.fast_atan_index] shows
    that [i] is in [[0, 64]] for the arguments of [fast_atan_core] and
    [fast_atan1] in [FastAtanIndex.core_arg], so that the default of
    [nth] in [atbl] is not taken there. *)
Definition ATAN_TABLE : list (Z * Z) := [
  (0x0000000000000000, 0x0000000000000000);
  (0x3f8fff555bbb729b, 0xbc2220c39d4dff50);
  (0x3f9ffd55bba97625, 0xbc35ec431444912c);
  (0x3fa7fb818430da2a, 0xbc086ef8f794f105);
  (0x3faff55bb72cfdea, 0xbc3c934d86d23f1d);
  (0x3fb3f59f0e7c559d, 0x3c5ac4ce285df847);
  (0x3fb7ee182602f10f, 0xbc5cfb654c0c3d98);
  (0x3fbbe39ebe6f07c3, 0x3c5f7b8f29a05987);
  (0x3fbfd5ba9aac2f6e, 0xbc4cd37686760c17);
  (0x3fc1e1fafb043727, 0xbc4b485914dacf8c);
  (0x3fc3d6eee8c6626c, 0x3c661a3b0ce9281b);
  (0x3fc5c9811e3ec26a, 0xbc5054ab2c010f3d);
  (0x3fc7b97b4bce5b02, 0x3c5347b0b4f881ca);
  (0x3fc9a6a8e96c8626, 0x3c4cf601e7b4348e);
  (0x3fcb90d7529260a2, 0x3c217b10d2e0e5ab);
  (0x3fcd77d5df205736, 0x3c6c648d1534597e);
  (0x3fcf5b75f92c80dd, 0x3c68ab6e3cf7afbd);
  (0x3fd09dc597d86362, 0x3c762e47390cb865);
  (0x3fd18bf5a30bf178, 0x3c630ca4748b1bf9);
  (0x3fd278372057ef46, 0xbc7077cdd36dfc81);
  (0x3fd362773707ebcc, 0xbc6963a544b672d8);
  (0x3fd44aa436c2af0a, 0xbc75d5e43c55b3ba);
  (0x3fd530ad9951cd4a, 0xbc62566480884082);
  (0x3fd614840309cfe2, 0xbc7a725715711f00);
  (0x3fd6f61941e4def1, 0xbc7c63aae6f6e918);
  (0x3fd7d5604b63b3f7, 0x3c769c885c2b249a);
  (0x3fd8b24d394a1b25, 0x3c7b6d0ba3748fa8);
  (0x3fd98cd5454d6b18, 0x3c79e6c988fd0a77);
  (0x3fda64eec3cc23fd, 0xbc724dec1b50b7ff);
  (0x3fdb3a911da65c6c, 0x3c7ae187b1ca5040);
  (0x3fdc0db4c94ec9f0, 0xbc7cc1ce70934c34);
  (0x3fdcde53432c1351, 0xbc7a2cfa4418f1ad);
  (0x3fddac670561bb4f, 0x3c7a2b7f222f65e2);
  (0x3fde77eb7f175a34, 0x3c70e53dc1bf3435);
  (0x3fdf40dd0b541418, 0xbc6a3992dc382a23);
  (0x3fe0039c73c1a40c, 0xbc8b32c949c9d593);
  (0x3fe0657e94db30d0, 0xbc7d5b495f6349e6);
  (0x3fe0c6145b5b43da, 0x3c5974fa13b5404f);
  (0x3fe1255d9bfbd2a9, 0xbc52bdaee1c0ee35);
  (0x3fe1835a88be7c13, 0x3c8c621cec00c301);
  (0x3fe1e00babdefeb4, 0xbc5928df287a668f);
  (0x3fe23b71e2cc9e6a, 0x3c6c421c9f38224e);
  (0x3fe2958e59308e31, 0xbc709e73b0c6c087);
  (0x3fe2ee628406cbca, 0x3c8c5d5e9ff0cf8d);
  (0x3fe345f01cce37bb, 0x3c81021137c71102);
  (0x3fe39c391cd4171a, 0xbc82304331d8bf46);
  (0x3fe3f13fb89e96f4, 0x3c7ecf8b492644f0);
  (0x3fe445065b795b56, 0xbc7f76d0163f79c8);
  (0x3fe4978fa3269ee1, 0x3c72419a87f2a458);
  (0x3fe4e8de5bb6ec04, 0x3c84a33dbeb3796c);
  (0x3fe538f57b89061f, 0xbc81bb74abda520c);
  (0x3fe587d81f732fbb, 0xbc75e5c9d8c5a950);
  (0x3fe5d58987169b18, 0x3c60028e4bc5e7ca);
  (0x3fe6220d115d7b8e, 0xbc62b785350ee8c1);
  (0x3fe66d663923e087, 0xbc76ea6febe8bbba);
  (0x3fe6b798920b3d99, 0xbc8a80386188c50e);
  (0x3fe700a7c5784634, 0xbc78c34d25aadef6);
  (0x3fe748978fba8e0f, 0x3c47b2a6165884a1);
  (0x3fe78f6bbd5d315e, 0x3c8406a089803740);
  (0x3fe7d528289fa093, 0x3c8560821e2f3aa9);
  (0x3fe819d0b7158a4d, 0xbc7bf76229d3b917);
  (0x3fe85d69576cc2c5, 0x3c66b66e7fc8b8c3);
  (0x3fe89ff5ff57f1f8, 0xbc855b9a5e177a1b);
  (0x3fe8e17aa99cc05e, 0xbc7ec182ab042f61);
  (0x3fe921fb54442d18, 0x3c81a62633145c07)].

Definition atbl (i : Z) : f64 * f64 :=
  let '(h, l) := nth (Z.to_nat i) ATAN_TABLE (0, 0) in (from_bits h, from_bits l).

(** [fn fast_atan_poly(uh: f64, ul: f64) -> (f64, f64)], where [fma] is
    [FMA] (see the section [Driver]) and the literal [2.0] is
    [DyadicExp.two]. [FastAtanPoly.v] proves it. *)
Definition fast_atan_poly (fma : bool) (uh ul : f64) : f64 * f64 :=
  let vh := mul uh uh in
  let vl := add (Generic.two_prod_err fma uh uh vh) (mul DyadicExp.two (mul uh ul)) in
  let a :=
    sub (from_bits A5)
      (mul vh (sub (from_bits A7) (mul vh (sub (from_bits A9) (mul vh (from_bits A11)))))) in
  let '(bh, b0) := Fast.fast_two_sum (from_bits (fst A3)) (opp (mul vh a)) in
  let bl := add b0 (from_bits (snd A3)) in
  let wh := mul uh vh in
  let wl := add (Generic.two_prod_err fma uh vh wh) (add (mul uh vl) (mul ul vh)) in
  let ch := mul wh bh in
  let cl := add (Generic.two_prod_err fma wh bh ch) (add (mul wh bl) (mul wl bh)) in
  let '(sh, s0) := Fast.fast_two_sum uh (opp ch) in
  Fast.fast_two_sum sh (sub (add s0 ul) cl).

(** [fn fast_atan_core(th: f64, tl: f64) -> Option<(f64, f64)>], where
    the literals [64.0] and [1.0 / 64.0], which Rust folds to 2^-6, are
    [from_bits 0x4050000000000000] and [from_bits 0x3f90000000000000],
    [ks.to_bits() as i32 as i64] is [DyadicExp.low_i32 (to_bits ks)], and
    the early [return]s are the [if]s. [FastAtanCore.v] proves it. *)
Definition fast_atan_core (fma : bool) (th tl : f64) : option (f64 * f64) :=
  let ks := add (mul th (from_bits 0x4050000000000000)) DyadicExp.shifter in
  let kf := sub ks DyadicExp.shifter in
  let i := DyadicExp.low_i32 (to_bits ks) in
  if Z.eqb i 0 then Some (fast_atan_poly fma th tl) else
  let '(gh, gl) := atbl i in
  let c := mul kf (from_bits 0x3f90000000000000) in
  let '(nh, nl) := Fast.fast_two_sum (sub th c) tl in
  if lt (fabs nh) two_m80 then (if eq nh zero then Some (gh, gl) else None) else
  let p := mul th c in
  let pe := Generic.two_prod_err fma th c p in
  let '(s, s0) := Fast.two_sum DyadicExp.one p in
  let '(dh, dl) := Fast.fast_two_sum s (add s0 (add pe (mul tl c))) in
  let '(uh, ul) :=
    if gt nh zero then Fast.dd_div fma nh nl dh dl
    else let '(qh, ql) := Fast.dd_div fma (opp nh) (opp nl) dh dl in (opp qh, opp ql) in
  let '(ph, pl) := fast_atan_poly fma uh ul in
  let '(sh, s1) := Fast.fast_two_sum gh ph in
  Some (Fast.fast_two_sum sh (add s1 (add gl pl))).

(** [ERR62], 2^-62. *)
Definition err62 : f64 := from_bits 0x3c10000000000000.

(** [fn fast_atan1(th: f64, tl: f64) -> Option<(f64, f64)>], with the
    literals and [ks.to_bits() as i32 as i64] of [fast_atan_core], and the
    early [return]s as the [if]s. [FastAtan1.v] proves it. *)
Definition fast_atan1 (fma : bool) (th tl : f64) : option (f64 * f64) :=
  let ks := add (mul th (from_bits 0x4050000000000000)) DyadicExp.shifter in
  let kf := sub ks DyadicExp.shifter in
  let i := DyadicExp.low_i32 (to_bits ks) in
  if Z.eqb i 0 then
    let v := mul th th in
    let b := sub (from_bits (fst A3))
      (mul v (sub (from_bits A5) (mul v (sub (from_bits A7) (mul v (from_bits A9)))))) in
    Some (Fast.fast_two_sum th (sub tl (mul (mul th v) b)))
  else
  let '(gh, gl) := atbl i in
  let c := mul kf (from_bits 0x3f90000000000000) in
  let '(nh, nl) := Fast.fast_two_sum (sub th c) tl in
  if lt (fabs nh) two_m80 then None else
  let p := mul th c in
  let pe := Generic.two_prod_err fma th c p in
  let '(s, s0) := Fast.two_sum DyadicExp.one p in
  let '(dh, dl) := Fast.fast_two_sum s (add s0 (add pe (mul tl c))) in
  let uh := div nh dh in
  let q := mul uh dh in
  let qe := Generic.two_prod_err fma uh dh q in
  let ul := div (sub (add (sub (sub nh q) qe) nl) (mul uh dl)) dh in
  let v := mul uh uh in
  let b := sub (from_bits (fst A3))
    (mul v (sub (from_bits A5) (mul v (sub (from_bits A7) (mul v (from_bits A9)))))) in
  let '(sh, s1) := Fast.fast_two_sum gh uh in
  Some (Fast.fast_two_sum sh (add s1 (add gl (sub ul (mul (mul uh v) b))))).

(** [fn fast_quot(n: f64, d: f64) -> (f64, f64)] and [fn fast_recip(t: f64)
    -> (f64, f64)], where the literal [1.0] is [DyadicExp.one].
    [FastAtan1Quot.v] proves them. *)
Definition fast_quot (fma : bool) (n d : f64) : f64 * f64 :=
  let qh := div n d in
  let p := mul qh d in
  let pe := Generic.two_prod_err fma qh d p in
  (qh, div (sub (sub n p) pe) d).
Definition fast_recip (fma : bool) (t : f64) : f64 * f64 :=
  let qh := div DyadicExp.one t in
  let p := mul qh t in
  let pe := Generic.two_prod_err fma qh t p in
  (qh, mul (sub (sub DyadicExp.one p) pe) qh).

(** [fn pio2_add(f: f64, rh: f64, rl: f64) -> (f64, f64)].
    [FastAtanAsm.v] proves it. *)
Definition pio2_add (f rh rl : f64) : f64 * f64 :=
  let '(s, s0) := Fast.fast_two_sum (mul (from_bits (fst PIO2)) f) rh in
  Fast.fast_two_sum s (add (add s0 (mul (from_bits (snd PIO2)) f)) rl).

(** [fn split(v: f64) -> (f64, i64)], where the shifts, masks and [|] of
    the [u64] [b] are those of the integer [b], which is in [[0, 2^64)],
    as in [DyadicLog.ln_split], and [two_pow(52)] is [DyadicExp.two_pow
    52]. [FastAtanAsm.v] proves it. *)
Definition split (v : f64) : f64 * Z :=
  let '(b, e0) :=
    if Z.ltb (to_bits v) (2 ^ 52) then (to_bits (mul v (DyadicExp.two_pow 52)), (-52)%Z)
    else (to_bits v, 0%Z) in
  (from_bits (Z.lor (Z.land b DyadicLog.frac) 0x3ff0000000000000), e0 + (Z.shiftr b 52 - 1023)).

(** [fn octant(swap: bool, neg: bool, rh: f64, rl: f64) -> (f64, f64, i64,
    f64)], where the literals [1.0], [0.5] and [-0.5] are
    [DyadicExp.one], [DyadicLog.half] and [DyadicLog.neg_half].
    [FastAtanAsm.v] proves it. *)
Definition octant (swap neg : bool) (rh rl : f64) : f64 * f64 * Z * f64 :=
  match swap, neg with
  | false, false => let '(h, l, k) := Fast.normalize rh rl in (h, l, k, err70)
  | false, true =>
      let '(h, l) := pio2_add DyadicExp.one (mul DyadicLog.neg_half rh) (mul DyadicLog.neg_half rl) in
      (h, l, 1%Z, err70)
  | true, false => let '(h, l) := pio2_add DyadicExp.one (opp rh) (opp rl) in (h, l, 0%Z, err70)
  | true, true =>
      let '(h, l) := pio2_add DyadicLog.half (mul DyadicLog.half rh) (mul DyadicLog.half rl) in
      (h, l, 1%Z, err70)
  end.

(** [fn fast_atan_pos(t: f64) -> Option<(f64, f64, i64, f64)>], where
    [?] is the [match]. [FastAtan.v] proves it. *)
Definition fast_atan_pos (fma : bool) (t : f64) : option (f64 * f64 * Z * f64) :=
  if le t DyadicExp.one then
    match fast_atan_core fma t zero with
    | Some (ah, al) => Some (octant false false ah al)
    | None => None
    end
  else
    let '(m, k) := split t in
    let '(qh, ql) := Fast.dd_div fma DyadicExp.one zero m zero in
    let p := DyadicExp.two_pow (- k) in
    match fast_atan_core fma (mul qh p) (mul ql p) with
    | Some (ah, al) => Some (octant true false ah al)
    | None => None
    end.

(** [fn fast_atan2_pos(a: f64, b: f64, neg: bool) -> Option<(f64, f64,
    i64, f64)>], where [?] is the [match], and [let (rh, rl) = if .. else
    { .. return .. };] is the [if]s. [FastAtan.v] proves it. *)
Definition fast_atan2_pos (fma : bool) (a b : f64) (neg : bool) : option (f64 * f64 * Z * f64) :=
  let swap := gt a b in
  let '(n, d) := if swap then (b, a) else (a, b) in
  let '(mn, en) := split n in
  let '(md, ed) := split d in
  let e := (en - ed)%Z in
  let '(qh, ql) := Fast.dd_div fma mn zero md zero in
  if Z.leb (-60) e then
    let p := DyadicExp.two_pow e in
    match fast_atan_core fma (mul qh p) (mul ql p) with
    | Some (rh, rl) => Some (octant swap neg rh rl)
    | None => None
    end
  else if swap || neg then Some (octant swap neg (div n d) zero)
  else
    let '(h, l, k) := Fast.normalize qh ql in
    if Z.ltb (e + k) (-1021) then None else Some (h, l, (e + k)%Z, err70).

(** [fn fast_sqrt1m(t: f64) -> (f64, f64)]. [FastAsinSqrt.v] proves it. *)
Definition fast_sqrt1m (fma : bool) (t : f64) : f64 * f64 :=
  let p := mul t t in
  let pe := Generic.two_prod_err fma t t p in
  let '(s, s0) := Fast.fast_two_sum DyadicExp.one (opp p) in
  let '(mh, ml) := Fast.fast_two_sum s (sub s0 pe) in
  Fast.dd_sqrt fma mh ml.

(** [fn fast_asin_atan(t: f64) -> Option<(f64, f64)>]. [FastAsin.v]
    proves it. *)
Definition fast_asin_atan (fma : bool) (t : f64) : option (f64 * f64) :=
  let '(rh, rl) := fast_sqrt1m fma t in
  let '(qh, ql) := if le t asin_s then Fast.dd_div fma t zero rh rl else Fast.dd_div fma rh rl t zero in
  fast_atan_core fma qh ql.

(** [fn fast_asin_pos(t: f64) -> Option<(f64, f64, i64, f64)>] and [fn
    fast_acos_val(x: f64) -> Option<(f64, f64, i64, f64)>], where [?] is
    the [match], the early [return]s are the [if]s, and the literals
    [1.0] and [-1.0] are [DyadicExp.one] and [DyadicExp.m_one].
    [FastAsin.v] proves them. *)
Definition fast_asin_pos (fma : bool) (t : f64) : option (f64 * f64 * Z * f64) :=
  if eq t DyadicExp.one then Some (from_bits (fst PIO2), from_bits (snd PIO2), 0%Z, err70) else
  match fast_asin_atan fma t with
  | Some (ch, cl) => Some (octant (gt t asin_s) false ch cl)
  | None => None
  end.
Definition fast_acos_val (fma : bool) (x : f64) : option (f64 * f64 * Z * f64) :=
  if eq x DyadicExp.one then None else
  if lt (fabs x) tiny_asin then
    let '(h, l) := pio2_add DyadicExp.one (opp x) zero in Some (h, l, 0%Z, err70) else
  if eq x DyadicExp.m_one then Some (from_bits (fst PIO2), from_bits (snd PIO2), 1%Z, err70) else
  let t := fabs x in
  match fast_asin_atan fma t with
  | Some (ch, cl) => Some (octant (le t asin_s) (lt x zero) ch cl)
  | None => None
  end.

(** [fn fast_atan_pos1(t: f64) -> Option<(f64, f64, i64, f64)>], where [?]
    is the [match]. [FastAtan.v] proves it. *)
Definition fast_atan_pos1 (fma : bool) (t : f64) : option (f64 * f64 * Z * f64) :=
  if le t DyadicExp.one then
    match fast_atan1 fma t zero with
    | Some (ah, al) => let '(h, l, e, _) := octant false false ah al in Some (h, l, e, err62)
    | None => None
    end
  else
    let '(qh, ql) := fast_recip fma t in
    match fast_atan1 fma qh ql with
    | Some (ah, al) => let '(h, l, e, _) := octant true false ah al in Some (h, l, e, err62)
    | None => None
    end.

(** [fn fast_atan2_pos1(a: f64, b: f64, neg: bool) -> Option<Option<(f64,
    f64, i64, f64)>>], where [?] is the [match]. [FastAtan.v] proves it. *)
Definition fast_atan2_pos1 (fma : bool) (a b : f64) (neg : bool)
  : option (option (f64 * f64 * Z * f64)) :=
  let swap := gt a b in
  let '(n, d) := if swap then (b, a) else (a, b) in
  let '(mn, en) := split n in
  let '(md, ed) := split d in
  let e := (en - ed)%Z in
  let '(qh, ql) := fast_quot fma mn md in
  if Z.leb (-60) e then
    let p := DyadicExp.two_pow e in
    match fast_atan1 fma (mul qh p) (mul ql p) with
    | Some (rh, rl) => let '(h, l, k, _) := octant swap neg rh rl in Some (Some (h, l, k, err62))
    | None => None
    end
  else if swap || neg then Some (Some (octant swap neg (div n d) zero))
  else
    let '(h, l, k) := Fast.normalize qh ql in
    if Z.ltb (e + k) (-1021) then Some None else Some (Some (h, l, (e + k)%Z, err70)).

(** [ERR60], 2^-60. *)
Definition err60 : f64 := from_bits 0x3c30000000000000.

(** [ERR61], 2^-61. *)
Definition err61 : f64 := from_bits 0x3c20000000000000.

(** [fn stage0_sqrt(u: f64) -> (f64, f64)], where [u.sqrt()] is [fsqrt
    u], the literal [2.0] is [DyadicExp.two] and [fma] is [FMA].
    [FastDdSqrt.v] proves it. *)
Definition stage0_sqrt (fma : bool) (u : f64) : f64 * f64 :=
  let s := fsqrt u in
  let p := mul s s in
  let pe := Generic.two_prod_err fma s s p in
  (s, div (sub (sub u p) pe) (mul DyadicExp.two s)).

(** [ASIN_TABLE] of [src/dyadic/atan/asin_table.rs], the Taylor
    polynomials of asin(√s) / √s at j / 256 for j from 0 to 64, each row
    [[c0h; c0l; c1; c2; c3; c4; c5; c6]] a list of 8, in
    [ModelAsinTable.v], which a test of [src/dyadic/atan/tests.rs]
    generates along with [asin_table.rs] and checks against it, and
    [ASIN_TABLE[j].map(f64::from_bits)] read as [asin_coef j k] for [k]
    from 0 to 7. The defaults of [nth] are never taken: [j] is in
    [[0, 64]] for the [t] in [[2^-27, 1)] that stage 0 gives
    [fast_asin_poly] ([FastAsinIndex.fast_asin_index], from
    [FastAsinPolyTail.idx] and [FastAsinPolyRed.reduce_B]).
    [FastAsinTable.v] bounds the rows. *)
Definition ASIN_TABLE : list (list Z) := ModelAsinTable.ASIN_TABLE.

Definition asin_coef (j : Z) (k : nat) : f64 :=
  from_bits (nth k (nth (Z.to_nat j) ASIN_TABLE nil) 0).

(** [fn fast_asin_poly(t: f64) -> (f64, f64)], where the literals [0.5],
    [2.0] and [0.25] are [DyadicLog.half], [DyadicExp.two] and [quarter],
    [256.0], [64.0] and [1.0 / 256.0] are written with [from_bits],
    [ks.to_bits() as i32 as usize] is [DyadicExp.low_i32 (to_bits ks)],
    and the row's [let [c0h, ..] = ..] is [asin_coef]. [FastAsinPoly.v]
    proves it. *)
Definition fast_asin_poly (fma : bool) (t : f64) : f64 * f64 :=
  let '(zh, zl, ks, tau) :=
    if le t DyadicLog.half then
      let p := mul t t in
      let ks := add (mul p (from_bits 0x4070000000000000)) DyadicExp.shifter in
      let jd := sub ks DyadicExp.shifter in
      let tau :=
        add (sub p (mul jd (from_bits 0x3f70000000000000))) (Generic.two_prod_err fma t t p) in
      (t, zero, ks, tau)
    else
      let u := sub DyadicExp.two (mul DyadicExp.two t) in
      let ks := add (mul u (from_bits 0x4050000000000000)) DyadicExp.shifter in
      let jd := sub ks DyadicExp.shifter in
      let '(zh, zl) := stage0_sqrt fma u in
      (zh, zl, ks, sub (mul quarter u) (mul jd (from_bits 0x3f70000000000000))) in
  let j := DyadicExp.low_i32 (to_bits ks) in
  let c0h := asin_coef j 0 in
  let c0l := asin_coef j 1 in
  let c1 := asin_coef j 2 in
  let c2 := asin_coef j 3 in
  let c3 := asin_coef j 4 in
  let c4 := asin_coef j 5 in
  let c5 := asin_coef j 6 in
  let c6 := asin_coef j 7 in
  let q :=
    add c1 (mul tau (add c2 (mul tau (add c3 (mul tau (add c4 (mul tau (add c5 (mul tau c6))))))))) in
  let fl := add c0l (mul tau q) in
  let rh := mul zh c0h in
  let rl := add (Generic.two_prod_err fma zh c0h rh) (add (mul zh fl) (mul zl c0h)) in
  Fast.fast_two_sum rh rl.

(** [fn octant0e(swap: bool, neg: bool, rh: f64, rl: f64) -> (f64, f64,
    i64, f64)], as [octant], with [err60] and [err61] in place of
    [err70]. [FastAsin.v] proves it. *)
Definition octant0e (swap neg : bool) (rh rl : f64) : f64 * f64 * Z * f64 :=
  match swap, neg with
  | false, false => let '(h, l, k) := Fast.normalize rh rl in (h, l, k, err60)
  | false, true =>
      let '(h, l) := pio2_add DyadicExp.one (mul DyadicLog.neg_half rh) (mul DyadicLog.neg_half rl) in
      (h, l, 1%Z, err61)
  | true, false => let '(h, l) := pio2_add DyadicExp.one (opp rh) (opp rl) in (h, l, 0%Z, err61)
  | true, true =>
      let '(h, l) := pio2_add DyadicLog.half (mul DyadicLog.half rh) (mul DyadicLog.half rl) in
      (h, l, 1%Z, err61)
  end.

(** [fn fast_asin_pos0(t: f64) -> (f64, f64, i64, f64)] and [fn
    fast_acos_val0(x: f64) -> Option<(f64, f64, i64, f64)>], as
    [fast_asin_pos] and [fast_acos_val], from [fast_asin_poly], where
    the literal [0.5] is [DyadicLog.half]. [FastAsin.v] proves them. *)
Definition fast_asin_pos0 (fma : bool) (t : f64) : f64 * f64 * Z * f64 :=
  if eq t DyadicExp.one then (from_bits (fst PIO2), from_bits (snd PIO2), 0%Z, err70) else
  let '(ch, cl) := fast_asin_poly fma t in
  let '(h, l, e, _) := octant (gt t DyadicLog.half) false ch cl in (h, l, e, err60).
Definition fast_acos_val0 (fma : bool) (x : f64) : option (f64 * f64 * Z * f64) :=
  if eq x DyadicExp.one then None else
  if lt (fabs x) tiny_asin then
    let '(h, l) := pio2_add DyadicExp.one (opp x) zero in Some (h, l, 0%Z, err70) else
  if eq x DyadicExp.m_one then Some (from_bits (fst PIO2), from_bits (snd PIO2), 1%Z, err70) else
  let t := fabs x in
  let '(ch, cl) := fast_asin_poly fma t in
  Some (octant0e (le t DyadicLog.half) (lt x zero) ch cl).

(** [fn fast_atan_dir2(x: f64, up: bool) -> Option<f64>], the same for
    [asin], [acos] and [atan2], and [fn fast_atan_near2(x: f64) ->
    Option<f64>] and the others, as [DyadicExp.fast_sinh_dir], where
    [x.abs()] is [fabs x]. Those of [atan] here and below, and [asin]'s
    stage 0 rounded down or up ([fast_asin_dir0] below), read the sign
    bit of [x]: [up != x.is_sign_negative()] is [xorb up (Bsign x)], as
    [x] is not NaN here. The other stages of [asin] (these two and
    [fast_asin_near0]) and those of [atan2] compare: [up != (x < 0.0)] is
    [xorb up (lt x zero)], and in [atan2], [up != (y < 0.0)] is [xorb up
    (lt y zero)]. [FastAtan.v] proves those of [atan] and [atan2], and
    [FastAsin.v] those of [asin] and [acos]. *)
Definition fast_atan_dir2 (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_atan_pos fma (fabs x) with
  | Some (h, l, e, err) =>
    match Fast.round_dir_err h l e err (xorb up (Bsign x)) with
    | Some r => Some (Fast.xor_sign r x)
    | None => None
    end
  | None => None
  end.
Definition fast_asin_dir2 (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_asin_pos fma (fabs x) with
  | Some (h, l, e, err) =>
    match Fast.round_dir_err h l e err (xorb up (lt x zero)) with
    | Some r => Some (if lt x zero then opp r else r)
    | None => None
    end
  | None => None
  end.
Definition fast_acos_dir2 (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_acos_val fma x with
  | Some (h, l, e, err) => Fast.round_dir_err h l e err up
  | None => None
  end.
Definition fast_atan2_dir2 (fma : bool) (y x : f64) (up : bool) : option f64 :=
  match fast_atan2_pos fma (fabs y) (fabs x) (lt x zero) with
  | Some (h, l, e, err) =>
    match Fast.round_dir_err h l e err (xorb up (lt y zero)) with
    | Some r => Some (if lt y zero then opp r else r)
    | None => None
    end
  | None => None
  end.
Definition fast_atan_near2 (fma : bool) (x : f64) : option f64 :=
  match fast_atan_pos fma (fabs x) with
  | Some (h, l, e, err) =>
    match Fast.round_near_err h l e err with
    | Some r => Some (Fast.xor_sign r x)
    | None => None
    end
  | None => None
  end.
Definition fast_asin_near2 (fma : bool) (x : f64) : option f64 :=
  match fast_asin_pos fma (fabs x) with
  | Some (h, l, e, err) =>
    match Fast.round_near_err h l e err with
    | Some r => Some (if lt x zero then opp r else r)
    | None => None
    end
  | None => None
  end.
Definition fast_acos_near2 (fma : bool) (x : f64) : option f64 :=
  match fast_acos_val fma x with
  | Some (h, l, e, err) => Fast.round_near_err h l e err
  | None => None
  end.
Definition fast_atan2_near2 (fma : bool) (y x : f64) : option f64 :=
  match fast_atan2_pos fma (fabs y) (fabs x) (lt x zero) with
  | Some (h, l, e, err) =>
    match Fast.round_near_err h l e err with
    | Some r => Some (if lt y zero then opp r else r)
    | None => None
    end
  | None => None
  end.

(** [fn fast_atan_dir1(x: f64, up: bool) -> Option<f64>], [fn
    fast_atan2_dir1(y: f64, x: f64, up: bool) -> Option<Option<f64>>],
    and [fn fast_atan_near1(x: f64) -> Option<f64>] and the other, as the
    second stages above, without the statements under [#[cfg(test)]],
    where [?] and [match .. { .. => return .. }] are the [match]es.
    [FastAtan.v] proves them. *)
Definition fast_atan_dir1 (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_atan_pos1 fma (fabs x) with
  | Some (h, l, e, err) =>
    match Fast.round_dir_err h l e err (xorb up (Bsign x)) with
    | Some r => Some (Fast.xor_sign r x)
    | None => None
    end
  | None => None
  end.
Definition fast_atan2_dir1 (fma : bool) (y x : f64) (up : bool) : option (option f64) :=
  match fast_atan2_pos1 fma (fabs y) (fabs x) (lt x zero) with
  | Some (Some (h, l, e, err)) =>
    match Fast.round_dir_err h l e err (xorb up (lt y zero)) with
    | Some r => Some (Some (if lt y zero then opp r else r))
    | None => None
    end
  | Some None => Some None
  | None => None
  end.
Definition fast_atan_near1 (fma : bool) (x : f64) : option f64 :=
  match fast_atan_pos1 fma (fabs x) with
  | Some (h, l, e, err) =>
    match Fast.round_near_err h l e err with
    | Some r => Some (Fast.xor_sign r x)
    | None => None
    end
  | None => None
  end.
Definition fast_atan2_near1 (fma : bool) (y x : f64) : option (option f64) :=
  match fast_atan2_pos1 fma (fabs y) (fabs x) (lt x zero) with
  | Some (Some (h, l, e, err)) =>
    match Fast.round_near_err h l e err with
    | Some r => Some (Some (if lt y zero then opp r else r))
    | None => None
    end
  | Some None => Some None
  | None => None
  end.

(** ** Stage 0 of atan2

    It takes one division, before [fast_atan2_dir1] and [fast_atan2_near1].
    [ATAN_ROW_TABLE] of [src/dyadic/atan/row_table.rs], for each c = i /
    128 with [i] from 0 to 128 atan c, 1 / (1 + c^2) and the higher
    Taylor coefficients of atan at c, each row [[k0; k1; ...; k10]] a
    list of 11, in [ModelAtanRowTable.v], which a test of
    [src/dyadic/atan/tests.rs] generates along with [row_table.rs] and
    checks against it, and [f64::from_bits(ATAN_ROW_TABLE[i as
    usize][k])] read as [atan_row_coef i k] for [k] from 0 to 10. The
    defaults of [nth] are never taken: [i] is in [[0, 128]] for the [q]
    of [atan_row] ([AtanRowQuot.row_index]). [AtanRowTable.v] proves how
    close the rows are to what they stand for ([atan_row_table_ok]). *)
Definition ATAN_ROW_TABLE : list (list Z) := ModelAtanRowTable.ATAN_ROW_TABLE.

Definition atan_row_coef (i : Z) (k : nat) : f64 :=
  from_bits (nth k (nth (Z.to_nat i) ATAN_ROW_TABLE nil) 0).

(** [ROW_TEST], 3/2 2^-64. *)
Definition row_test : f64 := from_bits 0x3bf8000000000000.

(** [const ROW_BASE: [(f64, f64); 4]], as the bits of its [f64]s: 0, π/2,
    π and π/2 in double-double, where [2.0 * h] and [2.0 * l] of [PIO2]
    are exact. *)
Definition ROW_BASE : list (Z * Z) := [
  (0, 0);
  PIO2;
  (0x400921fb54442d18, 0x3ca1a62633145c07);
  PIO2].

(** [fn row_range(a: f64, b: f64) -> bool], where [wrapping_sub] and
    [wrapping_add] of [u64]s are [-] and [+] mod 2^64, [|] is [Z.lor],
    [27 << 52] is [27 * 2^52], and [(1023 - 256) << 52] is
    [767 * 2^52]. *)
Definition row_range (a b : f64) : bool :=
  let k := (27 * 2^52)%Z in
  let l := (767 * 2^52)%Z in
  let a := to_bits a in
  let b := to_bits b in
  Z.eqb (Z.shiftr (Z.lor ((a - l) mod 2^64) ((b - l) mod 2^64)) 61) 0
  && Z.ltb (((a - b) mod 2^64 + (k - 1)) mod 2^64) (2 * k - 1).

(** [fn row_quot(n: f64, d: f64) -> (f64, f64)]. [AtanRowQuot.v] proves
    it. *)
Definition row_quot (fma : bool) (n d : f64) : f64 * f64 :=
  let v := div DyadicExp.one d in
  let q := mul n v in
  let p := mul q d in
  let pe := Generic.two_prod_err fma q d p in
  (q, mul (sub (sub n p) pe) v).

(** [fn atan_row(q: f64, ql: f64) -> (f64, f64)], where [128.0] and [1.0
    / 128.0] are written with [from_bits], and [ks.to_bits() as i32 as
    i64] is [DyadicExp.low_i32 (to_bits ks)]. [AtanRow.v] proves it. *)
Definition atan_row (fma : bool) (q ql : f64) : f64 * f64 :=
  let ks := add (mul q (from_bits 0x4060000000000000)) DyadicExp.shifter in
  let c := mul (sub ks DyadicExp.shifter) (from_bits 0x3f80000000000000) in
  let i := DyadicExp.low_i32 (to_bits ks) in
  let k := atan_row_coef i in
  let h := sub q c in
  let p1 := mul h (k 2%nat) in
  let e1 := Generic.two_prod_err fma h (k 2%nat) p1 in
  let h2 := mul h h in
  let tail :=
    add (add (k 4%nat) (mul h (k 5%nat)))
      (mul h2 (add (add (k 6%nat) (mul h (k 7%nat)))
        (mul h2 (add (add (k 8%nat) (mul h (k 9%nat))) (mul h2 (k 10%nat)))))) in
  let low :=
    add (add e1 (add (mul h (k 3%nat)) (mul ql (k 2%nat))))
      (mul h (add (mul h tail) (mul (k 4%nat) (add ql ql)))) in
  let '(s, e) := Fast.fast_two_sum (k 0%nat) p1 in
  Fast.fast_two_sum s (add e (add (k 1%nat) low)).

(** [fn row_octant(swap: bool, neg: bool, rh: f64, rl: f64) -> (f64,
    f64)], where [usize::from(swap) + 2 * usize::from(neg)] is below 4,
    so that the default of [nth] is never taken, and [swap != neg] is
    [xorb swap neg]. [AtanRowLast.v] proves it. *)
Definition row_octant (swap neg : bool) (rh rl : f64) : f64 * f64 :=
  let '(bh, bl) := nth (Z.to_nat (Z.b2z swap + 2 * Z.b2z neg)) ROW_BASE (0, 0) in
  let flip := xorb swap neg in
  let '(s, s0) := Fast.fast_two_sum (from_bits bh) (if flip then opp rh else rh) in
  Fast.fast_two_sum s (add (add s0 (from_bits bl)) (if flip then opp rl else rl)).

(** [fn row_round_dir(h: f64, l: f64, up: bool) -> Option<f64>] and [fn
    row_round_near(h: f64, l: f64) -> Option<f64>], without the
    statements under [#[cfg(test)]], and with the bits as in
    [Fast.round_dir]. [AtanRowLast.v] proves them. *)
Definition row_round_dir (h l : f64) (up : bool) : option f64 :=
  if gt (fabs l) (mul h row_test)
  then Some (from_bits (to_bits h + Z.b2z up - Z.shiftr (to_bits l) 63))
  else None.

Definition row_round_near (h l : f64) : option f64 :=
  let t := mul h row_test in
  let r := add h (add l t) in
  if eq r (add h (sub l t)) then Some r else None.

(** [fn fast_atan2_pos0(y: f64, x: f64) -> Option<(f64, f64)>], [fn
    fast_atan2_dir0(y: f64, x: f64, up: bool) -> Option<Option<f64>>] and
    [fn fast_atan2_near0(y: f64, x: f64) -> Option<Option<f64>>], without
    the statements under [#[cfg(test)]], where [?] is the [match]. They
    return [None] out of their range, and the other two [Some None] where
    the rounding test fails. [FastAtan2Row.v] proves them. *)
Definition fast_atan2_pos0 (fma : bool) (y x : f64) : option (f64 * f64) :=
  let a := fabs y in
  let b := fabs x in
  if negb (row_range a b) then None
  else
    let swap := gt a b in
    let '(n, d) := if swap then (b, a) else (a, b) in
    let '(q, ql) := row_quot fma n d in
    let '(rh, rl) := atan_row fma q ql in
    Some (row_octant swap (lt x zero) rh rl).

Definition fast_atan2_dir0 (fma : bool) (y x : f64) (up : bool) : option (option f64) :=
  match fast_atan2_pos0 fma y x with
  | Some (h, l) =>
    Some (match row_round_dir h l (xorb up (lt y zero)) with
          | Some r => Some (Fast.xor_sign r y)
          | None => None
          end)
  | None => None
  end.

Definition fast_atan2_near0 (fma : bool) (y x : f64) : option (option f64) :=
  match fast_atan2_pos0 fma y x with
  | Some (h, l) =>
    Some (match row_round_near h l with
          | Some r => Some (Fast.xor_sign r y)
          | None => None
          end)
  | None => None
  end.

(** [fn fast_asin_dir0(x: f64, up: bool) -> Option<f64>], the same for
    [acos], and [fn fast_asin_near0(x: f64) -> Option<f64>] and the
    other, as the first stages above, where [let (h, l, e, err) =
    fast_asin_pos0(..)] is the [let]. In [fast_asin_dir0], [up !=
    x.is_sign_negative()] is [xorb up (Bsign x)], as in [atan]'s stages,
    and in [fast_asin_near0], [x < 0.0] is [lt x zero], as in [asin]'s
    second stages. [FastAsin.v] proves them. *)
Definition fast_asin_dir0 (fma : bool) (x : f64) (up : bool) : option f64 :=
  let '(h, l, e, err) := fast_asin_pos0 fma (fabs x) in
  match Fast.round_dir_err h l e err (xorb up (Bsign x)) with
  | Some r => Some (Fast.xor_sign r x)
  | None => None
  end.
Definition fast_acos_dir0 (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_acos_val0 fma x with
  | Some (h, l, e, err) => Fast.round_dir_err h l e err up
  | None => None
  end.
Definition fast_asin_near0 (fma : bool) (x : f64) : option f64 :=
  let '(h, l, e, err) := fast_asin_pos0 fma (fabs x) in
  match Fast.round_near_err h l e err with
  | Some r => Some (if lt x zero then opp r else r)
  | None => None
  end.
Definition fast_acos_near0 (fma : bool) (x : f64) : option f64 :=
  match fast_acos_val0 fma x with
  | Some (h, l, e, err) => Fast.round_near_err h l e err
  | None => None
  end.

(** [fn fast_atan_dir(x: f64, up: bool) -> Option<f64>], the same for
    [asin] and [acos], and [fn fast_atan_near(x: f64) -> Option<f64>] and
    the others, where [if let Some(r) = o { return Some(r); } p] is [match
    o with Some v => Some v | None => p end]. [atan.rs] has no
    [fast_atan2_dir] and [fast_atan2_near]: [fast_atan2_dir] here is the
    fast path that [fast_acc_atan2_dir] below runs before the accurate
    stage, and [fast_atan2_near] the two stages that
    [atan2_fast_near_with] below matches on. Each is the first stage,
    whose [Some r] is [r], and the second, as [match o with Some v => v |
    None => p end], so that [FastAtan.v] proves the fast path of [atan2]
    apart from the accurate stage. [FastAtan.v] proves those of [atan] and
    [atan2], and [FastAsin.v] those of [asin] and [acos]. *)
Definition fast_atan_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_atan_dir1 fma x up with Some v => Some v | None => fast_atan_dir2 fma x up end.
Definition fast_asin_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_asin_dir0 fma x up with Some v => Some v | None => fast_asin_dir2 fma x up end.
Definition fast_acos_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_acos_dir0 fma x up with Some v => Some v | None => fast_acos_dir2 fma x up end.
Definition fast_atan2_dir (fma : bool) (y x : f64) (up : bool) : option f64 :=
  match fast_atan2_dir1 fma y x up with Some v => v | None => fast_atan2_dir2 fma y x up end.
Definition fast_atan_near (fma : bool) (x : f64) : option f64 :=
  match fast_atan_near1 fma x with Some v => Some v | None => fast_atan_near2 fma x end.
Definition fast_asin_near (fma : bool) (x : f64) : option f64 :=
  match fast_asin_near0 fma x with Some v => Some v | None => fast_asin_near2 fma x end.
Definition fast_acos_near (fma : bool) (x : f64) : option f64 :=
  match fast_acos_near0 fma x with Some v => Some v | None => fast_acos_near2 fma x end.
Definition fast_atan2_near (fma : bool) (y x : f64) : option f64 :=
  match fast_atan2_near1 fma y x with Some v => v | None => fast_atan2_near2 fma y x end.

(** [TWO_25] and [TWO_1021], 2^25 and 2^1021, by which [tiny_quotient] and
    [midpoint_quotient] scale [|y|] to compare it with [x]. *)
Definition two_25 : f64 := from_bits 0x4180000000000000.
Definition two_1021 : f64 := from_bits 0x7fc0000000000000.

(** [TWO_M968], [TWO_128], [TWO_996] and [TWO_M1021]: 2^-968, 2^128, 2^996
    and 2^-1021. *)
Definition two_m968 : f64 := from_bits 0x0370000000000000.
Definition two_128 : f64 := from_bits 0x47f0000000000000.
Definition two_996 : f64 := from_bits 0x7e30000000000000.
Definition two_m1021 : f64 := from_bits 0x0020000000000000.

(** [fn exact_div(y: f64, x: f64) -> Option<f64>], with [FMA] the
    parameter [fma]. [tiny_quotient] and [midpoint_quotient] pass their
    [FMA], and their definitions below [false]:
    [AtanExactDiv.exact_div_fma] shows that [true] gives the same for
    finite [y <> 0] and [|y| < x < 2^996], at which they call it.
    [AtanExactDiv.v] proves it. *)
Definition exact_div (fma : bool) (y x : f64) : option f64 :=
  let q := div y x in
  let s := if lt (fabs y) two_m968 then two_128 else DyadicExp.one in
  let qs := mul q s in
  let ys := mul y s in
  let p := mul qs x in
  if eq p ys && eq (Generic.two_prod_err fma qs x p) zero then Some q else None.

(** The accurate stage of [src/dyadic/atan/acc.rs], which [atan], [asin]
    and [acos] try after the fast path and before [ziv], and their forms
    rounded to nearest before [ziv_near], as the drivers below do. Its
    [u128]s, [u64]s, [u32]s and [i64]s are [Z]s: the
    conversions that cannot change a value ([u128::from] of a [u64],
    [i64::from] of a [u32], [i as u128] of the [usize] [i], and [as u64]
    of the bits of a [u128] from 2^64 up) are left out, [u128::from(b)]
    of a [bool] [b] is [if b then 1 else 0], [?] is [let*], the [<<]s of
    [u128]s that can drop bits from 2^128 up are [mod 2 ^ 128], and the
    operations that cannot overflow, as the comments of [acc.rs] say, are
    computed without a check. Rust compares tuples, and so pairs,
    lexicographically: [a < b] and [a <= b] of two pairs are [pair_lt a
    b] and [pair_le a b]. Without the statements under [#[cfg(test)]],
    which only the tests compile, [failed()] is [None] and [off()] is
    [false], as the definitions below write them. [AccAtanTables.v] proves
    the tables ([acc_atan_table_floor] and [acc_pio2_table_floor]),
    [AccAtanArith.v] the arithmetic of pairs, [AccAtanPoly.v] the
    polynomial ([acc_q_correct] and [acc_q_atan]), [shr_pair] and
    [atan_small], [AccAtanAngle.v] [acc_angle] and [acc_turn],
    [AccAtanFront.v] [acc_split] and [sqrt1m], [AccAtan.v] the rounding
    ([pair_dyadic], [to_dyadics], [round_dir] and [round_near]) and
    [acc_atan],
    [AccAtanAsin.v] [acc_asin] and [AccAtanAcos.v] [acc_acos], each with
    its [_bounds], [_dir] and [_near].

    [type Pair = (u128, u128)], the 256-bit integer hi 2^128 + lo as
    [(hi, lo)], and [type Bounds = (u128, u128, i64)]. *)
Definition Pair : Type := (Z * Z)%type.
Definition Bounds : Type := (Z * Z * Z)%type.

Definition pair_lt (a b : Pair) : bool :=
  (fst a <? fst b) || ((fst a =? fst b) && (snd a <? snd b)).
Definition pair_le (a b : Pair) : bool :=
  (fst a <? fst b) || ((fst a =? fst b) && (snd a <=? snd b)).

(** [ACC_ATAN] and [ACC_PIO2] of [src/dyadic/atan/acc_table.rs]:
    floor(atan(i / 64) 2^190) for [i] from 0 to 64, and floor(π/2 2^190),
    each as [[l0, l1, l2]], its 64-bit limbs from the lowest, for l0 + l1
    2^64 + l2 2^128, in [ModelAccAtanTable.v], which a test of
    [src/dyadic/atan/tests.rs] generates along with [acc_table.rs] and
    checks against it. [limbs_pair [l0; l1; l2]] is the pair
    [(u128::from(l2), u128::from(l1) << 64 | u128::from(l0))] that
    [acc_angle] and [acc_turn] make of [ACC_ATAN[i]] and [ACC_PIO2], where
    the [<<] drops no bit, as [l1 < 2^64]. The defaults of [nth] are never
    taken: [i] is in [[0, 64]], and each entry has 3 limbs. *)
Definition ACC_ATAN : list (list Z) := ModelAccAtanTable.ACC_ATAN.
Definition ACC_PIO2 : list Z := ModelAccAtanTable.ACC_PIO2.

Definition limbs_pair (r : list Z) : Pair :=
  (nth 2 r 0, Z.lor (Z.shiftl (nth 1 r 0) 64) (nth 0 r 0)).

(** [ACC_C k] is [ACC_C[k]], 2^127 / (2k + 1) rounded down for [k] in
    [0..=8], so that [ACC_C[0]] is 2^127. *)
Definition ACC_C (k : nat) : Z := 2 ^ 127 / (2 * Z.of_nat k + 1).

(** [ACC_C67 j] is [ACC_C67[j]], 2^67 / (2(5 + j) + 1) rounded down for
    [j] in [0..=3], where [as u64] is [mod 2 ^ 64]. [AccAtanPoly.v] bounds
    it ([acc_c67_bounds]). *)
Definition ACC_C67 (j : nat) : Z := (2 ^ 67 / (2 * Z.of_nat j + 11)) mod 2 ^ 64.

(** [V_MAX], 2^113 + 2^94, and [TINY_ACOS], 2^-74. *)
Definition V_MAX : Z := 2 ^ 113 + 2 ^ 94.
Definition tiny_acos : f64 := from_bits 0x3b50000000000000.

(** [fn add_pair(a: Pair, b: Pair) -> Pair] and [fn sub_pair(a: Pair, b:
    Pair) -> Pair], where [a.1.overflowing_add(b.1)] and
    [a.1.overflowing_sub(b.1)] are the sum and the difference [mod 2 ^
    128] and whether the exact one is out of the range of [u128]. *)
Definition add_pair (a b : Pair) : Pair :=
  let lo := (snd a + snd b) mod 2 ^ 128 in
  let carry := 2 ^ 128 <=? snd a + snd b in
  (fst a + fst b + (if carry then 1 else 0), lo).

Definition sub_pair (a b : Pair) : Pair :=
  let lo := (snd a - snd b) mod 2 ^ 128 in
  let borrow := snd a <? snd b in
  (fst a - fst b - (if borrow then 1 else 0), lo).

(** [fn shl_pair((hi, lo): Pair, s: u32) -> Pair], where [s] is below
    256 where it is called, so that no [<<] shifts by 128 or more. *)
Definition shl_pair (p : Pair) (s : Z) : Pair :=
  let '(hi, lo) := p in
  if 128 <=? s then (Z.shiftl lo (s - 128) mod 2 ^ 128, 0)
  else if 0 <? s then
    (Z.lor (Z.shiftl hi s mod 2 ^ 128) (Z.shiftr lo (128 - s)), Z.shiftl lo s mod 2 ^ 128)
  else (hi, lo).

(** [fn shr_pair((hi, lo): Pair, s: u32, up: bool) -> Pair], where the
    [||], whose right side is not evaluated where its left is true, is
    [||] of [bool]s, as in [Wide.shr_up]. [AccAtanPoly.v] proves it
    ([shr_pair_dn] and [shr_pair_up]). *)
Definition shr_pair (p : Pair) (s : Z) (up : bool) : Pair :=
  let '(hi, lo) := p in
  let '(q, dropped) :=
    if 256 <=? s then ((0, 0), negb (Z.lor hi lo =? 0))
    else if 128 <=? s then
      ((0, Z.shiftr hi (s - 128)),
       negb (lo =? 0) || negb (Z.land hi (Z.shiftl 1 (s - 128) - 1) =? 0))
    else if 0 <? s then
      ((Z.shiftr hi s, Z.lor (Z.shiftl hi (128 - s) mod 2 ^ 128) (Z.shiftr lo s)),
       negb (Z.land lo (Z.shiftl 1 s - 1) =? 0))
    else ((hi, lo), false) in
  add_pair q (0, if up && dropped then 1 else 0).

(** [fn bit_len((hi, lo): Pair) -> u32] *)
Definition bit_len (p : Pair) : Z :=
  let '(hi, lo) := p in
  if negb (hi =? 0) then 256 - leading_zeros 128 hi else 128 - leading_zeros 128 lo.

(** [TWO_64]: 2^64. *)
Definition two_64 : f64 := from_bits 0x43f0000000000000.

(** [fn u128_f64(x: u128) -> f64], where [as f64] of a [u64] is [of_u64]
    and [x as u64] is [x mod 2 ^ 64]. *)
Definition u128_f64 (x : Z) : f64 :=
  add (mul (of_u64 (Z.shiftr x 64)) two_64) (of_u64 (x mod 2 ^ 64)).

(** [fn f64_u128(c: f64) -> u128], where [(b >> 52).min(1150) as u32] is
    [Z.min (Z.shiftr b 52) 1150], [b & ((1 << 52) - 1) | 1 << 52] is
    [Z.lor (Z.land b (2 ^ 52 - 1)) (2 ^ 52)], [m >> (1075 - e).min(63)]
    shifts the [u64] [m] by less than 64, and [u128::from(m) << (e -
    1075)] drops no bit, as [m < 2^53] and [e - 1075 <= 75].
    [AccAtanArith.v] proves that it is a [u128] ([f64_u128_range]), and no
    proof needs more of its value. *)
Definition f64_u128 (c : f64) : Z :=
  let b := to_bits c in
  let e := Z.min (Z.shiftr b 52) 1150 in
  let m := Z.lor (Z.land b (2 ^ 52 - 1)) (2 ^ 52) in
  if e <? 1075 then Z.shiftr m (Z.min (1075 - e) 63)
  else Z.shiftl m (e - 1075).

(** [fn pair_f64((hi, lo): Pair) -> f64] *)
Definition pair_f64 (p : Pair) : f64 :=
  let '(hi, lo) := p in add (mul (u128_f64 hi) two_128) (u128_f64 lo).

(** [fn to_bounds(lo: Pair, hi: Pair, e: i64) -> Option<Bounds>] *)
Definition to_bounds (lo hi : Pair) (e : Z) : option Bounds :=
  let s := bit_len hi - 128 in
  let* l := Wide.shr_dn lo s in
  let* h := Wide.shr_up hi s in
  Some (l, h, e + s).

(** [fn quot_rem(a: u128, b: u128, q: u128) -> (bool, f64)], where the
    pair [x], [(a >> 1, a << 127)], is [a 2^127]. *)
Definition quot_rem (a b q : Z) : bool * f64 :=
  let x := (Z.shiftr a 1, Z.shiftl a 127 mod 2 ^ 128) in
  let p := Wide.mul_wide q b in
  if pair_lt x p then (true, pair_f64 (sub_pair p x)) else (false, pair_f64 (sub_pair x p)).

(** [fn quot_loop(a: u128, b: u128, bf: f64, mut q: u128, n: u32) ->
    Option<u128>], with [n] first, as a [nat], where [r / bf] is [div r
    bf], and [q.checked_sub(c)] and [q.checked_add(c)] are [checked_u
    128]. *)
Fixpoint quot_loop (n : nat) (a b : Z) (bf : f64) (q : Z) : option Z :=
  match n with
  | O => Some q
  | S j =>
      let '(neg, r) := quot_rem a b q in
      let c := f64_u128 (div r bf) in
      let* q := if neg then checked_u 128 (q - c) else checked_u 128 (q + c) in
      quot_loop j a b bf q
  end.

(** [fn quot(a: u128, b: u128) -> Option<u128>], where [TWO_128 / 2.0] is
    [div two_128 DyadicExp.two]. *)
Definition quot (a b : Z) : option Z :=
  let bf := u128_f64 b in
  let q := f64_u128 (mul (div (u128_f64 a) bf) (div two_128 DyadicExp.two)) in
  quot_loop 2 a b bf q.

(** [fn quot_dn(a: u128, b: u128) -> Option<u128>] and [fn quot_up(a:
    u128, b: u128, q0: u128) -> Option<u128>], where [failed()] is [None],
    [quot_loop(a, b, u128_f64(b), q0, 1)] is [quot_loop 1 a b (u128_f64
    b) q0], the [&&] of [quot_dn], whose right side is not evaluated where
    its left is false, is [&&] of [bool]s, and [q.checked_add(1)] is
    [checked_u 128]. *)
Definition quot_dn (a b : Z) : option Z :=
  let x := (Z.shiftr a 1, Z.shiftl a 127 mod 2 ^ 128) in
  let* q := quot a b in
  if pair_le (Wide.mul_wide q b) x then Some q
  else if negb (q =? 0) && pair_le (Wide.mul_wide (q - 1) b) x then Some (q - 1)
  else None.

Definition quot_up (a b q0 : Z) : option Z :=
  let x := (Z.shiftr a 1, Z.shiftl a 127 mod 2 ^ 128) in
  let* q := quot_loop 1 a b (u128_f64 b) q0 in
  if pair_le x (Wide.mul_wide q b) then Some q
  else
    let* q := checked_u 128 (q + 1) in
    if pair_le x (Wide.mul_wide q b) then Some q else None.

(** [fn mul64_dn(a: u64, b: u64, s: u32) -> u128] and [fn mul64_up(a:
    u64, b: u64, s: u32) -> u128], where [u128::from(a) * u128::from(b)]
    is [a * b], below 2^128, [(1 << s) - 1] is [2 ^ s - 1], as [s] is
    below 128 where they are called, and [u128::from(p & ((1 << s) - 1) !=
    0)] is 1 where the [&] is not 0, else 0. [AccAtanPoly.v] proves them
    equal to [Wide.mul_dn] and [Wide.mul_up] of the same values
    ([mul64_dn_eq] and [mul64_up_eq]). *)
Definition mul64_dn (a b s : Z) : Z := Z.shiftr (a * b) s.

Definition mul64_up (a b s : Z) : Z :=
  let p := a * b in
  Z.shiftr p s + (if Z.land p (2 ^ s - 1) =? 0 then 0 else 1).

(** The loop [for &c in ACC_C67[..3].iter().rev() { (tl, th) = (c -
    mul64_up(wh, th, 77) as u64, c + 1 - mul64_dn(wl, tl, 77) as u64); }]
    of [acc_q], run [n] times from [ACC_C67[n - 1]] down to [ACC_C67[0]],
    where [as u64] is [mod 2 ^ 64]. [AccAtanPoly.v] proves that it does
    not overflow and bounds it ([acc_q67_step] and [acc_q67_inv]). *)
Fixpoint acc_q67_loop (n : nat) (wl wh tl th : Z) : Z * Z :=
  match n with
  | O => (tl, th)
  | S j =>
      let c := ACC_C67 j in
      acc_q67_loop j wl wh (c - mul64_up wh th 77 mod 2 ^ 64)
        (c + 1 - mul64_dn wl tl 77 mod 2 ^ 64)
  end.

(** The loop [for &c in ACC_C[1..4].iter().rev() { (sl, sh) = (c -
    mul_up(vh, sh, 127), c + 1 - mul_dn(vl, sl, 127)); }] of [acc_q], run
    [n] times from [ACC_C[n]] down to [ACC_C[1]]. [AccAtanPoly.v] proves
    that it does not overflow and bounds it ([acc_q_inv] and
    [acc_q_correct]). *)
Fixpoint acc_q_loop (n : nat) (vl vh sl sh : Z) : Z * Z :=
  match n with
  | O => (sl, sh)
  | S k =>
      let c := ACC_C (S k) in
      acc_q_loop k vl vh (c - Wide.mul_up vh sh 127) (c + 1 - Wide.mul_dn vl sl 127)
  end.

(** [fn acc_q(vl: u128, vh: u128) -> (u128, u128)]: the steps in [u64]s
    from [(ACC_C67[3], ACC_C67[3] + 1)] for [k] from 7 down to 5, the step
    for [k = 4] from them, the loop for [k] from 3 down to 1, then the last
    step, [k = 0]. [as u64] is [mod 2 ^ 64] and [1 << 50] is [2 ^ 50].
    [AccAtanPoly.v] bounds it ([acc_q_atan]). *)
Definition acc_q (vl vh : Z) : Z * Z :=
  let wl := Z.shiftr vl 50 mod 2 ^ 64 in
  let wh := Z.shiftr (vh + 2 ^ 50 - 1) 50 mod 2 ^ 64 in
  let '(tl, th) := acc_q67_loop 3 wl wh (ACC_C67 3) (ACC_C67 3 + 1) in
  let '(sl, sh) :=
    acc_q_loop 3 vl vh (ACC_C 4 - mul64_up wh th 17) (ACC_C 4 + 1 - mul64_dn wl tl 17) in
  (ACC_C 0 - Wide.mul_up vh sh 127 - 1, ACC_C 0 - Wide.mul_dn vl sl 127).

(** [fn atan_small(ql: u128, qh: u128, e: i64) -> Option<(Pair, Pair)>],
    where [u32::try_from(-63 - e).ok()] is [checked_u 32 (-63 - e)].
    [AccAtanPoly.v] proves it ([atan_small_correct]). *)
Definition atan_small (ql qh e : Z) : option (Pair * Pair) :=
  let s := -2 * e - 127 in
  let* vl := Wide.shr_dn (Wide.mul_wide ql ql) s in
  let* vh := Wide.shr_up (Wide.mul_wide qh qh) s in
  if V_MAX <? vh then None else
  let '(sl, sh) := acc_q vl vh in
  let* s := checked_u 32 (-63 - e) in
  Some (shr_pair (Wide.mul_wide ql sl) s false, shr_pair (Wide.mul_wide qh sh) s true).

(** [fn scaled(x: u128, c: u128, s: u32) -> Pair] *)
Definition scaled (x c s : Z) : Pair := shl_pair (Wide.mul_wide x c) s.

(** [fn acc_angle(n: Bounds, d: Bounds, q: f64) -> Option<(Pair, Pair)>],
    where [64.0] is written with [from_bits], [0.5] is [half], and [f as
    usize] of [f = q * 64.0 + 0.5], which saturates and is 0 for NaN, and
    then [.min(64)], are [f] rounded toward zero and clamped to [[0, 64]],
    with 64 for +∞ and 0 for -∞, for a [usize] of 32 or 64 bits.
    [en.min(ed)] is [Z.min], [u32::try_from(s).ok().filter(|&s| s <= 64)]
    is [Some s] for [s] from 0 to 64 and [None] otherwise, [ah == (0, 0)]
    is [(fst ah =? 0) && (snd ah =? 0)], and the [return None] where [A]
    may be of either sign is [None]. [AccAtanAngle.v] proves it
    ([acc_angle_correct]). *)
Definition acc_angle (n d : Bounds) (q : f64) : option (Pair * Pair) :=
  let f := add (mul q (from_bits 0x4050000000000000)) half in
  let i :=
    match f with
    | B754_infinity s => if s then 0 else 64
    | _ => Z.max 0 (Z.min 64 (Btrunc f))
    end in
  let '(nl, nh, en) := n in
  let '(dl, dh, ed) := d in
  let* (al, ah, ea, bl, bh, eb, neg) :=
    if i =? 0 then Some ((0, nl), (0, nh), en, (0, dl), (0, dh), ed, false)
    else
      let e := Z.min en ed in
      let* sn := if (0 <=? en - e) && (en - e <=? 64) then Some (en - e) else None in
      let* sd := if (0 <=? ed - e) && (ed - e <=? 64) then Some (ed - e) else None in
      let c := i in
      let '(pl, ph) := (scaled nl 64 sn, scaled nh 64 sn) in
      let '(ml, mh) := (scaled dl c sd, scaled dh c sd) in
      let bl := add_pair (scaled dl 64 sd) (scaled nl c sn) in
      let bh := add_pair (scaled dh 64 sd) (scaled nh c sn) in
      if pair_le mh pl then Some (sub_pair pl mh, sub_pair ph ml, e, bl, bh, e, false)
      else if pair_le ph ml then Some (sub_pair ml ph, sub_pair mh pl, e, bl, bh, e, true)
      else None in
  let* (xl, xh) :=
    if (fst ah =? 0) && (snd ah =? 0) then Some ((0, 0), (0, 0))
    else
      let* (al, ah, ea) := to_bounds al ah ea in
      let* (bl, bh, eb) := to_bounds bl bh eb in
      let* ql := quot_dn al bh in
      let* qh := quot_up ah bl ql in
      atan_small ql qh (ea - eb - 127) in
  let t := limbs_pair (nth (Z.to_nat i) ACC_ATAN nil) in
  let t1 := add_pair t (0, 1) in
  Some (if neg then (sub_pair t xh, sub_pair t1 xl) else (add_pair t xl, add_pair t1 xh)).

(** [fn acc_turn(k: u32, minus: bool, (al, ah): (Pair, Pair)) -> (Pair,
    Pair)], where the [_] of [match k] is [k] 2 and above.
    [AccAtanAngle.v] proves it ([acc_turn_correct]). *)
Definition acc_turn (k : Z) (minus : bool) (a : Pair * Pair) : Pair * Pair :=
  let '(al, ah) := a in
  let p := limbs_pair ACC_PIO2 in
  let '(pl, ph) :=
    if k =? 0 then ((0, 0), (0, 0))
    else if k =? 1 then (p, add_pair p (0, 1))
    else (shl_pair p 1, shl_pair (add_pair p (0, 1)) 1) in
  if minus then (sub_pair pl ah, sub_pair ph al) else (add_pair pl al, add_pair ph ah).

(** [fn pair_dyadic(neg: bool, p: Pair, up: bool) -> Dyadic<2>], where
    [p == (0, 0)] is [(fst p =? 0) && (snd p =? 0)], [Dyadic::ZERO] is
    [Dyadic.dy_zero 2], [shr_dn] and [shr_up] are [Wide.shr_dn] and
    [Wide.shr_up], [1 << 127] is [2 ^ 127], and [m as u64] is [m mod 2 ^
    64]. [AccAtan.v] proves it ([pair_dyadic_correct]). *)
Definition pair_dyadic (neg : bool) (p : Pair) (up : bool) : Dyadic.dyadic :=
  if (fst p =? 0) && (snd p =? 0) then Dyadic.dy_zero 2 else
  let s := bit_len p - 128 in
  let m := if up then Wide.shr_up p s else Wide.shr_dn p s in
  let '(m, exp) := match m with Some m => (m, s - 190) | None => (2 ^ 127, s - 189) end in
  {| Dyadic.dy_neg := neg; Dyadic.dy_exp := exp; Dyadic.dy_m := m mod 2 ^ 64 :: Z.shiftr m 64 :: nil |}.

(** [fn to_dyadics(neg: bool, (rl, rh): (Pair, Pair)) -> (Dyadic<2>,
    Dyadic<2>)], with its tuple in [Some], which the callers below bind
    with [let*]: it cannot panic, and is never [None]. *)
Definition to_dyadics (neg : bool) (r : Pair * Pair)
  : option (Dyadic.dyadic * Dyadic.dyadic) :=
  let '(rl, rh) := r in
  if neg then Some (pair_dyadic true rh true, pair_dyadic true rl false)
  else Some (pair_dyadic false rl false, pair_dyadic false rh true).

(** [fn round_dir(bounds: Option<(Dyadic<2>, Dyadic<2>)>, up: bool) ->
    Option<f64>] and [fn round_near(bounds: Option<(Dyadic<2>,
    Dyadic<2>)>) -> Option<f64>], with [Some None] where they return
    [None], and [None] where they panic. *)
Definition round_dir (bounds : option (Dyadic.dyadic * Dyadic.dyadic)) (up : bool)
  : option (option f64) :=
  match bounds with
  | None => Some None
  | Some (lo, hi) =>
      let* lo := Dyadic.to_f64 2 lo up in
      let* hi := Dyadic.to_f64 2 hi up in
      Some (if to_bits lo =? to_bits hi then Some lo else None)
  end.

Definition round_near (bounds : option (Dyadic.dyadic * Dyadic.dyadic)) : option (option f64) :=
  match bounds with
  | None => Some None
  | Some (lo, hi) =>
      let* lo := Dyadic.to_f64_near 2 lo in
      let* hi := Dyadic.to_f64_near 2 hi in
      Some (if to_bits lo =? to_bits hi then Some lo else None)
  end.

(** [fn split(t: f64) -> (u128, i64)] of [acc.rs], named [acc_split] as
    [split] is that of [atan.rs] above, where [b & ((1 << 52) - 1) | 1 <<
    52] is [Z.lor (Z.land b (2 ^ 52 - 1)) (2 ^ 52)]. [AccAtanFront.v]
    proves it ([acc_split_correct] and [acc_split_unit]). *)
Definition acc_split (t : f64) : Z * Z :=
  let b := to_bits t in
  (Z.lor (Z.land b (2 ^ 52 - 1)) (2 ^ 52), 1075 - Z.shiftr b 52).

(** The loop [for _ in 0..2] of [sqrt1m], run [n] times, where [2.0 *
    u128_f64(s)] is [mul DyadicExp.two (u128_f64 s)], and [s.checked_sub(c)]
    and [s.checked_add(c)] are [checked_u 128]. *)
Fixpoint sqrt1m_loop (n : nat) (w : Pair) (s : Z) : option Z :=
  match n with
  | O => Some s
  | S j =>
      let p := Wide.mul_wide s s in
      let '(neg, r) :=
        if pair_lt w p then (true, pair_f64 (sub_pair p w)) else (false, pair_f64 (sub_pair w p)) in
      let c := f64_u128 (div r (mul DyadicExp.two (u128_f64 s))) in
      let* s := if neg then checked_u 128 (s - c) else checked_u 128 (s + c) in
      sqrt1m_loop j w s
  end.

(** [fn sqrt1m(m: u128, k: i64) -> Option<Bounds>], where
    [u32::try_from(k).ok().filter(|&k| k <= 126)] is [Some k] for [k] from
    0 to 126 and [None] otherwise, [pair_f64(w).sqrt()] is [fsqrt
    (pair_f64 w)], [s.checked_add(1)] and [s.checked_add(2)] are
    [checked_u 128], the [&&], whose right side is not evaluated where its
    left is false, is [&&] of [bool]s, and [return failed()] is [None].
    [AccAtanFront.v] proves it ([sqrt1m_correct]). *)
Definition sqrt1m (m k : Z) : option Bounds :=
  let* k := if (0 <=? k) && (k <=? 126) then Some k else None in
  let w := sub_pair (shl_pair (0, 1) (2 * k)) (Wide.mul_wide m m) in
  let h := (254 - bit_len w) / 2 in
  let w := shl_pair w (2 * h) in
  let s := f64_u128 (fsqrt (pair_f64 w)) in
  let* s := sqrt1m_loop 2 w s in
  let sq := fun s => Wide.mul_wide s s in
  let* s1 := checked_u 128 (s + 1) in
  let* s2 := checked_u 128 (s + 2) in
  let* rl :=
    if pair_le (sq s) w then
      if pair_le w (sq s1) then Some s
      else if pair_le w (sq s2) then Some s1
      else None
    else if negb (s =? 0) && pair_le (sq (s - 1)) w then Some (s - 1)
    else None in
  Some (rl, rl + 1, - (k + h)).

(** [pub(super) fn acc_atan(x: f64) -> Option<(Pair, Pair, bool)>], where
    [(TINY_ASIN..HUGE_ATAN).contains(&t)] is [le tiny_asin t && lt t
    huge_atan], [1.0] is [DyadicExp.one], [m << 75] drops no bit, as [m <
    2^53], and [r.0] and [r.1] are [fst r] and [snd r]. *)
Definition acc_atan (x : f64) : option (Pair * Pair * bool) :=
  let t := fabs x in
  if negb (le tiny_asin t && lt t huge_atan) then None else
  let '(m, k) := acc_split t in
  let tb := (Z.shiftl m 75, Z.shiftl m 75, - k - 75) in
  let one := (2 ^ 127, 2 ^ 127, -127) in
  let* r :=
    if le t DyadicExp.one then
      let* a := acc_angle tb one t in Some (acc_turn 0 false a)
    else
      let* a := acc_angle one tb (div DyadicExp.one t) in Some (acc_turn 1 true a) in
  Some (fst r, snd r, lt x zero).

(** [fn acc_atan_bounds(x: f64) -> Option<(Dyadic<2>, Dyadic<2>)>], where
    [off()] is [false], with [Some None] where it returns [None], and
    [None] where it panics, as [DyadicPow.acc_bounds]. *)
Definition acc_atan_bounds (x : f64) : option (option (Dyadic.dyadic * Dyadic.dyadic)) :=
  match acc_atan x with
  | None => Some None
  | Some (rl, rh, neg) =>
      let* b := to_dyadics neg (rl, rh) in
      Some (Some b)
  end.

(** [pub(super) fn acc_atan_dir(x: f64, up: bool) -> Option<f64>] and
    [pub(super) fn acc_atan_near(x: f64) -> Option<f64>], with [Some None]
    where they return [None], and [None] where they panic. [AccAtan.v]
    proves them, with [acc_atan] and [acc_atan_bounds]
    ([acc_atan_bounds_correct], [acc_atan_dir_correct] and the others). *)
Definition acc_atan_dir (x : f64) (up : bool) : option (option f64) :=
  let* b := acc_atan_bounds x in
  round_dir b up.

Definition acc_atan_near (x : f64) : option (option f64) :=
  let* b := acc_atan_bounds x in
  round_near b.

(** [pub(super) fn acc_asin(x: f64) -> Option<(Pair, Pair, bool)>], as
    [acc_atan], where [1.0 - t] and [1.0 + t] are [sub DyadicExp.one t]
    and [add DyadicExp.one t], and [ASIN_S] is [asin_s]. *)
Definition acc_asin (x : f64) : option (Pair * Pair * bool) :=
  let t := fabs x in
  if negb (le tiny_asin t && lt t DyadicExp.one) then None else
  let '(m, k) := acc_split t in
  let tb := (Z.shiftl m 75, Z.shiftl m 75, - k - 75) in
  let* r := sqrt1m m k in
  let rf := fsqrt (mul (sub DyadicExp.one t) (add DyadicExp.one t)) in
  let* a :=
    if le t asin_s then
      let* a := acc_angle tb r (div t rf) in Some (acc_turn 0 false a)
    else
      let* a := acc_angle r tb (div rf t) in Some (acc_turn 1 true a) in
  Some (fst a, snd a, lt x zero).

(** [fn acc_asin_bounds(x: f64) -> Option<(Dyadic<2>, Dyadic<2>)>], as
    [acc_atan_bounds]. *)
Definition acc_asin_bounds (x : f64) : option (option (Dyadic.dyadic * Dyadic.dyadic)) :=
  match acc_asin x with
  | None => Some None
  | Some (rl, rh, neg) =>
      let* b := to_dyadics neg (rl, rh) in
      Some (Some b)
  end.

(** [pub(super) fn acc_asin_dir(x: f64, up: bool) -> Option<f64>] and
    [pub(super) fn acc_asin_near(x: f64) -> Option<f64>], as
    [acc_atan_dir] and [acc_atan_near]. [AccAtanAsin.v] proves them, with
    [acc_asin] and [acc_asin_bounds] ([acc_asin_bounds_correct],
    [acc_asin_dir_correct] and the others). *)
Definition acc_asin_dir (x : f64) (up : bool) : option (option f64) :=
  let* b := acc_asin_bounds x in
  round_dir b up.

Definition acc_asin_near (x : f64) : option (option f64) :=
  let* b := acc_asin_bounds x in
  round_near b.

(** [pub(super) fn acc_acos(x: f64) -> Option<(Pair, Pair)>], as
    [acc_asin], where [(TINY_ACOS..1.0).contains(&t)] is [le tiny_acos t
    && lt t DyadicExp.one]. *)
Definition acc_acos (x : f64) : option (Pair * Pair) :=
  let t := fabs x in
  if negb (le tiny_acos t && lt t DyadicExp.one) then None else
  let '(m, k) := acc_split t in
  let tb := (Z.shiftl m 75, Z.shiftl m 75, - k - 75) in
  let* r := sqrt1m m k in
  let rf := fsqrt (mul (sub DyadicExp.one t) (add DyadicExp.one t)) in
  if ge x zero then
    if ge t asin_s then
      let* a := acc_angle r tb (div rf t) in Some (acc_turn 0 false a)
    else
      let* a := acc_angle tb r (div t rf) in Some (acc_turn 1 true a)
  else if lt t asin_s then
    let* a := acc_angle tb r (div t rf) in Some (acc_turn 1 false a)
  else
    let* a := acc_angle r tb (div rf t) in Some (acc_turn 2 true a).

(** [fn acc_acos_bounds(x: f64) -> Option<(Dyadic<2>, Dyadic<2>)>], as
    [acc_atan_bounds]. *)
Definition acc_acos_bounds (x : f64) : option (option (Dyadic.dyadic * Dyadic.dyadic)) :=
  match acc_acos x with
  | None => Some None
  | Some r =>
      let* b := to_dyadics false r in
      Some (Some b)
  end.

(** [pub(super) fn acc_acos_dir(x: f64, up: bool) -> Option<f64>] and
    [pub(super) fn acc_acos_near(x: f64) -> Option<f64>], as
    [acc_atan_dir] and [acc_atan_near]. [AccAtanAcos.v] proves them, with
    [acc_acos] and [acc_acos_bounds] ([acc_acos_bounds_correct],
    [acc_acos_dir_correct] and the others). *)
Definition acc_acos_dir (x : f64) (up : bool) : option (option f64) :=
  let* b := acc_acos_bounds x in
  round_dir b up.

Definition acc_acos_near (x : f64) : option (option f64) :=
  let* b := acc_acos_bounds x in
  round_near b.

(** The accurate stage of [atan2] in [src/dyadic/atan/acc_atan2.rs], which
    [fast_acc_atan2_dir2] and [acc_ziv_atan2_near_with] below try after the
    fast path and before [ziv] and [ziv_near]: that of [acc.rs] above with
    an exact quotient of 256 bits and a polynomial of 13 terms, the 9
    highest on [u128]s ([wide_q_high]) and the others on pairs, as the
    conventions above say, with [mul_wide] [Wide.mul_wide], [a.0] and
    [a.1] of a pair [fst a] and [snd a], and [x.overflowing_add(y)] of
    [u128]s the sum [mod 2 ^ 128] and whether [2 ^ 128 <= x + y].
    [AccAtan2Arith.v] proves [mul_hi], [sqr_hi], [quot_mid], [wide_quot]
    and [wide_dyadic], [AccAtan2Poly.v] [wide_q_high], [wide_q] and
    [wide_small], and [AccAtan2.v] [wide_angle], [acc_atan2] and the
    rounding, with [_bounds], [_dir] and [_near].

    [WIDE_C k] is [WIDE_C[k]], 2^255 / (2k + 1) rounded down, as the pair
    of its high and low 128 bits, for [k] in [0..=3], so that
    [WIDE_C[0]] is [(2^127, 0)]: the [const] block computes it by a long
    division of 2^127 2^128 by [d], 2^127 / d and then two digits of 64
    bits from the remainder, as a test of [src/dyadic/atan/tests.rs]
    ([wide_c_exact]) checks. [WIDE_VMAX] is [(2^114 + 2^95, 0)]. *)
Definition WIDE_C (k : nat) : Pair :=
  let c := 2 ^ 255 / (2 * Z.of_nat k + 1) in (c / 2 ^ 128, c mod 2 ^ 128).
Definition WIDE_VMAX : Pair := (2 ^ 114 + 2 ^ 95, 0).

(** [f64::MIN_POSITIVE], 2^-1022, the least positive normal [f64], and
    [f64::MAX] is [DyadicExp.max_f64]. *)
Definition min_positive : f64 := from_bits 0x0010000000000000.

(** [fn mul_hi(a: Pair, b: Pair, up: bool) -> Pair], where [(w1, c1)]
    and the second [(w1, c2)] are the [overflowing_add]s, and [u128::from]
    of a [bool] [b] is [if b then 1 else 0]. [AccAtan2Arith.v] proves it
    ([mul_hi_correct]). *)
Definition mul_hi (a b : Pair) (up : bool) : Pair :=
  let hh := Wide.mul_wide (fst a) (fst b) in
  let hl := Wide.mul_wide (fst a) (snd b) in
  let lh := Wide.mul_wide (snd a) (fst b) in
  let ll := Wide.mul_wide (snd a) (snd b) in
  let c1 := 2 ^ 128 <=? fst ll + snd hl in
  let w1 := (fst ll + snd hl) mod 2 ^ 128 in
  let c2 := 2 ^ 128 <=? w1 + snd lh in
  let w1 := (w1 + snd lh) mod 2 ^ 128 in
  let hi := add_pair (add_pair hh (0, fst hl)) (0, fst lh) in
  let hi := add_pair hi (0, (if c1 then 1 else 0) + (if c2 then 1 else 0)) in
  add_pair hi (0, if up && (negb (w1 =? 0) || negb (snd ll =? 0)) then 1 else 0).

(** [fn sqr_hi(a: Pair) -> Pair], where [hl.1 << 1], which drops the top
    bit, is [Z.shiftl (snd hl) 1 mod 2 ^ 128], and [c] is the second
    result of the [overflowing_add]. It is [mul_hi a a false], from three
    products instead of four. [AccAtan2Arith.v] proves it
    ([sqr_hi_correct]). *)
Definition sqr_hi (a : Pair) : Pair :=
  let hh := Wide.mul_wide (fst a) (fst a) in
  let hl := Wide.mul_wide (fst a) (snd a) in
  let ll := Wide.mul_wide (snd a) (snd a) in
  let c := 2 ^ 128 <=? fst ll + Z.shiftl (snd hl) 1 mod 2 ^ 128 in
  add_pair (add_pair hh (shr_pair hl 127 false)) (0, if c then 1 else 0).

(** [const QUOT_ERR: u128 = 1 << 28] *)
Definition QUOT_ERR : Z := 2 ^ 28.

(** [fn quot_mid(a: u128, b: u128) -> Option<u128>], where the [q] that
    [quot_loop(a, b, bf, q, 1)] starts from is that of [quot],
    [x.abs_diff(y)] is [Z.abs (x - y)], [a >> 1] and [b >> 100] are
    [Z.shiftr], and [return failed()] is [None]. [AccAtan2Arith.v] proves
    it ([quot_mid_correct]). *)
Definition quot_mid (a b : Z) : option Z :=
  let bf := u128_f64 b in
  let q := f64_u128 (mul (div (u128_f64 a) bf) (div two_128 DyadicExp.two)) in
  let* q := quot_loop 1 a b bf q in
  if Z.shiftr b 100 <=? Z.abs (fst (Wide.mul_wide q b) - Z.shiftr a 1) then None else Some q.

(** [fn wide_quot(a: u128, b: u128) -> Option<(Pair, Pair)>], where the
    pairs [(a >> 1, a << 127)] and [(q1 >> 1, q1 << 127)] are [a 2^127]
    and [q1 2^127], [r.0 != 0] is [negb (fst r =? 0)],
    [q2.saturating_sub(QUOT_ERR)] is [Z.max 0 (q2 - QUOT_ERR)], and
    [return failed()] is [None]. [AccAtan2Arith.v] proves it
    ([wide_quot_correct]). *)
Definition wide_quot (a b : Z) : option (Pair * Pair) :=
  let* q1 := quot_dn a b in
  let r := sub_pair (Z.shiftr a 1, Z.shiftl a 127 mod 2 ^ 128) (Wide.mul_wide q1 b) in
  if negb (fst r =? 0) then None else
  let* q2 := quot_mid (snd r) b in
  let q := (Z.shiftr q1 1, Z.shiftl q1 127 mod 2 ^ 128) in
  Some (add_pair q (0, Z.max 0 (q2 - QUOT_ERR)), add_pair (add_pair q (0, q2)) (0, QUOT_ERR)).

(** [HIGH_C j] is [HIGH_C[j]], 2^131 / (2k + 1) rounded down for [k = j +
    4], for [j] in [0..=8], as a test of [src/dyadic/atan/tests.rs]
    ([high_c_exact]) checks: the [const] block computes it with [d = 2j +
    9] as [(((1 << 127) / d) << 4) | ((((1 << 127) % d) << 4) / d)], whose
    second part is below 16, so that the two share no bit. *)
Definition HIGH_C (j : nat) : Z := 2 ^ 131 / (2 * Z.of_nat j + 9).

(** The loop [for &c in HIGH_C[..8].iter().rev() { (sl, sh) = (c -
    mul_wide(vh, sh).0 - 1, c + 1 - mul_wide(vl, sl).0); }] of
    [wide_q_high], run [n] times from [HIGH_C[n - 1]] down.
    [AccAtan2Poly.v] proves that it does not overflow and bounds it
    ([wide_q_high_correct]). *)
Fixpoint wide_q_high_loop (n : nat) (vl vh sl sh : Z) : Z * Z :=
  match n with
  | O => (sl, sh)
  | S j =>
      let c := HIGH_C j in
      wide_q_high_loop j vl vh (c - fst (Wide.mul_wide vh sh) - 1)
        (c + 1 - fst (Wide.mul_wide vl sl))
  end.

(** [fn wide_q_high(vl: u128, vh: u128) -> (Pair, Pair)]: the loop from
    [(HIGH_C[8], HIGH_C[8] + 1)], then each bound [s] at 2^-131 as the
    pair [(s >> 4, s << 124)], which is [s 2^124], at 2^-255.
    [AccAtan2Poly.v] proves it ([wide_q_high_correct]). *)
Definition wide_q_high (vl vh : Z) : Pair * Pair :=
  let '(sl, sh) := wide_q_high_loop 8 vl vh (HIGH_C 8) (HIGH_C 8 + 1) in
  ((Z.shiftr sl 4, Z.shiftl sl 124 mod 2 ^ 128), (Z.shiftr sh 4, Z.shiftl sh 124 mod 2 ^ 128)).

(** The loop [for &c in WIDE_C.iter().rev() { (sl, sh) = (sub_pair(c,
    mul_hi(vh, sh, true)), sub_pair(add_pair(c, (0, 1)), mul_hi(vl, sl,
    false))); }] of [wide_q], run [n] times from [WIDE_C[n - 1]] down.
    [AccAtan2Poly.v] bounds it ([wide_q_correct]). *)
Fixpoint wide_q_loop (n : nat) (vl vh sl sh : Pair) : Pair * Pair :=
  match n with
  | O => (sl, sh)
  | S k =>
      let c := WIDE_C k in
      wide_q_loop k vl vh (sub_pair c (mul_hi vh sh true))
        (sub_pair (add_pair c (0, 1)) (mul_hi vl sl false))
  end.

(** [fn wide_q(vl: Pair, vh: Pair) -> (Pair, Pair)]: the loop from
    [wide_q_high(vl.0, vh.0 + 1)], over the 4 entries of [WIDE_C], then
    the remainder [sub_pair(sl, (0, 1 << 69))]. [AccAtan2Poly.v] bounds it
    ([wide_q_atan]). *)
Definition wide_q (vl vh : Pair) : Pair * Pair :=
  let '(hl, hh) := wide_q_high (fst vl) (fst vh + 1) in
  let '(sl, sh) := wide_q_loop 4 vl vh hl hh in
  (sub_pair sl (0, 2 ^ 69), sh).

(** [fn wide_small(ql: Pair, qh: Pair, e: i64) -> Option<(Pair, Pair)>],
    where [u32::try_from(-2 * e - 512).ok()] and [u32::try_from(-191 -
    e).ok()] are [checked_u 32], and [vh > WIDE_VMAX] is [pair_lt
    WIDE_VMAX vh]. It takes [vh] from [vl], as [qh] is at most [ql + 2
    QUOT_ERR] where [wide_quot] gives them. [AccAtan2Poly.v] proves it
    ([wide_small_correct]). *)
Definition wide_small (ql qh : Pair) (e : Z) : option (Pair * Pair) :=
  let* s := checked_u 32 (-2 * e - 512) in
  let vl := shr_pair (sqr_hi ql) s false in
  let vh := add_pair vl (0, 4 * QUOT_ERR + 1) in
  if pair_lt WIDE_VMAX vh then None else
  let '(sl, sh) := wide_q vl vh in
  let* s := checked_u 32 (-191 - e) in
  Some (shr_pair (mul_hi ql sl false) s false, shr_pair (mul_hi qh sh true) s true).

(** [fn wide_angle(n: Bounds, d: Bounds, q: f64) -> Option<(Pair,
    Pair)>]: [acc_angle] but for the [else] arm of [(xl, xh)], where [al
    != ah || bl != bh], whose right side is not evaluated where its left
    is true, is [||] of [bool]s, and [return failed()] is [None].
    [AccAtan2.v] proves it ([wide_angle_correct]). *)
Definition wide_angle (n d : Bounds) (q : f64) : option (Pair * Pair) :=
  let f := add (mul q (from_bits 0x4050000000000000)) half in
  let i :=
    match f with
    | B754_infinity s => if s then 0 else 64
    | _ => Z.max 0 (Z.min 64 (Btrunc f))
    end in
  let '(nl, nh, en) := n in
  let '(dl, dh, ed) := d in
  let* (al, ah, ea, bl, bh, eb, neg) :=
    if i =? 0 then Some ((0, nl), (0, nh), en, (0, dl), (0, dh), ed, false)
    else
      let e := Z.min en ed in
      let* sn := if (0 <=? en - e) && (en - e <=? 64) then Some (en - e) else None in
      let* sd := if (0 <=? ed - e) && (ed - e <=? 64) then Some (ed - e) else None in
      let c := i in
      let '(pl, ph) := (scaled nl 64 sn, scaled nh 64 sn) in
      let '(ml, mh) := (scaled dl c sd, scaled dh c sd) in
      let bl := add_pair (scaled dl 64 sd) (scaled nl c sn) in
      let bh := add_pair (scaled dh 64 sd) (scaled nh c sn) in
      if pair_le mh pl then Some (sub_pair pl mh, sub_pair ph ml, e, bl, bh, e, false)
      else if pair_le ph ml then Some (sub_pair ml ph, sub_pair mh pl, e, bl, bh, e, true)
      else None in
  let* (xl, xh) :=
    if (fst ah =? 0) && (snd ah =? 0) then Some ((0, 0), (0, 0))
    else
      let* (al, ah, ea) := to_bounds al ah ea in
      let* (bl, bh, eb) := to_bounds bl bh eb in
      if negb (al =? ah) || negb (bl =? bh) then None else
      let* (ql, qh) := wide_quot al bl in
      wide_small ql qh (ea - eb - 254) in
  let t := limbs_pair (nth (Z.to_nat i) ACC_ATAN nil) in
  let t1 := add_pair t (0, 1) in
  Some (if neg then (sub_pair t xh, sub_pair t1 xl) else (add_pair t xl, add_pair t1 xh)).

(** [pub(super) fn acc_atan2(y: f64, x: f64) -> Option<(Pair, Pair,
    bool)>], where [normal.contains(&t)] of [normal =
    f64::MIN_POSITIVE..=f64::MAX] is [le min_positive t && le t
    DyadicExp.max_f64], [split] is [acc_split], [m << 75] drops no bit, as
    [m < 2^53], and [r.0] and [r.1] are [fst r] and [snd r]. *)
Definition acc_atan2 (y x : f64) : option (Pair * Pair * bool) :=
  let ay := fabs y in
  let ax := fabs x in
  if negb ((le min_positive ay && le ay DyadicExp.max_f64)
           && (le min_positive ax && le ax DyadicExp.max_f64)) then None else
  let '(my, ky) := acc_split ay in
  let '(mx, kx) := acc_split ax in
  let yb := (Z.shiftl my 75, Z.shiftl my 75, - ky - 75) in
  let xb := (Z.shiftl mx 75, Z.shiftl mx 75, - kx - 75) in
  let* r :=
    if le ay ax then
      let* a := wide_angle yb xb (div ay ax) in
      Some (if gt x zero then acc_turn 0 false a else acc_turn 2 true a)
    else
      let* a := wide_angle xb yb (div ax ay) in
      Some (if gt x zero then acc_turn 1 true a else acc_turn 1 false a) in
  Some (fst r, snd r, lt y zero).

(** [fn wide_dyadic(neg: bool, p: Pair) -> Option<Dyadic<3>>], where [l
    == 0 || l > 192] is [||] of [bool]s, [i64::from(s)] is [s], and [lo as
    u64], [(lo >> 64) as u64] and [hi as u64] are [lo mod 2 ^ 64],
    [Z.shiftr lo 64] and [hi mod 2 ^ 64]. [AccAtan2Arith.v] proves it
    ([wide_dyadic_correct]). *)
Definition wide_dyadic (neg : bool) (p : Pair) : option Dyadic.dyadic :=
  let l := bit_len p in
  if (l =? 0) || (192 <? l) then None else
  let s := 192 - l in
  let '(hi, lo) := shl_pair p s in
  Some {| Dyadic.dy_neg := neg; Dyadic.dy_exp := -190 - s;
          Dyadic.dy_m := lo mod 2 ^ 64 :: Z.shiftr lo 64 :: hi mod 2 ^ 64 :: nil |}.

(** [fn acc_atan2_bounds(y: f64, x: f64) -> Option<(Dyadic<3>,
    Dyadic<3>)>], where [off()] is [false]. It cannot panic. *)
Definition acc_atan2_bounds (y x : f64) : option (Dyadic.dyadic * Dyadic.dyadic) :=
  let* (rl, rh, neg) := acc_atan2 y x in
  if neg then
    let* lo := wide_dyadic true rh in
    let* hi := wide_dyadic true rl in
    Some (lo, hi)
  else
    let* lo := wide_dyadic false rl in
    let* hi := wide_dyadic false rh in
    Some (lo, hi).

(** [fn wide_round_dir(bounds: Option<(Dyadic<3>, Dyadic<3>)>, up: bool)
    -> Option<f64>] and [fn wide_round_near(bounds: Option<(Dyadic<3>,
    Dyadic<3>)>) -> Option<f64>], as [round_dir] and [round_near], with
    [Some None] where they return [None], and [None] where they panic.
    [AccAtan2.v] proves them ([wide_round_dir_correct] and
    [wide_round_near_correct]). *)
Definition wide_round_dir (bounds : option (Dyadic.dyadic * Dyadic.dyadic)) (up : bool)
  : option (option f64) :=
  match bounds with
  | None => Some None
  | Some (lo, hi) =>
      let* lo := Dyadic.to_f64 3 lo up in
      let* hi := Dyadic.to_f64 3 hi up in
      Some (if to_bits lo =? to_bits hi then Some lo else None)
  end.

Definition wide_round_near (bounds : option (Dyadic.dyadic * Dyadic.dyadic))
  : option (option f64) :=
  match bounds with
  | None => Some None
  | Some (lo, hi) =>
      let* lo := Dyadic.to_f64_near 3 lo in
      let* hi := Dyadic.to_f64_near 3 hi in
      Some (if to_bits lo =? to_bits hi then Some lo else None)
  end.

(** [pub(super) fn acc_atan2_dir(y: f64, x: f64, up: bool) ->
    Option<f64>] and [pub(super) fn acc_atan2_near(y: f64, x: f64) ->
    Option<f64>], with [Some None] where they return [None], and [None]
    where they panic. [AccAtan2.v] proves them
    ([acc_atan2_bounds_correct], [acc_atan2_dir_correct] and the
    others). *)
Definition acc_atan2_dir (y x : f64) (up : bool) : option (option f64) :=
  wide_round_dir (acc_atan2_bounds y x) up.

Definition acc_atan2_near (y x : f64) : option (option f64) :=
  wide_round_near (acc_atan2_bounds y x).

(** [fn fast_acc_atan2_dir2(y: f64, x: f64, up: bool) -> Option<f64>] of
    [atan.rs], with [Some None] where it returns [None], and [None] where
    it panics. It returns the second stage's [Some(r)] early, here
    [Some (Some v)], and otherwise what the accurate stage returns. To
    nearest, [acc_ziv_atan2_near_with] below runs that stage. [AccAtan2.v]
    proves it with the lemmas of [FastAtan.v] for the second stage. *)
Definition fast_acc_atan2_dir2 (fma : bool) (y x : f64) (up : bool) : option (option f64) :=
  match fast_atan2_dir2 fma y x up with
  | Some v => Some (Some v)
  | None => acc_atan2_dir y x up
  end.

(** [fn fast_acc_atan2_dir(y: f64, x: f64, up: bool) -> Option<f64>], as
    [fast_acc_atan2_dir2], which it calls unless the first stage gives
    [Some(r)], whose [r] it returns early, here [Some r]. [AccAtan2.v]
    proves it with the lemma of [fast_atan2_dir] for the fast path
    ([FastAtan.v]). *)
Definition fast_acc_atan2_dir (fma : bool) (y x : f64) (up : bool) : option (option f64) :=
  match fast_atan2_dir1 fma y x up with
  | Some r => Some r
  | None => fast_acc_atan2_dir2 fma y x up
  end.

(** The first level of [ziv] and [ziv_near] for [acos]: [fn acos_start(x:
    f64) -> usize], where [x != 1.0] is [negb (eq x DyadicExp.one)] and
    [usize::from(b)] of a [bool] [b] is [Nat.b2n b]. [atan] and [asin]
    start at 2, and [atan2] at 1. The proofs need of it only that
    [acos_start] is at most 64 at 1, in [DyAtanExact.acos_dir_exact_with]:
    the theorems of the drivers in [DyAtan.v], [DyAsin.v], [DyAtanNear.v]
    and [DyAtanSome.v] hold at every start. *)
Definition acos_start (x : f64) : nat := 1 + Nat.b2n (negb (eq x DyadicExp.one)).

(** The functions of the file with [ziv] a parameter: [atan_dir_with ziv] is
    [atan] with [ziv] for [Dyadic.ziv], and [atan_dir] after the section is
    [atan_dir_with Dyadic.ziv]. The proofs also apply them to a [ziv] that
    returns only where a rounding test passes ([DyDriver.ziv_strict]).

    [atan], [asin], [acos] and [atan2] try the fast path after their rules
    and before [ziv], and their forms rounded to nearest before
    [ziv_near]; then they try the accurate stage ([acc_atan_dir],
    [acc_atan2_dir] and the others above), and call [ziv] where it
    declines. [atan2] calls it at once, past that stage, where the first
    stage of its fast path gives [Some None]. For [atan2], these are the
    steps of [atan2_dir_rest_with] and [atan2_near_rest_with]: before its
    rules, [atan2] tries its stage 0, runs those steps where that stage
    gives [None], and goes on to the second stage of the fast path where
    it gives [Some None]. The fast path takes [FMA] as an argument, which
    the entries of the file pick as in [DyadicExp] (the section
    [Driver]), and the functions below pass [false]:
    [FastAtan.fast_atan_dir_fma], [FastAsin.fast_asin_dir_fma],
    [FastAtan2Row.fast_atan2_dir0_fma] and the others show that [true]
    gives the same result at every argument that reaches it. The arm of
    the accurate stage uses [AccAtan.v], [AccAtanAsin.v],
    [AccAtanAcos.v] and [AccAtan2.v] ([AccAtan.acc_atan_dir_correct] and
    the others).

    [DyAtanSome.v] and [DyAsinSome.v] show that [atan_dir], [atan_near],
    [atan2_dir], [atan2_near], [asin_dir], [asin_near], [acos_dir] and
    [acos_near] after the section return [Some] at every argument
    ([DyAtanSome.atan_dir_some] and the others). *)
Section Driver.
Variable ziv : (nat -> option Dyadic.encl) -> bool -> nat -> option f64.

(** [fn pi_times(c: f64, up: bool) -> f64], where [c.abs()] is
    [fabs c], [c.is_sign_positive()] is [negb (Bsign c)], as [c] is not
    NaN where [pi_bounds] gives a pair, and [==] of two [bool]s is
    [Bool.eqb]. [DyAtan.v] proves it ([pi_times_post]), with
    [AtanPiConst.v] for the constants. *)
Definition pi_times_with (c : f64) (up : bool) : option f64 :=
  match pi_bounds (fabs c) with
  | Some (lo, hi) =>
      Some (copysign (from_bits (if Bool.eqb up (negb (Bsign c)) then hi else lo)) c)
  | None => ziv (ev_pi c) up 1
  end.

(** [fn tiny_quotient_dyadic(y: f64, x: f64) -> Option<f64>], with
    [Some None] for [None]. [DyAtanTiny.v] proves it. *)
Definition tiny_quotient_dyadic (y x : f64) : option (option f64) :=
  let* a := Dyadic.from_f64 1 y in
  let* b := Dyadic.from_f64 1 x in
  let* lo := Dyadic.div 1 a b false in
  let* hi := Dyadic.div 1 a b true in
  let* q := Dyadic.to_f64 1 lo false in
  let* q' := Dyadic.to_f64 1 hi true in
  Some (if eq q q' && lt (fabs q) DyadicExp.tiny_hyp then Some q else None).

(** [fn tiny_quotient(y: f64, x: f64) -> Option<f64>], with [Some None]
    for [None], where [Some(q) if q.abs() < TINY_HYP] is the [if] of
    [Some q], and [_] is both other cases. [DyAtanTiny.v] proves it. *)
Definition tiny_quotient (y x : f64) : option (option f64) :=
  if ge (mul (fabs y) two_25) x then Some None
  else if ge x two_996 then tiny_quotient_dyadic y x
  else
    Some (match exact_div false y x with
          | Some q => if lt (fabs q) DyadicExp.tiny_hyp then Some q else None
          | None => None
          end).

(** [fn midpoint_quotient_dyadic(y: f64, x: f64) -> Option<f64>], with
    [Some None] for [None], where [a.exp - b.exp] and
    [lo.exp + i64::from(lo.m[0].trailing_zeros())], which cannot overflow,
    are computed without a check, and the derived [lo == hi] compares the
    fields [neg], [exp] and [m[0]] of the two. [DyAtanMidQ.v] proves
    it. *)
Definition midpoint_quotient_dyadic (y x : f64) : option (option f64) :=
  let* a := Dyadic.from_f64 1 y in
  let* b := Dyadic.from_f64 1 x in
  if -1022 <? Dyadic.dy_exp a - Dyadic.dy_exp b then Some None else
  let* lo := Dyadic.div 1 a b false in
  let* hi := Dyadic.div 1 a b true in
  let m := Limbs.limb (Dyadic.dy_m lo) 0 in
  if Bool.eqb (Dyadic.dy_neg lo) (Dyadic.dy_neg hi) && (Dyadic.dy_exp lo =? Dyadic.dy_exp hi)
     && (m =? Limbs.limb (Dyadic.dy_m hi) 0) && (Dyadic.dy_exp lo + trailing_zeros 64 m =? -1075)
  then
    let* f := Dyadic.to_f64 1 lo (Dyadic.dy_neg lo) in
    Some (Some f)
  else Some None.

(** [fn midpoint_quotient(y: f64, x: f64) -> Option<f64>], with
    [Some None] for [None], where the guard of [Some(q)] is the [if] of
    [Some q], and [_] is both other cases. [q.to_bits() - 1], which does
    not wrap as the bits are odd, is an integer subtraction, and
    [q.to_bits() & 1] is [Z.land (to_bits q) 1]. [DyAtanMidQ.v] proves
    it. *)
Definition midpoint_quotient (y x : f64) : option (option f64) :=
  if ge (mul (fabs y) two_1021) x then Some None
  else if ge x two_996 then midpoint_quotient_dyadic y x
  else
    Some (match exact_div false (mul DyadicExp.two y) x with
          | Some q =>
              if lt (fabs q) two_m1021 && (Z.land (to_bits q) 1 =? 1)
              then Some (mul (from_bits (to_bits q - 1)) half) else None
          | None => None
          end).

(** [fn atan_slow_dir<const UP: bool>(x: f64) -> f64], with [up] for
    [UP]: the accurate stage, and [ziv] where it declines. *)
Definition atan_slow_dir_with (x : f64) (up : bool) : option f64 :=
  let* r := acc_atan_dir x up in
  match r with Some v => Some v | None => ziv (ev_atan x) up 2 end.

(** [pub(crate) fn atan(x: f64, up: bool) -> f64], which calls
    [atan_dir::<true>(x)] if [up] and [atan_dir::<false>(x)] otherwise:
    this is the body of [fn atan_dir<const UP: bool>(x: f64) -> f64] with
    [up] for [UP]. *)
Definition atan_dir_with (x : f64) (up : bool) : option f64 :=
  if is_nan x then Some x
  else if ge (fabs x) huge_atan then pi_times_with (copysign DyadicLog.half x) up
  else if lt (fabs x) DyadicExp.tiny_hyp then Some (DyadicExp.toward_zero x up)
  else match fast_atan_dir false x up with Some r => Some r | None => atan_slow_dir_with x up end.

(** [pub(crate) fn asin(x: f64, up: bool) -> f64], with [asin_dir] as
    [atan_dir] in [atan], where the accurate stage and [ziv] are in the
    body, not in a function of their own. *)
Definition asin_dir_with (x : f64) (up : bool) : option f64 :=
  if is_nan x then Some x
  else if gt (fabs x) DyadicExp.one then Some B754_nan
  else if lt (fabs x) tiny_asin then Some (DyadicExp.away x up)
  else
    match fast_asin_dir false x up with
    | Some r => Some r
    | None =>
        let* r := acc_asin_dir x up in
        match r with Some v => Some v | None => ziv (ev_asin x) up 2 end
    end.

(** [fn acos_slow_dir<const UP: bool>(x: f64) -> f64], as
    [atan_slow_dir_with]. *)
Definition acos_slow_dir_with (x : f64) (up : bool) : option f64 :=
  let* r := acc_acos_dir x up in
  match r with Some v => Some v | None => ziv (ev_acos x) up (acos_start x) end.

(** [pub(crate) fn acos(x: f64, up: bool) -> f64], with [acos_dir] as
    [atan_dir] in [atan]. *)
Definition acos_dir_with (x : f64) (up : bool) : option f64 :=
  if is_nan x then Some x
  else if gt (fabs x) DyadicExp.one then Some B754_nan
  else
    match fast_acos_dir false x up with
    | Some r => Some r
    | None => acos_slow_dir_with x up
    end.

(** [fn atan2_dir_rest<const FMA: bool, const UP: bool>(y: f64, x: f64)
    -> f64], what [atan2_dir_with] below calls where stage 0 does not take
    [y] and [x], with [up] for [UP], where [x.is_sign_positive()] is
    [negb (Bsign x)], as [x] is not NaN there, [y.is_infinite()] is [y ==
    f64::INFINITY || y == f64::NEG_INFINITY], and [0.0_f64.copysign(y)]
    is [copysign zero y]. *)
Definition atan2_dir_rest_with (y x : f64) (up : bool) : option f64 :=
  if is_nan y || is_nan x then Some B754_nan
  else if eq y zero then
    if negb (Bsign x) then Some y else pi_times_with (copysign DyadicExp.one y) up
  else if eq y infinity || eq y DyadicExp.neg_infinity then
    if eq x infinity then pi_times_with (copysign quarter y) up
    else if eq x DyadicExp.neg_infinity then pi_times_with (copysign three_quarters y) up
    else pi_times_with (copysign DyadicLog.half y) up
  else if eq x infinity then Some (copysign zero y)
  else if eq x DyadicExp.neg_infinity then pi_times_with (copysign DyadicExp.one y) up
  else if eq x zero then pi_times_with (copysign DyadicLog.half y) up
  else
    let* q := if gt x zero then tiny_quotient y x else Some None in
    match q with
    | Some q => Some (DyadicExp.toward_zero q up)
    | None =>
        let* r := fast_acc_atan2_dir false y x up in
        match r with Some v => Some v | None => ziv (ev_atan2 y x) up 1 end
    end.

(** [pub(crate) fn atan2(y: f64, x: f64, up: bool) -> f64], which calls
    [atan2_dir::<true>(y, x)] if [up] and [atan2_dir::<false>(y, x)]
    otherwise: this is [fn atan2_dir_with<const FMA: bool, const UP:
    bool>(y: f64, x: f64) -> f64], the body of both, with [up] for
    [UP]. *)
Definition atan2_dir_with (y x : f64) (up : bool) : option f64 :=
  match fast_atan2_dir0 false y x up with
  | Some (Some r) => Some r
  | Some None =>
      let* r := fast_acc_atan2_dir2 false y x up in
      match r with Some v => Some v | None => ziv (ev_atan2 y x) up 1 end
  | None => atan2_dir_rest_with y x up
  end.

End Driver.

Definition pi_times := pi_times_with Dyadic.ziv.
Definition atan_dir := atan_dir_with Dyadic.ziv.
Definition asin_dir := asin_dir_with Dyadic.ziv.
Definition acos_dir := acos_dir_with Dyadic.ziv.
Definition atan2_dir := atan2_dir_with Dyadic.ziv.

(** The functions of the file rounded to nearest, with [ziv_near] a
    parameter, as in [DyadicExp]. [midpoint_quotient] and [tiny_quotient],
    which do not use [ziv], are those of [Driver]. [DyAtanNear.v] proves
    them, with [AccAtan.v], [AccAtanAsin.v], [AccAtanAcos.v] and
    [AccAtan2.v] for the arm of the accurate stage
    ([AccAtan.acc_atan_near_correct] and the others). *)
Section DriverNear.
Variable ziv_near : (nat -> option Dyadic.encl) -> nat -> option f64.

(** [fn pi_times_near(c: f64) -> f64] *)
Definition pi_times_near_with (c : f64) : option f64 :=
  match pi_bounds (fabs c) with
  | Some (lo, _) => Some (copysign (from_bits lo) c)
  | None => ziv_near (ev_pi c) 1
  end.

(** [fn atan_slow_near(x: f64) -> f64]: the accurate stage, and
    [ziv_near] where it declines. *)
Definition atan_slow_near_with (x : f64) : option f64 :=
  let* r := acc_atan_near x in
  match r with Some v => Some v | None => ziv_near (ev_atan x) 2 end.

(** [pub(crate) fn atan_near(x: f64) -> f64] *)
Definition atan_near_with (x : f64) : option f64 :=
  if is_nan x then Some x
  else if ge (fabs x) huge_atan then pi_times_near_with (copysign DyadicLog.half x)
  else if lt (fabs x) DyadicExp.tiny_near then Some x
  else match fast_atan_near false x with Some r => Some r | None => atan_slow_near_with x end.

(** [pub(crate) fn asin_near(x: f64) -> f64], where the accurate stage
    and [ziv_near] are in the body, as in [asin_dir_with]. *)
Definition asin_near_with (x : f64) : option f64 :=
  if is_nan x then Some x
  else if gt (fabs x) DyadicExp.one then Some B754_nan
  else if lt (fabs x) tiny_asin then Some x
  else
    match fast_asin_near false x with
    | Some r => Some r
    | None =>
        let* r := acc_asin_near x in
        match r with Some v => Some v | None => ziv_near (ev_asin x) 2 end
    end.

(** [fn acos_slow_near(x: f64) -> f64], as [atan_slow_near_with]. *)
Definition acos_slow_near_with (x : f64) : option f64 :=
  let* r := acc_acos_near x in
  match r with Some v => Some v | None => ziv_near (ev_acos x) (acos_start x) end.

(** [pub(crate) fn acos_near(x: f64) -> f64] *)
Definition acos_near_with (x : f64) : option f64 :=
  if is_nan x then Some x
  else if gt (fabs x) DyadicExp.one then Some B754_nan
  else
    match fast_acos_near false x with
    | Some r => Some r
    | None => acos_slow_near_with x
    end.

(** [fn acc_ziv_atan2_near(y: f64, x: f64) -> f64]: the accurate stage,
    and [ziv_near] where it declines, as [atan_slow_near_with]. *)
Definition acc_ziv_atan2_near_with (y x : f64) : option f64 :=
  let* r := acc_atan2_near y x in
  match r with Some v => Some v | None => ziv_near (ev_atan2 y x) 1 end.

(** [fn atan2_fast_near(y: f64, x: f64) -> f64], where [Some None] of the
    first stage goes to [ziv_near] at once, past the accurate stage. *)
Definition atan2_fast_near_with (y x : f64) : option f64 :=
  match fast_atan2_near1 false y x with
  | Some (Some r) => Some r
  | Some None => ziv_near (ev_atan2 y x) 1
  | None =>
      match fast_atan2_near2 false y x with
      | Some r => Some r
      | None => acc_ziv_atan2_near_with y x
      end
  end.

(** [fn atan2_near_rest<const FMA: bool>(y: f64, x: f64) -> f64], as
    [atan2_dir_rest_with], where the guard [if q.abs() < TINY_NEAR] of the arm
    [Some(q)] of [tiny_quotient] is the [if] of [Some q], and [_] is both
    other cases. For [x > 0], [midpoint_quotient] settles a quotient
    midway between two [f64]s below 2^-1021, and [tiny_quotient] an [f64]
    quotient below 2^-27 by the rule of [atan_near]; the other arguments
    go to [atan2_fast_near_with], the fast path, the accurate stage and
    then the loop. *)
Definition atan2_near_rest_with (y x : f64) : option f64 :=
  if is_nan y || is_nan x then Some B754_nan
  else if eq y zero then
    if negb (Bsign x) then Some y else pi_times_near_with (copysign DyadicExp.one y)
  else if eq y infinity || eq y DyadicExp.neg_infinity then
    let c :=
      if eq x infinity then quarter
      else if eq x DyadicExp.neg_infinity then three_quarters
      else DyadicLog.half in
    pi_times_near_with (copysign c y)
  else if eq x infinity then Some (copysign zero y)
  else if eq x DyadicExp.neg_infinity then pi_times_near_with (copysign DyadicExp.one y)
  else if eq x zero then pi_times_near_with (copysign DyadicLog.half y)
  else if gt x zero then
    let* mq := midpoint_quotient y x in
    match mq with
    | Some f => Some f
    | None =>
        let* q := tiny_quotient y x in
        match q with
        | Some q => if lt (fabs q) DyadicExp.tiny_near then Some q else atan2_fast_near_with y x
        | None => atan2_fast_near_with y x
        end
    end
  else atan2_fast_near_with y x.

(** [pub(crate) fn atan2_near(y: f64, x: f64) -> f64], with the body [fn
    atan2_near_with<const FMA: bool>(y: f64, x: f64) -> f64], as
    [atan2_dir_with]. *)
Definition atan2_near_with (y x : f64) : option f64 :=
  match fast_atan2_near0 false y x with
  | Some (Some r) => Some r
  | Some None =>
      match fast_atan2_near2 false y x with
      | Some r => Some r
      | None => acc_ziv_atan2_near_with y x
      end
  | None => atan2_near_rest_with y x
  end.

End DriverNear.

Definition pi_times_near := pi_times_near_with Dyadic.ziv_near.
Definition atan_near := atan_near_with Dyadic.ziv_near.
Definition asin_near := asin_near_with Dyadic.ziv_near.
Definition acos_near := acos_near_with Dyadic.ziv_near.
Definition atan2_near := atan2_near_with Dyadic.ziv_near.

End DyadicAtan.

(** ** The trigonometric functions of the dyadic kernel

    The functions of [src/dyadic/trig.rs]: [sin_dir x up] is [sin(x,
    up)], and the same for [cos] and [tan], with [None] where the Rust
    function panics: an [assert!] of this file or any operation of the
    kernel that panics. The [Eval]s are the functions [ev_sin x] and the
    others of a level [n]. The constants and functions of
    [src/dyadic/exp.rs] that they use are those of [DyadicExp], as are
    the literals [1.0] and [-1.0], and [PI] is that of [DyadicConsts].
    The scratch buffer of [reduce] is not modelled, as the one of
    [with_buf] is not. [DyTrigReduce.v], [DyTrigCore.v] and [DyTrig.v]
    prove them, with the rules before the loop proved in [DyTrigTiny.v]
    and, for [cos_small], [sin_small] and [tan_small], in [DyCosSmall.v],
    [DySinSmall.v] and [DyTanSmall.v], [DyTrigExact.v] shows that they
    return the result at every finite argument at which it is an [f64],
    and [DyPoint.v] makes a [point] of them with [DyDriver.ziv_strict]
    for [ziv] (the section [Driver] below). *)
Module DyadicTrig.

(** [NO_REDUCE] = 0.78515625 = 201/256, written with [from_bits]. *)
Definition no_reduce : f64 := from_bits 0x3fe9200000000000.

(** [GUARD_LIMBS]. The bounds of [reduce] in [DyTrigReduce.v] and
    [DyTrigSign.v] use its value. *)
Definition guard_limbs : nat := 1.

(** [fn reduce<N>(t: f64) -> (u64, bool, Encl<N>)], where [(d.exp + 64)
    as usize] is [Z.to_nat], as [d.exp + 64] is not negative there, [64 *
    l as i64 - 2], [d.exp + s + 1], which is positive, and [-(s + 1)] are
    computed without a check, as they cannot overflow, [&PI[66 - l..]] is
    [skipn], [c.copy_from_slice(p)] and the [sub_assign] are [c], whose
    borrow is dropped, as is the carry of the [add_assign], and the
    [assert!] is [None]. *)
Definition reduce (n : nat) (t : f64) : option (Z * bool * Dyadic.encl) :=
  if le t no_reduce then
    let* r := Dyadic.encl_point n t in Some (0, false, r)
  else
  let* d := Dyadic.from_f64 1 t in
  let b := Z.to_nat (Dyadic.dy_exp d + 64) in
  let l := Nat.min (n + guard_limbs + b / 64) 66 in
  let s := 64 * Z.of_nat l - 2 in
  let nx := (l + 1 + b / 64)%nat in
  let p := skipn (66 - l) DyadicConsts.PI in
  let x := Limbs.shl_into nx (Dyadic.dy_m d) (Dyadic.dy_exp d + s + 1) in
  let* (q, r) := Limbs.div_rem x p in
  let c := fst (Limbs.sub_assign p r false) in
  let up := match Limbs.cmp r c with Gt => true | _ => false end in
  let q' := if up then fst (Limbs.add_assign q (1 :: nil)) else q in
  let e := - (s + 1) in
  let* k := Dyadic.round n false q' e false true in
  let center := if up then c else r in
  let* lo := Dyadic.round n false center e false false in
  let* hi := Dyadic.round n false center e false true in
  let w := {| Dyadic.en_lo := lo; Dyadic.en_hi := hi |} in
  let kd := {| Dyadic.en_lo := Dyadic.dy_zero n; Dyadic.en_hi := k |} in
  let* rho := if up then Dyadic.encl_add n w kd else Dyadic.encl_sub n w kd in
  let* m1 := Dyadic.from_f64 n DyadicExp.m_one in
  if DyadicExp.dy_lt n (Dyadic.en_lo rho) m1 then None else
  let* p1 := Dyadic.from_f64 n DyadicExp.one in
  if DyadicExp.dy_gt n (Dyadic.en_hi rho) p1 then None else
  Some (Z.land (Limbs.limb q' 0) 3, up, rho).

(** [fn terms<N>(z: &Encl<N>) -> u64], where [-bits - z.hi.exp], which
    is positive there, and [64 * N as u64 + 3 + e], which is below
    [2^64], are computed without a check. *)
Definition terms (n : nat) (z : Dyadic.encl) : Z :=
  if - (64 * Z.of_nat n) <=? Dyadic.dy_exp (Dyadic.en_hi z) then 6 * Z.of_nat n + 5
  else
    let e := - (64 * Z.of_nat n) - Dyadic.dy_exp (Dyadic.en_hi z) in
    Z.min (6 * Z.of_nat n + 5) ((64 * Z.of_nat n + 3 + e) / e).

(** The loop [for k in (0..n).rev() { t = one.sub(&z.mul(&t).div_u64((2
    * k + 1 + o) * (2 * k + 2 + o))) }] of [series], for [k] from [i - 1]
    down to 0, where the product, which is below [2^64], is computed
    without a check. *)
Fixpoint series_loop (n : nat) (one_e z : Dyadic.encl) (o : Z) (i : nat) (t : Dyadic.encl)
  : option Dyadic.encl :=
  match i with
  | O => Some t
  | S k =>
      let* p := Dyadic.encl_mul n z t in
      let* q := Dyadic.encl_div_u64 n p ((2 * Z.of_nat k + 1 + o) * (2 * Z.of_nat k + 2 + o)) in
      let* t' := Dyadic.encl_sub n one_e q in
      series_loop n one_e z o k t'
  end.

(** [fn series<N>(r: &Encl<N>, odd: bool) -> Encl<N>], where
    [u64::from(odd)] is [Z.b2z]. *)
Definition series (n : nat) (r : Dyadic.encl) (odd : bool) : option Dyadic.encl :=
  let* one_e := Dyadic.encl_point n DyadicExp.one in
  let* z := Dyadic.encl_mul n r r in
  let* t :=
    series_loop n one_e z (Z.b2z odd) (Z.to_nat (terms n z))
      {| Dyadic.en_lo := Dyadic.dy_zero n; Dyadic.en_hi := Dyadic.en_hi one_e |} in
  if odd then Dyadic.encl_mul n r t else Some t.

(** [fn sin_k<N>(quad: u64, neg: bool, r: &Encl<N>) -> Encl<N>] *)
Definition sin_k (n : nat) (quad : Z) (neg : bool) (r : Dyadic.encl) : option Dyadic.encl :=
  if quad mod 2 =? 0 then
    let* v := series n r true in
    Some (if xorb neg (quad mod 4 =? 2) then Dyadic.encl_neg n v else v)
  else
    let* v := series n r false in
    Some (if quad mod 4 =? 3 then Dyadic.encl_neg n v else v).

(** The [eval::<N>()] of [Sin(x)], [Cos(t)] and [Tan(x)], where
    [x.abs()] is [fabs x], [quad + 1], which cannot overflow, as [quad <
    4], is computed without a check, and [a != b] of two [bool]s is
    [xorb]. *)
Definition ev_sin (x : f64) (n : nat) : option Dyadic.encl :=
  let* (quad, neg, r) := reduce n (fabs x) in
  let* v := sin_k n quad neg r in
  Some (if lt x zero then Dyadic.encl_neg n v else v).

Definition ev_cos (t : f64) (n : nat) : option Dyadic.encl :=
  let* (quad, neg, r) := reduce n t in
  sin_k n (quad + 1) neg r.

Definition ev_tan (x : f64) (n : nat) : option Dyadic.encl :=
  let* (quad, neg, r) := reduce n (fabs x) in
  let* one_e := Dyadic.encl_point n DyadicExp.one in
  let* s := series n r true in
  let* a := Dyadic.encl_sub n one_e s in
  let* b := Dyadic.encl_add n one_e s in
  let* p := Dyadic.encl_mul n a b in
  let* c := Dyadic.encl_sqrt n p in
  let odd := quad mod 2 =? 1 in
  let* v := if odd then Dyadic.encl_div n c s else Dyadic.encl_div n s c in
  Some (if xorb (xorb neg odd) (lt x zero) then Dyadic.encl_neg n v else v).

(** [fn cube(m: u128) -> (u128, u64)], where [sq as u64] and [lo as u64]
    are [mod 2 ^ 64], [u128::from] keeps the value, and the products and
    the sum, which cannot overflow for the [m < 2^53] that its callers
    pass, are computed without a check. *)
Definition cube (m : Z) : Z * Z :=
  let sq := m * m in
  let lo := sq mod 2 ^ 64 * m in
  (Z.shiftr sq 64 * m + Z.shiftr lo 64, lo mod 2 ^ 64).

(** [fn cos_small(t: f64, up: bool) -> Option<f64>], where
    [(997..=1008).contains(&be)] is [(997 <=? be) && (be <=? 1008)],
    [u128::from] of an integer and [(sq >> 64) as u64], for the
    [sq < 2^106] there, keep the value, [sq as u64] and
    [hi << (64 - e)] are [mod 2 ^ 64], [u64::from] of a [bool] is
    [Z.b2z], [1.0f64.to_bits()] is [0x3ff0000000000000], and
    [2034 - 2 * be], [64 - e], [93 - 2 * e], the shifts, which are by
    less than 64, or 128 for [sq >> 64], the sum [v], whose two terms
    have no bit in common, and the bits of the result, which stay below
    [2^64], are computed without a check. *)
Definition cos_small (t : f64) (up : bool) : option f64 :=
  let b := to_bits t in
  let be := Z.shiftr b 52 in
  if negb ((997 <=? be) && (be <=? 1008)) then None else
  let m := Z.lor (Z.land b (Z.shiftl 1 52 - 1)) (Z.shiftl 1 52) in
  let sq := m * m in
  let hi := Z.shiftr sq 64 in
  let lo := sq mod 2 ^ 64 in
  let e := 2034 - 2 * be in
  let k := Z.shiftr hi e in
  let v := Z.shiftl hi (64 - e) mod 2 ^ 64 + Z.shiftr lo e in
  let nz := negb (Z.lor (Z.shiftl hi (64 - e) mod 2 ^ 64) lo =? 0) in
  if nz && (Z.shiftr v (93 - 2 * e) =? 0) then None else
  Some (from_bits (0x3ff0000000000000 - (k + Z.b2z nz) + Z.b2z up)).

(** [fn sin_small(x: f64, up: bool) -> Option<f64>], where [x.abs()] is
    [fabs x], [x < 0.0] is [lt x zero], [a != b] of two [bool]s is
    [xorb], [|] of [u64]s is [Z.lor], [u64::from(neg) << 63], which is
    0 or [2^63], is [Z.shiftl (Z.b2z neg) 63], [/ 6] of a [u64] is
    [Z.div], [(y >> 64) as u64], for the [u128]s [y < 2^95] there, keeps
    the value, which is below [2^31], [u128::from] of a [u64] and [<< 2]
    of it, which stays below [2^66], keep the value, the differences
    [h - u128::from(l == 0)] and [h - w], which are not negative, as
    [h >= 2^92], [b - (j + 1)], which is not negative after the test
    [f <= j], [2022 - 2 * be], [2 * be - 1955], the shifts, which are by
    less than 64, or 128 for [>> 64], and [6 * j] are computed without a
    check, and the rest is as in [cos_small]. *)
Definition sin_small (x : f64) (up : bool) : option f64 :=
  let b := to_bits (fabs x) in
  let be := Z.shiftr b 52 in
  if negb ((997 <=? be) && (be <=? 1009)) then None else
  let f := Z.land b (Z.shiftl 1 52 - 1) in
  let '(h, l) := cube (Z.lor f (Z.shiftl 1 52)) in
  let e := 2022 - 2 * be in
  let j := Z.shiftr (Z.shiftr (h - Z.b2z (l =? 0)) 64) e / 6 in
  let w := Z.shiftl (Z.shiftl 1 (2 * be - 1955)) 2 in
  if (Z.shiftr (Z.shiftr (h - w) 64) e <? 6 * j) || (f <=? j) then None else
  let neg := lt x zero in
  Some (from_bits
    (Z.lor (b - (j + 1) + Z.b2z (xorb up neg)) (Z.shiftl (Z.b2z neg) 63))).

(** [fn tan_small(x: f64, up: bool) -> Option<f64>], where [/ 3] of a
    [u64] is [Z.div], [((h + w) >> 64) as u64], for the [h + w < 2^96]
    there, keeps the value, [<< 4] of a [u128] below [2^64] keeps the
    value, [2 * be - 1953], the sums and [3 * j + 3] are computed without
    a check, and the rest is as in [sin_small]. *)
Definition tan_small (x : f64) (up : bool) : option f64 :=
  let b := to_bits (fabs x) in
  let be := Z.shiftr b 52 in
  if negb ((997 <=? be) && (be <=? 1008)) then None else
  let f := Z.land b (Z.shiftl 1 52 - 1) in
  let '(h, _) := cube (Z.lor f (Z.shiftl 1 52)) in
  let e := 2022 - 2 * be in
  let j := Z.shiftr (Z.shiftr h 64) e / 3 in
  let w := Z.shiftl (Z.shiftl 1 (2 * be - 1953)) 4 in
  if (3 * j + 3 <=? Z.shiftr (Z.shiftr (h + w) 64) e) || (Z.shiftl 1 52 <=? f + j)
  then None else
  let neg := lt x zero in
  let v := from_bits (b + j + Z.b2z (xorb up neg)) in
  Some (if neg then opp v else v).

(** ** The fast path

    The constants of [fn fast_reduce] and the others, as the bits of
    [f64]s: [INV], [U1], [U2], [U3], [U4], [S3], [S5] and [C4], [SHIFTER], 1.5
    * 2^52, and [LIMIT], 2^16. *)
Import ListNotations.

Definition INV : Z := 0x40945f306dc9c883.
Definition U1 : Z := 0x3f4921fb50000000.
Definition U2 : Z := 0x3da110b460000000.
Definition U3 : Z := 0x3be1a62633145c07.
Definition U4 : Z := 0xb86f1976b7ed8fbc.
Definition S3 : Z := 0x3fc5555555555555.
Definition S5 : Z := 0x3f81111111111111.
Definition C4 : Z := 0x3fa5555555555555.
Definition shifter : f64 := from_bits 0x4338000000000000.
Definition limit : f64 := from_bits 0x40f0000000000000.

(** [SC] of [src/dyadic/trig/sc_table.rs], sin and cos of i π/4096 for
    i from 0 to 1024 in double-double, each row [[sh, sl, ch, cl]] a
    4-tuple, in [ModelTrigTable.v], which a test of
    [src/dyadic/trig/tests.rs] generates along with [sc_table.rs] and
    checks against it, and [SC[i]] read with [f64::from_bits], for [i] in
    the bounds of the table, where the index cannot be out of bounds. *)
Definition SC : list (Z * Z * Z * Z) := ModelTrigTable.SC.

Definition sc (t : list (Z * Z * Z * Z)) (i : Z) : f64 * f64 * f64 * f64 :=
  let '(a, b, c, d) := nth (Z.to_nat i) t (0, 0, 0, 0) in
  (from_bits a, from_bits b, from_bits c, from_bits d).

(** [fn fast_reduce(x: f64) -> Option<(i64, f64, f64, f64)>], where
    [x.abs()] is [fabs x] and [ks.to_bits() as i32 as i64] is
    [DyadicExp.low_i32 (to_bits ks)]. [FastTrigReduce.v] proves it. *)
Definition fast_reduce (x : f64) : option (Z * f64 * f64 * f64) :=
  if is_nan x || ge (fabs x) limit then None
  else
    let ks := add (mul x (from_bits INV)) shifter in
    let kf := sub ks shifter in
    let '(u1, u2) := (from_bits U1, from_bits U2) in
    let rh := sub (sub x (mul kf u1)) (mul kf u2) in
    let rl := opp (mul kf (from_bits U3)) in
    Some (DyadicExp.low_i32 (to_bits ks), rh, rl, add rh rl).

(** [fn fast_mul(ah: f64, al: f64, bh: f64, bl: f64) -> (f64, f64)], where
    [fma] is [FMA] (see the section [Driver]). *)
Definition fast_mul (fma : bool) (ah al bh bl : f64) : f64 * f64 :=
  let p := mul ah bh in
  (p, add (Generic.two_prod_err fma ah bh p) (add (mul ah bl) (mul al bh))).

(** [INV2PI] of [src/dyadic/trig/tables.rs], the bits of 1/(2π) from the
    most significant limb, and [INV2PI[j]], read where [j] is in the
    bounds of the table, at most 19. [FastTrigBigInt.v] proves that,
    read as one integer T, T <= 2^1215 / π <= T + 1 ([inv2pi_bounds]). *)
Definition INV2PI : list Z := [
  0x0000000000000000; 0x28be60db9391054a; 0x7f09d5f47d4d3770; 0x36d8a5664f10e410;
  0x7f9458eaf7aef158; 0x6dc91b8e909374b8; 0x01924bba82746487; 0x3f877ac72c4a69cf;
  0xba208d7d4baed121; 0x3a671c09ad17df90; 0x4e64758e60d4ce7d; 0x272117e2ef7e4a0e;
  0xc7fe25fff7816603; 0xfbcbc462d6829b47; 0xdb4d9fb3c9f2c26d; 0xd3d18fd9a797fa8b;
  0x5d49eeb1faf97c5e; 0xcf41ce7de294a4ba; 0x9afed7ec47e35742; 0x1580cc11bf1edaea].

Definition inv2pi (j : Z) : Z := nth (Z.to_nat j) INV2PI 0.

(** [k as f64] for an [i64] [k], which rounds to nearest, ties to even,
    as [DyadicLog.of_i64]. *)
Definition of_i64 (k : Z) : f64 := binary_normalize 53 1024 _ _ mode_NE k 0 false.

(** The closure [w] of [fn fast_reduce_big_band] at [k] = [be - 1011] and
    [j], where [i] = [k >> 6] and [f] = [k & 63] are [Z.shiftr] and
    [Z.land], [<<] of a [u64] drops the bits above 64, and [INV2PI[i + j]]
    and [INV2PI[i + j + 1]] are [inv2pi], as [k] is at most 1035 and [j] at
    most 2, so that [i + j + 1] is at most 19. *)
Definition big_w (k j : Z) : Z :=
  let i := Z.shiftr k 6 in
  let f := Z.land k 63 in
  Z.lor (Z.shiftl (inv2pi (i + j)) f mod 2^64)
        (Z.shiftr (Z.shiftr (inv2pi (i + j + 1)) 1) (63 - f)).

(** [enum BigRed { Red(i64, f64, f64, f64), Band(i64, i64, u64), No }],
    what [fast_reduce_big_band] finds at an [x]: the reduction [Red n rh
    rl rr] of [fast_reduce_big], or, where [n mod 2048 = 0], [Band n a lo]
    with [n] and the 128 bits [a 2^64 + lo] of the window below those of
    [n], from which [fast_reduce_band_win] reduces [x], or [No]. Each
    [i64] and the [u64] is an integer, as in [fast_reduce_big_band]: [a]
    is the [i64] value, in [-2^63, 2^63), and [lo] the [u64] value, in
    [0, 2^64). [FastTrigBig.v], [FastTrigBandBig.v] and [FastTrigCore.v]
    take it apart. *)
Inductive BigRed : Type := Red (n : Z) (rh rl rr : f64) | Band (n a lo : Z) | No.

(** [fn fast_reduce_big_band(x: f64) -> BigRed], where the [u64] and
    [u128] values are integers, [u64::MAX >> 1] is [2^63 - 1],
    [be.wrapping_sub(1039) > 1007] of the [u64] [be] is [1007 <? (be -
    1039) mod 2^64], which for [be] in [0, 2^11), as here, is [negb
    ((1039 <=? be) && (be <=? 2046))] ([big_range] of [FastTrigBig.v]),
    [(be - 1011) as usize] is [be - 1011], which is in [28, 1035] there,
    [p1 & u128::from(u64::MAX)] and [c as u64] are [mod 2^64], as are
    [wrapping_mul], [wrapping_add], [r2 << 13] and [r1 << 13], [(p1 >> 64)
    as u64] and [(c >> 64) as u64] are [Z.shiftr], as both are below
    2^64, [as i64] of [r2.wrapping_add(1 << 50) >> 51], which is below
    2^13, keeps its value, [as i64] of a [u64] [v] is [v - 2^64] for [v >=
    2^63], [p0 as u64] is [p0 mod 2^64], [a >> 11] of an [i64] is
    [Z.shiftr], which rounds toward -∞ as Rust's does, [as f64] of an
    [i64] and [as i64 as f64] of a [u64] below 2^53 are [of_i64], [(-n) &
    8191] is [Z.land (- n) 8191], [x < 0.0] is [lt x zero],
    [f64::from_bits(U1) + f64::from_bits(U2)] is [add], [rh.abs()] is
    [fabs rh], and each [return] is the value of an [if] whose [else]
    holds the rest. [FastTrigBig.v] proves it through [fast_reduce_big]
    and in [fast_reduce_big_band_fma], and [FastTrigBandBig.v] through
    [fast_reduce_band_big]. [FastTrigCore.v] reads its [Red] and [Band]
    as [Some]s of [fast_reduce_big] and [fast_reduce_band_big], for
    [fast_sin] and the others. *)
Definition fast_reduce_big_band (fma : bool) (x : f64) : BigRed :=
  let b := Z.land (to_bits x) (2^63 - 1) in
  let be := Z.shiftr b 52 in
  if 1007 <? (be - 1039) mod 2^64 then No else
  let m := Z.lor (Z.land b (2^52 - 1)) (2^52) in
  let k := be - 1011 in
  let p1 := m * big_w k 1 in
  let p0 := m * big_w k 2 in
  let c := Z.shiftr p0 64 + p1 mod 2^64 in
  let r1 := c mod 2^64 in
  let r2 := (m * big_w k 0 + Z.shiftr p1 64 + Z.shiftr c 64) mod 2^64 in
  let n := Z.shiftr ((r2 + 2^50) mod 2^64) 51 in
  let a0 := Z.lor (Z.shiftl r2 13 mod 2^64) (Z.shiftr r1 51) in
  let a := if a0 <? 2^63 then a0 else a0 - 2^64 in
  if Z.land n 2047 =? 0 then
    Band n a (Z.lor (Z.shiftl r1 13 mod 2^64) (Z.shiftr (p0 mod 2^64) 51))
  else
  let fh := mul (of_i64 (Z.shiftr a 11)) (from_bits 0x3ca0000000000000) in
  let fl := mul (of_i64 (Z.land (Z.shiftr r1 9) (2^53 - 1))) (from_bits 0x3950000000000000) in
  let '(n, fh, fl) :=
    if lt x zero then (Z.land (- n) 8191, opp fh, opp fl) else (n, fh, fl) in
  let uh := add (from_bits U1) (from_bits U2) in
  let '(rh, rl) := fast_mul fma fh fl uh (from_bits U3) in
  if lt (fabs rh) (from_bits 0x3be0000000000000) then No
  else Red n rh rl (add rh rl).

(** [fn fast_reduce_big(x: f64) -> Option<(i64, f64, f64, f64)>], which is
    [#[cfg(test)]] in Rust: the reduction alone of [fast_reduce_big_band],
    which the tests check, where the [_] of the [match] is the [Band] and
    the [No]. [FastTrigBig.v] proves it: [fast_reduce_big_correct] and
    [fast_reduce_big_fma] are stated of it. [FastTrigCore.v] unfolds it,
    to read a [Red] of [fast_reduce_big_band] as its [Some]. *)
Definition fast_reduce_big (fma : bool) (x : f64) : option (Z * f64 * f64 * f64) :=
  match fast_reduce_big_band fma x with
  | Red n rh rl rr => Some (n, rh, rl, rr)
  | _ => None
  end.

(** [fn fast_reduce_any(x: f64) -> Option<(i64, f64, f64, f64)>] with [fn
    fast_reduce_any_band(x: f64) -> BigRed] inlined into it, both
    [#[cfg(test)]] in Rust: the [Red] that [fast_reduce_any_band] makes of
    a [Some r] of [fast_reduce] is [Some r] again, and its arm
    [fast_reduce_big_band] under the [match] of [fast_reduce_any] is
    [fast_reduce_big]. [FastTrigBig.v] proves it. [FastTrigCore.v] proves
    [fast_sin] and the others through it: a [Some] of [fast_reduce], and a
    [Red] of [fast_reduce_big_band] where [fast_reduce] gives [None], are
    reductions of it. *)
Definition fast_reduce_any (fma : bool) (x : f64) : option (Z * f64 * f64 * f64) :=
  match fast_reduce x with
  | Some r => Some r
  | None => fast_reduce_big fma x
  end.

(** [fn fast_reduce_band_win(n: i64, a: i64, lo: u64, x: f64) -> (i64,
    f64, f64, f64)], the steps of [fast_reduce_band_big] after [lo], from
    the [Band n a lo] of [fast_reduce_big_band] at [x], where [a ^ (a >>
    63)] of an [i64] is [Z.lxor] and [Z.shiftr], which give the same
    integer, at least 0, [leading_zeros()] of it is [leading_zeros 64], [-
    1] of that cannot overflow, as it is at least 1, [a << s] of an [i64]
    is [<<] of its bits [a mod 2^64], which keeps [as i64] of a [u64], [<<]
    of a [u64] drops the bits above 64, [|] of an [i64] and [as i64] of a
    [u64] is [Z.lor] of their bits, [as i64] of a [u64] [v] is [v - 2^64]
    for [v >= 2^63], [t >> 11] of an [i64] is [Z.shiftr], [t & 2047] of
    an [i64] is [Z.land], [as u64] of it keeps its value, [<< 42] of it
    cannot drop a bit, as it is below 2^53, [u64::from(970 - s) << 52] is
    [Z.shiftl], as [s] is at most 63, [as f64] of an [i64] and of a [u64]
    below 2^53 is [of_i64], and the rest is as in [fast_reduce_big_band].
    [FastTrigBandBig.v] proves it through [fast_reduce_band_big], whose
    theorems [FastTrigCore.v] applies to it in [fast_band_big] and
    [fast_tan_band_big]. *)
Definition fast_reduce_band_win (fma : bool) (n a lo : Z) (x : f64) : Z * f64 * f64 * f64 :=
  let s := leading_zeros 64 (Z.lxor a (Z.shiftr a 63)) - 1 in
  let t0 := Z.lor (Z.shiftl (a mod 2^64) s mod 2^64) (Z.shiftr (Z.shiftr lo 1) (63 - s)) in
  let t := if t0 <? 2^63 then t0 else t0 - 2^64 in
  let v := Z.shiftl lo s mod 2^64 in
  let fh := mul (of_i64 (Z.shiftr t 11)) (from_bits (Z.shiftl (970 - s) 52)) in
  let fl := mul (of_i64 (Z.lor (Z.shiftl (Z.land t 2047) 42) (Z.shiftr v 22)))
                (from_bits (Z.shiftl (917 - s) 52)) in
  let '(n, fh, fl) :=
    if lt x zero then (Z.land (- n) 8191, opp fh, opp fl) else (n, fh, fl) in
  let uh := add (from_bits U1) (from_bits U2) in
  let '(rh, rl) := fast_mul fma fh fl uh (from_bits U3) in
  (n, rh, rl, add rh rl).

(** [fn fast_reduce_band_big(x: f64) -> Option<(i64, f64, f64, f64)>],
    which is [#[cfg(test)]] in Rust: [fast_reduce_big_band] and
    [fast_reduce_band_win] composed, which the tests check, where the [_]
    of the [match] is the [Red] and the [No]. [FastTrigBandBig.v] proves
    it: [fast_reduce_band_big_correct] and [fast_reduce_band_big_fma] are
    stated of it. [FastTrigCore.v] unfolds it, to read the
    [fast_reduce_band_win] of a [Band n a lo] of [fast_reduce_big_band] as
    its [Some]. *)
Definition fast_reduce_band_big (fma : bool) (x : f64) : option (Z * f64 * f64 * f64) :=
  match fast_reduce_big_band fma x with
  | Band n a lo => Some (fast_reduce_band_win fma n a lo x)
  | _ => None
  end.

(** [f64::from_bits(r[k])] of [fast_sc], for a row [r] of [SC] read with
    [sc] and [k] from 0 to 3, the only indices that [fast_sc] takes. It
    is total: at any other [k], where Rust would panic, it returns the
    last part. *)
Definition sc_at (r : f64 * f64 * f64 * f64) (k : Z) : f64 :=
  let '(a, b, c, d) := r in
  if k =? 0 then a else if k =? 1 then b else if k =? 2 then c else d.

(** [fn fast_sc(i: i64) -> (f64, f64, f64, f64)], where [i > 1024] is
    [1024 <? i], the row [&SC[(2048 - i) as usize]] or [&SC[i as usize]]
    read with [sc] is [r], and [f64::from_bits(r[k])] is [sc_at r k]. As
    [k] is 0 or 2, the indices [k], [k + 1], [2 - k] and [3 - k] are from
    0 to 3. It takes [fma] as the other steps do and does not read it, as
    it has no product, which [FastTrigSC.fast_sc_fma] states.
    [FastTrigSC.v] proves it. *)
Definition fast_sc (fma : bool) (i : Z) : f64 * f64 * f64 * f64 :=
  let r := if 1024 <? i then sc SC (2048 - i) else sc SC i in
  let k := if 1024 <? i then 2 else 0 in
  (sc_at r k, sc_at r (k + 1), sc_at r (2 - k), sc_at r (3 - k)).

(** [fn fast_eval(sh: f64, sl: f64, ch: f64, cl: f64, rh: f64, rl: f64,
    rr: f64) -> (f64, f64)], where [0.5] is [half]. [FastTrigEval.v]
    proves it. *)
Definition fast_eval (fma : bool) (sh sl ch cl rh rl rr : f64) : f64 * f64 :=
  let a := mul ch rh in
  let ae := add (Generic.two_prod_err fma ch rh a) (add (mul ch rl) (mul cl rr)) in
  let z := mul rr rr in
  let cm := mul z (sub (mul z (from_bits C4)) half) in
  let s3 := mul (mul rr z) (sub (mul z (from_bits S5)) (from_bits S3)) in
  let '(h, t) := Fast.fast_two_sum sh a in
  let l := add t (add (add (add sl ae) (mul sh cm)) (mul ch s3)) in
  Fast.fast_two_sum h l.

(** [fn fast_sin0(x: f64) -> (f64, f64)] and [fn fast_cos0(x: f64) ->
    (f64, f64)], where [1.0] is [Fast.one]. [FastTrigEval.v] proves
    them. *)
Definition fast_sin0 (x : f64) : f64 * f64 :=
  let z := mul x x in
  Fast.fast_two_sum x (mul (mul x z) (sub (mul z (from_bits S5)) (from_bits S3))).

Definition fast_cos0 (x : f64) : f64 * f64 :=
  let z := mul x x in
  Fast.fast_two_sum Fast.one (mul z (sub (mul z (from_bits C4)) half)).

(** [fn fast_band_reduce(n: i64, rh: f64, rl: f64) -> (f64, f64, f64)],
    where [n as f64] is [of_i64 n] and [-rl] is [opp rl].
    [FastTrigBandRed.v] proves it. *)
Definition fast_band_reduce (fma : bool) (n : Z) (rh rl : f64) : f64 * f64 * f64 :=
  let kf := of_i64 n in
  let pl := Generic.two_prod_err fma kf (from_bits U3) (opp rl) in
  let '(s, e) := Fast.two_sum rh rl in
  let t := sub e (add pl (mul kf (from_bits U4))) in
  (s, t, add s t).

(** [fn fast_band_sin(rh: f64, rl: f64, rr: f64) -> (f64, f64)] and [fn
    fast_band_eval(q: i64, rh: f64, rl: f64, rr: f64) -> (f64, f64)],
    where [q & 1] and [q & 2] are [Z.land], as in [fast_quad].
    [FastTrigBandEval.v] proves them. *)
Definition fast_band_sin (rh rl rr : f64) : f64 * f64 :=
  let z := mul rr rr in
  Fast.fast_two_sum rh (add rl (mul (mul rr z) (sub (mul z (from_bits S5)) (from_bits S3)))).

Definition fast_band_eval (q : Z) (rh rl rr : f64) : f64 * f64 :=
  let '(h, l) := if Z.land q 1 =? 0 then fast_band_sin rh rl rr else fast_cos0 rr in
  if Z.land q 2 =? 0 then (h, l) else (opp h, opp l).

(** [fn fast_band(n: i64, s: i64, rh: f64, rl: f64) -> (f64, f64)] and [fn
    fast_band_big(n: i64, a: i64, lo: u64, x: f64, s: i64) -> (f64, f64)],
    where [n >> 11] is [Z.shiftr], as in [fast_quad]. Each calls its body,
    [fast_band_body] or [fast_band_big_body], which these transcribe, or,
    in a build with [cfg(fushimi_kernel_dispatch)] and with [FMA] false,
    [fast_band_dekker] or [fast_band_big_dekker], which call that body
    with [false]. [FastTrigCore.v] proves them, with [fast_sin] and the
    others. *)
Definition fast_band (fma : bool) (n s : Z) (rh rl : f64) : f64 * f64 :=
  let '(rh, rl, rr) := fast_band_reduce fma n rh rl in
  fast_band_eval (Z.shiftr n 11 + s) rh rl rr.

Definition fast_band_big (fma : bool) (n a lo : Z) (x : f64) (s : Z) : f64 * f64 :=
  let '(n, rh, rl, rr) := fast_reduce_band_win fma n a lo x in
  fast_band_eval (Z.shiftr n 11 + s) rh rl rr.

(** [fn fast_quad(n: i64, s: i64, rh: f64, rl: f64, rr: f64) ->
    Option<(f64, f64)>], where [n & 2047], [n >> 11], [q & 1] and [q & 2]
    are [Z.land] and [Z.shiftr] of the integers, which agree with Rust's
    on negative [n], [(n >> 11) + s] cannot overflow, as [|n| < 2^27], and
    [rh == 0.0] is [eq rh zero], true for both zeros. *)
Definition fast_quad (fma : bool) (n s : Z) (rh rl rr : f64) : option (f64 * f64) :=
  let i := Z.land n 2047 in
  if i =? 0 then Some (fast_band fma n s rh rl)
  else if eq rh zero then None
  else
    let q := Z.shiftr n 11 + s in
    let '(sh, sl, ch, cl) := fast_sc fma i in
    let '(h, l) :=
      if Z.land q 1 =? 0 then fast_eval fma sh sl ch cl rh rl rr
      else fast_eval fma ch cl sh sl (opp rh) (opp rl) (opp rr) in
    Some (if Z.land q 2 =? 0 then (h, l) else (opp h, opp l)).

(** [fn fast_sin(x: f64) -> Option<(f64, f64)>] and [fn fast_cos(t: f64) ->
    Option<(f64, f64)>], where the [match] that gives [(n, rh, rl, rr)] to
    [fast_quad] is a [match] whose arms are its [return]s and [fast_quad]
    of the reduction, and the arm [Some((0, ..))], ahead of [Some(r)], is
    [n =? 0] in the arm [Some (n, rh, rl, rr)]. [FastTrigCore.v] proves
    them. *)
Definition fast_sin (fma : bool) (x : f64) : option (f64 * f64) :=
  match fast_reduce x with
  | Some (n, rh, rl, rr) => if n =? 0 then Some (fast_sin0 x) else fast_quad fma n 0 rh rl rr
  | None =>
    match fast_reduce_big_band fma x with
    | Red n rh rl rr => fast_quad fma n 0 rh rl rr
    | Band n a lo => Some (fast_band_big fma n a lo x 0)
    | No => None
    end
  end.

Definition fast_cos (fma : bool) (t : f64) : option (f64 * f64) :=
  match fast_reduce t with
  | Some (n, rh, rl, rr) => if n =? 0 then Some (fast_cos0 t) else fast_quad fma n 1 rh rl rr
  | None =>
    match fast_reduce_big_band fma t with
    | Red n rh rl rr => fast_quad fma n 1 rh rl rr
    | Band n a lo => Some (fast_band_big fma n a lo t 1)
    | No => None
    end
  end.

(** [fn fast_div(nh: f64, nl: f64, dh: f64, dl: f64) -> (f64, f64)].
    [FastTrigDiv.v] proves it. *)
Definition fast_div (fma : bool) (nh nl dh dl : f64) : f64 * f64 :=
  let qh := div nh dh in
  let p := mul qh dh in
  let pe := Generic.two_prod_err fma qh dh p in
  Fast.fast_two_sum qh (div (add (sub (sub nh p) pe) (sub nl (mul qh dl))) dh).

(** [fn fast_band_tan(n: i64, rh: f64, rl: f64, rr: f64) -> (f64, f64)],
    where [n & 2048] is [Z.land n 2048]. [FastTrigBandEval.v] proves
    it. *)
Definition fast_band_tan (fma : bool) (n : Z) (rh rl rr : f64) : f64 * f64 :=
  let '(sh, sl) := fast_band_sin rh rl rr in
  let '(ch, cl) := fast_cos0 rr in
  if Z.land n 2048 =? 0 then fast_div fma sh sl ch cl
  else let '(h, l) := fast_div fma ch cl sh sl in (opp h, opp l).

(** [fn fast_tan_band(n: i64, rh: f64, rl: f64) -> (f64, f64)] and [fn
    fast_tan_band_big(n: i64, a: i64, lo: u64, x: f64) -> (f64, f64)].
    Each calls its body, [fast_tan_band_body] or [fast_tan_band_big_body],
    or its copy without an FMA, as [fast_band] does. [FastTrigCore.v]
    proves them, with [fast_tan]. *)
Definition fast_tan_band (fma : bool) (n : Z) (rh rl : f64) : f64 * f64 :=
  let '(rh, rl, rr) := fast_band_reduce fma n rh rl in
  fast_band_tan fma n rh rl rr.

Definition fast_tan_band_big (fma : bool) (n a lo : Z) (x : f64) : f64 * f64 :=
  let '(n, rh, rl, rr) := fast_reduce_band_win fma n a lo x in
  fast_band_tan fma n rh rl rr.

(** [fn fast_tan(x: f64) -> Option<(f64, f64)>], where the [match] is as
    in [fast_sin], the steps after it, which Rust writes once, are [quad]
    of the [(n, rh, rl, rr)] that it gives, [n & 2048] is [Z.land n 2048],
    and the rest is as in [fast_quad]. [FastTrigCore.v] proves it. *)
Definition fast_tan (fma : bool) (x : f64) : option (f64 * f64) :=
  let quad (n : Z) (rh rl rr : f64) :=
    let i := Z.land n 2047 in
    if i =? 0 then Some (fast_tan_band fma n rh rl)
    else if eq rh zero then None
    else
      let '(sh, sl, ch, cl) := fast_sc fma i in
      let '(s0, s1) := fast_eval fma sh sl ch cl rh rl rr in
      let '(c0, c1) := fast_eval fma ch cl sh sl (opp rh) (opp rl) (opp rr) in
      Some (if Z.land n 2048 =? 0 then fast_div fma s0 s1 c0 c1
            else let '(h, l) := fast_div fma c0 c1 s0 s1 in (opp h, opp l)) in
  match fast_reduce x with
  | Some (n, rh, rl, rr) =>
    if n =? 0 then
      let '(sh, sl) := fast_sin0 x in
      let '(ch, cl) := fast_cos0 x in
      Some (fast_div fma sh sl ch cl)
    else quad n rh rl rr
  | None =>
    match fast_reduce_big_band fma x with
    | Red n rh rl rr => quad n rh rl rr
    | Band n a lo => Some (fast_tan_band_big fma n a lo x)
    | No => None
    end
  end.

(** [fn fast_unscale(h: f64, l: f64) -> (f64, f64, i64)], where
    [((h.to_bits() >> 52) & 0x7ff) as i64] is [Z.land (Z.shiftr (to_bits
    h) 52) 0x7ff], [(1023 - e) as u64] is [(1023 - e) mod 2^64], and [<<
    52] drops the bits above 64, as in [Fast.scale]. *)
Definition fast_unscale (h l : f64) : f64 * f64 * Z :=
  let e := Z.land (Z.shiftr (to_bits h) 52) 0x7ff - 1023 in
  let s := from_bits (Z.shiftl ((1023 - e) mod 2^64) 52 mod 2^64) in
  (mul h s, mul l s, e).

(** [fn fast_round_dir(h: f64, l: f64, up: bool) -> Option<f64>], [fn
    fast_round_dir_branch(h: f64, l: f64, up: bool) -> Option<f64>] and
    [fn fast_round_near(h: f64, l: f64) -> Option<f64>]. [FastTrigRound.v]
    proves them. *)
Definition fast_round_dir (h l : f64) (up : bool) : option f64 :=
  let '(h, l, e) := fast_unscale h l in Fast.round_dir_signed h l e up.

Definition fast_round_dir_branch (h l : f64) (up : bool) : option f64 :=
  let '(h, l, e) := fast_unscale h l in Fast.round_dir_signed_branch h l e up.

Definition fast_round_near (h l : f64) : option f64 :=
  let '(h, l, e) := fast_unscale h l in Fast.round_near_signed_branch h l e.

(** [fn fast_one_dir(h: f64, up: bool) -> Option<f64>], which follows
    [fn fast_cos_dir] in Rust, where [h.abs() != 1.0] is [negb (eq (fabs
    h) Fast.one)], the literal [-1.0] is [DyadicExp.m_one], [up != (h <
    0.0)] is [xorb up (lt h zero)] and [-v] is [opp v]. [FastTrigOne.v]
    proves it. *)
Definition fast_one_dir (h : f64) (up : bool) : option f64 :=
  if negb (eq (fabs h) Fast.one) then None
  else
    let v := DyadicExp.near_one DyadicExp.m_one (xorb up (lt h zero)) in
    Some (if lt h zero then opp v else v).

(** [fn fast_sin_dir(x: f64, up: bool) -> Option<f64>], the same for [cos]
    (of [t]) and [tan], and [fn fast_sin_near(x: f64) -> Option<f64>] and
    the others, where [o.or_else(|| p)] is [match o with Some v => Some v
    | None => p end]. [FastTrig.v] proves them. *)
Definition fast_sin_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_sin fma x with
  | Some (h, l) =>
    match fast_round_dir_branch h l up with Some v => Some v | None => fast_one_dir h up end
  | None => None
  end.
Definition fast_cos_dir (fma : bool) (t : f64) (up : bool) : option f64 :=
  match fast_cos fma t with
  | Some (h, l) =>
    match fast_round_dir h l up with Some v => Some v | None => fast_one_dir h up end
  | None => None
  end.
Definition fast_tan_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_tan fma x with Some (h, l) => fast_round_dir h l up | None => None end.
Definition fast_sin_near (fma : bool) (x : f64) : option f64 :=
  match fast_sin fma x with Some (h, l) => fast_round_near h l | None => None end.
Definition fast_cos_near (fma : bool) (t : f64) : option f64 :=
  match fast_cos fma t with Some (h, l) => fast_round_near h l | None => None end.
Definition fast_tan_near (fma : bool) (x : f64) : option f64 :=
  match fast_tan fma x with Some (h, l) => fast_round_near h l | None => None end.

(** The functions of the file with [ziv] a parameter: [sin_dir_with ziv] is
    [sin] with [ziv] for [Dyadic.ziv], and [sin_dir] after the section is
    [sin_dir_with Dyadic.ziv]. The proofs also apply them to a [ziv] that
    returns only where a rounding test passes ([DyDriver.ziv_strict]).

    [sin], [cos] and [tan] try the fast path after their rules and before
    [ziv], and their forms rounded to nearest before [ziv_near]. The fast
    path takes [FMA] as an argument, which the entries of the file pick as
    in [DyadicExp] (the section [Driver]), and the functions below pass
    [false]: [FastTrig.fast_sin_dir_fma] and the
    others show that [true] gives the same result at every argument that
    reaches it. *)
Section Driver.
Variable ziv : (nat -> option Dyadic.encl) -> bool -> nat -> option f64.

(** [pub(crate) fn sin(x: f64, up: bool) -> f64], which calls
    [sin_dir::<true>(x)] if [up] and [sin_dir::<false>(x)] otherwise: this
    is the body of [fn sin_dir<const UP: bool>(x: f64) -> f64] with [up]
    for [UP], where [f64::NAN] is [B754_nan], [x.abs()] is [fabs x], and,
    of an [Option<f64>] [o], [o.or_else(|| p)] is [match o with Some v =>
    Some v | None => p end] and [o.unwrap_or_else(|| e)] is [match o with
    Some v => Some v | None => e end]. In a build with
    [cfg(fushimi_kernel_dispatch)], the body ends in an [if let] chain
    instead, which is the same [match]. *)
Definition sin_dir_with (x : f64) (up : bool) : option f64 :=
  if negb (is_finite x) then Some B754_nan
  else if lt (fabs x) DyadicExp.tiny_hyp then Some (DyadicExp.toward_zero x up)
  else match sin_small x up with
       | Some v => Some v
       | None =>
         match fast_sin_dir false x up with Some r => Some r | None => ziv (ev_sin x) up 1 end
       end.

(** [pub(crate) fn cos(x: f64, up: bool) -> f64], with [cos_dir] as
    [sin_dir] in [sin], where [-t] is [opp t], and the rest is as in
    [sin]. *)
Definition cos_dir_with (x : f64) (up : bool) : option f64 :=
  let t := fabs x in
  if negb (is_finite t) then Some B754_nan
  else if lt t DyadicExp.tiny_hyp then Some (DyadicExp.near_one (opp t) up)
  else match cos_small t up with
       | Some v => Some v
       | None =>
         match fast_cos_dir false t up with Some r => Some r | None => ziv (ev_cos t) up 1 end
       end.

(** [pub(crate) fn tan(x: f64, up: bool) -> f64], with [tan_dir] as
    [sin_dir] in [sin], and the rest as in [sin]. The body is an [if let]
    chain in every build, which calls
    [fn tan_dir_fast<const FMA: bool, const UP: bool>(x: f64) -> f64]
    where [tan_small] declines x, and the inner [match] is the body of
    [tan_dir_fast]. *)
Definition tan_dir_with (x : f64) (up : bool) : option f64 :=
  if negb (is_finite x) then Some B754_nan
  else if lt (fabs x) DyadicExp.tiny_hyp then Some (DyadicExp.away x up)
  else match tan_small x up with
       | Some v => Some v
       | None =>
         match fast_tan_dir false x up with Some r => Some r | None => ziv (ev_tan x) up 1 end
       end.

End Driver.

Definition sin_dir := sin_dir_with Dyadic.ziv.
Definition cos_dir := cos_dir_with Dyadic.ziv.
Definition tan_dir := tan_dir_with Dyadic.ziv.

(** The functions of the file rounded to nearest, with [ziv_near] a
    parameter, as in [DyadicExp]. [DyTrigNear.v] proves them. *)
Section DriverNear.
Variable ziv_near : (nat -> option Dyadic.encl) -> nat -> option f64.

(** [pub(crate) fn sin_near(x: f64) -> f64], as [sin_dir_with]. *)
Definition sin_near_with (x : f64) : option f64 :=
  if negb (is_finite x) then Some B754_nan
  else if lt (fabs x) DyadicExp.tiny_near then Some x
  else match fast_sin_near false x with Some r => Some r | None => ziv_near (ev_sin x) 1 end.

(** [pub(crate) fn cos_near(x: f64) -> f64] *)
Definition cos_near_with (x : f64) : option f64 :=
  let t := fabs x in
  if negb (is_finite t) then Some B754_nan
  else if lt t DyadicExp.tiny_near then Some DyadicExp.one
  else match fast_cos_near false t with Some r => Some r | None => ziv_near (ev_cos t) 1 end.

(** [pub(crate) fn tan_near(x: f64) -> f64] *)
Definition tan_near_with (x : f64) : option f64 :=
  if negb (is_finite x) then Some B754_nan
  else if lt (fabs x) DyadicExp.tiny_near then Some x
  else match fast_tan_near false x with Some r => Some r | None => ziv_near (ev_tan x) 1 end.

End DriverNear.

Definition sin_near := sin_near_with Dyadic.ziv_near.
Definition cos_near := cos_near_with Dyadic.ziv_near.
Definition tan_near := tan_near_with Dyadic.ziv_near.

End DyadicTrig.

(** ** The powers of the dyadic kernel

    The functions of [src/dyadic/pow.rs]: [pow_dir x y up] is [pow(x, y,
    up)], and [pown_dir x k up] is [pown(x, n, up)] for [k = n], with
    [None] where the Rust function panics: an [assert!] of this file or
    any operation of the kernel that panics. The [Eval]s are the
    functions [ev_pow x y] and [ev_pown x k] of a level [n]. The
    constants and functions of [src/dyadic/exp.rs] that they use are
    those of [DyadicExp], as are the literals [1.0] and [-1.0],
    [reduce] is that of [DyadicLog], and [ln2] that of [DyadicConsts].
    [DyPowCore.v], [DyPown.v] and [DyPow.v] prove them, with the rules
    before the loop proved in [DyPowRules.v] and [exact] in
    [DyPowExact.v], which builds on the integers of [DyPowArith.v], and
    [DyPoint.v] makes a [point] of them with [DyDriver.ziv_strict] for
    [ziv] (the section [Driver] below). *)
Module DyadicPow.

(** [POWN_START_BITS]. No proof depends on it. *)
Definition pown_start_bits : Z := 9.

(** [k as f64] for an [i64] [k], which rounds to nearest, ties to even,
    as [of_u64], and [f64::from(n)] for an [i32] [n], which is exact. *)
Definition of_i64 (k : Z) : f64 := binary_normalize 53 1024 _ _ mode_NE k 0 false.

(** [c as u64], which saturates, and is 0 for NaN. *)
Definition to_u64 (c : f64) : Z :=
  match c with
  | B754_infinity s => if s then 0 else 2 ^ 64 - 1
  | _ => Z.max 0 (Z.min (2 ^ 64 - 1) (Btrunc c))
  end.

(** [c as i32], which saturates, and is 0 for NaN. *)
Definition to_i32 (c : f64) : Z :=
  match c with
  | B754_infinity s => if s then - 2 ^ 31 else 2 ^ 31 - 1
  | _ => Z.max (- 2 ^ 31) (Z.min (2 ^ 31 - 1) (Btrunc c))
  end.

(** [pub(super) fn odd_parts(x: f64) -> (u64, i64)], where [m >> z] is
    [Z.shiftr], as [z < 64] for the nonzero [x] that its callers pass, and
    [e + z] is computed without a check. *)
Definition odd_parts (x : f64) : Z * Z :=
  let bits := to_bits x in
  let be := Z.land (Z.shiftr bits 52) 0x7ff in
  let f := Z.land bits (Z.shiftl 1 52 - 1) in
  let '(m, e) := if be =? 0 then (f, -1074) else (Z.lor f (Z.shiftl 1 52), be - 1075) in
  let z := trailing_zeros 64 m in
  (Z.shiftr m z, e + z).

(** [fn expo(x: f64) -> i64], where the sums are computed without a
    check. *)
Definition expo (x : f64) : Z :=
  let be := Z.land (Z.shiftr (to_bits x) 52) 0x7ff in
  if be =? 0 then let '(m, e) := odd_parts x in e + 63 - leading_zeros 64 m
  else be - 1023.

(** [fn ilog2(v: i64) -> i64], where [v as u64] is [v mod 2 ^ 64]. *)
Definition ilog2 (v : Z) : Z := 63 - leading_zeros 64 (v mod 2 ^ 64).

(** [fn ln_expo(x: f64) -> i64], where [-g - 1] and the differences are
    computed without a check. *)
Definition ln_expo (x : f64) : Z :=
  let g := expo x in
  if 1 <=? g then ilog2 g - 1
  else if g <=? -2 then ilog2 (- g - 1) - 1
  else expo (sub x DyadicExp.one) - 1.

(** [fn is_odd_integer(y: f64) -> bool] *)
Definition is_odd_integer (y : f64) : bool :=
  negb (eq y zero) && (snd (odd_parts y) =? 0).

(** [fn maybe_exact(x: f64, y: f64) -> bool], where [y.to_bits() as u32]
    is [to_bits y mod 2 ^ 32], the difference of [u32]s in [b] is the
    difference in [Z], as bit 52 is set, so that [trailing_zeros] is at
    most 52, [f64::from(b)] is [of_i64 b], and
    [(0.0..53.0).contains(&t)] is [le zero t && lt t (of_i64 53)].
    [DyPowMaybe.v] proves that it is true at a normal [x > 0] other than 1
    and a finite [y] other than 0 where [exact] returns an [f64]
    ([maybe_exact_complete]). *)
Definition maybe_exact (x y : f64) : bool :=
  if negb (to_bits y mod 2 ^ 32 =? 0) then false else
  let b := 52 - trailing_zeros 64 (Z.lor (to_bits x) (Z.shiftl 1 52)) in
  let t := mul (of_i64 b) y in
  le zero t && lt t (of_i64 53).

(** [f64::MIN_POSITIVE], 2 ^ -1022, the least positive normal [f64]. *)
Definition min_normal : f64 := from_bits 0x0010000000000000.

(** The loop of [fn small_power(r: u64, p: u64) -> Option<u64>], run [p]
    times, where [t as u64] is [t], as [t < 2 ^ 53] there. *)
Fixpoint small_power_loop (fuel : nat) (r q : Z) : option Z :=
  match fuel with
  | O => Some q
  | S f => let t := q * r in if 2 ^ 53 <=? t then None else small_power_loop f r t
  end.

(** [fn small_power(r: u64, p: u64) -> Option<u64>] *)
Definition small_power (r p : Z) : option Z := small_power_loop (Z.to_nat p) r 1.

(** [fn small_power_near(r: u64, p: u64) -> Option<u64>] and its loop,
    as [small_power] with the bound 2 ^ 54. *)
Fixpoint small_power_near_loop (fuel : nat) (r q : Z) : option Z :=
  match fuel with
  | O => Some q
  | S f => let t := q * r in if 2 ^ 54 <=? t then None else small_power_near_loop f r t
  end.

Definition small_power_near (r p : Z) : option Z := small_power_near_loop (Z.to_nat p) r 1.

(** The loop of [fn exact], run [k] times, where [mx as i64 as f64] is
    [of_i64 mx], as [mx < 2 ^ 53] there, [as i64] of an [f64] is
    [DyadicExp.to_i64], [as u64] of an [i64] is [mod 2 ^ 64], [ex % 2] is
    [Z.rem], [ex /= 2] is [Z.quot], and [s * s], which stays below
    2 ^ 54, is computed without a check. *)
Fixpoint roots_loop (fuel : nat) (mx ex : Z) : option (Z * Z) :=
  match fuel with
  | O => Some (mx, ex)
  | S f =>
      let s := DyadicExp.to_i64 (fsqrt (of_i64 mx)) mod 2 ^ 64 in
      if negb (Z.rem ex 2 =? 0) || negb (s * s =? mx) then None
      else roots_loop f s (Z.quot ex 2)
  end.

(** [fn exact(x: f64, y: f64) -> Option<f64>], with [Some None] where it
    returns [None], and [None] where it panics. [my << ey] stays below
    2 ^ 64, the [i128] products and sums are computed without a check,
    [q as f64] is [of_u64 q], and [e as i64], after the check of [e], is
    [e]. *)
Definition exact (x y : f64) : option (option f64) :=
  let '(mx, ex) := odd_parts x in
  let '(my, ey) := odd_parts y in
  if 11 <? ey then Some None else
  let '(p, k) := if 0 <=? ey then (Z.shiftl my ey, 0) else (my, - ey) in
  match roots_loop (Z.to_nat k) mx ex with
  | None => Some None
  | Some (mr, er) =>
      match (if mr =? 1 then Some 1 else if lt y zero then None else small_power mr p) with
      | None => Some None
      | Some q =>
          let e := if lt y zero then - (er * p) else er * p in
          if (e <? -1074) || (1023 <? e + (63 - leading_zeros 64 q)) then Some None else
          let* d := Dyadic.from_f64 1 (of_u64 q) in
          let* d' := Dyadic.shl 1 d e in
          let* v := Dyadic.to_f64 1 d' false in
          Some (Some v)
      end
  end.

(** [fn exact_near(x: f64, y: f64) -> Option<f64>], as [exact], where
    [round] is [Dyadic.round], and [e as i64], after the check of [e], is
    [e]. [DyPowNearExact.v] proves it. *)
Definition exact_near (x y : f64) : option (option f64) :=
  let '(mx, ex) := odd_parts x in
  let '(my, ey) := odd_parts y in
  if 11 <? ey then Some None else
  let '(p, k) := if 0 <=? ey then (Z.shiftl my ey, 0) else (my, - ey) in
  match roots_loop (Z.to_nat k) mx ex with
  | None => Some None
  | Some (mr, er) =>
      match (if mr =? 1 then Some 1 else if lt y zero then None else small_power_near mr p) with
      | None => Some None
      | Some q =>
          let e := if lt y zero then - (er * p) else er * p in
          if (e <? -1075) || (1023 <? e + (63 - leading_zeros 64 q)) then Some None else
          let* d := Dyadic.round 1 false (q :: nil) e false false in
          let* v := Dyadic.to_f64_near 1 d in
          Some (Some v)
      end
  end.

(** [fn to_k(c: f64) -> i64] of this file, where the [assert!] is
    [None]. *)
Definition to_k (c : f64) : option Z :=
  let k := DyadicExp.to_i64 c in
  if Z.abs k <=? 2 ^ 14 then Some k else None.

(** The [eval::<N>()] of [Pow(x, y)], where [e as f64] and [k as f64]
    are [of_i64], and [LOG2_E] is [DyadicExp.log2_e]. *)
Definition ev_pow (x y : f64) (n : nat) : option Dyadic.encl :=
  let* d := Dyadic.from_f64 n x in
  let* (e, a, less) := DyadicLog.reduce n d in
  let* ah := Dyadic.to_f64 n (Dyadic.en_hi a) true in
  let r := mul ah DyadicExp.log2_e in
  let c := mul y (add (of_i64 e) (if less then opp r else r)) in
  let* k := to_k (fceil c) in
  let* (h, l) := DyadicConsts.ln2 n in
  let* pk := Dyadic.encl_point n (of_i64 k) in
  let* py := Dyadic.encl_point n y in
  let* ye := DyadicExp.mul_int n py e in
  let* z := Dyadic.encl_sub n pk ye in
  let* hl := Dyadic.encl_add n {| Dyadic.en_lo := h; Dyadic.en_hi := h |} l in
  let* zl := Dyadic.encl_mul n z hl in
  let* ya := DyadicExp.mul_f64 n a y in
  let* w := if less then Dyadic.encl_add n zl ya else Dyadic.encl_sub n zl ya in
  DyadicExp.scaled n w k h l.

(** [fn pow_t(x: f64, y: f64) -> (f64, f64)], where [fma] is [FMA].
    [FastPowMul.v] bounds it. *)
Definition pow_t (fma : bool) (x y : f64) : f64 * f64 :=
  let '(lh, ll) := DyadicLog.ln_acc fma x in
  let th := mul y lh in
  (th, add (Generic.two_prod_err fma y lh th) (mul y ll)).

(** [T_OVER] and [T_UNDER]: 709.7828 and -746. [FastPowRules.v] proves
    the rules on them. *)
Definition t_over : f64 := from_bits 0x40862e432ca57a78.
Definition t_under : f64 := from_bits 0xc087500000000000.

(** [fn fast_pow_wide_dir(th: f64, tl: f64, up: bool) -> Option<f64>] and
    [fn fast_pow_wide_near(th: f64, tl: f64) -> Option<f64>], where [?]
    is a [match] and [f64::INFINITY] and [0.0] are [infinity] and [zero].
    [FastPow.v] proves them as part of [fast_pow_dir] and [fast_pow_near]. *)
Definition fast_pow_wide_dir (fma : bool) (th tl : f64) (up : bool) : option f64 :=
  if ge th t_over then Some (DyadicExp.overflow up)
  else if le th t_under then Some (DyadicExp.underflow up)
  else
    match DyadicExp.fast_exp_edge fma th tl with
    | Some (h, l, e) => Fast.round_dir_wide_err h l e DyadicExp.err67 up
    | None => None
    end.

Definition fast_pow_wide_near (fma : bool) (th tl : f64) : option f64 :=
  if ge th t_over then Some infinity
  else if le th t_under then Some zero
  else
    match DyadicExp.fast_exp_edge fma th tl with
    | Some (h, l, e) => Fast.round_near_wide_err h l e DyadicExp.err67
    | None => None
    end.

(** [fn fast_pow_dir(x: f64, y: f64, up: bool) -> Option<f64>] and [fn
    fast_pow_near(x: f64, y: f64) -> Option<f64>]. [FastPow.v] proves
    them. *)
Definition fast_pow_dir (fma : bool) (x y : f64) (up : bool) : option f64 :=
  let '(th, tl) := pow_t fma x y in
  match DyadicExp.fast_exp fma th tl with
  | Some (h, l, e) => Fast.round_dir_err h l e DyadicExp.err67 up
  | None => fast_pow_wide_dir fma th tl up
  end.

Definition fast_pow_near (fma : bool) (x y : f64) : option f64 :=
  let '(th, tl) := pow_t fma x y in
  match DyadicExp.fast_exp fma th tl with
  | Some (h, l, e) => Fast.round_near_err h l e DyadicExp.err67
  | None => fast_pow_wide_near fma th tl
  end.

(** [fn fast_pow_dir_call<const UP: bool>(x: f64, y: f64) -> Option<f64>],
    with [up] for [UP], and [fn fast_pow_near_call(x: f64, y: f64) ->
    Option<f64>], which [pow] and [pow_near] call: entries that
    [level_entry!] defines from the bodies [fast_pow_dir_call_with], which
    is [fast_pow_dir(x, y, UP)], and [fast_pow_near] (see the section
    [Driver]), behind [#[inline(never)]], where [fast_pow_dir] and
    [fast_pow_near] are [#[inline(always)]], so that [pown_pos] and
    [pown_pos_near] inline the fast path and [pow] and [pow_near] call it,
    and [fma] is the [FMA] with which the entry runs its body. [Model.v]
    has no attributes. [DyPow.v] and [DyPowNear.v] use them. *)
Definition fast_pow_dir_call (fma : bool) (x y : f64) (up : bool) : option f64 :=
  fast_pow_dir fma x y up.

Definition fast_pow_near_call (fma : bool) (x y : f64) : option f64 :=
  fast_pow_near fma x y.

(** The accurate phase of [src/dyadic/pow/acc.rs], which [pow_dir] and
    [pow_near] try after the fast path and [exact], and before [ziv], at a
    [y] that is not an integer of [i32]. Its tables [ACC_R], [ACC_G],
    [ACC_LN], [EXP_HI] and [EXP_LO] of [src/dyadic/pow/tables.rs] are in
    [ModelPowTable.v], which the test [acc_table_in_rocq] of
    [src/dyadic/pow/tests/acc.rs] checks against [tables.rs], and a table
    read at [i] is [nth (Z.to_nat i) T 0], where [i] is in bounds. The
    [u64]s, [u128]s, [i64]s and [i128]s are [Z]s: the conversions that
    cannot change a value ([u128::from], [i128::from] and [i64::from] of an
    integer, [as usize] of [(k >> 6) & 63] and [k & 63], [(tl >> 64) as
    i64], the [as i64] of the product shifted by 101, and [wl as u128] and
    [wh as u128] after their check) are left out, [unsigned_abs] is
    [Z.abs], [u128::from(b)] of a [bool] [b] is [if b then 1 else 0], [!=]
    of two [bool]s is [xorb], [?] is [let*], and the operations that cannot
    overflow are computed without a check. [AccPowArith.v], [AccPowTables.v],
    [AccPowLn.v], [AccPowExp.v] and [AccPow.v] prove them. *)
Definition ACC_R : list Z := ModelPowTable.ACC_R.
Definition ACC_G : list Z := ModelPowTable.ACC_G.
Definition ACC_LN : list Z := ModelPowTable.ACC_LN.
Definition EXP_HI : list Z := ModelPowTable.EXP_HI.
Definition EXP_LO : list Z := ModelPowTable.EXP_LO.

Definition acc_r (i : Z) : Z := nth (Z.to_nat i) ACC_R 0.
Definition acc_g (i : Z) : Z := nth (Z.to_nat i) ACC_G 0.
Definition acc_ln (i : Z) : Z := nth (Z.to_nat i) ACC_LN 0.
Definition exp_hi (j : Z) : Z := nth (Z.to_nat j) EXP_HI 0.
Definition exp_lo (j : Z) : Z := nth (Z.to_nat j) EXP_LO 0.

(** [FRAC] of [acc.rs]. *)
Definition FRAC : Z := 2 ^ 52 - 1.

(** [LOG_C[j]] and [EXP_D[j]], which [const] blocks compute:
    [(1 << 127) / (j as u128 + 1)], and [1 << 127] for [j] 0 and 1 and
    [EXP_D[j - 1] / j as u128] from [j = 2] on. *)
Definition log_c (j : nat) : Z := 2 ^ 127 / (Z.of_nat j + 1).

Fixpoint exp_d (j : nat) : Z :=
  match j with
  | O => 2 ^ 127
  | S k => match k with O => 2 ^ 127 | _ => exp_d k / Z.of_nat j end
  end.

(** [LN2] and [INV_LN2] of [acc.rs]. *)
Definition LN2 : Z := 0xb17217f7d1cf79abc9e3b39803f2f6af.
Definition INV_LN2 : Z := 0x5c551d94ae0bf85e.

(** The loop [for &c in LOG_C[..13].iter().rev()] of [acc_t], run [n]
    times from [LOG_C[n - 1]] down, with [z > 0] as [pos]. *)
Fixpoint log_q (n : nat) (pos : bool) (a ql qh : Z) : Z * Z :=
  match n with
  | O => (ql, qh)
  | S j =>
      let c := log_c j in
      let '(l, h) :=
        if pos then (c - Wide.mul_up a qh 63, c + 1 - Wide.mul_dn a ql 63)
        else (c + Wide.mul_dn a ql 63, c + 1 + Wide.mul_up a qh 63) in
      log_q j pos a l h
  end.

(** The loop [for &d in EXP_D[..8].iter().rev()] of [acc_exp], run [n]
    times from [EXP_D[n - 1]] down. *)
Fixpoint exp_p (n : nat) (wl wh pl ph : Z) : Z * Z :=
  match n with
  | O => (pl, ph)
  | S j =>
      let d := exp_d j in
      exp_p j wl wh (d + Wide.mul_dn wl pl 115) (d + 1 + Wide.mul_up wh ph 115)
  end.

(** [fn acc_t(x: f64, y: f64) -> Option<(i128, i128)>], where the
    [u64] [b] is [to_bits m], whose exponent field is 1022 or 1023, so
    that [(b >> 52) - 1022] does not wrap and the [<<] drops no bit,
    [y < 0.0] is [lt y zero], and [checked_add] is [checked_i 128]. *)
Definition acc_t (x y : f64) : option (Z * Z) :=
  let '(e, m, i) := DyadicLog.ln_split x in
  let b := to_bits m in
  let mm := Z.shiftl (Z.lor (Z.land b FRAC) (Z.shiftl 1 52)) (Z.shiftr b 52 - 1022) in
  let z := mm * acc_r i - 2 ^ 63 in
  let a := Z.abs z in
  if 2 ^ 54 <? a then None else
  let '(ql, qh) := log_q 13 (0 <? z) a (log_c 13) (log_c 13 + 1) in
  let '(ql, qh) := (ql - 1, qh + 1) in
  let '(my, ey) := odd_parts y in
  let neg_y := lt y zero in
  let ae := my * Z.abs e in
  let s := 13 - ey in
  let* lo := Wide.shr_dn (Wide.mul_wide ae LN2) s in
  let* hi := Wide.shr_up (Wide.mul_wide ae (LN2 + 1)) s in
  let* (al, ah) := Wide.signed (xorb neg_y (e <? 0)) lo hi in
  let t := acc_ln i in
  let tm := Z.abs t in
  let s := 12 + acc_g i - ey in
  let* lo := Wide.shr_dn (Wide.mul_wide my (tm - (if t <? 0 then 1 else 0))) s in
  let* hi := Wide.shr_up (Wide.mul_wide my (tm + (if 0 <? t then 1 else 0))) s in
  let* (bl, bh) := Wide.signed (xorb neg_y (t <? 0)) lo hi in
  let n := my * a in
  let s := 75 - ey in
  let* lo := Wide.shr_dn (Wide.mul_wide n ql) s in
  let* hi := Wide.shr_up (Wide.mul_wide n qh) s in
  let* (cl, ch) := Wide.signed (xorb neg_y (z <? 0)) lo hi in
  let* tl := checked_i 128 (al + bl) in
  let* tl := checked_i 128 (tl + cl) in
  let* th := checked_i 128 (ah + bh) in
  let* th := checked_i 128 (th + ch) in
  Some (tl, th).

(** [fn acc_exp(tl: i128, th: i128) -> Option<(u128, u128, i64)>],
    where the [>>] of [i128]s and [i64]s, which round toward -∞, are
    [Z.shiftr], the [&] of an [i64] is [Z.land], which reads a negative
    [Z] in two's complement as Rust does, and [checked_sub] is
    [checked_i 128]. *)
Definition acc_exp (tl th : Z) : option (Z * Z * Z) :=
  let k := Z.shiftr (Z.shiftr tl 64 * INV_LN2) 101 in
  let km := Z.abs k in
  if 2 ^ 25 <=? km then None else
  let* (cl, ch) := Wide.signed (k <? 0) (Wide.mul_dn km LN2 25) (Wide.mul_up km (LN2 + 1) 25) in
  let* wl := checked_i 128 (tl - ch) in
  let* wh := checked_i 128 (th - cl) in
  if (wl <? 0) || (2 ^ 103 <? wh) then None else
  let '(pl, ph) := exp_p 8 wl wh (exp_d 8) (exp_d 8 + 1) in
  let ph := ph + 2 in
  let eh := exp_hi (Z.land (Z.shiftr k 6) 63) in
  let el := exp_lo (Z.land k 63) in
  let sl := Wide.mul_dn eh el 127 in
  let sh := Wide.mul_up (eh + 1) (el + 1) 127 in
  let '(lo, _) := Wide.mul_wide sl pl in
  let '(hi, rest) := Wide.mul_wide sh ph in
  Some (lo, hi + (if rest =? 0 then 0 else 1), Z.shiftr k 12 - 126).

(** [pub(super) fn acc_pow(x: f64, y: f64) -> Option<(u128, u128, i64)>] *)
Definition acc_pow (x y : f64) : option (Z * Z * Z) :=
  let* (tl, th) := acc_t x y in
  acc_exp tl th.

(** [fn acc_bounds(x: f64, y: f64) -> Option<(Dyadic<2>, Dyadic<2>)>],
    with [Some None] where [acc_pow] declines, and [None] where [round]
    panics, as in [exact]; [&[lo as u64, (lo >> 64) as u64]] is
    [lo mod 2 ^ 64 :: Z.shiftr lo 64 :: nil]. *)
Definition acc_bounds (x y : f64) : option (option (Dyadic.dyadic * Dyadic.dyadic)) :=
  match acc_pow x y with
  | None => Some None
  | Some (lo, hi, e) =>
      let* l := Dyadic.round 2 false (lo mod 2 ^ 64 :: Z.shiftr lo 64 :: nil) e false false in
      let* h := Dyadic.round 2 false (hi mod 2 ^ 64 :: Z.shiftr hi 64 :: nil) e false true in
      Some (Some (l, h))
  end.

(** [pub(super) fn acc_pow_dir(x: f64, y: f64, up: bool) -> Option<f64>]
    and [pub(super) fn acc_pow_near(x: f64, y: f64) -> Option<f64>],
    without the statements under [#[cfg(test)]], which only the tests
    compile, with [Some None] where they return [None], and [None] where
    they panic. *)
Definition acc_pow_dir (x y : f64) (up : bool) : option (option f64) :=
  let* r := acc_bounds x y in
  match r with
  | None => Some None
  | Some (l, h) =>
      let* a := Dyadic.to_f64 2 l up in
      let* b := Dyadic.to_f64 2 h up in
      Some (if eq a b then Some a else None)
  end.

Definition acc_pow_near (x y : f64) : option (option f64) :=
  let* r := acc_bounds x y in
  match r with
  | None => Some None
  | Some (l, h) =>
      let* a := Dyadic.to_f64_near 2 l in
      let* b := Dyadic.to_f64_near 2 h in
      Some (if to_bits a =? to_bits b then Some a else None)
  end.

(** [const SMALL_MAX: i64 = 8]. [FastPowi.v] uses that it is 8, as
    [FastPowiLoop.v] bounds the loop of [pown_small] for [|n|] from 1 to
    8 only. *)
Definition small_max : Z := 8.

(** The loop of [fn pown_small<const FMA: bool>(x: f64, n: i32, g: i64) ->
    Option<(f64, f64, i64)>] on [a = |n|] and [m], run [j] times from
    [i = j], where [j] counts down with [i], so that the [i] after [i -=
    1] is [Z.of_nat j'], and [(a >> i) & 1] is [Z.land (Z.shiftr a i) 1].
    [FastPowiLoop.v] bounds it. *)
Fixpoint small_loop (fma : bool) (a : Z) (m : f64) (j : nat) (h l : f64) : f64 * f64 :=
  match j with
  | O => (h, l)
  | S j' =>
      let s := mul h h in
      let l := add (Generic.two_prod_err fma h h s) (mul (add h h) l) in
      if Z.land (Z.shiftr a (Z.of_nat j')) 1 =? 1 then
        let p := mul s m in
        small_loop fma a m j' p (add (Generic.two_prod_err fma s m p) (mul l m))
      else small_loop fma a m j' s l
  end.

(** [fn pown_small<const FMA: bool>(x: f64, n: i32, g: i64) -> Option<(f64,
    f64, i64)>] for [k = n], where [fma] is [FMA], [i64::from(n).abs()]
    is [Z.abs k], [(1 << 52) - 1] is [DyadicLog.frac], the [while] loop
    is [small_loop] run [Z.to_nat (ilog2 a)] times, [1.0] and [0.0] are
    [Fast.one] and [zero], and the products, sums and differences of
    [i64]s, which stay below 2 ^ 14, are computed without a check.
    [FastPowi.v] proves it. *)
Definition pown_small (fma : bool) (x : f64) (k g : Z) : option (f64 * f64 * Z) :=
  let a := Z.abs k in
  if (small_max <? a) || (g <? -1022) then None
  else
    let m := from_bits (Z.lor (Z.land (to_bits x) DyadicLog.frac) 0x3fe0000000000000) in
    let '(h, l) := small_loop fma a m (Z.to_nat (ilog2 a)) m zero in
    let '(h, l) := Fast.fast_two_sum h l in
    let '(h, l, j) := Fast.normalize h l in
    let e := (g + 1) * a + j in
    if 0 <? k then Some (h, l, e)
    else
      let '(qh, ql) := Fast.dd_div fma Fast.one zero h l in
      let '(qh, ql, j) := Fast.normalize qh ql in
      Some (qh, ql, j - e).

(** [fn pown_small_dir<const FMA: bool>(x: f64, n: i32, g: i64, up:
    bool) -> Option<f64>] and [fn pown_small_near<const FMA: bool>(x:
    f64, n: i32, g: i64) -> Option<f64>] for [k = n], where [?] is a
    [match]. [FastPowi.v] proves them. *)
Definition pown_small_dir (fma : bool) (x : f64) (k g : Z) (up : bool) : option f64 :=
  match pown_small fma x k g with
  | Some (h, l, e) => Fast.round_dir_wide_err h l e DyadicExp.err67 up
  | None => None
  end.

Definition pown_small_near (fma : bool) (x : f64) (k g : Z) : option f64 :=
  match pown_small fma x k g with
  | Some (h, l, e) => Fast.round_near_wide_err h l e DyadicExp.err67
  | None => None
  end.

(** The functions of the file with [ziv] a parameter: [pow_dir_with ziv] is
    [pow] with [ziv] for [Dyadic.ziv], and [pow_dir] after the section is
    [pow_dir_with Dyadic.ziv]. The proofs also apply them to a [ziv] that
    returns only where a rounding test passes ([DyDriver.ziv_strict]).

    [pown_pos] tries [pown_small_dir] after its two rules, then the fast
    path, with [y = f64::from(n)], and then [ziv]. [pow] tries [exact]
    before the fast path where [maybe_exact] says so, and otherwise after
    it at a subnormal [x] only, and then passes an integer [y] to
    [pown_pos_ziv], which is [pown_pos] without [pown_small_dir] and the
    fast path, and any other [y] to the accurate phase [acc_pow_dir] and,
    where that declines, to [ziv]. Their forms rounded to nearest do the
    same before [ziv_near], with [pown_small_near] for [pown_small_dir],
    [acc_pow_near] for [acc_pow_dir] and [exact_near] after the fast
    path. The fast path and [pown_small] take [FMA] as an argument. The
    entries of the file, [fast_pow_dir_call], [fast_pow_near_call],
    [pown_pos_dir] and [pown_pos_near], pick it as in [DyadicExp] (the
    section [Driver]), and the functions below pass [false]:
    [FastPow.fast_pow_dir_fma], [FastPow.fast_pow_near_fma],
    [FastPowi.pown_small_dir_fma] and [FastPowi.pown_small_near_fma] show
    that [true] gives the same result at every argument that reaches it. *)
Section Driver.
Variable ziv : (nat -> option Dyadic.encl) -> bool -> nat -> option f64.

(** [fn powi<N>(x: &Encl<N>, n: u32) -> Encl<N>] for [n = Zpos p]: [xH]
    is [n == 1], and [xO q] and [xI q] are the even and the odd [n], with
    [n / 2 = Zpos q]. *)
Fixpoint powi (n : nat) (x : Dyadic.encl) (p : positive) : option Dyadic.encl :=
  match p with
  | xH => Some x
  | xO q => let* x2 := Dyadic.encl_mul n x x in powi n x2 q
  | xI q =>
      let* x2 := Dyadic.encl_mul n x x in
      let* r := powi n x2 q in
      Dyadic.encl_mul n x r
  end.

(** The [eval::<N>()] of [Pown(x, k)], where [k.unsigned_abs()] is
    [Z.to_pos (Z.abs k)], as [k <> 0] there. *)
Definition ev_pown (x : f64) (k : Z) (n : nat) : option Dyadic.encl :=
  let* px := Dyadic.encl_point n x in
  let* p := powi n px (Z.to_pos (Z.abs k)) in
  if k <? 0 then
    let* one_e := Dyadic.encl_point n DyadicExp.one in
    Dyadic.encl_div n one_e p
  else Some p.

(** [fn pown_pos(x: f64, n: i32, up: bool) -> f64] for [k = n], which
    calls [fn pown_pos_dir<const UP: bool>(x: f64, n: i32) -> f64] with
    [up] for [UP], an entry that [level_entry!] defines from the body
    [pown_pos_dir_with], which is [pown_pos_with(x, n, UP)] (see the
    section [Driver]), and where the products and sums of [i64]s, which
    stay below 2 ^ 42, are computed without a check. *)
Definition pown_pos_with (x : f64) (k : Z) (up : bool) : option f64 :=
  let g := expo x in
  let '(lo, hi) := if 0 <? k then (g * k, (g + 1) * k) else ((g + 1) * k, g * k) in
  if 1024 <=? lo then Some (DyadicExp.overflow up)
  else if hi <=? -1075 then Some (DyadicExp.underflow up)
  else
    match pown_small_dir false x k g up with
    | Some r => Some r
    | None =>
        match fast_pow_dir false x (of_i64 k) up with
        | Some r => Some r
        | None => ziv (ev_pown x k) up (if 2 ^ pown_start_bits <=? Z.abs k then 2%nat else 1%nat)
        end
    end.

(** [fn pown_pos_ziv(x: f64, n: i32, up: bool) -> f64] for [k = n], as
    [pown_pos_with] without [pown_small_dir] and the fast path. *)
Definition pown_pos_ziv_with (x : f64) (k : Z) (up : bool) : option f64 :=
  let g := expo x in
  let '(lo, hi) := if 0 <? k then (g * k, (g + 1) * k) else ((g + 1) * k, g * k) in
  if 1024 <=? lo then Some (DyadicExp.overflow up)
  else if hi <=? -1075 then Some (DyadicExp.underflow up)
  else ziv (ev_pown x k) up (if 2 ^ pown_start_bits <=? Z.abs k then 2%nat else 1%nat).

(** [pub(crate) fn pow(x: f64, y: f64, up: bool) -> f64], which calls
    [pow_dir::<true>(x, y)] if [up] and [pow_dir::<false>(x, y)]
    otherwise: this is the body of [fn pow_dir<const UP: bool>(x: f64, y:
    f64) -> f64] of [src/dyadic/pow.rs] with [up] for [UP], not the
    [pow_dir] of [src/cr.rs] that [Cr.pow_dir_with] transcribes, where
    [f64::NAN] is [B754_nan], [y.is_infinite()] is [eq y infinity || eq
    y DyadicExp.neg_infinity], [x.is_sign_negative()] is [Bsign x], as
    [x] is not NaN there, [a == b] of two [bool]s is [Bool.eqb], the
    sums of [i64]s are computed without a check, [y as i32] is [to_i32 y],
    and [f64::from(y as i32)] is [of_i64 (to_i32 y)]. The blocks under
    [if first] and [if !first && x < f64::MIN_POSITIVE], which return
    from the function where [exact] gives an [f64], are [r1] and [r2],
    [Some None] where their [exact] is not called, with [min_normal] for
    [f64::MIN_POSITIVE]. The functions it calls come before it here, and
    [pown_pos_ziv_with] after it in the Rust. *)
Definition pow_dir_with (x y : f64) (up : bool) : option f64 :=
  if eq y zero then Some DyadicExp.one
  else if is_nan x then Some x
  else if is_nan y then Some (if eq x DyadicExp.one then DyadicExp.one else y)
  else if lt x zero then Some B754_nan
  else if eq x DyadicExp.one then Some DyadicExp.one
  else if eq y infinity || eq y DyadicExp.neg_infinity then
    Some (if Bool.eqb (gt x DyadicExp.one) (gt y zero) then infinity else zero)
  else if eq x zero then
    let r := if lt y zero then infinity else zero in
    Some (if Bsign x && is_odd_integer y then opp r else r)
  else if eq x infinity then Some (if gt y zero then x else zero)
  else
    let ey := expo y in
    let s := ey + ln_expo x in
    let above := Bool.eqb (gt y zero) (gt x DyadicExp.one) in
    if 10 <=? s then Some (if above then DyadicExp.overflow up else DyadicExp.underflow up)
    else if s <=? -58 then
      Some (DyadicExp.near_one (if above then DyadicExp.one else DyadicExp.m_one) up)
    else
      let first := maybe_exact x y in
      let* r1 := (if first then exact x y else Some None) in
      match r1 with
      | Some v => Some v
      | None =>
          match fast_pow_dir_call false x y up with
          | Some v => Some v
          | None =>
              let* r2 :=
                (if first || negb (lt x min_normal) then Some None else exact x y) in
              match r2 with
              | Some v => Some v
              | None =>
                  if eq (of_i64 (to_i32 y)) y then pown_pos_ziv_with x (to_i32 y) up
                  else
                    let* r3 := acc_pow_dir x y up in
                    match r3 with
                    | Some v => Some v
                    | None => ziv (ev_pow x y) up 4%nat
                    end
              end
          end
      end.

(** [pub(crate) fn pown(x: f64, n: i32, up: bool) -> f64] for [k = n],
    where [n % 2] is [Z.rem], [x.is_infinite()] is as in [pow_dir], and
    [x.is_sign_negative()] is [Bsign x], as [x] is not NaN there. *)
Definition pown_dir_with (x : f64) (k : Z) (up : bool) : option f64 :=
  if k =? 0 then Some DyadicExp.one
  else if is_nan x then Some x
  else if eq x zero || (eq x infinity || eq x DyadicExp.neg_infinity) then
    let r := if Bool.eqb (eq x zero) (k <? 0) then infinity else zero in
    Some (if Bsign x && negb (Z.rem k 2 =? 0) then opp r else r)
  else if lt x zero && negb (Z.rem k 2 =? 0) then
    let* v := pown_pos_with (opp x) k (negb up) in Some (opp v)
  else pown_pos_with (fabs x) k up.

End Driver.

Definition pow_dir := pow_dir_with Dyadic.ziv.
Definition pown_pos := pown_pos_with Dyadic.ziv.
Definition pown_dir := pown_dir_with Dyadic.ziv.

(** The functions of the file rounded to nearest, with [ziv_near] a
    parameter, as in [DyadicExp]. [DyPowNear.v] proves them. *)
Section DriverNear.
Variable ziv_near : (nat -> option Dyadic.encl) -> nat -> option f64.

(** [fn pown_pos_near(x: f64, n: i32) -> f64] for [k = n], as
    [pown_pos_with]. *)
Definition pown_pos_near_with (x : f64) (k : Z) : option f64 :=
  let g := expo x in
  let '(lo, hi) := if 0 <? k then (g * k, (g + 1) * k) else ((g + 1) * k, g * k) in
  if 1024 <=? lo then Some infinity
  else if hi <=? -1075 then Some zero
  else
    match pown_small_near false x k g with
    | Some r => Some r
    | None =>
        match fast_pow_near false x (of_i64 k) with
        | Some r => Some r
        | None => ziv_near (ev_pown x k) (if 2 ^ pown_start_bits <=? Z.abs k then 2%nat else 1%nat)
        end
    end.

(** [fn pown_pos_near_ziv(x: f64, n: i32) -> f64] for [k = n], as
    [pown_pos_near_with] without [pown_small_near] and the fast path. *)
Definition pown_pos_near_ziv_with (x : f64) (k : Z) : option f64 :=
  let g := expo x in
  let '(lo, hi) := if 0 <? k then (g * k, (g + 1) * k) else ((g + 1) * k, g * k) in
  if 1024 <=? lo then Some infinity
  else if hi <=? -1075 then Some zero
  else ziv_near (ev_pown x k) (if 2 ^ pown_start_bits <=? Z.abs k then 2%nat else 1%nat).

(** [pub(crate) fn pow_near(x: f64, y: f64) -> f64], as [pow_dir_with],
    with the fast path before [exact_near] and no [maybe_exact]. *)
Definition pow_near_with (x y : f64) : option f64 :=
  if eq y zero then Some DyadicExp.one
  else if is_nan x then Some x
  else if is_nan y then Some (if eq x DyadicExp.one then DyadicExp.one else y)
  else if lt x zero then Some B754_nan
  else if eq x DyadicExp.one then Some DyadicExp.one
  else if eq y infinity || eq y DyadicExp.neg_infinity then
    Some (if Bool.eqb (gt x DyadicExp.one) (gt y zero) then infinity else zero)
  else if eq x zero then
    let r := if lt y zero then infinity else zero in
    Some (if Bsign x && is_odd_integer y then opp r else r)
  else if eq x infinity then Some (if gt y zero then x else zero)
  else
    let ey := expo y in
    let s := ey + ln_expo x in
    let above := Bool.eqb (gt y zero) (gt x DyadicExp.one) in
    if 10 <=? s then Some (if above then infinity else zero)
    else if s <=? -58 then Some DyadicExp.one
    else
      match fast_pow_near_call false x y with
      | Some v => Some v
      | None =>
          let* r := exact_near x y in
          match r with
          | Some v => Some v
          | None =>
              if eq (of_i64 (to_i32 y)) y then pown_pos_near_ziv_with x (to_i32 y)
              else
                let* r3 := acc_pow_near x y in
                match r3 with
                | Some v => Some v
                | None => ziv_near (ev_pow x y) 4%nat
                end
          end
      end.

(** [pub(crate) fn pown_near(x: f64, n: i32) -> f64] for [k = n], as
    [pown_dir_with]. *)
Definition pown_near_with (x : f64) (k : Z) : option f64 :=
  if k =? 0 then Some DyadicExp.one
  else if is_nan x then Some x
  else if eq x zero || (eq x infinity || eq x DyadicExp.neg_infinity) then
    let r := if Bool.eqb (eq x zero) (k <? 0) then infinity else zero in
    Some (if Bsign x && negb (Z.rem k 2 =? 0) then opp r else r)
  else if lt x zero && negb (Z.rem k 2 =? 0) then
    let* v := pown_pos_near_with (opp x) k in Some (opp v)
  else pown_pos_near_with (fabs x) k.

End DriverNear.

Definition pow_near := pow_near_with Dyadic.ziv_near.
Definition pown_pos_near := pown_pos_near_with Dyadic.ziv_near.
Definition pown_near := pown_near_with Dyadic.ziv_near.

End DyadicPow.

(** ** The roots of the dyadic kernel

    The functions of [src/dyadic/root.rs]: [cbrt x up], [cbrt_near x],
    [hypot x y up] and [hypot_near x y] are [cbrt(x, up)],
    [cbrt_near(x)], [hypot(x, y, up)] and [hypot_near(x, y)], with [None]
    where the Rust function panics. Behind their fast paths in [f64]
    ([fast_cbrt_dir], [fast_cbrt_near], [fast_hypot] and
    [fast_hypot_near]), they do not use Ziv's strategy. A
    [u128] product of two [u64]s, which cannot overflow, is a product in
    [Z], and [w as u64] and [(w >> 64) as u64] of such a [w] are
    [w mod 2 ^ 64] and [w / 2 ^ 64]. [x.is_infinite()] is
    [eq x infinity || eq x DyadicExp.neg_infinity], [x.abs()] is
    [fabs x], and [f64::INFINITY] and [f64::NAN] are [infinity] and
    [B754_nan]. [RootRound.v] proves [odd], [DyIcbrt.v] [icbrt],
    [DyCbrt.v] [cbrt_odd], [cbrt] and [cbrt_near], [DyHypotOdd.v]
    [hypot_odd], with [DyHypotExact.v] for its branch below the cut, and
    [DyHypot.v] [hypot] and [hypot_near]. [FastCbrtReduce.v] proves the
    reduction of [fast_cbrt], [FastCbrtNewton.v] and [FastCbrtStep.v]
    [cbrt_step], and [FastCbrt.v] [fast_cbrt], [cbrt_exact],
    [fast_cbrt_dir] and [fast_cbrt_near]. [FastHypotFar.v] proves the
    rule at a difference of 27 of [fast_hypot] and [fast_hypot_near],
    [FastHypotSum.v] and [FastHypotDd.v] [hypot_dd], and [FastHypot.v]
    [hypot_exact], [abs_order], [fast_hypot] and [fast_hypot_near]. *)
Module DyadicRoot.

(** [fn odd<N>(neg: bool, s: &[u64], e: i64, inexact: bool) -> Dyadic<N>]
    for [n = N], where [w[0] |= u64::from(inexact)] updates limb 0, and
    [e - 1] is computed without a check, as it cannot overflow. *)
Definition odd (n : nat) (neg : bool) (s : list Z) (e : Z) (inexact : bool)
  : option Dyadic.dyadic :=
  let w := Limbs.shl_into n s 1 in
  Dyadic.round n neg (Limbs.update w 0 (Z.lor (Limbs.limb w 0) (Z.b2z inexact) :: nil))
    (e - 1) false false.

(** The [loop] of [fn icbrt(x: &[u64]) -> (u64, bool)], with fuel
    ([DyIcbrt.v] proves that the fuel of [icbrt] is enough), where the
    [u64] sum [2 * s + q[0]] is checked as one, which also checks
    [2 * s], and [o == Ordering::Less] is [o = Lt]. *)
Fixpoint icbrt_loop (fuel : nat) (x : list Z) (s : Z) : option (Z * bool) :=
  match fuel with
  | O => None
  | S f =>
      let sq := s * s in
      let* (q, _) := Limbs.div_rem x (sq mod 2 ^ 64 :: sq / 2 ^ 64 :: nil) in
      let* t := checked_u 64 (2 * s + Limbs.limb q 0) in
      let y := t / 3 in
      let yy := y * y in
      let* cube := Limbs.mul_into 3 (y :: nil) (yy mod 2 ^ 64 :: yy / 2 ^ 64 :: nil) in
      match Limbs.cmp cube x with
      | Gt => icbrt_loop f x y
      | o => Some (y, match o with Lt => true | _ => false end)
      end
  end.

(** [fn icbrt(x: &[u64]) -> (u64, bool)], where [t[0] as f64] is
    [of_u64], [t.to_bits() / 3 + 0x2a9f_7893_782d_a1ce], which cannot
    overflow, is computed without a check, the [for] loop is
    [Nat.iter 3], [c * c * c] is [mul (mul c c) c], [3.0 * c * c] is
    [mul (mul three c) c] for the [f64] [three] = 3.0, [8_589_934_592.0]
    is the [f64] [two33] = 2^33, [as u64] is [DyadicPow.to_u64], and
    [a.clamp(lo, hi)] is [Z.max lo (Z.min hi a)]. *)
Definition icbrt (x : list Z) : option (Z * bool) :=
  let t := of_u64 (Limbs.limb (Limbs.shr_into 1 x 99) 0) in
  let three := from_bits 0x4008000000000000 in
  let two33 := from_bits 0x4200000000000000 in
  let c0 := from_bits (to_bits t / 3 + 0x2a9f7893782da1ce) in
  let c := Nat.iter 3 (fun c => sub c (div (sub (mul (mul c c) c) t) (mul (mul three c) c))) c0 in
  let s := Z.max (2 ^ 53) (Z.min (2 ^ 54) (DyadicPow.to_u64 (mul c two33))) in
  icbrt_loop (Z.to_nat (Limbs.val x) + 2) x s.

(** [fn cbrt_odd(x: f64) -> Dyadic<1>], where
    [(a.exp - 96).rem_euclid(3)] is [(dy_exp a - 96) mod 3], [k as u64]
    is [k], as [k] is in [96, 98], [(a.exp - k) / 3], which rounds toward
    zero, is [Z.quot], and the [i64] operations, which cannot overflow,
    are computed without a check. *)
Definition cbrt_odd (x : f64) : option Dyadic.dyadic :=
  let* a := Dyadic.from_f64 1 x in
  let k := 96 + (Dyadic.dy_exp a - 96) mod 3 in
  let* (s, inexact) := icbrt (Limbs.shl_into 3 (Dyadic.dy_m a) k) in
  odd 1 (Dyadic.dy_neg a) (s :: nil) (Z.quot (Dyadic.dy_exp a - k) 3) inexact.

(** [CBRT_C], [THIRD], [TWO_NINTHS] and [ESCALE] by their bits, where
    [escale i] is [f64::from_bits(ESCALE[i as usize])] for [i] in
    [0, 2], and [CBRT_RES] and [ERR_CBRT]: 2^-32 and 2^-65. *)
Definition cbrt_c0 : f64 := from_bits 0x3fe1b0babcb61b30.
Definition cbrt_c1 : f64 := from_bits 0x3fe2c9a3e9acd5ba.
Definition cbrt_c2 : f64 := from_bits 0xbfc4dc30b2d8c7f2.
Definition cbrt_c3 : f64 := from_bits 0x3f97a8d3e76f9633.
Definition third : f64 := from_bits 0x3fd5555555555555.
Definition two_ninths : f64 := from_bits 0x3fcc71c71c71c71c.
Definition escale (i : Z) : f64 :=
  from_bits (if i =? 0 then 0x3ff0000000000000
             else if i =? 1 then 0x3ff428a2f98d728b else 0x3ff965fea53d6e3d).
Definition cbrt_res : f64 := from_bits 0x3df0000000000000.
Definition err_cbrt : f64 := from_bits 0x3be0000000000000.

(** [fn cbrt_step(y: f64, zz: f64, rr: f64) -> Option<(f64, f64)>], where
    [fma] is [FMA], as in [DyadicExp.fast_exp], and [-dy] is
    [opp dy]. [FastCbrtStep.v] proves it. *)
Definition cbrt_step (fma : bool) (y zz rr : f64) : option (f64 * f64) :=
  let y2 := mul y y in
  let y3 := mul y y2 in
  let d := sub y3 zz in
  if le (fabs d) cbrt_res then
    let y2l := Generic.two_prod_err fma y y y2 in
    let y3l := add (Generic.two_prod_err fma y y2 y3) (mul y y2l) in
    let h := mul (add d y3l) rr in
    let dy := mul h (mul y third) in
    Some (Fast.fast_two_sum y (opp dy))
  else None.

(** [fn fast_cbrt(x: f64) -> Option<(f64, f64, i64)>], where [>> 52] and
    [<< 52] are [Z.shiftr] and [Z.shiftl], [&] and [|] are [Z.land] and
    [Z.lor], [bits.leading_zeros()] is [leading_zeros 64 bits], the [u32]
    subtraction [- 11], which cannot overflow for the subnormal [x] that
    reach it, is computed without a check, [(m << nz) & MASK] is
    [Z.land (Z.shiftl m nz) MASK], as the mask also drops the bits above
    64, [i64::from(nz)] is [nz], the [i64] division and remainder of the
    positive [e + 3072] are [Z.div] and [Z.modulo], [i as u64] and
    [(1023 - i) as u64] are [i] and [1023 - i], as [i] is in [0, 2], the
    [u64] addition, which cannot overflow, is computed without a check,
    [1.0 / z] is [div Fast.one z], [y -= a] and [y *= a] are
    [sub y a] and [mul y a], and the [i64] operations, which cannot
    overflow, are computed without a check. [FastCbrt.v] proves it. *)
Definition fast_cbrt (fma : bool) (x : f64) : option (f64 * f64 * Z) :=
  let bits := Z.land (to_bits x) 0x7fffffffffffffff in
  let '(m, e) :=
    if Z.shiftr bits 52 =? 0 then
      let nz := leading_zeros 64 bits - 11 in
      (Z.land (Z.shiftl (Z.land bits 0x000fffffffffffff) nz) 0x000fffffffffffff, 1 - nz)
    else (Z.land bits 0x000fffffffffffff, Z.shiftr bits 52) in
  let et := (e + 3072) / 3 in
  let i := (e + 3072) mod 3 in
  let z := from_bits (Z.lor m 0x3ff0000000000000) in
  let zz := from_bits (Z.lor m 0x3ff0000000000000 + Z.shiftl i 52) in
  let r := div Fast.one z in
  let rr := mul r (from_bits (Z.shiftl (1023 - i) 52)) in
  let z2 := mul z z in
  let c0 := add cbrt_c0 (mul z cbrt_c1) in
  let c2 := add cbrt_c2 (mul z cbrt_c3) in
  let y := add c0 (mul z2 c2) in
  let y2 := mul y y in
  let t := sub (mul y2 (mul y r)) Fast.one in
  let y := sub y (mul (mul t y) (sub third (mul two_ninths t))) in
  let y := mul y (escale i) in
  match cbrt_step fma y zz rr with
  | Some (h, l) => Some (h, l, et - 1365)
  | None => None
  end.

(** [fn cbrt_exact(x: f64, h: f64, e: i64) -> Option<f64>], without the
    statement under [#[cfg(test)]], where [h.to_bits() & ((1 << 35) - 1)]
    is [Z.land (to_bits h) (2 ^ 35 - 1)], the [u64] product
    [mh * mh * mh], below 2^54 as [mh < 2^18] where the test of the low
    bits passes, and the [i64] operations, which cannot overflow, are
    computed without a check. [FastCbrt.v] proves it. *)
Definition cbrt_exact (x h : f64) (e : Z) : option f64 :=
  if Z.land (to_bits h) (2 ^ 35 - 1) =? 0 then
    let '(mh, eh) := DyadicPow.odd_parts h in
    let '(mx, ex) := DyadicPow.odd_parts x in
    if (mh * mh * mh =? mx) && (3 * (eh + e) =? ex) then Some (Fast.scale h e) else None
  else None.

(** [fn fast_cbrt_dir(x: f64, up: bool) -> Option<f64>] and [fn
    fast_cbrt_near(x: f64) -> Option<f64>], where [up != (x < 0.0)] is
    [xorb up (lt x zero)], and [o.or_else(|| p)] is [match o with Some v
    => Some v | None => p end]. [FastCbrt.v] proves them. *)
Definition fast_cbrt_dir (fma : bool) (x : f64) (up : bool) : option f64 :=
  match fast_cbrt fma x with
  | Some (h, l, e) =>
    match
      match Fast.round_dir_err h l e err_cbrt (xorb up (lt x zero)) with
      | Some r => Some r
      | None => cbrt_exact x h e
      end
    with
    | Some r => Some (if lt x zero then opp r else r)
    | None => None
    end
  | None => None
  end.
Definition fast_cbrt_near (fma : bool) (x : f64) : option f64 :=
  match fast_cbrt fma x with
  | Some (h, l, e) =>
    match Fast.round_near_err h l e err_cbrt with
    | Some r => Some (Fast.xor_sign r x)
    | None => None
    end
  | None => None
  end.

(** [pub(crate) fn cbrt(x: f64, up: bool) -> f64]. The fast path takes
    [FMA] as an argument, which the entries of the file, [cbrt],
    [cbrt_near], [hypot_dir] and [hypot_near], pick as in [DyadicExp]
    (the section [Driver]), and [cbrt] and [cbrt_near] pass [false]:
    [FastCbrt.fast_cbrt_dir_fma] and [FastCbrt.fast_cbrt_near_fma] show
    that [true] gives the same result at every argument that reaches it. *)
Definition cbrt (x : f64) (up : bool) : option f64 :=
  if eq x zero || negb (is_finite x) then Some x
  else match fast_cbrt_dir false x up with
       | Some r => Some r
       | None => let* d := cbrt_odd x in Dyadic.to_f64 1 d up
       end.

(** [pub(crate) fn cbrt_near(x: f64) -> f64] *)
Definition cbrt_near (x : f64) : option f64 :=
  if eq x zero || negb (is_finite x) then Some x
  else match fast_cbrt_near false x with
       | Some r => Some r
       | None => let* d := cbrt_odd x in Dyadic.to_f64_near 1 d
       end.

(** [fn hypot_odd(x: f64, y: f64) -> Dyadic<3>], where [a.m[0] >> 10] is
    [Z.shiftr], [g as u64] is [g mod 2 ^ 64], the [u64] subtraction
    [257 - limbs::bit_len(&sum)] is checked, [2 * h], which cannot
    overflow, is computed without a check, [h as i64] is [h], as
    [h < 2 ^ 63], the carry that [limbs::add_assign] returns is dropped,
    and the [i64] operations, which cannot overflow, are computed without
    a check. *)
Definition hypot_odd (x y : f64) : option Dyadic.dyadic :=
  let '(big, small) := if ge (fabs x) (fabs y) then (fabs x, fabs y) else (fabs y, fabs x) in
  let* a := Dyadic.from_f64 1 big in
  let* b := Dyadic.from_f64 1 small in
  let g := Dyadic.dy_exp a - Dyadic.dy_exp b in
  if 27 <=? g then
    odd 3 false (Z.shiftr (Limbs.limb (Dyadic.dy_m a) 0) 10 :: nil) (Dyadic.dy_exp a + 10) true
  else
    let wide := Limbs.shl_into 2 (Dyadic.dy_m a) (g mod 2 ^ 64) in
    let* sum := Limbs.mul_into 4 wide wide in
    let mb := Limbs.limb (Dyadic.dy_m b) 0 in
    let mm := mb * mb in
    let sum := fst (Limbs.add_assign sum (mm mod 2 ^ 64 :: mm / 2 ^ 64 :: nil)) in
    let* t := checked_u 64 (257 - Limbs.bit_len sum) in
    let h := t / 2 in
    let xx := Limbs.shl_into 5 sum (2 * h) in
    let* s := Dyadic.isqrt 2 xx in
    let* sq := Limbs.mul_into 6 s s in
    odd 3 false s (Dyadic.dy_exp b - h) (match Limbs.cmp sq xx with Eq => false | _ => true end).

(** [ERR_HYPOT]: 2^-98. *)
Definition err_hypot : f64 := from_bits 0x39d0000000000000.

(** [fn hypot_dd(big: f64, small: f64) -> Option<(f64, f64, i64)>], where
    [(big.to_bits() >> 52) as i64] is [Z.shiftr (to_bits big) 52],
    [((2045 - eb) as u64) << 52] is [Z.shiftl (2045 - eb) 52], as
    [2045 - eb] is in [1, 2044] there, the [i64] operations, which cannot
    overflow, are computed without a check, and [fma] is [FMA].
    [FastHypotDd.v] proves it. *)
Definition hypot_dd (fma : bool) (big small : f64) : option (f64 * f64 * Z) :=
  let eb := Z.shiftr (to_bits big) 52 in
  if (eb =? 0) || (2044 <? eb) then None
  else
    let s := from_bits (Z.shiftl (2045 - eb) 52) in
    let x := mul big s in
    let y := mul small s in
    let x2 := mul x x in
    let y2 := mul y y in
    let dx2 := Generic.two_prod_err fma x x x2 in
    let dy2 := Generic.two_prod_err fma y y y2 in
    let '(r2, e2) := Fast.fast_two_sum x2 y2 in
    let '(ah, al) := Fast.fast_two_sum r2 (add e2 (add dx2 dy2)) in
    let '(h, l) := Fast.dd_sqrt fma ah al in
    Some (h, l, eb - 1022).

(** [fn hypot_exact(big: f64, small: f64, h: f64, e: i64) ->
    Option<f64>], where the shifts [<<], whose amounts are in [0, 52] and
    whose results are at most [mc < 2^53] where they run, are [Z.shiftl],
    the [u128] squares [sq(v)] and their sum, below 2^107, are computed
    in [Z], and the [i64] subtractions, which cannot overflow, are
    computed without a check. [FastHypot.v] proves it. *)
Definition hypot_exact (big small h : f64) (e : Z) : option f64 :=
  let c := Fast.scale h e in
  if ge c big then
    let '(mc, ec) := DyadicPow.odd_parts c in
    let '(ms, es) := DyadicPow.odd_parts small in
    if ec <=? es then
      let '(mb, eb) := DyadicPow.odd_parts big in
      if ec <=? eb then
        let a := Z.shiftl mb (eb - ec) in
        let b := Z.shiftl ms (es - ec) in
        if a * a + b * b =? mc * mc then Some c else None
      else None
    else None
  else None.

(** [fn abs_order(x: f64, y: f64) -> (f64, f64)], where [x.abs()] is
    [fabs x], and the [bool] [gt], [ax > ay], is [g]. [FastHypot.v]
    proves that, for finite nonzero [x] and [y], it returns finite [big]
    and [small] with [0 < small <= big] and [big^2 + small^2 = x^2 + y^2]
    (the local lemma [order]). *)
Definition abs_order (x y : f64) : f64 * f64 :=
  let ax := fabs x in
  let ay := fabs y in
  let g := gt ax ay in
  (if g then ax else ay, if g then ay else ax).

(** [fn fast_hypot(x: f64, y: f64, up: bool) -> Option<f64>] and [fn
    fast_hypot_near(x: f64, y: f64) -> Option<f64>], without the
    statements under [#[cfg(test)]], where [(v.to_bits() >> 52) as i64]
    is [Z.shiftr (to_bits v) 52] and [big.to_bits() + 1] is
    [to_bits big + 1], which stays within [u64] for a finite [big].
    [FastHypot.v] proves them. *)
Definition fast_hypot (fma : bool) (x y : f64) (up : bool) : option f64 :=
  let '(big, small) := abs_order x y in
  if 27 <=? Z.shiftr (to_bits big) 52 - Z.shiftr (to_bits small) 52 then
    Some (if up then from_bits (to_bits big + 1) else big)
  else
    match hypot_dd fma big small with
    | Some (h, l, e) =>
      match Fast.round_dir_err h l e err_hypot up with
      | Some r => Some r
      | None => hypot_exact big small h e
      end
    | None => None
    end.
Definition fast_hypot_near (fma : bool) (x y : f64) : option f64 :=
  let '(big, small) := abs_order x y in
  if 27 <=? Z.shiftr (to_bits big) 52 - Z.shiftr (to_bits small) 52 then Some big
  else
    match hypot_dd fma big small with
    | Some (h, l, e) => Fast.round_near_err h l e err_hypot
    | None => None
    end.

(** [pub(crate) fn hypot(x: f64, y: f64, up: bool) -> f64], which calls
    [hypot_dir::<true>(x, y)] if [up] and [hypot_dir::<false>(x, y)]
    otherwise: this is the body of [fn hypot_dir<const UP: bool>(x: f64,
    y: f64) -> f64] with [up] for [UP], with the fast path as in [cbrt]:
    [FastHypot.fast_hypot_dir_fma] and [FastHypot.fast_hypot_near_fma]
    show that [true] gives the same result. *)
Definition hypot (x y : f64) (up : bool) : option f64 :=
  if (eq x infinity || eq x DyadicExp.neg_infinity)
     || (eq y infinity || eq y DyadicExp.neg_infinity) then Some infinity
  else if is_nan x || is_nan y then Some B754_nan
  else if eq y zero then Some (fabs x)
  else if eq x zero then Some (fabs y)
  else match fast_hypot false x y up with
       | Some r => Some r
       | None => let* d := hypot_odd x y in Dyadic.to_f64 3 d up
       end.

(** [pub(crate) fn hypot_near(x: f64, y: f64) -> f64] *)
Definition hypot_near (x y : f64) : option f64 :=
  if (eq x infinity || eq x DyadicExp.neg_infinity)
     || (eq y infinity || eq y DyadicExp.neg_infinity) then Some infinity
  else if is_nan x || is_nan y then Some B754_nan
  else if eq y zero then Some (fabs x)
  else if eq x zero then Some (fabs y)
  else match fast_hypot_near false x y with
       | Some r => Some r
       | None => let* d := hypot_odd x y in Dyadic.to_f64_near 3 d
       end.

End DyadicRoot.

(** ** The signs of [pow] in [src/cr.rs]

    [fn pow_dir(x: f64, y: f64, up: bool) -> f64] and [fn
    pow_near_signed(x: f64, y: f64) -> f64] of [src/cr.rs], where [-x]
    is [opp x], [y.floor()] is [ffloor y], [f64::NAN] is [B754_nan], and
    [dyadic::is_odd_integer], [dyadic::pow] and [dyadic::pow_near] are
    those of [DyadicPow], with [ziv] and [ziv_near] parameters as there.
    The other functions of [src/cr.rs] call a function of the kernel and
    nothing else, except [sqrt_rn], [sqrt_rd] and [sqrt_ru], which call
    [x.sqrt()], i.e. [fsqrt], and the backend's [sqrt1_rd] and
    [sqrt1_ru], [Generic.sqrt1_rd] and [Generic.sqrt1_ru] for the
    portable one. [CrPow.v] proves these two, and [CrRoot.v] the three
    square roots. *)
Module Cr.

Section Driver.
Variable ziv : (nat -> option Dyadic.encl) -> bool -> nat -> option f64.

Definition pow_dir_with (x y : f64) (up : bool) : option f64 :=
  if lt x zero && negb (is_nan y) then
    if DyadicPow.is_odd_integer y then
      let* v := DyadicPow.pow_dir_with ziv (opp x) y (negb up) in Some (opp v)
    else if eq y (ffloor y) || eq x DyadicExp.neg_infinity then
      DyadicPow.pow_dir_with ziv (opp x) y up
    else Some B754_nan
  else DyadicPow.pow_dir_with ziv x y up.

End Driver.

Section DriverNear.
Variable ziv_near : (nat -> option Dyadic.encl) -> nat -> option f64.

Definition pow_near_signed_with (x y : f64) : option f64 :=
  if lt x zero && negb (is_nan y) then
    if DyadicPow.is_odd_integer y then
      let* v := DyadicPow.pow_near_with ziv_near (opp x) y in Some (opp v)
    else if eq y (ffloor y) || eq x DyadicExp.neg_infinity then
      DyadicPow.pow_near_with ziv_near (opp x) y
    else Some B754_nan
  else DyadicPow.pow_near_with ziv_near x y.

End DriverNear.

Definition pow_dir := pow_dir_with Dyadic.ziv.
Definition pow_near_signed := pow_near_signed_with Dyadic.ziv_near.

End Cr.

(** ** MPFR

    [src/elementary.rs] computes the bounds of [exp] and the other
    elementary functions with functions of [src/mpfr_calls.rs]. Those
    functions are the fields of the record [point] below, which the
    elementary functions take as their first argument [pt]. They have two
    backends, with the same names and arguments.
    [src/mpfr_calls/kernel.rs], which no [cfg] gates, calls the dyadic
    kernel of [src/dyadic.rs] and is the one that the library uses.
    [kernel_point] of [DyPoint.v] models it with [kernel_field] and the
    functions of [DyadicExp] and the other modules above, at the calls
    that a rule settles or at which a rounding test of Ziv's strategy
    passes (see [DyPoint.v]). [src/mpfr_calls/mpfr.rs] calls MPFR through
    [rug] and [gmp_mpfr_sys]. Only the tests compile it, on 64-bit Linux
    and macOS, and this section models it.

    The model leaves MPFR's functions abstract: an MPFR number is an
    [mpfr_t], and the MPFR functions with which [src/mpfr_calls/mpfr.rs]
    computes those bounds, [mpfr::get_d] and the 23 that the uses of
    [mpfr_fn!], [mpfr_fn2!] and [mpfr_fn_si!] there call, are the fields
    of a record [mpfr], of which [mpfr_point] makes the record [point]
    of the MPFR backend. [Mpfr.v] states what the MPFR manual says of
    them, and the theorems stated for MPFR functions [m] assume it of
    [m]. The other functions of [gmp_mpfr_sys::mpfr] that
    [src/mpfr_calls/mpfr.rs] calls are not fields:
    [assert_thread_safe()], which calls [mpfr::buildopt_tls_p], is left
    out; and [with_parse_range] and [round_rational], which call
    [mpfr::get_emin], [mpfr::get_emax], [mpfr::set_emin],
    [mpfr::set_emax], [mpfr::set_q] and [mpfr::subnormalize], and
    [fmt_bound_mpfr], which prints a bound of an interval with
    [mpfr::asprintf] and [mpfr::free_str], as inari 2.0.0 did and
    fushimi did before [src/format/digits.rs], are not modelled. Outside
    these, what it does through [rug] is [Float::with_val], which is
    [with_val] below, and the allocation and freeing of MPFR numbers,
    which are left out.

    [Contract.v] states what each field of [point] must do at the level
    of [f64]s; [MpfrPoint.v] shows that [mpfr_point m] does it under
    [Mpfr.v]'s hypotheses, and [DyPoint.v] that [kernel_point] does it
    ([k_exp_c] and the others). [PointTheorems.v] proves [exp_correct]
    and the other theorems that its header lists for every record that
    does (as [exp_correct_point] and the others), and [PointDec.v] and
    [PointValid.v] the theorems about the decorated functions and about
    [valid] that their headers list. *)

(** [mpfr::rnd_t::RNDD] and [mpfr::rnd_t::RNDU], rounding toward -inf and
    toward +inf. *)
Inductive mpfr_rnd : Type := RNDD | RNDU.

(** The value of an MPFR number: NaN, an infinity or a zero with its sign,
    [true] for negative as in Flocq, or a real other than 0. [Mpfr.v] says
    which reals an MPFR number of 53 bits holds. NaN payloads are not
    modelled. *)
Inductive mpfr_t : Type :=
  | MNaN
  | MInf (s : bool)
  | MZero (s : bool)
  | MNum (r : R).

(** [Float::with_val(f64::MANTISSA_DIGITS, x)], an MPFR number of 53 bits
    that holds [x] exactly, as every [f64] is an MPFR number of 53 bits if
    MPFR's exponent range contains that of [f64], which [Mpfr.v] assumes.
    It keeps the sign of a zero and the infinities. *)
Definition with_val (x : f64) : mpfr_t :=
  match x with
  | B754_zero s => MZero s
  | B754_infinity s => MInf s
  | B754_nan => MNaN
  | B754_finite _ _ _ _ => MNum (B2R x)
  end.

(** The MPFR functions with which [src/mpfr_calls/mpfr.rs] computes
    bounds; the others that it calls are not fields (see the start of this
    section). The fields are each a function of the rounding direction
    and of the argument: [mpfr_get_d], through [get_d], and [mpfr_acos]
    and the 22 others that the uses of [mpfr_fn!], [mpfr_fn2!] and
    [mpfr_fn_si!] call, of which [mpfr_log] is MPFR's [log].
    [mpfr::f(x.as_raw_mut(), x.as_raw(), rnd)] sets the MPFR number [x] to
    [f rnd x], rounded to the 53 bits of [x], which is both the argument
    and the result. [mpfr_atan2], [mpfr_hypot] and [mpfr_pow] take a
    second MPFR number, and [mpfr_pow_si] a [c_long], which is an integer
    here: [mpfr::atan2(x.as_raw_mut(), x.as_raw(), y.as_raw(), rnd)] sets
    [x] to [mpfr_atan2 rnd x y],
    [mpfr::hypot(x.as_raw_mut(), x.as_raw(), y.as_raw(), rnd)] to
    [mpfr_hypot rnd x y],
    [mpfr::pow(x.as_raw_mut(), x.as_raw(), y.as_raw(), rnd)] to
    [mpfr_pow rnd x y], and
    [mpfr::pow_si(x.as_raw_mut(), x.as_raw(), n, rnd)] to
    [mpfr_pow_si rnd x n]. No field takes MPFR's exponent range, [emin]
    and [emax], as the functions that [mpfr_fn!] and the other macros
    define do not set it, and [Mpfr.v] states what it assumes of them for
    any range that contains that of [f64].

    [ideal] in [MpfrIdeal.v] is a record of this type, which
    [MpfrConsistent.v] shows satisfies those hypotheses, so a change to
    the fields has to be made there too. *)
Record mpfr : Type := {
  mpfr_get_d : mpfr_rnd -> mpfr_t -> f64;
  mpfr_acos : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_acosh : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_asin : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_asinh : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_atan : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_atan2 : mpfr_rnd -> mpfr_t -> mpfr_t -> mpfr_t;
  mpfr_atanh : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_cbrt : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_cos : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_cosh : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_exp : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_exp10 : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_exp2 : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_hypot : mpfr_rnd -> mpfr_t -> mpfr_t -> mpfr_t;
  mpfr_log : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_log10 : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_log2 : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_pow : mpfr_rnd -> mpfr_t -> mpfr_t -> mpfr_t;
  mpfr_pow_si : mpfr_rnd -> mpfr_t -> Z -> mpfr_t;
  mpfr_sin : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_sinh : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_tan : mpfr_rnd -> mpfr_t -> mpfr_t;
  mpfr_tanh : mpfr_rnd -> mpfr_t -> mpfr_t
}.

(** The body [mpfr_fn!(let x = $mpfr_f(x, rnd)); get_d(&x, rnd)] of the
    functions that [mpfr_fn!] defines, for the MPFR function [f]: [x] as
    an MPFR number of 53 bits, set to [f] of it rounded in the direction
    [rnd], and then converted to an [f64] in the same direction by
    [get_d], which calls [mpfr::get_d]. The call of
    [crate::mpfr_calls::mpfr::assert_thread_safe()] that begins the [let]
    arm is left out: it panics where the linked MPFR is not built
    thread-safe, and does nothing otherwise. *)
Definition mpfr_fn (m : mpfr) (f : mpfr_rnd -> mpfr_t -> mpfr_t)
    (rnd : mpfr_rnd) (x : f64) : f64 :=
  mpfr_get_d m rnd (f rnd (with_val x)).

(** The body [mpfr_fn2!(let x = $mpfr_f(x, y, rnd)); get_d(&x, rnd)] of
    the functions that [mpfr_fn2!] defines, for the MPFR function [f] of
    two numbers: [x] and [y] as MPFR numbers of 53 bits, [x] set to [f] of
    them rounded in the direction [rnd], and then converted to an [f64] in
    the same direction by [get_d]. The call of [assert_thread_safe()] is
    left out, as in [mpfr_fn]. *)
Definition mpfr_fn2 (m : mpfr) (f : mpfr_rnd -> mpfr_t -> mpfr_t -> mpfr_t)
    (rnd : mpfr_rnd) (x y : f64) : f64 :=
  mpfr_get_d m rnd (f rnd (with_val x) (with_val y)).

(** The body [mpfr_fn_si!(let x = $mpfr_f(x, y, rnd)); get_d(&x, rnd)] of
    the functions that [mpfr_fn_si!] defines, for the MPFR function [f] of
    a number and a [c_long], with the [i32] [y] as the integer [n], which
    [y.into()] converts to a [c_long] exactly. The call of
    [assert_thread_safe()] is left out, as in [mpfr_fn]. *)
Definition mpfr_fn_si (m : mpfr) (f : mpfr_rnd -> mpfr_t -> Z -> mpfr_t)
    (rnd : mpfr_rnd) (x : f64) (n : Z) : f64 :=
  mpfr_get_d m rnd (f rnd (with_val x) n).

(** The integers that an [i32] holds. *)
Definition is_i32 (n : Z) : Prop := (- 2 ^ 31 <= n < 2 ^ 31)%Z.

(** The functions that [src/mpfr_calls.rs] gives the elementary functions
    to compute bounds with, each a function of the rounding direction: a
    field [p_f] for each pair of functions [f_rd] and [f_ru] that
    [kernel_fn!], [kernel_fn2!] or [kernel_fn_si!] defines in
    [src/mpfr_calls/kernel.rs], and [mpfr_fn!], [mpfr_fn2!] or
    [mpfr_fn_si!] in [src/mpfr_calls/mpfr.rs], with [f_rd] as
    [p_f pt RNDD] and [f_ru] as [p_f pt RNDU]. The fields are in the order
    of the uses of those macros in either file, which is that of the
    record [mpfr], and are named after the Rust functions: [p_ln] is
    [ln_rd] and [ln_ru], which call [dyadic::ln] in the kernel backend and
    MPFR's [log] in the MPFR one, and [p_pown] is [pown_rd] and [pown_ru],
    which call [dyadic::pown] and MPFR's [pow_si]. In the tests on 64-bit
    Linux and macOS, the macro [mpfr_in_tests!] of
    [src/mpfr_calls/kernel.rs] lets a test of [src/mpfr_calls/tests.rs]
    make the functions of [src/mpfr_calls/kernel.rs] return those of
    [src/mpfr_calls/mpfr.rs] instead. That macro expands to nothing
    outside the tests, and is not modelled.

    The elementary functions below take such a record as their first
    argument [pt]. [kernel_point] of [DyPoint.v] models the one that
    [src/mpfr_calls/kernel.rs] makes, which the library uses, and
    [mpfr_point m] is the one that [src/mpfr_calls/mpfr.rs], which only
    the tests compile, makes of the MPFR functions [m]. [Contract.v]
    states what each field must do at the level of [f64]s; [MpfrPoint.v]
    shows that [mpfr_point m] does it under [Mpfr.v]'s hypotheses,
    [DyPoint.v] that [kernel_point] does it, and [PointTheorems.v] proves
    [exp_correct] for every record that does. *)
Record point : Type := {
  p_acos : mpfr_rnd -> f64 -> f64;
  p_acosh : mpfr_rnd -> f64 -> f64;
  p_asin : mpfr_rnd -> f64 -> f64;
  p_asinh : mpfr_rnd -> f64 -> f64;
  p_atan : mpfr_rnd -> f64 -> f64;
  p_atan2 : mpfr_rnd -> f64 -> f64 -> f64;
  p_atanh : mpfr_rnd -> f64 -> f64;
  p_cbrt : mpfr_rnd -> f64 -> f64;
  p_cos : mpfr_rnd -> f64 -> f64;
  p_cosh : mpfr_rnd -> f64 -> f64;
  p_exp : mpfr_rnd -> f64 -> f64;
  p_exp10 : mpfr_rnd -> f64 -> f64;
  p_exp2 : mpfr_rnd -> f64 -> f64;
  p_hypot : mpfr_rnd -> f64 -> f64 -> f64;
  p_ln : mpfr_rnd -> f64 -> f64;
  p_log10 : mpfr_rnd -> f64 -> f64;
  p_log2 : mpfr_rnd -> f64 -> f64;
  p_pow : mpfr_rnd -> f64 -> f64 -> f64;
  p_pown : mpfr_rnd -> f64 -> Z -> f64;
  p_sin : mpfr_rnd -> f64 -> f64;
  p_sinh : mpfr_rnd -> f64 -> f64;
  p_tan : mpfr_rnd -> f64 -> f64;
  p_tanh : mpfr_rnd -> f64 -> f64
}.

(** The record [point] that [src/mpfr_calls/mpfr.rs], the MPFR backend
    that only the tests compile, makes of the MPFR functions [m].
    [mpfr_fn!(acos, acos_rd, acos_ru)] defines [acos_rd]
    and [acos_ru] as [mpfr_fn m (mpfr_acos m)] in the directions [RNDD]
    and [RNDU], and the other uses of [mpfr_fn!] the same, those of
    [mpfr_fn2!] with [mpfr_fn2] and that of [mpfr_fn_si!] with
    [mpfr_fn_si]. *)
Definition mpfr_point (m : mpfr) : point := {|
  p_acos := mpfr_fn m (mpfr_acos m);
  p_acosh := mpfr_fn m (mpfr_acosh m);
  p_asin := mpfr_fn m (mpfr_asin m);
  p_asinh := mpfr_fn m (mpfr_asinh m);
  p_atan := mpfr_fn m (mpfr_atan m);
  p_atan2 := mpfr_fn2 m (mpfr_atan2 m);
  p_atanh := mpfr_fn m (mpfr_atanh m);
  p_cbrt := mpfr_fn m (mpfr_cbrt m);
  p_cos := mpfr_fn m (mpfr_cos m);
  p_cosh := mpfr_fn m (mpfr_cosh m);
  p_exp := mpfr_fn m (mpfr_exp m);
  p_exp10 := mpfr_fn m (mpfr_exp10 m);
  p_exp2 := mpfr_fn m (mpfr_exp2 m);
  p_hypot := mpfr_fn2 m (mpfr_hypot m);
  p_ln := mpfr_fn m (mpfr_log m);
  p_log10 := mpfr_fn m (mpfr_log10 m);
  p_log2 := mpfr_fn m (mpfr_log2 m);
  p_pow := mpfr_fn2 m (mpfr_pow m);
  p_pown := mpfr_fn_si m (mpfr_pow_si m);
  p_sin := mpfr_fn m (mpfr_sin m);
  p_sinh := mpfr_fn m (mpfr_sinh m);
  p_tan := mpfr_fn m (mpfr_tan m);
  p_tanh := mpfr_fn m (mpfr_tanh m)
|}.

(** The theorems about the elementary functions, other than those of
    [PointTheorems.v], [PointDec.v], [PointValid.v], [DyPoint.v] and
    [DyPointDec.v] and the constructors [made_kernel_exp],
    [dmade_kernel_exp] and the others of [Valid.v], are stated for the
    MPFR functions [m], and apply the functions below to [mpfr_point m],
    which this coercion lets them write as [m]. *)
Coercion mpfr_point : mpfr >-> point.

(** The functions that [kernel_fn!(acos, acos_rd, acos_ru)] and the other
    uses of [kernel_fn!], [kernel_fn2!] and [kernel_fn_si!] in
    [src/mpfr_calls/kernel.rs] define, and in the tests those that
    [mpfr_fn!(acos, acos_rd, acos_ru)] and the other uses of [mpfr_fn!],
    [mpfr_fn2!] and [mpfr_fn_si!] in [src/mpfr_calls/mpfr.rs] define, of
    the record [pt] of their backend. *)
Definition acos_rd (pt : point) := p_acos pt RNDD.
Definition acos_ru (pt : point) := p_acos pt RNDU.
Definition acosh_rd (pt : point) := p_acosh pt RNDD.
Definition acosh_ru (pt : point) := p_acosh pt RNDU.
Definition asin_rd (pt : point) := p_asin pt RNDD.
Definition asin_ru (pt : point) := p_asin pt RNDU.
Definition asinh_rd (pt : point) := p_asinh pt RNDD.
Definition asinh_ru (pt : point) := p_asinh pt RNDU.
Definition atan_rd (pt : point) := p_atan pt RNDD.
Definition atan_ru (pt : point) := p_atan pt RNDU.
Definition atan2_rd (pt : point) := p_atan2 pt RNDD.
Definition atan2_ru (pt : point) := p_atan2 pt RNDU.
Definition atanh_rd (pt : point) := p_atanh pt RNDD.
Definition atanh_ru (pt : point) := p_atanh pt RNDU.
Definition cbrt_rd (pt : point) := p_cbrt pt RNDD.
Definition cbrt_ru (pt : point) := p_cbrt pt RNDU.
Definition cos_rd (pt : point) := p_cos pt RNDD.
Definition cos_ru (pt : point) := p_cos pt RNDU.
Definition cosh_rd (pt : point) := p_cosh pt RNDD.
Definition cosh_ru (pt : point) := p_cosh pt RNDU.
Definition exp_rd (pt : point) := p_exp pt RNDD.
Definition exp_ru (pt : point) := p_exp pt RNDU.
Definition exp10_rd (pt : point) := p_exp10 pt RNDD.
Definition exp10_ru (pt : point) := p_exp10 pt RNDU.
Definition exp2_rd (pt : point) := p_exp2 pt RNDD.
Definition exp2_ru (pt : point) := p_exp2 pt RNDU.
Definition hypot_rd (pt : point) := p_hypot pt RNDD.
Definition hypot_ru (pt : point) := p_hypot pt RNDU.
Definition ln_rd (pt : point) := p_ln pt RNDD.
Definition ln_ru (pt : point) := p_ln pt RNDU.
Definition log10_rd (pt : point) := p_log10 pt RNDD.
Definition log10_ru (pt : point) := p_log10 pt RNDU.
Definition log2_rd (pt : point) := p_log2 pt RNDD.
Definition log2_ru (pt : point) := p_log2 pt RNDU.
Definition pow_rd (pt : point) := p_pow pt RNDD.
Definition pow_ru (pt : point) := p_pow pt RNDU.
Definition pown_rd (pt : point) := p_pown pt RNDD.
Definition pown_ru (pt : point) := p_pown pt RNDU.
Definition sin_rd (pt : point) := p_sin pt RNDD.
Definition sin_ru (pt : point) := p_sin pt RNDU.
Definition sinh_rd (pt : point) := p_sinh pt RNDD.
Definition sinh_ru (pt : point) := p_sinh pt RNDU.
Definition tan_rd (pt : point) := p_tan pt RNDD.
Definition tan_ru (pt : point) := p_tan pt RNDU.
Definition tanh_rd (pt : point) := p_tanh pt RNDD.
Definition tanh_ru (pt : point) := p_tanh pt RNDU.

(** [x.max(y)] of two [f64]s that are not NaN, as [Interval::cosh],
    [Interval::cos], [Interval::pow] and [Interval::sin] call it: the
    larger of the two. If they compare equal, Rust returns either, and
    such floats differ only as +0 and -0, so the argument [first] says
    whether it is [x]. *)
Definition fmax (first : bool) (x y : f64) : f64 :=
  if lt x y then y else if lt y x then x else if first then x else y.

(** [x.min(y)] of two [f64]s that are not NaN, as [Interval::cos],
    [Interval::pow] and [Interval::sin] call it: the smaller of the two,
    and as for [fmax], [first] says which one Rust returns if they compare
    equal. *)
Definition fmin (first : bool) (x y : f64) : f64 :=
  if lt x y then x else if lt y x then y else if first then x else y.

(** [fn rem_euclid_2(x: f64) -> f64] in [src/elementary.rs]. *)
Definition rem_euclid_2 (x : f64) : f64 :=
  if eq (mul (of_u64 2) (ffloor (div x (of_u64 2)))) x then zero else of_u64 1.

(** [fn quadrant(x: f64) -> f64] in [src/elementary.rs], with
    [sin_rd(x) < 0.0] as [lt (sin_rd pt x) zero], [cos_ru(x) > 0.0] as
    [lt zero (cos_ru pt x)], and the [match] on the two as [if]s. *)
Definition quadrant (pt : point) (x : f64) : f64 :=
  let sin_neg := lt (sin_rd pt x) zero in
  let cos_pos := lt zero (cos_ru pt x) in
  if sin_neg then (if cos_pos then of_u64 3 else of_u64 2)
  else (if cos_pos then zero else of_u64 1).

(** [fn quadrants(a: f64, b: f64) -> (f64, f64)] in [src/elementary.rs],
    with [(..).rem_euclid(4.0)] as [rem_euclid _ (of_u64 4)]. *)
Definition quadrants (pt : point) (a b : f64) : f64 * f64 :=
  let qa := quadrant pt a in
  let d := rem_euclid (sub (quadrant pt b) qa) (of_u64 4) in
  let n := if le (sub b a) (add (mul (of_u64 2) d) (of_u64 3)) then d
           else add d (of_u64 4) in
  (qa, n).

(** ** Intervals

    The parts of [src/interval.rs], [src/interval/dec_interval.rs],
    [src/boolean.rs], [src/classify.rs],
    [src/integer.rs], [src/absmax.rs], [src/arith.rs], [src/basic.rs],
    [src/set_op.rs], [src/constants.rs] and [src/elementary.rs] that
    [Interval::abs], [Interval::cancel_minus], [Interval::cancel_plus],
    [Interval::ceil], [Interval::floor], [Interval::max], [Interval::min],
    [Interval::mul_add], [Interval::mul_rev_to_pair], [Interval::recip],
    [Interval::round], [Interval::round_ties_even], [Interval::sign],
    [Interval::sqr], [Interval::sqrt], [Interval::trunc],
    [-x], [x + y], [x - y], [x * y] and [x / y] of intervals, the
    elementary functions [Interval::acos], [Interval::acosh],
    [Interval::asin], [Interval::asinh], [Interval::atan],
    [Interval::atan2], [Interval::atanh], [Interval::cos],
    [Interval::cosh], [Interval::exp], [Interval::exp10],
    [Interval::exp2], [Interval::ln], [Interval::log10], [Interval::log2],
    [Interval::pow], [Interval::powi], [Interval::sin], [Interval::sinh],
    [Interval::tan] and [Interval::tanh], and their decorated versions,
    use. Those call the
    backend's [floor], [ceil], [round], [round_ties_even], [trunc],
    [neg0], [splat], [constant], [extract], [eq], [ge], [gt], [le], [lt],
    [all], [bitmask], [and], [or], [max], [maximum], [min], [minimum],
    [shuffle02], [shuffle03], [shuffle13], [swap], [add_rn], [sub_rn],
    [hadd_rn], [add_ru], [sub_ru], [mul_ru], [div_ru], [mul_add_ru],
    [sqrt1_ru] and [sqrt_rd_ru], which are the ones in [Generic] here.
    [Interval::sqrt] is [sqrt_with] of [impl Interval] called with the
    token [Baseline], whose backend is the build's (see
    [src/simd/token.rs]). [x + y], [x - y], [x / y], [Interval::mul_add],
    [Interval::recip] and [Interval::sqr] are [add_with], [sub_with],
    [div_with], [mul_add_with], [recip_with] and [sqr_with] called with
    the token [CrateBaseline], private to the crate, whose backend is
    that of [Baseline] (see [src/simd/token.rs]), [x * y] is the body of
    [mul_with] with [CrateBaseline] for its token (see [mul] below), and
    [mul_rev_to_pair] calls the divisions of [div_with] with
    [CrateBaseline] too. These methods and divisions call the backend of
    their token [s], as in [s.add_ru(x, y)], and are transcribed here for
    an [s] whose backend is the portable one. For [mul_with], [div_with],
    [mul_add_with], [recip_with] and [sqr_with], which classify their
    arguments with [classify_with] or [classify2_with], [s] is also one
    for which [classify] transcribes [classify_with] (see the comment on
    [classify] below). [x * y], [x / y], [Interval::abs],
    [Interval::atan2], [Interval::mul_add], [Interval::mul_rev_to_pair],
    [Interval::recip] and [Interval::sqr], which classify their arguments
    with the token [Baseline] or [CrateBaseline], and the operations above
    that call one of them, such as [Interval::cos] and [Interval::powi],
    are thus transcribed here only for a build whose [Baseline] is such an
    [s]; [CrateBaseline], whose backend and [classify_bits] are those of
    [Baseline], is then one too.
    [add_with], [sub_with], [mul_with], [div_with], [mul_add_with],
    [recip_with], [sqr_with] and [sqrt_with] of [impl DecInterval] call
    those of [impl Interval] with their token [s], and are transcribed
    here for the same [s] as those. Such an [s] exists only in a build
    whose backend is the portable one, so the functions that they call
    without [s], such as [is_empty] and [Self::zero()], are the portable
    backend's there too. The
    bodies of these eight methods of [impl DecInterval] are the macros
    [dec_add_sub_mul_with_body!] and [dec_div_with_body!] of
    [src/arith.rs] and [dec_mul_add_with_body!], [dec_recip_with_body!],
    [dec_sqr_with_body!] and [dec_sqrt_with_body!] of [src/basic.rs]. The
    decorated [x + y], [x - y], [x * y], [x / y], [DecInterval::mul_add],
    [DecInterval::recip], [DecInterval::sqr] and [DecInterval::sqrt]
    expand the same macros with the operation of intervals without a
    token in place of the call with [s], such as [self.x() + rhs.x()] for
    [self.x().add_with(s, rhs.x())], and with [set_dec], which calls
    [set_dec_impl], in place of [set_dec_impl] (see [set_dec] and [add] of
    [DecInterval] below).
    The elementary functions also compute bounds with the functions that
    are the argument [pt] here: those of the dyadic kernel in the library,
    and in the tests those of MPFR too (see the record [point] above).
    [Interval::max] and [Interval::min] also read the backend's
    [HAS_MAXIMUM], whose value depends on the backend, so it is the
    argument [has_maximum] here.

    For [ComCommon.v], it also transcribes the other places that make a
    [DecInterval]: [new], the constants, [convex_hull] and [intersection],
    [try_from_be_bytes] and its siblings, and [const_dec_interval!].
    [try_from_be_bytes] calls the backend's [constant].

    For [Valid.v], it also transcribes the places that make an [Interval]
    other than the operations above: the condition that [const_interval!]
    asserts, [TryFrom<(f64, f64)>] of [Interval] and of [DecInterval],
    [try_from_be_bytes] and its siblings of [Interval], [convex_hull] and
    [intersection] of [Interval], and the conversions in [src/parse.rs]
    that [FromStr] and [interval_exact!] call. [convex_hull] and
    [intersection] call the backend's [max] and [min]. The conversions in
    [parse.rs] round the bounds of an interval literal in [number_to_f64]
    and [rational_to_f64], with [Nat]s and the portable backend's
    [round_up_exact], which [Parse*.v] prove correct. *)

(** [pub struct Interval], whose only field is [rep: F64X2]. *)
Record Interval : Type := { rep : Generic.F64X2 }.

(** The intervals that [rep] can hold, from the comment on
    [struct Interval]: a nonempty interval [[a, b]] is stored as [[-a; b]],
    and an empty one as [[NaN; NaN]]. The bounds are the ones that
    [TryFrom<(f64, f64)>] accepts,
    [a <= b && a != f64::INFINITY && b != f64::NEG_INFINITY], where [<=] is
    Flocq's [Bleb]. So [a] may be -inf, [b] may be +inf, and a zero bound
    may have either sign. *)
Definition valid (x : Interval) : Prop :=
  let '(x0, x1) := rep x in
  (is_nan x0 = true /\ is_nan x1 = true) \/
  (Bleb (opp x0) x1 = true /\ opp x0 <> B754_infinity false /\
   x1 <> B754_infinity true).

(** The real [r] is in [x]: [a <= r <= b], where [a = -inf] and [b = +inf]
    bound no real. A NaN bound excludes every real, so no real is in an
    empty interval. *)
Definition mem (r : R) (x : Interval) : Prop :=
  match opp (fst (rep x)) with
  | B754_infinity s => s = true
  | B754_nan => False
  | a => (B2R a <= r)%R
  end /\
  match snd (rep x) with
  | B754_infinity s => s = false
  | B754_nan => False
  | b => (r <= B2R b)%R
  end.

(** [pub enum Decoration], with the discriminants by which the derived
    [Ord] compares its variants. *)
Inductive Decoration : Type := Ill | Trv | Def | Dac | Com.

Definition discriminant (d : Decoration) : Z :=
  match d with Ill => 0 | Trv => 4 | Def => 8 | Dac => 12 | Com => 16 end.

(** [d == e], and [d.min(e)], which returns [d] if [d <= e] and [e]
    otherwise. *)
Definition dec_eqb (d e : Decoration) : bool := discriminant d =? discriminant e.
Definition dec_min (d e : Decoration) : Decoration :=
  if discriminant d <=? discriminant e then d else e.

(** [pub struct DecInterval] in [src/interval/dec_interval.rs], with its
    fields [x] and [d] as [itv] and [dec]. The fields are private to that
    module, and the rest of the library reads them with
    [pub(crate) const fn x(self) -> Interval] and
    [pub(crate) const fn d(self) -> Decoration], which return them, so
    [x()] and [d()] are [itv] and [dec] too. *)
Record DecInterval : Type := { itv : Interval; dec : Decoration }.

(** [pub(crate) enum IntervalClass], with the variants [E], [M], [N0],
    [N1], [P0], [P1] and [Z] as [CE], [CM], [CN0], [CN1], [CP0], [CP1] and
    [CZ], as [Z] is the type of integers here. *)
Inductive IntervalClass : Type := CE | CM | CN0 | CN1 | CP0 | CP1 | CZ.

(** [unsafe { transmute(c) }] for a [u8] [c] and the result type
    [IntervalClass], whose behaviour is undefined unless [c] is the
    discriminant of a variant. The model returns [None] then, so a theorem
    that a function returns [Some] shows that it is defined. *)
Definition transmute_class (c : Z) : option IntervalClass :=
  if c =? 0 then Some CE
  else if c =? 3 then Some CM
  else if c =? 11 then Some CN0
  else if c =? 9 then Some CN1
  else if c =? 7 then Some CP0
  else if c =? 6 then Some CP1
  else if c =? 15 then Some CZ
  else None.

(** [c as u8] for an [IntervalClass] [c]: its discriminant, the one that
    [transmute_class] maps to [c]. *)
Definition class_discriminant (c : IntervalClass) : Z :=
  match c with
  | CE => 0 | CM => 3 | CN0 => 11 | CN1 => 9 | CP0 => 7 | CP1 => 6 | CZ => 15
  end.

(** [unsafe { transmute(c) }] for a [u8] [c] and the result type
    [IntervalClass2]. [pub(crate) enum IntervalClass2] has a variant [X_Y]
    for each pair of variants [X] and [Y] of [IntervalClass], which the
    model writes as the pair [(X, Y)], e.g. [M_N0] as [(CM, CN0)]. The
    discriminant of [X_Y] is
    [discr!(X, Y) = ((IntervalClass::X as u8) << 4) | IntervalClass::Y as u8].
    Every discriminant of [IntervalClass] is below 16, so the shift drops
    no bits and the [|] adds, which makes it
    [16 * class_discriminant X + class_discriminant Y], whose quotient and
    remainder by 16 are [class_discriminant X] and [class_discriminant Y].
    So [c] is the discriminant of a variant exactly when [c / 16] and
    [c mod 16] are both discriminants of [IntervalClass], and then it is
    that of [(X, Y)] for the [X] and [Y] that [transmute_class] decodes them
    to. Otherwise the behaviour is undefined, and the model returns [None],
    as [transmute_class] does. A [c] of 256 or more, which no [u8] is, gives
    [None] too, as its [c / 16 >= 16] is no discriminant of
    [IntervalClass]. *)
Definition transmute_class2 (c : Z) : option (IntervalClass * IntervalClass) :=
  let* x := transmute_class (c / 16) in
  let* y := transmute_class (c mod 16) in
  Some (x, y).

(** The types and functions of [src/parse.rs] that turn the bounds of an
    interval literal into [f64]s, and the step of its grammar that
    decorates a literal. The rest of the [nom] grammar of [parse.rs], which
    reads the literal and computes its bounds as exact rationals, is not
    modelled. Each [Nat] of [src/nat.rs], the unsigned integer of
    any width that [parse.rs] computes with, is the [Z] [z >= 0] that it
    holds, with the limbs [NatLimbs.to_limbs z], the only limbs with no
    zero limb at the top that hold [z]. Each of its operations is the loop
    of [NatLimbs] above on those limbs, through the wrapper of [NatLimbs]
    on [Z]s, such as [NatLimbs.mul_z] for [&a * &b]. [NatOps.v] proves what
    each wrapper computes, and that the loops of [NatLimbs] return limbs
    with no zero limb at the top. Of [-], [Nat::from_hex] and
    [Nat::from_dec], with which the grammar computes the [Nat]s of a
    literal, [nat_sub_correct] in [NatOps.v], [from_hex_correct] in
    [NatDigits.v] and [from_dec_correct] in [NatFromDec.v] prove it too. *)

(** [enum InfSup { Inf, Sup }], which says whether a bound is the lower or
    the upper one. [as_rnd_t] is not Rust: it names the direction in which
    the proofs round the bound, toward -inf for [Inf] and toward +inf for
    [Sup]. *)
Inductive InfSup : Type := Inf | Sup.

Definition as_rnd_t (infsup : InfSup) : mpfr_rnd :=
  match infsup with Inf => RNDD | Sup => RNDU end.

(** [struct Rat { neg: bool, num: Nat, den: Nat, e2: i32, e5: i32 }] of
    [src/parse/rat.rs], with its fields as [rat_neg], [rat_num],
    [rat_den], [rat_e2] and [rat_e5], and the value
    [(-1)^neg * num * 2^e2 * 5^e5 / den] that its comment gives it as
    [rat_R]. *)
Record Rat : Type :=
  { rat_neg : bool; rat_num : Z; rat_den : Z; rat_e2 : Z; rat_e5 : Z }.

Definition radix5 : radix := Build_radix 5 eq_refl.

Definition rat_R (x : Rat) : R :=
  let v :=
    Rdiv (Rmult (Rmult (IZR (rat_num x)) (bpow radix2 (rat_e2 x))) (bpow radix5 (rat_e5 x)))
      (IZR (rat_den x)) in
  if rat_neg x then Ropp v else v.

(** What the grammar guarantees of each [Rat] that it makes, which is not
    proved: [den > 0], as the comment of [Rat] says, and [e2] and [e5] are
    [i32]s. [num] and [den] have at most [2^63] bits, which is
    [2^60] bytes, more memory than any machine has. [rat_cmp_correct] in
    [RatOrd.v] takes them below [2 ^ 2 ^ 61], at most [2^61] bits, which is
    [2^58] bytes, also more memory than any machine has. *)
Definition rat_ok (x : Rat) : Prop :=
  0 <= rat_num x < 2 ^ 2 ^ 63 /\ 0 < rat_den x < 2 ^ 2 ^ 63 /\
  - 2 ^ 31 <= rat_e2 x < 2 ^ 31 /\ - 2 ^ 31 <= rat_e5 x < 2 ^ 31.

(** The number of bits of an integer [n >= 0], 0 for 0, which
    [n.bits()] of a [Nat] computes ([NatOps.v]). *)
Definition nat_bits (n : Z) : Z := if n =? 0 then 0 else Z.log2 n + 1.

(** The functions of [src/parse/rat.rs] through which [impl Ord for Rat]
    compares two [Rat]s. As in [scale] below, the [i128] operations are
    checked, [i128::from] keeps the value, and the operations of [Nat]s are
    the wrappers of [NatLimbs] on [Z]s, with [Nat::from_u64(x)] as
    [NatLimbs.from_u64_z x]. *)

(** [fn sign(&self) -> i32] of [Rat] *)
Definition rat_sign (x : Rat) : Z :=
  if NatLimbs.is_zero_z (rat_num x) then 0 else if rat_neg x then -1 else 1.

(** [const LOG2_5_LO: u128] and [const LOG2_5_HI: u128], with the literal
    as the Rust writes it. *)
Definition LOG2_5_LO : Z := 0x2_5269_e12f_346e_2bf9.
Definition LOG2_5_HI : Z := LOG2_5_LO + 1.

(** [fn log2_5_bounds(m: u32) -> (i128, i128)], where
    [u128::from(u64::MAX)] is [2 ^ 64 - 1], each [u128] product is checked
    as one with its sum, and [as i128] keeps the low 128 bits as a two's
    complement [i128]. *)
Definition rat_log2_5_bounds (m : Z) : option (Z * Z) :=
  let* p := checked_u 128 (m * LOG2_5_LO) in
  let* q := checked_u 128 (m * LOG2_5_HI + (2 ^ 64 - 1)) in
  let lo := Z.shiftr p 64 in
  let hi := Z.shiftr q 64 in
  Some ((lo + 2 ^ 127) mod 2 ^ 128 - 2 ^ 127, (hi + 2 ^ 127) mod 2 ^ 128 - 2 ^ 127).

(** [fn cmp_shifted(x: &Nat, e: i128, y: &Nat) -> Ordering], where
    [bx.cmp(&by)] is [Z.compare], and [e as u64] and [(-e) as u64] keep the
    low 64 bits. *)
Definition rat_cmp_shifted (x e y : Z) : option comparison :=
  let* bx := checked_i 128 (NatLimbs.bits_z x + e) in
  match Z.compare bx (NatLimbs.bits_z y) with
  | Eq =>
      if 0 <=? e then Some (NatLimbs.cmp_z (NatLimbs.shl_z x (e mod 2 ^ 64)) y)
      else
        let* ne := checked_i 128 (- e) in
        Some (NatLimbs.cmp_z x (NatLimbs.shl_z y (ne mod 2 ^ 64)))
  | o => Some o
  end.

(** One pass of the [for] loop of [pow5_bound] below, for the bit [i] of
    [a], on [(m, k, exact)], where [saturating_sub] of [u64]s is [Z.max 0]
    of the difference. *)
Definition rat_pow5_bound_step (a p : Z) (up : bool) (i : Z) (st : Z * Z * bool)
  : option (Z * Z * bool) :=
  let '(m, k, exact) := st in
  let* m := NatLimbs.mul_z m m in
  let* k := checked_i 128 (k * 2) in
  let* ai := shr 32 a i in
  let* m := if Z.land ai 1 =? 1 then NatLimbs.mul_z m (NatLimbs.from_u64_z 5) else Some m in
  let s := Z.max 0 (NatLimbs.bits_z m - p) in
  if 0 <? s then
    let* (q, r) := NatLimbs.div_rem_z m (NatLimbs.shl_z (NatLimbs.from_u64_z 1) s) in
    let exact := exact && NatLimbs.is_zero_z r in
    let m := if up && negb (NatLimbs.is_zero_z r) then NatLimbs.add_z q (NatLimbs.from_u64_z 1) else q in
    let* k := checked_i 128 (k + s) in
    Some (m, k, exact)
  else Some (m, k, exact).

(** The [for] loop of [pow5_bound], for [i] from [j - 1] down to 0. *)
Fixpoint rat_pow5_bound_loop (j : nat) (a p : Z) (up : bool) (st : Z * Z * bool)
  : option (Z * Z * bool) :=
  match j with
  | O => Some st
  | S j' =>
      let* st' := rat_pow5_bound_step a p up (Z.of_nat j') st in
      rat_pow5_bound_loop j' a p up st'
  end.

(** [fn pow5_bound(a: u32, p: u64, up: bool) -> (Nat, i128, bool)] *)
Definition rat_pow5_bound (a p : Z) (up : bool) : option (Z * Z * bool) :=
  rat_pow5_bound_loop (Z.to_nat (32 - leading_zeros 32 a)) a p up (NatLimbs.from_u64_z 1, 0, true).

(** The [loop] of [cmp_pow5] below, with fuel: [RatPow5.v] proves that 64
    passes are enough, as it returns at the latest once [p] reaches the
    number of bits of [5 ^ a]. [p *= 2] of a [u64] is checked. *)
Fixpoint rat_cmp_pow5_loop (fuel : nat) (x a b y p : Z) : option comparison :=
  match fuel with
  | O => None
  | S f =>
      let* (lo, k, exact) := rat_pow5_bound a p false in
      let* xl := NatLimbs.mul_z x lo in
      let* bk := checked_i 128 (b + k) in
      let* o := rat_cmp_shifted xl bk y in
      if exact || (match o with Gt => true | _ => false end) then Some o else
      let* (hi, k', _) := rat_pow5_bound a p true in
      let* xh := NatLimbs.mul_z x hi in
      let* bk' := checked_i 128 (b + k') in
      let* o' := rat_cmp_shifted xh bk' y in
      if (match o' with Lt => true | _ => false end) then Some Lt else
      let* p' := checked_u 64 (p * 2) in
      rat_cmp_pow5_loop f x a b y p'
  end.

(** [fn cmp_pow5(x: &Nat, a: u32, b: i128, y: &Nat, loop_only: bool) -> Ordering],
    where the [u64] sum [x.bits() + y.bits() + 4096] is checked. *)
Definition rat_cmp_pow5 (x a b y : Z) (loop_only : bool) : option comparison :=
  let* limit :=
    if loop_only then Some 0
    else
      let* t := checked_u 64 (NatLimbs.bits_z x + NatLimbs.bits_z y) in
      checked_u 64 (t + 4096) in
  if a <=? limit then
    let* p := NatLimbs.pow5_z a in
    let* xp := NatLimbs.mul_z x p in
    rat_cmp_shifted xp b y
  else rat_cmp_pow5_loop 64 x a b y 128.

(** [fn cmp_abs_with(x: &Rat, y: &Rat, loop_only: bool) -> Ordering],
    where [x.e5.abs_diff(y.e5)] is [Z.abs (rat_e5 x - rat_e5 y)], [c] is
    summed from the left, and [.reverse()] is [CompOpp]. *)
Definition rat_cmp_abs_with (x y : Rat) (loop_only : bool) : option comparison :=
  let* c1 := checked_i 128 (NatLimbs.bits_z (rat_num x) - NatLimbs.bits_z (rat_den x)) in
  let* c2 := checked_i 128 (c1 - NatLimbs.bits_z (rat_num y)) in
  let* c3 := checked_i 128 (c2 + NatLimbs.bits_z (rat_den y)) in
  let* c4 := checked_i 128 (c3 + rat_e2 x) in
  let* c := checked_i 128 (c4 - rat_e2 y) in
  let a := Z.abs (rat_e5 x - rat_e5 y) in
  let* (lo, hi) := rat_log2_5_bounds a in
  let* (lo5, hi5) :=
    if rat_e5 y <=? rat_e5 x then Some (lo, hi)
    else
      let* nhi := checked_i 128 (- hi) in
      let* nlo := checked_i 128 (- lo) in
      Some (nhi, nlo) in
  let* g1 := checked_i 128 (c - 2) in
  let* g := checked_i 128 (g1 + lo5) in
  if 0 <=? g then Some Gt else
  let* l1 := checked_i 128 (c + 2) in
  let* l := checked_i 128 (l1 + hi5) in
  if l <=? 0 then Some Lt else
  let* xx := NatLimbs.mul_z (rat_num x) (rat_den y) in
  let* yy := NatLimbs.mul_z (rat_num y) (rat_den x) in
  let* b := checked_i 128 (rat_e2 x - rat_e2 y) in
  if rat_e5 y <=? rat_e5 x then rat_cmp_pow5 xx a b yy loop_only
  else
    let* nb := checked_i 128 (- b) in
    let* o := rat_cmp_pow5 yy a nb xx loop_only in
    Some (CompOpp o).

(** [fn cmp_abs(x: &Rat, y: &Rat) -> Ordering] *)
Definition rat_cmp_abs (x y : Rat) : option comparison := rat_cmp_abs_with x y false.

(** [fn cmp(&self, other: &Self) -> Ordering] of [impl Ord for Rat], where
    [s.cmp(&t)] of [i32]s is [Z.compare s t]. *)
Definition rat_cmp (x y : Rat) : option comparison :=
  let s := rat_sign x in
  let t := rat_sign y in
  if negb (s =? t) || (s =? 0) then Some (Z.compare s t)
  else if 0 <? s then rat_cmp_abs x y
  else rat_cmp_abs y x.

(** [enum Number { NegInfinity, Rational(Rat), Infinity }], and
    [fn neg(self) -> Self] of [impl Neg for Number], which negates a [Rat]
    by [impl Neg for Rat], flipping [neg]. *)
Inductive Number : Type := NegInfinity | Rational (r : Rat) | Infinity.

Definition number_neg (n : Number) : Number :=
  match n with
  | NegInfinity => Infinity
  | Rational r =>
      Rational {| rat_neg := negb (rat_neg r); rat_num := rat_num r; rat_den := rat_den r;
                  rat_e2 := rat_e2 r; rat_e5 := rat_e5 r |}
  | Infinity => NegInfinity
  end.

(** [a <= b] for [Number]s, by the derived [PartialOrd], which compares
    the variants in the order of their declaration, and two [Rational]s by
    [impl Ord for Rat], which compares their values: [rat_cmp_correct] in
    [RatOrd.v] shows that [rat_cmp], its model, gives the [Rcompare] of
    the values of two [Rat]s with [rat_ok] whose [num] and [den] are below
    [2 ^ 2 ^ 61], so that [a <= b], whether [a.partial_cmp(&b)] is not
    [Greater], is [Rle] of the values. *)
Definition number_le (a b : Number) : Prop :=
  match a, b with
  | NegInfinity, _ => True
  | Rational p, Rational q => Rle (rat_R p) (rat_R q)
  | Rational _, Infinity => True
  | Infinity, Infinity => True
  | _, _ => False
  end.

(** What the grammar guarantees of a bound: [rat_ok] of a [Rational]. *)
Definition number_ok (n : Number) : Prop :=
  match n with Rational x => rat_ok x | _ => True end.

(** [enum NInterval { InfSup(Number, Number), Point(Number) }], with the
    variants as [NInfSup] and [NPoint], as [InfSup] is the type above, and
    its [fn inf(&self) -> &Number], [fn sup(&self) -> &Number] and
    [fn is_common_interval(&self) -> bool]. *)
Inductive NInterval : Type := NInfSup (a b : Number) | NPoint (a : Number).

(** [const EMPTY: Self] of [NInterval] *)
Definition n_EMPTY : NInterval := NInfSup Infinity NegInfinity.

Definition ninf (x : NInterval) : Number :=
  match x with NInfSup a _ => a | NPoint a => a end.

Definition nsup (x : NInterval) : Number :=
  match x with NInfSup _ b => b | NPoint a => a end.

Definition nis_common_interval (x : NInterval) : bool :=
  match ninf x, nsup x with Rational _, Rational _ => true | _, _ => false end.

(** [x == NInterval::EMPTY], by the derived [PartialEq], where
    [NInterval::EMPTY] is [Self::InfSup(Number::Infinity, Number::NegInfinity)]. *)
Definition nis_empty (x : NInterval) : bool :=
  match x with NInfSup Infinity NegInfinity => true | _ => false end.

(** What the grammar guarantees of the [NInterval]s that it returns,
    which is not proved: [x] is [NInterval::EMPTY], or its lower bound is
    at most its upper bound, the lower bound is not [Infinity] and the
    upper bound is not [NegInfinity]. [infsup_interval] tests the latter
    before it returns [InfSup(a, b)], and the other rules return
    [NInterval::EMPTY], [NInterval::ENTIRE], a [Point] of a [Rational], or,
    in [uncertain_interval], bounds that are [center - radius] or [center],
    and [center + radius] or [center], for a radius that is not negative,
    or [NegInfinity] and [Infinity]. Each bound has [number_ok]. *)
Definition ninterval_ok (x : NInterval) : Prop :=
  (nis_empty x = true \/
   (number_le (ninf x) (nsup x) /\ ninf x <> Infinity /\ nsup x <> NegInfinity)) /\
  number_ok (ninf x) /\ number_ok (nsup x).

(** [struct DecNInterval { x: NInterval, d: Decoration }], with its fields
    as [nx] and [nd]. *)
Record DecNInterval : Type := { nx : NInterval; nd : Decoration }.

(** [const EMPTY: Self] and [const NAI: Self] of [DecNInterval] *)
Definition dn_EMPTY : DecNInterval := {| nx := n_EMPTY; nd := Trv |}.
Definition dn_NAI : DecNInterval := {| nx := n_EMPTY; nd := Ill |}.

(** [fn new(x: NInterval) -> Self] of [DecNInterval] *)
Definition dn_new (x : NInterval) : DecNInterval :=
  let d :=
    if nis_empty x then Trv
    else if negb (nis_common_interval x) then Dac
    else Com in
  {| nx := x; nd := d |}.

(** [fn set_dec(x: NInterval, d: Decoration) -> Self] of [DecNInterval],
    which only the grammar calls. *)
Definition dn_set_dec (x : NInterval) (d : Decoration) : DecNInterval :=
  if dec_eqb d Ill then dn_NAI
  else if nis_empty x then dn_EMPTY
  else if dec_eqb d Com && negb (nis_common_interval x) then
    {| nx := x; nd := Dac |}
  else {| nx := x; nd := d |}.

(** The arm [(Ok(x), Some(d))] of the closure that [decorated_interval]
    passes to [map], for a literal [x] with the decoration [d], with
    [Ok(xd)] as [Some xd] and the [Err] as [None]. *)
Definition dn_decorated (x : NInterval) (d : Decoration) :
    option DecNInterval :=
  let xd := dn_set_dec x d in
  if dec_eqb (nd xd) d then Some xd else None.

(** What the grammar guarantees of each [DecNInterval] [x] that it
    returns: [nx x] has [ninterval_ok], [nd x] is [com] only if both bounds
    of [nx x] are [Rational]s, [NInterval::EMPTY] is decorated only [trv]
    or [ill], and only [NInterval::EMPTY] is decorated [ill].
    [decorated_interval] returns [DecNInterval::NAI] for [[nai]], and for
    a literal whose [NInterval] is [n], [DecNInterval::new(n)] if it has
    no decoration, and if it has the decoration [d], the [y] of
    [dn_decorated n d] if that is [Some y], and otherwise rejects the
    literal. [ParseDec.v] proves [dec_ninterval_ok] of [dn_NAI]
    ([dn_NAI_ok]), and, for an [n] with [ninterval_ok], of [dn_new n]
    ([dn_new_ok]) and of the [y] of a [Some y] that [dn_decorated n d]
    returns ([dn_decorated_ok]). That the [n] of each literal has
    [ninterval_ok], and that the [nom] combinators of [decorated_interval]
    return what is said above, is checked by reading, not proved. *)
Definition dec_ninterval_ok (x : DecNInterval) : Prop :=
  ninterval_ok (nx x) /\
  (nd x = Com -> nis_common_interval (nx x) = true) /\
  (nis_empty (nx x) = true -> nd x = Trv \/ nd x = Ill) /\
  (nd x = Ill -> nis_empty (nx x) = true).

(** [struct F64 { f: f64, inexact: bool, overflow: bool }], with its fields
    as [f64_f], [f64_inexact] and [f64_overflow]. *)
Record F64 : Type := { f64_f : f64; f64_inexact : bool; f64_overflow : bool }.

(** [f64::is_infinite] *)
Definition f64_is_infinite (x : f64) : bool :=
  match x with B754_infinity _ => true | _ => false end.

(** [enum Scaled { Huge, Tiny, Mid(u128, i32, bool) }] *)
Inductive Scaled : Type := Huge | Tiny | Mid (q e : Z) (sticky : bool).

(** [fn scale(x: &Rat) -> Scaled]. The [i128] operations are checked,
    [i128::from] of a [u64] or an [i32] keeps the value, and [as] keeps the
    low bits, as a cast between integers does. [a.bits()],
    [Nat::pow5(k)], [&a * &b], [&a << s], [a.div_rem(&b)], which panics for
    [b = 0], [a.low_u128()] and [a.is_zero()] of [Nat]s are
    [NatLimbs.bits_z a], [NatLimbs.pow5_z k], [NatLimbs.mul_z a b],
    [NatLimbs.shl_z a s], [NatLimbs.div_rem_z a b], [NatLimbs.low_u128_z a]
    and [NatLimbs.is_zero_z a], as the comment of this section says. *)
Definition scale (x : Rat) : option Scaled :=
  let e2 := rat_e2 x in
  let e5 := rat_e5 x in
  let* t := checked_i 128 (NatLimbs.bits_z (rat_num x) - NatLimbs.bits_z (rat_den x)) in
  let* b0 := checked_i 128 (t + e2) in
  let* lohi :=
    if 0 <=? e5 then
      let* lo5 := checked_i 128 (2 * e5) in
      let* hi5 := checked_i 128 (3 * e5) in
      Some (lo5, hi5)
    else
      let* lo5 := checked_i 128 (3 * e5) in
      let* hi5 := checked_i 128 (2 * e5) in
      Some (lo5, hi5) in
  let (lo5, hi5) := lohi in
  let* u := checked_i 128 (b0 + lo5) in
  if 1025 <=? u then Some Huge else
  let* v := checked_i 128 (b0 + hi5) in
  if v <=? -1075 then Some Tiny else
  (* [x.e5.unsigned_abs()] is [Z.abs e5]. *)
  let* p := NatLimbs.pow5_z (Z.abs e5) in
  let* nd :=
    if 0 <=? e5 then
      let* n := NatLimbs.mul_z (rat_num x) p in Some (n, rat_den x)
    else
      let* d := NatLimbs.mul_z (rat_den x) p in Some (rat_num x, d) in
  let (n, d) := nd in
  let* t' := checked_i 128 (NatLimbs.bits_z n - NatLimbs.bits_z d) in
  let* b := checked_i 128 (t' + e2) in
  if 1025 <=? b then Some Huge else
  if b <=? -1075 then Some Tiny else
  let* e := checked_i 128 (b - 56) in
  let* sh := checked_i 128 (e2 - e) in
  let* qr :=
    if 0 <=? sh then
      (* [sh as u64] *)
      let s := sh mod 2 ^ 64 in
      NatLimbs.div_rem_z (NatLimbs.shl_z n s) d
    else
      let* ns := checked_i 128 (- sh) in
      (* [(-sh) as u64] *)
      let s := ns mod 2 ^ 64 in
      NatLimbs.div_rem_z n (NatLimbs.shl_z d s) in
  let (q, r) := qr in
  (* [e as i32], which keeps the low 32 bits of [e] as a two's complement
     [i32]. *)
  let e32 := (e + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31 in
  Some (Mid (NatLimbs.low_u128_z q) e32 (negb (NatLimbs.is_zero_z r))).

(** [fn round_up_scaled(neg: bool, s: &Scaled) -> f64], where
    [f64::MIN], [f64::INFINITY], [-0.0] and [f64::from_bits(1)] are
    [min_f64], [infinity], [B754_zero true] and [from_bits 1]. *)
Definition round_up_scaled (neg : bool) (s : Scaled) : option f64 :=
  match s with
  | Huge => Some (if neg then min_f64 else infinity)
  | Tiny => Some (if neg then B754_zero true else from_bits 1)
  | Mid q e sticky => Generic.round_up_exact neg q e sticky
  end.

(** [fn rational_to_f64(x: &Rat, infsup: InfSup) -> F64], where
    [x.num.is_zero()] is [NatLimbs.is_zero_z (rat_num x)], [0.0] is
    [zero], [-round_up_scaled(..)] is [opp], [up != down] is
    [negb (eq up down)], and [f.is_infinite()] is [f64_is_infinite f]. *)
Definition rational_to_f64 (x : Rat) (infsup : InfSup) : option F64 :=
  if NatLimbs.is_zero_z (rat_num x) then
    Some {| f64_f := zero; f64_inexact := false; f64_overflow := false |}
  else
    let* s := scale x in
    let* up := round_up_scaled (rat_neg x) s in
    let* down := round_up_scaled (negb (rat_neg x)) s in
    let down := opp down in
    let f := match infsup with Inf => down | Sup => up end in
    Some {| f64_f := f; f64_inexact := negb (eq up down); f64_overflow := f64_is_infinite f |}.

(** [fn number_to_f64(n: &Number, infsup: InfSup) -> F64], where
    [f64::NEG_INFINITY] and [f64::INFINITY] are [B754_infinity true] and
    [B754_infinity false]. *)
Definition number_to_f64 (n : Number) (infsup : InfSup) : option F64 :=
  match n with
  | NegInfinity =>
      Some {| f64_f := B754_infinity true; f64_inexact := false; f64_overflow := false |}
  | Rational r => rational_to_f64 r infsup
  | Infinity =>
      Some {| f64_f := B754_infinity false; f64_inexact := false; f64_overflow := false |}
  end.

(** The functions of [src/format/digits.rs] that give the digits of a
    finite nonzero bound of an interval that [src/format.rs] prints,
    rounded in the direction of the bound: [fixed] for [{}] of [Display],
    [sci] for [{:e}] of [LowerExp] and [hex] for [{:x}] of [LowerHex], as an
    integer [d] and an exponent [k] of the radix, 10 or 2. The rest of
    [src/format.rs], which writes the text of [d] and [k] with
    [Nat::to_dec], the point, the zeros, the exponent and the sign, and
    the text of zeros and infinities, is not modelled. As in the section
    above, each [Nat] is the [Z] that it holds, with the limbs
    [NatLimbs.to_limbs] of that [Z], and each of its operations is the loop
    of [NatLimbs] on those limbs, through its wrapper on [Z]s. [usize] is
    [u64], as on 64-bit targets: the model does not cover 32-bit targets,
    on which it is [u32]. *)

Definition radix16 : radix := Build_radix 16 eq_refl.

(** [fn decompose(x: f64) -> (u64, i64)], where [!(1 << 63)] of a [u64]
    is [2 ^ 63 - 1]. *)
Definition format_decompose (x : f64) : option (Z * Z) :=
  let c := Z.land (to_bits x) (2 ^ 63 - 1) in
  let be := Z.shiftr c 52 in
  let m := Z.land c (Z.shiftl 1 52 - 1) in
  let* m := if be =? 0 then Some m else checked_u 64 (m + Z.shiftl 1 52) in
  (* [be.max(1) as i64] *)
  let b := (Z.max be 1 + 2 ^ 63) mod 2 ^ 64 - 2 ^ 63 in
  let* e := checked_i 64 (b - 1075) in
  Some (m, e).

(** [fn exact_dec(x: f64) -> (Nat, i64)], where [Nat::from_u64(m)],
    [&m << s], [&a * &b] and [Nat::pow5(k)] are [NatLimbs.from_u64_z m],
    [NatLimbs.shl_z m s], [NatLimbs.mul_z a b] and [NatLimbs.pow5_z k]. *)
Definition format_exact_dec (x : f64) : option (Z * Z) :=
  let* (m, e) := format_decompose x in
  let m := NatLimbs.from_u64_z m in
  if 0 <=? e then
    (* [e as u64] *)
    Some (NatLimbs.shl_z m (e mod 2 ^ 64), 0)
  else
    let* ne := checked_i 64 (- e) in
    (* [-e as u32] *)
    let* p := NatLimbs.pow5_z (ne mod 2 ^ 32) in
    let* n := NatLimbs.mul_z m p in
    Some (n, e).

(** [fn away(x: f64, up: bool) -> bool], where [x.is_sign_negative()] is
    [Bsign x], as [x] is not NaN here, and [a != b] is [negb (Bool.eqb a b)]. *)
Definition format_away (x : f64) (up : bool) : bool := negb (Bool.eqb (Bsign x) up).

(** [fn cut_dec(n: Nat, s: i64, t: i64, away: bool) -> (Nat, i64)], where
    [Nat::pow5(k)], [&a << s], [n.div_rem(&b)], which panics for [b = 0],
    [r.is_zero()], [&a + &b] and [Nat::from_u64(x)] are
    [NatLimbs.pow5_z k], [NatLimbs.shl_z a s], [NatLimbs.div_rem_z n b],
    [NatLimbs.is_zero_z r], [NatLimbs.add_z a b] and
    [NatLimbs.from_u64_z x], and [u64::from] keeps the value. *)
Definition format_cut_dec (n s t : Z) (away : bool) : option (Z * Z) :=
  if t <=? s then Some (n, s) else
  let* ts := checked_i 64 (t - s) in
  (* [(t - s) as u32] *)
  let j := ts mod 2 ^ 32 in
  let* p := NatLimbs.pow5_z j in
  let* (q, r) := NatLimbs.div_rem_z n (NatLimbs.shl_z p j) in
  if away && negb (NatLimbs.is_zero_z r) then Some (NatLimbs.add_z q (NatLimbs.from_u64_z 1), t)
  else Some (q, t).

(** [fn cut(x: f64, t: i64, away: bool) -> (Nat, i64)], where [e.min(0)]
    is [Z.min e 0], [exact_dec(x).0] is the first of the pair that
    [format_exact_dec x] gives, and [Nat::from_u64(m)], [Nat::pow5(k)],
    [&a * &b], [&a >> j] and [&a + &b] are [NatLimbs.from_u64_z m],
    [NatLimbs.pow5_z k], [NatLimbs.mul_z a b], [NatLimbs.shr_z a j] and
    [NatLimbs.add_z a b]. *)
Definition format_cut (x : f64) (t : Z) (away : bool) : option (Z * Z) :=
  let* (m, e) := format_decompose x in
  let s := Z.min e 0 in
  if t <=? s then format_exact_dec x
  else if t <=? 0 then
    let* te := checked_i 64 (t - e) in
    (* [(t - e) as u64] *)
    let j := te mod 2 ^ 64 in
    let* nt := checked_i 64 (- t) in
    (* [-t as u32] *)
    let* p := NatLimbs.pow5_z (nt mod 2 ^ 32) in
    let* n := NatLimbs.mul_z (NatLimbs.from_u64_z m) p in
    let q := NatLimbs.shr_z n j in
    (* [j >= 64 || m & ((1 << j) - 1) != 0] is only evaluated if [away],
       and its second test only if [j < 64]. *)
    let* inexact :=
      if away then
        if 64 <=? j then Some true
        else
          let* b := shl 64 1 j in
          let* mask := checked_u 64 (b - 1) in
          Some (negb (Z.land m mask =? 0))
      else Some false in
    if inexact then Some (NatLimbs.add_z q (NatLimbs.from_u64_z 1), t) else Some (q, t)
  else
    let* (n, _) := format_exact_dec x in
    format_cut_dec n s t away.

(** [fn fixed(x: f64, p: usize, up: bool) -> (Nat, i64)], where
    [ALL_DIGITS] is 1100. *)
Definition format_fixed (x : f64) (p : Z) (up : bool) : option (Z * Z) :=
  (* [p.min(ALL_DIGITS) as i64] *)
  let c := (Z.min p 1100 + 2 ^ 63) mod 2 ^ 64 - 2 ^ 63 in
  let* t := checked_i 64 (- c) in
  format_cut x t (format_away x up).

(** [fn ge_pow10(m: u64, e: i64, k: i64) -> bool], where
    [Nat::from_u64(m)], [Nat::pow5(k)], [&a << s], [&a * &b] and [n.bits()]
    are [NatLimbs.from_u64_z m], [NatLimbs.pow5_z k], [NatLimbs.shl_z a s],
    [NatLimbs.mul_z a b] and [NatLimbs.bits_z n], and [a >= b] of [Nat]s is
    whether [NatLimbs.cmp_z a b] is not [Lt]. *)
Definition format_ge_pow10 (m e k : Z) : option bool :=
  let m := NatLimbs.from_u64_z m in
  if 0 <=? k then
    (* [k as u32] *)
    let* p := NatLimbs.pow5_z (k mod 2 ^ 32) in
    if k <=? e then
      let* ek := checked_i 64 (e - k) in
      (* [(e - k) as u64] *)
      match NatLimbs.cmp_z (NatLimbs.shl_z m (ek mod 2 ^ 64)) p with
      | Lt => Some false
      | _ => Some true
      end
    else
      let* ke := checked_i 64 (k - e) in
      (* [(k - e) as u64] *)
      match NatLimbs.cmp_z m (NatLimbs.shl_z p (ke mod 2 ^ 64)) with
      | Lt => Some false
      | _ => Some true
      end
  else
    (* [e >= k || ...] evaluates the rest only if [e < k]. *)
    if k <=? e then Some true else
    let* nk := checked_i 64 (- k) in
    (* [-k as u32] *)
    let* p := NatLimbs.pow5_z (nk mod 2 ^ 32) in
    let* n := NatLimbs.mul_z m p in
    let* ke := checked_i 64 (k - e) in
    (* [(k - e) as u64] *)
    Some (ke mod 2 ^ 64 <? NatLimbs.bits_z n).

(** [fn lead(m: u64, e: i64) -> i64], where [i64::from] keeps the value,
    and [>> 20] of an [i64] is [Z.shiftr], which rounds toward -∞ as Rust's
    does. *)
Definition format_lead (m e : Z) : option Z :=
  let* b1 := checked_i 64 (e + 63) in
  let* b := checked_i 64 (b1 - leading_zeros 64 m) in
  let* gb := checked_i 64 (b * 315653) in
  let g := Z.shiftr gb 20 in
  let* g1 := checked_i 64 (g + 1) in
  let* ge := format_ge_pow10 m e g1 in
  if ge then Some g1 else Some g.

(** [fn sci(x: f64, p: usize, up: bool) -> (Nat, i64)] *)
Definition format_sci (x : f64) (p : Z) (up : bool) : option (Z * Z) :=
  let* (m, e) := format_decompose x in
  let* l := format_lead m e in
  (* [p.min(ALL_DIGITS) as i64] *)
  let c := (Z.min p 1100 + 2 ^ 63) mod 2 ^ 64 - 2 ^ 63 in
  let* t := checked_i 64 (l - c) in
  format_cut x t (format_away x up).

(** [fn cut_bin(m: u64, j: u32, away: bool) -> u64] *)
Definition format_cut_bin (m j : Z) (away : bool) : option Z :=
  let* q := shr 64 m j in
  (* [m & ((1 << j) - 1) != 0] is only evaluated if [away]. *)
  let* inexact :=
    if away then
      let* p := shl 64 1 j in
      let* mask := checked_u 64 (p - 1) in
      Some (negb (Z.land m mask =? 0))
    else Some false in
  if inexact then checked_u 64 (q + 1) else Some q.

(** [fn hex(x: f64, p: Option<usize>, up: bool) -> (u64, i64)], where
    [i64::from] keeps the value, and [ex.rem_euclid(4)] and
    [ex.div_euclid(4)] are [ex mod 4] and [ex / 4]. *)
Definition format_hex (x : f64) (p : option Z) (up : bool) : option (Z * Z) :=
  let* (m, e) := format_decompose x in
  let* lz := checked_u 32 (leading_zeros 64 m - 11) in
  let* m53 := shl 64 m lz in
  let* ex1 := checked_i 64 (e + 52) in
  let* ex := checked_i 64 (ex1 - lz) in
  let away := format_away x up in
  if match p with Some p0 => p0 =? 0 | None => false end then
    let* d := format_cut_bin m53 49 away in
    let* k := checked_i 64 (ex - 3) in
    Some (d, k)
  else
    let* d14 := shl 64 m53 (ex mod 4) in
    let* k1 := checked_i 64 (4 * (ex / 4)) in
    let* k := checked_i 64 (k1 - 52) in
    match p with
    | Some p0 =>
        if p0 <? 13 then
          (* [p as u32] *)
          let* j1 := checked_u 32 (13 - p0 mod 2 ^ 32) in
          let* j := checked_u 32 (4 * j1) in
          let* d := format_cut_bin d14 j away in
          let* k' := checked_i 64 (k + j) in
          Some (d, k')
        else Some (d14, k)
    | None => Some (d14, k)
    end.

Module Interval.

(** [pub const EMPTY: Self], i.e. [[NaN; NaN]]. *)
Definition EMPTY : Interval := {| rep := (B754_nan, B754_nan) |}.

(** [const_interval!(a, b)], which [transmute]s [[-(a), b]] into an
    [Interval]. It does not compile unless
    [a <= b && a != f64::INFINITY && b != f64::NEG_INFINITY]. *)
Definition const_interval (a b : f64) : Interval := {| rep := (opp a, b) |}.

(** [$a <= $b && $a != f64::INFINITY && $b != f64::NEG_INFINITY], which
    [const_interval!(a, b)] asserts in a [const], so that it does not
    compile unless this is [true]. Its [&&] gives the same value as Rocq's,
    and [a != b] is [!(a == b)]. *)
Definition const_interval_ok (a b : f64) : bool :=
  le a b && negb (eq a (B754_infinity false)) && negb (eq b (B754_infinity true)).

(** [pub const ENTIRE: Self], i.e.
    [const_interval!(f64::NEG_INFINITY, f64::INFINITY)], where
    [f64::NEG_INFINITY] and [f64::INFINITY] are [B754_infinity true] and
    [B754_infinity false]. *)
Definition ENTIRE : Interval :=
  const_interval (B754_infinity true) (B754_infinity false).

(** The other constants of [Interval] in [src/constants.rs], from [E] to
    [TAU]. Each is [const_interval!(a, b)] for two decimal literals [a] and
    [b], which rustc rounds to the nearest [f64]s. They are given here by
    the bit patterns of those [f64]s, below a comment that gives [a] and
    [b]. The test [tests/model_constants.rs] checks that the definitions
    below are those of these constants, each once, that their bit patterns
    are those of the bounds of the Rust constants, and that [a] and [b] in
    the comment above each round to nearest to them. It reads only a
    definition in the form [Definition C : Interval :=] at the start of a
    line, with [const_interval (from_bits 0x...) (from_bits 0x...).] on the
    next line, right below a comment whose text is
    [pub const C: Self = const_interval!(a, b)] in square brackets, on one
    line or more, so keep each in that form. *)

(** [pub const E: Self = const_interval!(2.718281828459045, 2.7182818284590455)] *)
Definition E : Interval :=
  const_interval (from_bits 0x4005bf0a8b145769) (from_bits 0x4005bf0a8b14576a).

(** [pub const FRAC_1_PI: Self =
    const_interval!(0.31830988618379064, 0.3183098861837907)] *)
Definition FRAC_1_PI : Interval :=
  const_interval (from_bits 0x3fd45f306dc9c882) (from_bits 0x3fd45f306dc9c883).

(** [pub const FRAC_1_SQRT_2: Self =
    const_interval!(0.7071067811865475, 0.7071067811865476)] *)
Definition FRAC_1_SQRT_2 : Interval :=
  const_interval (from_bits 0x3fe6a09e667f3bcc) (from_bits 0x3fe6a09e667f3bcd).

(** [pub const FRAC_2_PI: Self =
    const_interval!(0.6366197723675813, 0.6366197723675814)] *)
Definition FRAC_2_PI : Interval :=
  const_interval (from_bits 0x3fe45f306dc9c882) (from_bits 0x3fe45f306dc9c883).

(** [pub const FRAC_2_SQRT_PI: Self =
    const_interval!(1.1283791670955126, 1.1283791670955128)] *)
Definition FRAC_2_SQRT_PI : Interval :=
  const_interval (from_bits 0x3ff20dd750429b6d) (from_bits 0x3ff20dd750429b6e).

(** [pub const FRAC_PI_2: Self =
    const_interval!(1.5707963267948966, 1.5707963267948968)] *)
Definition FRAC_PI_2 : Interval :=
  const_interval (from_bits 0x3ff921fb54442d18) (from_bits 0x3ff921fb54442d19).

(** [pub const FRAC_PI_3: Self =
    const_interval!(1.0471975511965976, 1.0471975511965979)] *)
Definition FRAC_PI_3 : Interval :=
  const_interval (from_bits 0x3ff0c152382d7365) (from_bits 0x3ff0c152382d7366).

(** [pub const FRAC_PI_4: Self =
    const_interval!(0.7853981633974483, 0.7853981633974484)] *)
Definition FRAC_PI_4 : Interval :=
  const_interval (from_bits 0x3fe921fb54442d18) (from_bits 0x3fe921fb54442d19).

(** [pub const FRAC_PI_6: Self =
    const_interval!(0.5235987755982988, 0.5235987755982989)] *)
Definition FRAC_PI_6 : Interval :=
  const_interval (from_bits 0x3fe0c152382d7365) (from_bits 0x3fe0c152382d7366).

(** [pub const FRAC_PI_8: Self =
    const_interval!(0.39269908169872414, 0.3926990816987242)] *)
Definition FRAC_PI_8 : Interval :=
  const_interval (from_bits 0x3fd921fb54442d18) (from_bits 0x3fd921fb54442d19).

(** [pub const LN_10: Self = const_interval!(2.3025850929940455, 2.302585092994046)] *)
Definition LN_10 : Interval :=
  const_interval (from_bits 0x40026bb1bbb55515) (from_bits 0x40026bb1bbb55516).

(** [pub const LN_2: Self = const_interval!(0.6931471805599453, 0.6931471805599454)] *)
Definition LN_2 : Interval :=
  const_interval (from_bits 0x3fe62e42fefa39ef) (from_bits 0x3fe62e42fefa39f0).

(** [pub const LOG10_2: Self =
    const_interval!(0.30102999566398114, 0.3010299956639812)] *)
Definition LOG10_2 : Interval :=
  const_interval (from_bits 0x3fd34413509f79fe) (from_bits 0x3fd34413509f79ff).

(** [pub const LOG10_E: Self =
    const_interval!(0.4342944819032518, 0.43429448190325187)] *)
Definition LOG10_E : Interval :=
  const_interval (from_bits 0x3fdbcb7b1526e50e) (from_bits 0x3fdbcb7b1526e50f).

(** [pub const LOG2_10: Self =
    const_interval!(3.321928094887362, 3.3219280948873626)] *)
Definition LOG2_10 : Interval :=
  const_interval (from_bits 0x400a934f0979a371) (from_bits 0x400a934f0979a372).

(** [pub const LOG2_E: Self =
    const_interval!(1.4426950408889634, 1.4426950408889636)] *)
Definition LOG2_E : Interval :=
  const_interval (from_bits 0x3ff71547652b82fe) (from_bits 0x3ff71547652b82ff).

(** [pub const PI: Self = const_interval!(3.141592653589793, 3.1415926535897936)] *)
Definition PI : Interval :=
  const_interval (from_bits 0x400921fb54442d18) (from_bits 0x400921fb54442d19).

(** [pub const SQRT_2: Self = const_interval!(1.414213562373095, 1.4142135623730951)] *)
Definition SQRT_2 : Interval :=
  const_interval (from_bits 0x3ff6a09e667f3bcc) (from_bits 0x3ff6a09e667f3bcd).

(** [pub const TAU: Self = const_interval!(6.283185307179586, 6.283185307179587)] *)
Definition TAU : Interval :=
  const_interval (from_bits 0x401921fb54442d18) (from_bits 0x401921fb54442d19).

(** [pub(crate) fn with_infsup_raw(a: f64, b: f64) -> Self] *)
Definition with_infsup_raw (a b : f64) : Interval :=
  {| rep := Generic.constant (opp a) b |}.

(** [pub(crate) fn inf_raw(self) -> f64] and
    [pub(crate) fn sup_raw(self) -> f64] *)
Definition inf_raw (self : Interval) : f64 := opp (fst (rep self)).
Definition sup_raw (self : Interval) : f64 := snd (rep self).

(** [fn try_from((a, b): (f64, f64)) -> Result<Self>] of
    [impl TryFrom<(f64, f64)> for Interval], with [Ok(x)] as [Some x] and
    the [Err] as [None]. *)
Definition try_from (a b : f64) : option Interval :=
  if le a b && negb (eq a (B754_infinity false)) && negb (eq b (B754_infinity true))
  then Some (with_infsup_raw a b)
  else None.

(** [pub fn try_from_be_bytes(bytes: [u8; 16]) -> Option<Self>],
    [try_from_le_bytes] and [try_from_ne_bytes] of [Interval], which
    [impl_try_from_bytes!] in [src/bytes.rs] defines. [a] and [b] are the
    floats that [f64::from_be_bytes] and so on decode from [bytes[..8]] and
    [bytes[8..16]], and [0.0] is +0. [a.is_sign_negative()] is Flocq's
    [Bsign a], and [b.is_sign_positive()] is [negb (Bsign b)], which differ
    from Rust only for a NaN, for which [a <= b] is false, so the condition
    is false either way. *)
Definition try_from_bytes (a b : f64) : option Interval :=
  if le a b
     && negb (eq a (B754_infinity false))
     && negb (eq b (B754_infinity true))
     && (negb (eq a zero) || Bsign a)
     && (negb (eq b zero) || negb (Bsign b))
  then Some (with_infsup_raw a b)
  else if eq a (B754_infinity false) && eq b (B754_infinity true) then Some EMPTY
  else None.

(** [fn try_from_ninterval_exact(x: NInterval) -> Result<Self>] in
    [src/parse.rs], with [Ok(x)] as [Some (Some x)], the [Err] as
    [Some None], and a panic as [None].
    [unwrap_or(Self::EMPTY)] is the [match]. *)
Definition try_from_ninterval_exact (x : NInterval) : option (option Interval) :=
  let* a := number_to_f64 (ninf x) Inf in
  let* b := number_to_f64 (nsup x) Sup in
  let x := match try_from (f64_f a) (f64_f b) with Some x => x | None => EMPTY end in
  Some (if f64_inexact a || f64_inexact b then None else Some x).

(** [pub fn is_common_interval(self) -> bool] *)
Definition is_common_interval (self : Interval) : bool :=
  Generic.all (Generic.lt (rep self) (Generic.splat infinity)).

(** [pub fn is_empty(self) -> bool], where [f64::is_nan] is Flocq's
    [is_nan]. *)
Definition is_empty (self : Interval) : bool := is_nan (fst (rep self)).

(** [pub fn is_singleton(self) -> bool] *)
Definition is_singleton (self : Interval) : bool :=
  eq (inf_raw self) (sup_raw self).

(** [pub fn contains(self, rhs: f64) -> bool], where [f64::is_finite] is
    Flocq's [is_finite], which is true exactly for the floats that are
    neither infinite nor NaN, as [f64::is_finite] is, and whose [&] on
    [bool]s gives the same value as [&&]. *)
Definition contains (self : Interval) (rhs : f64) : bool :=
  is_finite rhs &&
  Generic.all (Generic.le (Generic.neg0 (Generic.splat rhs)) (rep self)).

(** [pub(crate) fn either_empty(self, rhs: Self) -> bool], whose [|] on
    [bool]s gives the same value as [||]. *)
Definition either_empty (self rhs : Interval) : bool :=
  is_empty self || is_empty rhs.

(** [pub fn convex_hull(self, rhs: Self) -> Self] in [src/set_op.rs]. Each
    [return] is the value of an [if] whose [else] holds the rest of the
    body. *)
Definition convex_hull (self rhs : Interval) : Interval :=
  if is_empty self then rhs
  else if is_empty rhs then self
  else {| rep := Generic.max (rep self) (rep rhs) |}.

(** [pub fn intersection(self, rhs: Self) -> Self] in [src/set_op.rs],
    whose [return] is the value of an [if] whose [else] holds the rest of
    the body *)
Definition intersection (self rhs : Interval) : Interval :=
  if either_empty self rhs then EMPTY
  else
    let i := {| rep := Generic.min (rep self) (rep rhs) |} in
    if gt (inf_raw i) (sup_raw i) then EMPTY else i.

(** [pub fn interior(self, rhs: Self) -> bool] in [src/boolean.rs], whose
    [||] and [&&] give the same values as Rocq's. *)
Definition interior (self rhs : Interval) : bool :=
  let l :=
    is_empty self || lt (sup_raw self) (sup_raw rhs) ||
    Generic.all
      (Generic.eq (Generic.shuffle13 (rep self) (rep rhs)) (Generic.splat infinity)) in
  let r :=
    is_empty self || lt (inf_raw rhs) (inf_raw self) ||
    Generic.all
      (Generic.eq (Generic.shuffle02 (rep self) (rep rhs)) (Generic.splat infinity)) in
  l && r.

(** [pub fn subset(self, rhs: Self) -> bool] in [src/boolean.rs], whose [|]
    on [bool]s gives the same value as [||]. *)
Definition subset (self rhs : Interval) : bool :=
  is_empty self || Generic.all (Generic.le (rep self) (rep rhs)).

(** [pub(crate) fn classify_with<S: Simd>(self, s: S) -> IntervalClass],
    for an [s] whose backend is the portable one and whose
    [s.classify_bits(&self.rep)] is [pub(crate) fn classify_bits(x: &F64X2)
    -> u8] of [src/classify.rs], written inline here, whose [let x = *x]
    reads [rep self]. That is every [s] whose backend is the portable one
    but [Baseline] and [CrateBaseline] in an x86-64 build without
    [sse4.2], such as plain [x86-64], and without the feature
    [force-generic], whose [classify_bits] is that of [src/simd/x86_64.rs].
    [pub(crate) fn classify(self) -> IntervalClass] is
    [self.classify_with(Baseline)]. The casts [bitmask(...) as u8] in
    [classify_bits] keep the value, which is below 4, and are left out. *)
Definition classify (self : Interval) : option IntervalClass :=
  let zero := Generic.splat zero in
  let ge_zero := Generic.bitmask (Generic.ge (rep self) zero) in
  let le_zero := Generic.bitmask (Generic.le (rep self) zero) in
  let* l := shl 8 le_zero 2 in
  transmute_class (Z.lor l ge_zero).

(** [pub(crate) fn classify2_with<S: Simd>(self, s: S, rhs: Self) ->
    IntervalClass2], for an [s] for which [classify] above transcribes
    [classify_with], where the casts [self.classify_with(s) as u8] and
    [rhs.classify_with(s) as u8] are [class_discriminant];
    [pub(crate) fn classify2(self, rhs: Self) -> IntervalClass2] is
    [self.classify2_with(Baseline, rhs)]. *)
Definition classify2 (self rhs : Interval) :
    option (IntervalClass * IntervalClass) :=
  let* c1 := classify self in
  let* c2 := classify rhs in
  let* l := shl 8 (class_discriminant c1) 4 in
  transmute_class2 (Z.lor l (class_discriminant c2)).

(** [pub fn abs(self) -> Self] *)
Definition abs (self : Interval) : option Interval :=
  let* c := classify self in
  match c with
  | CE | CP0 | CP1 | CZ => Some self
  | CM =>
      let x := rep self in
      let r := Generic.max x (Generic.swap x) in
      Some {| rep := Generic.shuffle02 (Generic.splat zero) r |}
  | CN0 | CN1 => Some {| rep := Generic.swap (rep self) |}
  end.

(** [pub fn ceil(self) -> Self] *)
Definition ceil (self : Interval) : Interval :=
  let x := Generic.neg0 (rep self) in
  let r := Generic.ceil x in
  {| rep := Generic.neg0 r |}.

(** [pub fn floor(self) -> Self] *)
Definition floor (self : Interval) : Interval :=
  let x := Generic.neg0 (rep self) in
  let r := Generic.floor x in
  {| rep := Generic.neg0 r |}.

(** [pub fn max(self, rhs: Self) -> Self]. It branches on the backend's
    [HAS_MAXIMUM], which is [true] in [generic.rs] and [false] in
    [x86_64.rs], so it is the argument [has_maximum], as [HAS_FMA] is for
    [mul]. *)
Definition max (has_maximum : bool) (self rhs : Interval) : Interval :=
  if has_maximum then
    let min := Generic.minimum (rep self) (rep rhs) in
    let max := Generic.maximum (rep self) (rep rhs) in
    {| rep := Generic.shuffle03 min max |}
  else if either_empty self rhs then EMPTY
  else
    let min := Generic.min (rep self) (rep rhs) in
    let max := Generic.max (rep self) (rep rhs) in
    {| rep := Generic.shuffle03 min max |}.

(** [pub fn min(self, rhs: Self) -> Self], with [has_maximum] as for
    [max]. *)
Definition min (has_maximum : bool) (self rhs : Interval) : Interval :=
  if has_maximum then
    let max := Generic.maximum (rep self) (rep rhs) in
    let min := Generic.minimum (rep self) (rep rhs) in
    {| rep := Generic.shuffle03 max min |}
  else if either_empty self rhs then EMPTY
  else
    let max := Generic.max (rep self) (rep rhs) in
    let min := Generic.min (rep self) (rep rhs) in
    {| rep := Generic.shuffle03 max min |}.

(** [pub fn round(self) -> Self] *)
Definition round (self : Interval) : Interval :=
  {| rep := Generic.round (rep self) |}.

(** [pub fn round_ties_even(self) -> Self] *)
Definition round_ties_even (self : Interval) : Interval :=
  {| rep := Generic.round_ties_even (rep self) |}.

(** [pub fn sign(self) -> Self], where [1.0] is [of_u64 1], as in
    [sqrt1_slow], and [-1.0] is [opp] of it, as Rust's [-1.0] negates the
    literal [1.0]. *)
Definition sign (self : Interval) : Interval :=
  if is_empty self then EMPTY
  else
    let zero := Generic.splat zero in
    let gt_zero_mask := Generic.gt (rep self) zero in
    let lt_zero_mask := Generic.lt (rep self) zero in
    let one_or_zero := Generic.and (Generic.splat (of_u64 1)) gt_zero_mask in
    let m_one_or_zero :=
      Generic.and (Generic.splat (opp (of_u64 1))) lt_zero_mask in
    let r := Generic.or one_or_zero m_one_or_zero in
    {| rep := r |}.

(** [pub fn sqrt_with<S: Simd>(self, s: S) -> Self], for an [s] whose
    backend is the portable one, in a build for a [target_arch] other than
    ["wasm32"]: the [else] arm of its [cfg_if!] ([sqrt_wasm32] below
    transcribes the other one); [pub fn sqrt(self) -> Self] is
    [self.sqrt_with(Baseline)]. Its [s.sqrt1_ru] and [s.sqrt_rd_ru] call
    [sqrt1_ru_impl::<HAS_FMA>] and [sqrt1_rd_impl::<HAS_FMA>], so
    [has_fma] is an argument, as for [mul]. [b >= 0.0] is [ge b zero], and
    [0.0] is +0. *)
Definition sqrt (has_fma : bool) (self : Interval) : option Interval :=
  let a := inf_raw self in
  let b := sup_raw self in
  if ge b zero then
    if le a zero then
      let* s := Generic.sqrt1_ru has_fma b in
      Some (with_infsup_raw zero s)
    else
      let* r := Generic.sqrt_rd_ru has_fma (Generic.neg0 (rep self)) in
      Some {| rep := Generic.neg0 r |}
  else Some EMPTY.

(** [pub fn sqrt_with<S: Simd>(self, s: S) -> Self], for an [s] whose
    backend is the portable one, in a build for [target_arch = "wasm32"]
    (whose [Baseline] has that backend without [target_feature =
    "simd128"], or with the [force-generic] feature): the arm of its
    [cfg_if!] for that target, which tests
    for the empty results twice; [pub fn sqrt(self) -> Self] is
    [self.sqrt_with(Baseline)]. [has_fma] is an argument, as in [sqrt]
    above. Each [return] is the value of an [if] whose [else] holds the
    rest of the body, and [0.0] is +0. *)
Definition sqrt_wasm32 (has_fma : bool) (self : Interval) : option Interval :=
  if is_empty self then Some EMPTY
  else
    let a := inf_raw self in
    let b := sup_raw self in
    if lt b zero then Some EMPTY
    else if le a zero then
      let* s := Generic.sqrt1_ru has_fma b in
      Some (with_infsup_raw zero s)
    else
      let* r := Generic.sqrt_rd_ru has_fma (Generic.neg0 (rep self)) in
      Some {| rep := Generic.neg0 r |}.

(** [pub fn trunc(self) -> Self] *)
Definition trunc (self : Interval) : Interval :=
  {| rep := Generic.trunc (rep self) |}.

(** [fn neg(self) -> Self] of [impl Neg for Interval] *)
Definition neg (self : Interval) : Interval :=
  {| rep := Generic.swap (rep self) |}.

(** [pub fn add_with<S: Simd>(self, s: S, rhs: Self) -> Self] of
    [impl Interval], for an [s] whose backend is the portable one;
    [fn add(self, rhs: Self) -> Self] of [impl Add for Interval] is
    [self.add_with(CrateBaseline, rhs)] *)
Definition add (self rhs : Interval) : option Interval :=
  let x := rep self in
  let y := rep rhs in
  let* r := Generic.add_ru x y in
  Some {| rep := r |}.

(** [pub fn sub_with<S: Simd>(self, s: S, rhs: Self) -> Self] of
    [impl Interval], for an [s] whose backend is the portable one;
    [fn sub(self, rhs: Self) -> Self] of [impl Sub for Interval] is
    [self.sub_with(CrateBaseline, rhs)] *)
Definition sub (self rhs : Interval) : option Interval :=
  let x := rep self in
  let y := Generic.swap (rep rhs) in
  let* r := Generic.add_ru x y in
  Some {| rep := r |}.

(** [pub fn cancel_minus(self, rhs: Self) -> Self], with [0.5] as [half]
    and [f64::INFINITY] as [infinity]. [wx > wy] is [gt wx wy], and
    [wx < wy] is [lt wx wy]. Each [return] is the value of an [if] whose
    [else] holds the rest of the body. It comes before [mul], which
    shadows the [mul] on floats that [0.5 * ma] is. *)
Definition cancel_minus (self rhs : Interval) : option Interval :=
  if is_empty self && (is_empty rhs || is_common_interval rhs) then Some EMPTY
  else if negb (is_common_interval self) || is_empty rhs
          || negb (is_common_interval rhs) then Some ENTIRE
  else
    let x := rep self in
    let y := rep rhs in
    let* z := Generic.sub_ru x y in
    let w_rn := Generic.hadd_rn x y in
    let '(wx, wy) := Generic.extract w_rn in
    let '(x, y, w_rn) :=
      if eq wx infinity && eq wy infinity then
        let '(ma, b) := Generic.extract x in
        let '(mc, d) := Generic.extract y in
        let x := Generic.constant (mul half ma) (mul half b) in
        let y := Generic.constant (mul half mc) (mul half d) in
        (x, y, Generic.hadd_rn x y)
      else (x, y, w_rn) in
    let '(wx, wy) := Generic.extract w_rn in
    if gt wx wy then Some {| rep := z |}
    else if lt wx wy then Some ENTIRE
    else
      let hi := Generic.max (Generic.shuffle02 x y) (Generic.shuffle13 x y) in
      let lo := Generic.min (Generic.shuffle02 x y) (Generic.shuffle13 x y) in
      let t := Generic.sub_rn hi w_rn in
      let dw := Generic.add_rn lo t in
      let '(dwx, dwy) := Generic.extract dw in
      if ge dwx dwy then Some {| rep := z |} else Some ENTIRE.

(** [pub fn cancel_plus(self, rhs: Self) -> Self], where [-rhs] is
    [neg rhs]. *)
Definition cancel_plus (self rhs : Interval) : option Interval :=
  cancel_minus self (neg rhs).

(** [pub(crate) fn zero() -> Self]. [zero], [sqr], [mul], [mul_add], the
    divisions, [recip] and [div] come last, as [zero], [mul], [mul_add] and
    [div] shadow the [zero], [mul], [mul_add] and [div] on floats, and
    [classify], [abs], [sign] and [sqrt] above use that [zero]. [sqr] and
    [div] come after [zero], which they call. *)
Definition zero : Interval := {| rep := Generic.splat zero |}.

(** [pub fn sqr_with<S: Simd>(self, s: S) -> Self], for an [s] whose
    backend is the portable one and for which [classify] transcribes
    [classify_with]; [pub fn sqr(self) -> Self] is
    [self.sqr_with(CrateBaseline)]. Its [s.mul_ru] calls
    [mul_ru_impl::<HAS_FMA>], or [mul_ru_rust_abi], whose body is that of
    [mul_ru_impl::<HAS_FMA>] up to eta, so [has_fma] is an argument, as for
    [mul]. [Self::zero()] is [zero], and [0.0] is the float [Model.zero],
    i.e. +0, which [zero] shadows here. *)
Definition sqr (has_fma : bool) (self : Interval) : option Interval :=
  let* c := classify self in
  match c with
  | CE => Some EMPTY
  | CZ => Some zero
  | CM =>
      let x := rep self in
      let* r := Generic.mul_ru has_fma x x in
      let r := Generic.max r (Generic.swap r) in
      Some {| rep := Generic.shuffle02 (Generic.splat Model.zero) r |}
  | CN0 | CN1 =>
      let x := Generic.swap (rep self) in
      let y := Generic.neg0 x in
      let* r := Generic.mul_ru has_fma x y in
      Some {| rep := r |}
  | CP0 | CP1 =>
      let x := rep self in
      let y := Generic.neg0 x in
      let* r := Generic.mul_ru has_fma x y in
      Some {| rep := r |}
  end.

(** [pub fn mul_with<S: Simd>(self, s: S, rhs: Self) -> Self] of
    [impl Interval], for an [s] whose backend is the portable one and for
    which [classify] transcribes [classify_with]: its body is
    [mul_with_body!(self, s, rhs)], which binds [lhs], [s] and
    [rhs] to its arguments; [fn mul(self, rhs: Self) -> Self] of
    [impl Mul for Interval] is [mul_with_body!(self, CrateBaseline, rhs)],
    the same body with [CrateBaseline] for [s], whose backend is that of
    [Baseline] and whose methods there are those of [TokenMethods], each
    of which calls the method of the same name of [CrateBaseline] through
    the bound [S: Simd]. Its [s.mul_ru] calls
    [mul_ru_impl::<HAS_FMA>], or [mul_ru_rust_abi], whose body is that of
    [mul_ru_impl::<HAS_FMA>] up to eta, and [HAS_FMA] depends on the
    target, so it is an argument, as for [Generic.mul_ru]. The variant
    [X_Y] of [IntervalClass2] is the pair [(X, Y)], as in
    [transmute_class2], and [Self::zero()] is [zero]. *)
Definition mul (has_fma : bool) (self rhs : Interval) : option Interval :=
  let* c := classify2 self rhs in
  match c with
  | (CE, CE) | (CE, CM) | (CE, CN0) | (CE, CN1) | (CE, CP0) | (CE, CP1)
  | (CE, CZ) | (CM, CE) | (CN0, CE) | (CN1, CE) | (CP0, CE) | (CP1, CE)
  | (CZ, CE) =>
      Some EMPTY
  | (CM, CZ) | (CN0, CZ) | (CN1, CZ) | (CP0, CZ) | (CP1, CZ) | (CZ, CM)
  | (CZ, CN0) | (CZ, CN1) | (CZ, CP0) | (CZ, CP1) | (CZ, CZ) =>
      Some zero
  | (CM, CM) =>
      let x := Generic.shuffle02 (rep self) (rep self) in
      let y := Generic.swap (rep rhs) in
      let* xy := Generic.mul_ru has_fma x y in
      let z := Generic.shuffle13 (rep self) (rep self) in
      let w := rep rhs in
      let* zw := Generic.mul_ru has_fma z w in
      let r := Generic.max xy zw in
      Some {| rep := r |}
  | (CM, CN0) | (CM, CN1) =>
      let x := Generic.swap (rep self) in
      let y := Generic.shuffle02 (rep rhs) (rep rhs) in
      let* r := Generic.mul_ru has_fma x y in
      Some {| rep := r |}
  | (CM, CP0) | (CM, CP1) =>
      let x := rep self in
      let y := Generic.shuffle13 (rep rhs) (rep rhs) in
      let* r := Generic.mul_ru has_fma x y in
      Some {| rep := r |}
  | (CN0, CM) | (CN1, CM) =>
      let x := Generic.shuffle02 (rep self) (rep self) in
      let y := Generic.swap (rep rhs) in
      let* r := Generic.mul_ru has_fma x y in
      Some {| rep := r |}
  | (CN0, CN0) | (CN0, CN1) | (CN1, CN0) | (CN1, CN1) =>
      let x := Generic.swap (rep self) in
      let x := Generic.neg0 x in
      let y := Generic.swap (rep rhs) in
      let* r := Generic.mul_ru has_fma x y in
      Some {| rep := r |}
  | (CN0, CP0) | (CN0, CP1) | (CN1, CP0) | (CN1, CP1) =>
      let x := rep self in
      let y := Generic.neg0 (rep rhs) in
      let y := Generic.swap y in
      let* r := Generic.mul_ru has_fma x y in
      Some {| rep := r |}
  | (CP0, CM) | (CP1, CM) =>
      let x := Generic.shuffle13 (rep self) (rep self) in
      let y := rep rhs in
      let* r := Generic.mul_ru has_fma x y in
      Some {| rep := r |}
  | (CP0, CN0) | (CP0, CN1) | (CP1, CN0) | (CP1, CN1) =>
      let x := Generic.neg0 (rep self) in
      let x := Generic.swap x in
      let y := rep rhs in
      let* r := Generic.mul_ru has_fma x y in
      Some {| rep := r |}
  | (CP0, CP0) | (CP0, CP1) | (CP1, CP0) | (CP1, CP1) =>
      let x := rep self in
      let y := Generic.neg0 (rep rhs) in
      let* r := Generic.mul_ru has_fma x y in
      Some {| rep := r |}
  end.

(** [pub fn mul_add_with<S: Simd>(self, s: S, rhs: Self, addend: Self) -> Self]
    of [impl Interval] in [src/basic.rs], for an [s] whose backend is the
    portable one and for which [classify] transcribes [classify_with];
    [pub fn mul_add(self, rhs: Self, addend: Self) -> Self] is
    [self.mul_add_with(CrateBaseline, rhs, addend)]. Its [s.mul_add_ru]
    calls [mul_add_ru_impl::<HAS_FMA>], through [mul_add_ru] or through its
    copy [mul_add_ru_sysv64], which has the same body (see
    [Generic.mul_add_ru]), so
    [has_fma] is an argument, as for [mul], and the variants of
    [IntervalClass2] are as in [mul]. The [return] is the value of an [if]
    whose [else] holds the rest of the body. *)
Definition mul_add (has_fma : bool) (self rhs addend : Interval) : option Interval :=
  if is_empty addend then Some EMPTY
  else
    let* c := classify2 self rhs in
    match c with
    | (CE, CE) | (CE, CM) | (CE, CN0) | (CE, CN1) | (CE, CP0) | (CE, CP1)
    | (CE, CZ) | (CM, CE) | (CN0, CE) | (CN1, CE) | (CP0, CE) | (CP1, CE)
    | (CZ, CE) =>
        Some EMPTY
    | (CM, CZ) | (CN0, CZ) | (CN1, CZ) | (CP0, CZ) | (CP1, CZ) | (CZ, CM)
    | (CZ, CN0) | (CZ, CN1) | (CZ, CP0) | (CZ, CP1) | (CZ, CZ) =>
        Some addend
    | (CM, CM) =>
        let x := Generic.shuffle02 (rep self) (rep self) in
        let y := Generic.swap (rep rhs) in
        let* xy := Generic.mul_add_ru has_fma x y (rep addend) in
        let z := Generic.shuffle13 (rep self) (rep self) in
        let w := rep rhs in
        let* zw := Generic.mul_add_ru has_fma z w (rep addend) in
        let r := Generic.max xy zw in
        Some {| rep := r |}
    | (CM, CN0) | (CM, CN1) =>
        let x := Generic.swap (rep self) in
        let y := Generic.shuffle02 (rep rhs) (rep rhs) in
        let* r := Generic.mul_add_ru has_fma x y (rep addend) in
        Some {| rep := r |}
    | (CM, CP0) | (CM, CP1) =>
        let x := rep self in
        let y := Generic.shuffle13 (rep rhs) (rep rhs) in
        let* r := Generic.mul_add_ru has_fma x y (rep addend) in
        Some {| rep := r |}
    | (CN0, CM) | (CN1, CM) =>
        let x := Generic.shuffle02 (rep self) (rep self) in
        let y := Generic.swap (rep rhs) in
        let* r := Generic.mul_add_ru has_fma x y (rep addend) in
        Some {| rep := r |}
    | (CN0, CN0) | (CN0, CN1) | (CN1, CN0) | (CN1, CN1) =>
        let x := Generic.swap (rep self) in
        let x := Generic.neg0 x in
        let y := Generic.swap (rep rhs) in
        let* r := Generic.mul_add_ru has_fma x y (rep addend) in
        Some {| rep := r |}
    | (CN0, CP0) | (CN0, CP1) | (CN1, CP0) | (CN1, CP1) =>
        let x := rep self in
        let y := Generic.neg0 (rep rhs) in
        let y := Generic.swap y in
        let* r := Generic.mul_add_ru has_fma x y (rep addend) in
        Some {| rep := r |}
    | (CP0, CM) | (CP1, CM) =>
        let x := Generic.shuffle13 (rep self) (rep self) in
        let y := rep rhs in
        let* r := Generic.mul_add_ru has_fma x y (rep addend) in
        Some {| rep := r |}
    | (CP0, CN0) | (CP0, CN1) | (CP1, CN0) | (CP1, CN1) =>
        let x := Generic.neg0 (rep self) in
        let x := Generic.swap x in
        let y := rep rhs in
        let* r := Generic.mul_add_ru has_fma x y (rep addend) in
        Some {| rep := r |}
    | (CP0, CP0) | (CP0, CP1) | (CP1, CP0) | (CP1, CP1) =>
        let x := rep self in
        let y := Generic.neg0 (rep rhs) in
        let* r := Generic.mul_add_ru has_fma x y (rep addend) in
        Some {| rep := r |}
    end.

(** [pub(crate) fn div_m_n1<S: Simd>(self, s: S, rhs: Self) -> Self] and the
    other divisions of [[a, b]] by [[c, d]] in [src/basic.rs], one for each
    case of [div] below, for an [s] whose backend is the portable one. Their
    [s.div_ru] calls [div_ru_impl::<HAS_FMA>], or [div_ru_rust_abi], whose
    body is that of [div_ru_impl::<HAS_FMA>] up to eta (see
    [Generic.div_ru]), so [has_fma] is an argument, as for [mul], and
    [f64::INFINITY] is [infinity]. *)
Definition div_m_n1 (has_fma : bool) (self rhs : Interval) : option Interval :=
  let x := Generic.swap (rep self) in
  let y := Generic.swap (rep rhs) in
  let y := Generic.neg0 y in
  let y := Generic.shuffle02 y y in
  let* r := Generic.div_ru has_fma x y in
  Some {| rep := r |}.

(** [pub(crate) fn div_m_p1<S: Simd>(self, s: S, rhs: Self) -> Self] *)
Definition div_m_p1 (has_fma : bool) (self rhs : Interval) : option Interval :=
  let x := rep self in
  let y := Generic.neg0 (rep rhs) in
  let y := Generic.shuffle02 y y in
  let* r := Generic.div_ru has_fma x y in
  Some {| rep := r |}.

(** [pub(crate) fn div_n_n0<S: Simd>(self, s: S, rhs: Self) -> Self] *)
Definition div_n_n0 (has_fma : bool) (self rhs : Interval) : option Interval :=
  let x := Generic.swap (rep self) in
  let y := rep rhs in
  let* r := Generic.div_ru has_fma x y in
  Some {| rep := Generic.shuffle02 r (Generic.splat infinity) |}.

(** [pub(crate) fn div_n_n1<S: Simd>(self, s: S, rhs: Self) -> Self] *)
Definition div_n_n1 (has_fma : bool) (self rhs : Interval) : option Interval :=
  let x := Generic.neg0 (rep self) in
  let x := Generic.swap x in
  let y := rep rhs in
  let* r := Generic.div_ru has_fma x y in
  Some {| rep := r |}.

(** [pub(crate) fn div_n_p0<S: Simd>(self, s: S, rhs: Self) -> Self] *)
Definition div_n_p0 (has_fma : bool) (self rhs : Interval) : option Interval :=
  let x := rep self in
  let y := rep rhs in
  let* r := Generic.div_ru has_fma x y in
  Some {| rep := Generic.shuffle03 (Generic.splat infinity) r |}.

(** [pub(crate) fn div_n_p1<S: Simd>(self, s: S, rhs: Self) -> Self] *)
Definition div_n_p1 (has_fma : bool) (self rhs : Interval) : option Interval :=
  let x := rep self in
  let y := Generic.neg0 (rep rhs) in
  let* r := Generic.div_ru has_fma x y in
  Some {| rep := r |}.

(** [pub(crate) fn div_p_n0<S: Simd>(self, s: S, rhs: Self) -> Self] *)
Definition div_p_n0 (has_fma : bool) (self rhs : Interval) : option Interval :=
  let x := rep self in
  let y := rep rhs in
  let* r := Generic.div_ru has_fma x y in
  Some {| rep := Generic.shuffle02 (Generic.splat infinity) r |}.

(** [pub(crate) fn div_p_n1<S: Simd>(self, s: S, rhs: Self) -> Self] *)
Definition div_p_n1 (has_fma : bool) (self rhs : Interval) : option Interval :=
  let x := Generic.swap (rep self) in
  let x := Generic.neg0 x in
  let y := Generic.swap (rep rhs) in
  let* r := Generic.div_ru has_fma x y in
  Some {| rep := r |}.

(** [pub(crate) fn div_p_p0<S: Simd>(self, s: S, rhs: Self) -> Self] *)
Definition div_p_p0 (has_fma : bool) (self rhs : Interval) : option Interval :=
  let x := rep self in
  let y := Generic.swap (rep rhs) in
  let* r := Generic.div_ru has_fma x y in
  Some {| rep := Generic.shuffle02 r (Generic.splat infinity) |}.

(** [pub(crate) fn div_p_p1<S: Simd>(self, s: S, rhs: Self) -> Self] *)
Definition div_p_p1 (has_fma : bool) (self rhs : Interval) : option Interval :=
  let x := rep self in
  let y := Generic.neg0 (rep rhs) in
  let y := Generic.swap y in
  let* r := Generic.div_ru has_fma x y in
  Some {| rep := r |}.

(** [pub fn recip_with<S: Simd>(self, s: S) -> Self], for an [s] whose
    backend is the portable one and for which [classify] transcribes
    [classify_with]; [pub fn recip(self) -> Self] is
    [self.recip_with(CrateBaseline)]. [has_fma] is as for the divisions
    above, and [-1.0] is [opp (of_u64 1)], as in [sign]. *)
Definition recip (has_fma : bool) (self : Interval) : option Interval :=
  let* c := classify self in
  match c with
  | CE | CZ => Some EMPTY
  | CM => Some ENTIRE
  | CN0 =>
      let x := Generic.splat (opp (of_u64 1)) in
      let y := rep self in
      let* r := Generic.div_ru has_fma x y in
      Some {| rep := Generic.shuffle02 (Generic.splat infinity) r |}
  | CN1 =>
      let x := Generic.splat (opp (of_u64 1)) in
      let y := Generic.swap (rep self) in
      let* r := Generic.div_ru has_fma x y in
      Some {| rep := r |}
  | CP0 =>
      let x := Generic.splat (opp (of_u64 1)) in
      let y := rep self in
      let* r := Generic.div_ru has_fma x y in
      Some {| rep := Generic.shuffle13 r (Generic.splat infinity) |}
  | CP1 =>
      let x := Generic.splat (opp (of_u64 1)) in
      let y := Generic.swap (rep self) in
      let* r := Generic.div_ru has_fma x y in
      Some {| rep := r |}
  end.

(** [pub fn div_with<S: Simd>(self, s: S, rhs: Self) -> Self] of
    [impl Interval], for an [s] whose backend is the portable one and for
    which [classify] transcribes [classify_with];
    [fn div(self, rhs: Self) -> Self] of [impl Div for Interval] is
    [self.div_with(CrateBaseline, rhs)]. [has_fma] is as for the
    divisions above, and the variants of [IntervalClass2] and
    [Self::zero()] are as in [mul]. *)
Definition div (has_fma : bool) (self rhs : Interval) : option Interval :=
  let* c := classify2 self rhs in
  match c with
  | (CE, CE) | (CE, CM) | (CE, CN0) | (CE, CN1) | (CE, CP0) | (CE, CP1)
  | (CE, CZ) | (CM, CE) | (CM, CZ) | (CN0, CE) | (CN0, CZ) | (CN1, CE)
  | (CN1, CZ) | (CP0, CE) | (CP0, CZ) | (CP1, CE) | (CP1, CZ) | (CZ, CE)
  | (CZ, CZ) =>
      Some EMPTY
  | (CM, CM) | (CM, CN0) | (CM, CP0) | (CN0, CM) | (CN1, CM) | (CP0, CM)
  | (CP1, CM) =>
      Some ENTIRE
  | (CZ, CM) | (CZ, CN0) | (CZ, CN1) | (CZ, CP0) | (CZ, CP1) => Some zero
  | (CM, CN1) => div_m_n1 has_fma self rhs
  | (CM, CP1) => div_m_p1 has_fma self rhs
  | (CN0, CN0) | (CN1, CN0) => div_n_n0 has_fma self rhs
  | (CN0, CN1) | (CN1, CN1) => div_n_n1 has_fma self rhs
  | (CN0, CP0) | (CN1, CP0) => div_n_p0 has_fma self rhs
  | (CN0, CP1) | (CN1, CP1) => div_n_p1 has_fma self rhs
  | (CP0, CN0) | (CP1, CN0) => div_p_n0 has_fma self rhs
  | (CP0, CN1) | (CP1, CN1) => div_p_n1 has_fma self rhs
  | (CP0, CP0) | (CP1, CP0) => div_p_p0 has_fma self rhs
  | (CP0, CP1) | (CP1, CP1) => div_p_p1 has_fma self rhs
  end.

(** [pub fn mul_rev_to_pair(self, numerator: Self) -> [Self; 2]], with the
    array [[u, v]] as the pair [(u, v)], [has_fma] as for the divisions
    above, which it calls with [CrateBaseline], the variants of
    [IntervalClass2] and [Self::zero()] as in [mul], and [f64::INFINITY]
    as [infinity]. *)
Definition mul_rev_to_pair (has_fma : bool) (self numerator : Interval) :
    option (Interval * Interval) :=
  let* c := classify2 numerator self in
  match c with
  | (CE, CE) | (CE, CM) | (CE, CN0) | (CE, CN1) | (CE, CP0) | (CE, CP1)
  | (CE, CZ) | (CM, CE) | (CN0, CE) | (CN1, CE) | (CN1, CZ) | (CP0, CE)
  | (CP1, CE) | (CP1, CZ) | (CZ, CE) =>
      Some (EMPTY, EMPTY)
  | (CM, CZ) | (CN0, CZ) | (CP0, CZ) | (CZ, CZ) | (CM, CM) | (CM, CN0)
  | (CM, CP0) | (CN0, CM) | (CP0, CM) | (CZ, CM) | (CZ, CN0) | (CZ, CP0)
  | (CN0, CN0) | (CN0, CP0) | (CP0, CN0) | (CP0, CP0) =>
      Some (ENTIRE, EMPTY)
  | (CZ, CN1) | (CZ, CP1) => Some (zero, EMPTY)
  | (CN1, CM) =>
      let x := rep numerator in
      let x := Generic.shuffle13 x x in
      let* q := Generic.div_ru has_fma x (rep self) in
      Some ({| rep := Generic.shuffle13 (Generic.splat infinity) q |},
            {| rep := Generic.shuffle02 q (Generic.splat infinity) |})
  | (CP1, CM) =>
      let x := rep numerator in
      let x := Generic.shuffle02 x x in
      let* q := Generic.div_ru has_fma x (rep self) in
      Some ({| rep := Generic.shuffle02 (Generic.splat infinity) q |},
            {| rep := Generic.shuffle13 q (Generic.splat infinity) |})
  | (CM, CN1) => let* z := div_m_n1 has_fma numerator self in Some (z, EMPTY)
  | (CM, CP1) => let* z := div_m_p1 has_fma numerator self in Some (z, EMPTY)
  | (CN1, CN0) => let* z := div_n_n0 has_fma numerator self in Some (z, EMPTY)
  | (CN0, CN1) | (CN1, CN1) =>
      let* z := div_n_n1 has_fma numerator self in Some (z, EMPTY)
  | (CN1, CP0) => let* z := div_n_p0 has_fma numerator self in Some (z, EMPTY)
  | (CN0, CP1) | (CN1, CP1) =>
      let* z := div_n_p1 has_fma numerator self in Some (z, EMPTY)
  | (CP1, CN0) => let* z := div_p_n0 has_fma numerator self in Some (z, EMPTY)
  | (CP0, CN1) | (CP1, CN1) =>
      let* z := div_p_n1 has_fma numerator self in Some (z, EMPTY)
  | (CP1, CP0) => let* z := div_p_p0 has_fma numerator self in Some (z, EMPTY)
  | (CP0, CP1) | (CP1, CP1) =>
      let* z := div_p_p1 has_fma numerator self in Some (z, EMPTY)
  end.

(** *** The elementary functions of [src/elementary.rs]

    [pt] gives the functions of [src/mpfr_calls.rs] that compute bounds
    (see the record [point]), [-1.0] is [opp (of_u64 1)], as in [sign],
    and [0.0] is
    the float [Model.zero], i.e. +0, which [zero] shadows here. *)

(** The functions [$f_impl] and [$f] that [impl_log!] defines, for its
    [$f_rd] and [$f_ru] as [f_rd] and [f_ru].
    [const_interval!(0.0, f64::INFINITY)] is
    [const_interval Model.zero (B754_infinity false)], and the
    [return] is the value of an [if] whose [else] holds the rest of the
    body. [$f] returns the first element of the pair that [$f_impl]
    returns. *)
Definition log_impl (f_rd f_ru : f64 -> f64) (self : Interval) :
    Interval * Decoration :=
  let DOM := const_interval Model.zero (B754_infinity false) in
  let x := intersection self DOM in
  let a := inf_raw x in
  let b := sup_raw x in
  if is_empty x || le b Model.zero then (EMPTY, Trv)
  else
    let y := with_infsup_raw (f_rd a) (f_ru b) in
    let d := if interior self DOM then Com else Trv in
    (y, d).

(** The function [$f] that [impl_mono_inc!] defines, for its [$f_rd] and
    [$f_ru] as [f_rd] and [f_ru]. The [return] is the value of an [if]
    whose [else] holds the rest of the body. *)
Definition mono_inc (f_rd f_ru : f64 -> f64) (self : Interval) : Interval :=
  if is_empty self then self
  else with_infsup_raw (f_rd (inf_raw self)) (f_ru (sup_raw self)).

(** [fn acos_impl(self) -> (Self, Decoration)] and
    [pub fn acos(self) -> Self], with [return] as in [log_impl]. *)
Definition acos_impl (pt : point) (self : Interval) : Interval * Decoration :=
  let DOM := const_interval (opp (of_u64 1)) (of_u64 1) in
  let x := intersection self DOM in
  if is_empty x then (x, Trv)
  else
    let y := with_infsup_raw (acos_rd pt (sup_raw x)) (acos_ru pt (inf_raw x)) in
    let d := if subset self DOM then Com else Trv in
    (y, d).
Definition acos (pt : point) (self : Interval) : Interval := fst (acos_impl pt self).

(** [fn acosh_impl(self) -> (Self, Decoration)] and
    [pub fn acosh(self) -> Self], with [f64::INFINITY] as
    [B754_infinity false] and [return] as in [log_impl]. *)
Definition acosh_impl (pt : point) (self : Interval) : Interval * Decoration :=
  let DOM := const_interval (of_u64 1) (B754_infinity false) in
  let x := intersection self DOM in
  if is_empty x then (x, Trv)
  else
    let y := with_infsup_raw (acosh_rd pt (inf_raw x)) (acosh_ru pt (sup_raw x)) in
    let d := if subset self DOM then Com else Trv in
    (y, d).
Definition acosh (pt : point) (self : Interval) : Interval := fst (acosh_impl pt self).

(** [fn asin_impl(self) -> (Self, Decoration)] and
    [pub fn asin(self) -> Self], with [return] as in [log_impl]. *)
Definition asin_impl (pt : point) (self : Interval) : Interval * Decoration :=
  let DOM := const_interval (opp (of_u64 1)) (of_u64 1) in
  let x := intersection self DOM in
  if is_empty x then (x, Trv)
  else
    let y := with_infsup_raw (asin_rd pt (inf_raw x)) (asin_ru pt (sup_raw x)) in
    let d := if subset self DOM then Com else Trv in
    (y, d).
Definition asin (pt : point) (self : Interval) : Interval := fst (asin_impl pt self).

(** [impl_mono_inc!(asinh, asinh_rd, asinh_ru)] and
    [impl_mono_inc!(atan, atan_rd, atan_ru)] *)
Definition asinh (pt : point) : Interval -> Interval :=
  mono_inc (asinh_rd pt) (asinh_ru pt).
Definition atan (pt : point) : Interval -> Interval :=
  mono_inc (atan_rd pt) (atan_ru pt).

(** [fn atan2_impl(self, rhs: Self) -> (Self, Decoration)] and
    [pub fn atan2(self, rhs: Self) -> Self]. [(x, y) = (rhs, self)], so the
    class of [rhs] comes first in [x.classify2(y)], which returns an
    [option], as these do too. The arms are in the order of the Rust code.
    [0.0] is the float [Model.zero], i.e. +0, [Self::zero()] is [zero],
    [-Self::PI.sup_raw()] is [opp (sup_raw PI)], and [-Self::FRAC_PI_2] is
    [neg FRAC_PI_2]. *)
Definition atan2_impl (pt : point) (self rhs : Interval) :
    option (Interval * Decoration) :=
  let x := rhs in
  let y := self in
  let a := inf_raw x in
  let b := sup_raw x in
  let c := inf_raw y in
  let d := sup_raw y in
  let* cl := classify2 x y in
  Some
    match cl with
    | (CE, CE) | (CE, CM) | (CE, CN0) | (CE, CN1) | (CE, CP0) | (CE, CP1)
    | (CE, CZ) | (CM, CE) | (CN0, CE) | (CN1, CE) | (CP0, CE) | (CP1, CE)
    | (CZ, CE) | (CZ, CZ) =>
        (EMPTY, Trv)
    | (CM, CM) | (CM, CN0) | (CN0, CM) | (CN0, CN0) =>
        (with_infsup_raw (opp (sup_raw PI)) (sup_raw PI), Trv)
    (* First quadrant *)
    | (CP0, CP0) => (with_infsup_raw Model.zero (sup_raw FRAC_PI_2), Trv)
    | (CP0, CP1) | (CP1, CP0) | (CP1, CP1) | (CP1, CZ) | (CZ, CP1) =>
        (with_infsup_raw (atan2_rd pt c b) (atan2_ru pt d a), Com)
    (* First & second quadrant *)
    | (CM, CP0) | (CM, CZ) => (with_infsup_raw Model.zero (sup_raw PI), Trv)
    | (CM, CP1) => (with_infsup_raw (atan2_rd pt c b) (atan2_ru pt c a), Com)
    (* Second quadrant *)
    | (CN0, CP0) => (with_infsup_raw (inf_raw FRAC_PI_2) (sup_raw PI), Trv)
    | (CN0, CP1) | (CN1, CP1) =>
        (with_infsup_raw (atan2_rd pt d b) (atan2_ru pt c a), Com)
    | (CN1, CP0) => (with_infsup_raw (atan2_rd pt d b) (sup_raw PI), Dac)
    (* Second & third quadrant *)
    | (CN1, CM) | (CN1, CN0) =>
        (with_infsup_raw (opp (sup_raw PI)) (sup_raw PI), Def)
    (* Third quadrant *)
    | (CN0, CN1) | (CN1, CN1) =>
        (with_infsup_raw (atan2_rd pt d a) (atan2_ru pt c b), Com)
    (* Third & fourth quadrant *)
    | (CM, CN1) => (with_infsup_raw (atan2_rd pt d a) (atan2_ru pt d b), Com)
    (* Fourth quadrant *)
    | (CP0, CN0) => (with_infsup_raw (opp (sup_raw FRAC_PI_2)) Model.zero, Trv)
    | (CP0, CN1) | (CP1, CN0) | (CP1, CN1) | (CZ, CN1) =>
        (with_infsup_raw (atan2_rd pt c a) (atan2_ru pt d b), Com)
    (* Fourth & first quadrant *)
    | (CP0, CM) | (CZ, CM) =>
        (with_infsup_raw (opp (sup_raw FRAC_PI_2)) (sup_raw FRAC_PI_2), Trv)
    | (CP1, CM) => (with_infsup_raw (atan2_rd pt c a) (atan2_ru pt d a), Com)
    (* X axis *)
    | (CN0, CZ) => (PI, Trv)
    | (CN1, CZ) => (PI, Dac)
    | (CP0, CZ) => (zero, Trv)
    (* Y axis *)
    | (CZ, CN0) => (neg FRAC_PI_2, Trv)
    | (CZ, CP0) => (FRAC_PI_2, Trv)
    end.
Definition atan2 (pt : point) (self rhs : Interval) : option Interval :=
  let* p := atan2_impl pt self rhs in
  Some (fst p).

(** [fn atanh_impl(self) -> (Self, Decoration)] and
    [pub fn atanh(self) -> Self], with [return] as in [log_impl]. *)
Definition atanh_impl (pt : point) (self : Interval) : Interval * Decoration :=
  let DOM := const_interval (opp (of_u64 1)) (of_u64 1) in
  let x := intersection self DOM in
  let a := inf_raw x in
  let b := sup_raw x in
  if is_empty x || le b (opp (of_u64 1)) || ge a (of_u64 1) then (EMPTY, Trv)
  else
    let y := with_infsup_raw (atanh_rd pt a) (atanh_ru pt b) in
    let d := if interior self DOM then Com else Trv in
    (y, d).
Definition atanh (pt : point) (self : Interval) : Interval := fst (atanh_impl pt self).

(** [impl_mono_inc!(cbrt, cbrt_rd, cbrt_ru)] *)
Definition cbrt (pt : point) : Interval -> Interval :=
  mono_inc (cbrt_rd pt) (cbrt_ru pt).

(** [fn floors_exact(a: f64, b: f64, qa: f64, qb: f64, c: Interval) ->
    bool] in [src/elementary.rs]. Its [/] is [div], so [has_fma] is an
    argument and the result an [option], [f64::floor] is [ffloor], and
    Rust's [&&] does not evaluate its right side, with the second [div],
    when the left one is false. *)
Definition floors_exact (has_fma : bool) (a b qa qb : f64) (c : Interval) :
    option bool :=
  let* za := div has_fma (with_infsup_raw a a) c in
  if Model.eq (ffloor (sup_raw za)) qa then
    let* zb := div has_fma (with_infsup_raw b b) c in
    Some (Model.eq (ffloor (inf_raw zb)) qb)
  else Some false.

(** [pub fn cos(self) -> Self]. Its [self / Self::PI] is [div] and its
    [(..).floor()] is [floor] of intervals, so [has_fma] is an argument, as
    for [div], and the result is an [option], [None] where [div] would be.
    [x.max(y)] and [x.min(y)] are [fmax first x y] and [fmin first x y],
    which pick the same argument only if the two compare equal; there is at
    most one such call on each path, so one [first] covers every choice
    Rust may make. [a == b], [n == 0.0] and the like are [Model.eq],
    [n <= 1.0] is [Model.le], [qb - qa] is [Model.sub], [0.0] is
    [Model.zero], [1.0] is [of_u64 1] and [-1.0] is [opp (of_u64 1)]
    ([Model.] avoids the [sub] and [zero] of intervals). [return] is as in
    [log_impl]. The [(q, n)] that the branches test is the one above if
    [exact] holds, and otherwise one from [quadrants], as in Rust: [b - a >= 8.0]
    is [Model.le (of_u64 8) (Model.sub b a)], [(qa / 2.0).floor()] is
    [ffloor (Model.div qa (of_u64 2))], [qa % 2.0] is
    [frem qa (of_u64 2)], and Rust's [||] does not evaluate
    [floors_exact], whose [div]s make it an [option], when a test before it
    holds, so it is under an [if]. *)
Definition cos (pt : point) (has_fma first : bool) (self : Interval) :
    option Interval :=
  if is_empty self then Some self
  else
    let a := inf_raw self in
    let b := sup_raw self in
    let* q_nowrap0 := div has_fma self PI in
    let q_nowrap := floor q_nowrap0 in
    let qa := inf_raw q_nowrap in
    let qb := sup_raw q_nowrap in
    let n := if Model.eq a b then Model.zero else Model.sub qb qa in
    let q := rem_euclid_2 qa in
    let* exact :=
      if Model.eq n Model.zero || Model.le (of_u64 8) (Model.sub b a) then Some true
      else floors_exact has_fma a b qa qb PI in
    let '(q, n) :=
      if exact then (q, n)
      else
        let '(qa, n) := quadrants pt a b in
        (ffloor (Model.div qa (of_u64 2)),
         ffloor (Model.div (Model.add (frem qa (of_u64 2)) n) (of_u64 2))) in
    if Model.eq n Model.zero then
      if Model.eq q Model.zero then Some (with_infsup_raw (cos_rd pt b) (cos_ru pt a))
      else Some (with_infsup_raw (cos_rd pt a) (cos_ru pt b))
    else if Model.le n (of_u64 1) then
      if Model.eq q Model.zero then
        Some (with_infsup_raw (opp (of_u64 1)) (fmax first (cos_ru pt a) (cos_ru pt b)))
      else Some (with_infsup_raw (fmin first (cos_rd pt a) (cos_rd pt b)) (of_u64 1))
    else Some (const_interval (opp (of_u64 1)) (of_u64 1)).

(** [pub fn cosh(self) -> Self], with [1.0] as [of_u64 1],
    [(-a).max(b)] as [fmax first (opp a) b], where [-a] and [b] are not
    NaN, and [return] as in [log_impl]. *)
Definition cosh (pt : point) (first : bool) (self : Interval) : Interval :=
  if is_empty self then self
  else
    let a := inf_raw self in
    let b := sup_raw self in
    if lt b Model.zero then with_infsup_raw (cosh_rd pt b) (cosh_ru pt a)
    else if gt a Model.zero then with_infsup_raw (cosh_rd pt a) (cosh_ru pt b)
    else with_infsup_raw (of_u64 1) (cosh_ru pt (fmax first (opp a) b)).

(** [impl_mono_inc!(exp, exp_rd, exp_ru)] and those for [exp10] and
    [exp2] *)
Definition exp (pt : point) : Interval -> Interval := mono_inc (exp_rd pt) (exp_ru pt).
Definition exp10 (pt : point) : Interval -> Interval :=
  mono_inc (exp10_rd pt) (exp10_ru pt).
Definition exp2 (pt : point) : Interval -> Interval :=
  mono_inc (exp2_rd pt) (exp2_ru pt).

(** [pub fn hypot(self, rhs: Self) -> Self], with an [option] as [abs]
    returns one, and [return] as in [log_impl]. *)
Definition hypot (pt : point) (self rhs : Interval) : option Interval :=
  let* x := abs self in
  let* y := abs rhs in
  if is_empty x || is_empty y then Some EMPTY
  else
    Some (with_infsup_raw (hypot_rd pt (inf_raw x) (inf_raw y))
            (hypot_ru pt (sup_raw x) (sup_raw y))).

(** [impl_log!(ln, ln_impl, ln_rd, ln_ru)] and those for [log10] and
    [log2] *)
Definition ln_impl (pt : point) : Interval -> Interval * Decoration :=
  log_impl (ln_rd pt) (ln_ru pt).
Definition ln (pt : point) (self : Interval) : Interval := fst (ln_impl pt self).
Definition log10_impl (pt : point) : Interval -> Interval * Decoration :=
  log_impl (log10_rd pt) (log10_ru pt).
Definition log10 (pt : point) (self : Interval) : Interval := fst (log10_impl pt self).
Definition log2_impl (pt : point) : Interval -> Interval * Decoration :=
  log_impl (log2_rd pt) (log2_ru pt).
Definition log2 (pt : point) (self : Interval) : Interval := fst (log2_impl pt self).

(** [fn pow_impl(self, rhs: Self) -> (Self, Decoration)] and
    [pub fn pow(self, rhs: Self) -> Self]. [DOM] is
    [const_interval!(0.0, f64::INFINITY)], [0.0] and [1.0] are the floats
    [Model.zero], i.e. +0, and [of_u64 1], and [Self::zero()] is [zero].
    Each [return] is the value of an [if] whose [else] holds the rest of
    the body. [z_ad.min(z_bc)] and [z_ac.max(z_bd)] are [fmin first_min]
    and [fmax first_max], with one argument each, as they are two calls
    on the same path. *)
Definition pow_impl (pt : point) (first_min first_max : bool) (self rhs : Interval) :
    Interval * Decoration :=
  let DOM := const_interval Model.zero (B754_infinity false) in
  let x := intersection self DOM in
  if either_empty x rhs then (EMPTY, Trv)
  else
    let a := inf_raw x in
    let b := sup_raw x in
    let c := inf_raw rhs in
    let d := sup_raw rhs in
    if Model.le d Model.zero then
      if Model.eq b Model.zero then (EMPTY, Trv)
      else
        let dec := if interior self DOM then Com else Trv in
        if Model.lt b (of_u64 1) then
          (with_infsup_raw (pow_rd pt b d) (pow_ru pt a c), dec)
        else if Model.gt a (of_u64 1) then
          (with_infsup_raw (pow_rd pt b c) (pow_ru pt a d), dec)
        else (with_infsup_raw (pow_rd pt b c) (pow_ru pt a c), dec)
    else if Model.gt c Model.zero then
      let dec := if subset self DOM then Com else Trv in
      if Model.lt b (of_u64 1) then
        (with_infsup_raw (pow_rd pt a d) (pow_ru pt b c), dec)
      else if Model.gt a (of_u64 1) then
        (with_infsup_raw (pow_rd pt a c) (pow_ru pt b d), dec)
      else (with_infsup_raw (pow_rd pt a d) (pow_ru pt b d), dec)
    else if Model.eq b Model.zero then (zero, Trv)
    else
      let z_ac := pow_ru pt a c in
      let z_ad := pow_rd pt a d in
      let z_bc := pow_rd pt b c in
      let z_bd := pow_ru pt b d in
      let dec := if interior self DOM then Com else Trv in
      (with_infsup_raw (fmin first_min z_ad z_bc) (fmax first_max z_ac z_bd), dec).
Definition pow (pt : point) (first_min first_max : bool) (self rhs : Interval) :
    Interval :=
  fst (pow_impl pt first_min first_max self rhs).

(** [fn powi_impl(self, rhs: i32) -> (Self, Decoration)] and
    [pub fn powi(self, rhs: i32) -> Self], with [rhs] as the integer [n],
    [rhs < 0] as [Z.ltb n 0] and [rhs % 2 == 0] as [Z.rem n 2 =? 0], since
    Rust's [%] on integers rounds the quotient toward zero, as [Z.rem]
    does. [abs] returns an [option], so these do too. [0.0] and [-0.0]
    are the floats [Model.zero] and [opp Model.zero], and the assignments
    to [a] and [b] are [let]s. Each [return] is the value of an [if] whose
    [else] holds the rest of the body. *)
Definition powi_impl (pt : point) (n : Z) (self : Interval) :
    option (Interval * Decoration) :=
  if is_empty self then Some (self, Trv)
  else
    let a := inf_raw self in
    let b := sup_raw self in
    if Z.ltb n 0 then
      let d := if Model.le a Model.zero && Model.ge b Model.zero then Trv else Com in
      if Model.eq a Model.zero && Model.eq b Model.zero then Some (EMPTY, d)
      else if Z.eqb (Z.rem n 2) 0 then
        let* abs := abs self in
        Some (with_infsup_raw (pown_rd pt (sup_raw abs) n) (pown_ru pt (inf_raw abs) n), d)
      else if Model.lt a Model.zero && Model.gt b Model.zero then Some (ENTIRE, d)
      else
        let a := if Model.eq a Model.zero then Model.zero else a in
        let b := if Model.eq b Model.zero then opp Model.zero else b in
        Some (with_infsup_raw (pown_rd pt b n) (pown_ru pt a n), d)
    else if Z.eqb (Z.rem n 2) 0 then
      let* abs := abs self in
      Some (with_infsup_raw (pown_rd pt (inf_raw abs) n) (pown_ru pt (sup_raw abs) n), Com)
    else Some (with_infsup_raw (pown_rd pt a n) (pown_ru pt b n), Com).
Definition powi (pt : point) (n : Z) (self : Interval) : option Interval :=
  let* p := powi_impl pt n self in
  Some (fst p).

(** [pub fn sin(self) -> Self], written as [cos] is, with
    [qa.rem_euclid(4.0)] as [rem_euclid qa (of_u64 4)] and [n < 1.0] as
    [Model.lt]. Rust's [&&] binds tighter than its [||], as Rocq's do. *)
Definition sin (pt : point) (has_fma first : bool) (self : Interval) :
    option Interval :=
  if is_empty self then Some self
  else
    let a := inf_raw self in
    let b := sup_raw self in
    let* q_nowrap0 := div has_fma self FRAC_PI_2 in
    let q_nowrap := floor q_nowrap0 in
    let qa := inf_raw q_nowrap in
    let qb := sup_raw q_nowrap in
    let n := if Model.eq a b then Model.zero else Model.sub qb qa in
    let q := rem_euclid qa (of_u64 4) in
    let* exact :=
      if Model.eq n Model.zero || Model.le (of_u64 8) (Model.sub b a) then Some true
      else floors_exact has_fma a b qa qb FRAC_PI_2 in
    let '(q, n) := if exact then (q, n) else quadrants pt a b in
    if Model.eq q Model.zero && Model.lt n (of_u64 1)
       || Model.eq q (of_u64 3) && Model.lt n (of_u64 2) then
      Some (with_infsup_raw (sin_rd pt a) (sin_ru pt b))
    else if Model.eq q (of_u64 1) && Model.lt n (of_u64 2)
            || Model.eq q (of_u64 2) && Model.lt n (of_u64 1) then
      Some (with_infsup_raw (sin_rd pt b) (sin_ru pt a))
    else if Model.eq q Model.zero && Model.lt n (of_u64 3)
            || Model.eq q (of_u64 3) && Model.lt n (of_u64 4) then
      Some (with_infsup_raw (fmin first (sin_rd pt a) (sin_rd pt b)) (of_u64 1))
    else if Model.eq q (of_u64 1) && Model.lt n (of_u64 4)
            || Model.eq q (of_u64 2) && Model.lt n (of_u64 3) then
      Some (with_infsup_raw (opp (of_u64 1)) (fmax first (sin_ru pt a) (sin_ru pt b)))
    else Some (const_interval (opp (of_u64 1)) (of_u64 1)).

(** [impl_mono_inc!(sinh, sinh_rd, sinh_ru)] *)
Definition sinh (pt : point) : Interval -> Interval :=
  mono_inc (sinh_rd pt) (sinh_ru pt).

(** [fn tan_impl(self) -> (Self, Decoration)] and [pub fn tan(self) ->
    Self], written as [cos] and [sin] are. *)
Definition tan_impl (pt : point) (has_fma : bool) (self : Interval) :
    option (Interval * Decoration) :=
  if is_empty self then Some (self, Trv)
  else
    let a := inf_raw self in
    let b := sup_raw self in
    let* q_nowrap0 := div has_fma self FRAC_PI_2 in
    let q_nowrap := floor q_nowrap0 in
    let qa := inf_raw q_nowrap in
    let qb := sup_raw q_nowrap in
    let n := if Model.eq a b then Model.zero else Model.sub qb qa in
    let q := rem_euclid_2 qa in
    let* exact :=
      if Model.eq n Model.zero || Model.le (of_u64 4) (Model.sub b a) then Some true
      else floors_exact has_fma a b qa qb FRAC_PI_2 in
    let '(q, n) :=
      if exact then (q, n)
      else
        let '(qa, n) := quadrants pt a b in
        (frem qa (of_u64 2), n) in
    if Model.eq q Model.zero && Model.lt n (of_u64 1)
       || Model.eq q (of_u64 1) && Model.lt n (of_u64 2) then
      Some (with_infsup_raw (tan_rd pt a) (tan_ru pt b), Com)
    else Some (ENTIRE, Trv).
Definition tan (pt : point) (has_fma : bool) (self : Interval) : option Interval :=
  let* p := tan_impl pt has_fma self in
  Some (fst p).

(** [impl_mono_inc!(tanh, tanh_rd, tanh_ru)] *)
Definition tanh (pt : point) : Interval -> Interval :=
  mono_inc (tanh_rd pt) (tanh_ru pt).

End Interval.

Module DecInterval.

(** [pub const EMPTY: Self] and [pub const NAI: Self] *)
Definition EMPTY : DecInterval := {| itv := Interval.EMPTY; dec := Trv |}.
Definition NAI : DecInterval := {| itv := Interval.EMPTY; dec := Ill |}.

(** [pub fn is_nai(self) -> bool] *)
Definition is_nai (self : DecInterval) : bool := dec_eqb (dec self) Ill.

(** [pub(crate) const fn new_unchecked(x: Interval, d: Decoration) -> Self] *)
Definition new_unchecked (x : Interval) (d : Decoration) : DecInterval :=
  {| itv := x; dec := d |}.

(** [pub fn set_dec(x: Interval, d: Decoration) -> Self], whose body is
    [Self::set_dec_impl(x, d)]: this is the body of
    [pub(crate) fn set_dec_impl(x: Interval, d: Decoration) -> Self],
    which [add_with], [sub_with], [mul_with], [div_with], [mul_add_with],
    [recip_with], [sqr_with] and [sqrt_with] of [impl DecInterval] call in
    place of [set_dec] *)
Definition set_dec (x : Interval) (d : Decoration) : DecInterval :=
  if dec_eqb d Ill then NAI
  else if Interval.is_empty x then EMPTY
  else if dec_eqb d Com && negb (Interval.is_common_interval x) then
    new_unchecked x Dac
  else new_unchecked x d.

(** [pub fn new(x: Interval) -> Self] *)
Definition new (x : Interval) : DecInterval :=
  let d :=
    if Interval.is_empty x then Trv
    else if negb (Interval.is_common_interval x) then Dac
    else Com in
  new_unchecked x d.

(** [fn try_from(x: (f64, f64)) -> Result<Self>] of
    [impl TryFrom<(f64, f64)> for DecInterval], with [Ok] and [Err] as in
    [Interval.try_from], where [x] is the pair [(a, b)]. *)
Definition try_from (a b : f64) : option DecInterval :=
  match Interval.try_from a b with
  | Some x => Some (new x)
  | None => None
  end.

(** [fn from(DecNInterval { x, d }: DecNInterval) -> Self] of
    [impl From<DecNInterval> for DecInterval] in [src/parse.rs], which
    [FromStr] for [DecInterval] calls, with the argument as [x] and its
    fields as [nx x] and [nd x]. [unwrap_or(Interval::EMPTY)] is the
    [match], and [d.min(Decoration::Dac)] is [dec_min (nd x) Dac]. [None]
    is a panic. *)
Definition from_dec_ninterval (x : DecNInterval) : option DecInterval :=
  let* a := number_to_f64 (ninf (nx x)) Inf in
  let* b := number_to_f64 (nsup (nx x)) Sup in
  let y :=
    match Interval.try_from (f64_f a) (f64_f b) with
    | Some y => y
    | None => Interval.EMPTY
    end in
  let d := if f64_overflow a || f64_overflow b then dec_min (nd x) Dac else nd x in
  Some (set_dec y d).

(** [fn from(x: NInterval) -> Self] of [impl From<NInterval> for Interval]
    in [src/parse.rs], which [FromStr] for [Interval] calls:
    [DecInterval::from(DecNInterval::new(x)).x()]. [None] is a panic. *)
Definition from_ninterval (x : NInterval) : option Interval :=
  let* y := from_dec_ninterval (dn_new x) in
  Some (itv y).

(** [pub const ENTIRE: Self] *)
Definition ENTIRE : DecInterval := new_unchecked Interval.ENTIRE Dac.

(** A constant that [def_com!(C)] in [src/constants.rs] defines,
    [new_unchecked(Interval::C, Decoration::Com)], where [Interval::C] is
    [const_interval!(a, b)] for two float literals [a] and [b]. Whatever
    made [Interval::C], [def_com!(C)] compiles only if it passes the
    assertion [def_com_ok] below, and then it is [const_interval a b] for
    finite floats [a] and [b] ([def_com_ok_bounds] in [ComCommon.v]). *)
Definition def_com (a b : f64) : DecInterval :=
  new_unchecked (Interval.const_interval a b) Com.

(** [f64::NEG_INFINITY < -na && -na <= b && b < f64::INFINITY] for the
    lanes [[na; b]] of [Interval::C], which [def_com!(C)] [transmute]s into
    an array and asserts in a [const], so that it does not compile unless
    this is [true]. Its [&&] gives the same value as Rocq's. *)
Definition def_com_ok (x : Interval) : bool :=
  let (na, b) := rep x in
  lt (B754_infinity true) (opp na) && le (opp na) b && lt b (B754_infinity false).

(** [def_com!(E)] to [def_com!(TAU)] in [src/constants.rs]:
    [pub const C: Self = { const _: () = { ... }; Self::new_unchecked(Interval::C, Decoration::Com) }]
    for each constant [C] of [Interval] other than [EMPTY] and [ENTIRE],
    where the [const] item asserts [def_com_ok Interval.C] and makes no
    interval. Each is [def_com a b], up to unfolding, where [Interval.C] is
    [const_interval a b]. *)
Definition E : DecInterval := new_unchecked Interval.E Com.
Definition FRAC_1_PI : DecInterval := new_unchecked Interval.FRAC_1_PI Com.
Definition FRAC_1_SQRT_2 : DecInterval := new_unchecked Interval.FRAC_1_SQRT_2 Com.
Definition FRAC_2_PI : DecInterval := new_unchecked Interval.FRAC_2_PI Com.
Definition FRAC_2_SQRT_PI : DecInterval := new_unchecked Interval.FRAC_2_SQRT_PI Com.
Definition FRAC_PI_2 : DecInterval := new_unchecked Interval.FRAC_PI_2 Com.
Definition FRAC_PI_3 : DecInterval := new_unchecked Interval.FRAC_PI_3 Com.
Definition FRAC_PI_4 : DecInterval := new_unchecked Interval.FRAC_PI_4 Com.
Definition FRAC_PI_6 : DecInterval := new_unchecked Interval.FRAC_PI_6 Com.
Definition FRAC_PI_8 : DecInterval := new_unchecked Interval.FRAC_PI_8 Com.
Definition LN_10 : DecInterval := new_unchecked Interval.LN_10 Com.
Definition LN_2 : DecInterval := new_unchecked Interval.LN_2 Com.
Definition LOG10_2 : DecInterval := new_unchecked Interval.LOG10_2 Com.
Definition LOG10_E : DecInterval := new_unchecked Interval.LOG10_E Com.
Definition LOG2_10 : DecInterval := new_unchecked Interval.LOG2_10 Com.
Definition LOG2_E : DecInterval := new_unchecked Interval.LOG2_E Com.
Definition PI : DecInterval := new_unchecked Interval.PI Com.
Definition SQRT_2 : DecInterval := new_unchecked Interval.SQRT_2 Com.
Definition TAU : DecInterval := new_unchecked Interval.TAU Com.

(** [pub fn convex_hull(self, rhs: Self) -> Self] and
    [pub fn intersection(self, rhs: Self) -> Self], which [impl_dec!] in
    [src/set_op.rs] defines, where [f] is [Interval::convex_hull] or
    [Interval::intersection]. *)
Definition set_op (f : Interval -> Interval -> Interval)
    (self rhs : DecInterval) : DecInterval :=
  if is_nai self || is_nai rhs then NAI
  else new_unchecked (f (itv self) (itv rhs)) Trv.

(** [impl_dec!(convex_hull)] and [impl_dec!(intersection)] *)
Definition convex_hull : DecInterval -> DecInterval -> DecInterval :=
  set_op Interval.convex_hull.
Definition intersection : DecInterval -> DecInterval -> DecInterval :=
  set_op Interval.intersection.

(** [pub fn try_from_be_bytes(bytes: [u8; 17]) -> Option<Self>],
    [try_from_le_bytes] and [try_from_ne_bytes], which
    [impl_try_from_bytes!] in [src/bytes.rs] defines. [a] and [b] are the
    floats that [f64::from_be_bytes] and so on decode from [bytes[..8]] and
    [bytes[8..16]], and [c] is [bytes[16]]. [return None] from the [match]
    is [let*]. [a.is_sign_negative()] is Flocq's [Bsign a], and
    [b.is_sign_positive()] is [negb (Bsign b)], which differ from Rust only
    for a NaN, for which [a <= b] is false, so the condition is false
    either way. *)
Definition try_from_bytes (a b : f64) (c : Z) : option DecInterval :=
  let* dec :=
    if c =? 0 then Some Ill
    else if c =? 4 then Some Trv
    else if c =? 8 then Some Def
    else if c =? 12 then Some Dac
    else if c =? 16 then Some Com
    else None in
  if le a b
     && negb (eq a (B754_infinity false))
     && negb (eq b (B754_infinity true))
     && (negb (eq a zero) || Bsign a)
     && (negb (eq b zero) || negb (Bsign b))
     && (negb (dec_eqb dec Com) ||
         negb (eq a (B754_infinity true)) && negb (eq b (B754_infinity false)))
  then Some (new_unchecked (Interval.with_infsup_raw a b) dec)
  else if eq a (B754_infinity false) && eq b (B754_infinity true) &&
          dec_eqb dec Trv then Some EMPTY
  else if is_nan a && is_nan b && dec_eqb dec Ill then Some NAI
  else None.

(** [const_dec_interval!(a, b)], which [transmute]s a [#[repr(C)]] struct
    of an [Interval] [x] and a [Decoration] [d] into a [DecInterval], whose
    fields are the same and in the same order. As it calls
    [const_interval!(a, b)], it does not compile unless
    [a <= b && a != f64::INFINITY && b != f64::NEG_INFINITY]. *)
Definition const_dec_interval (a b : f64) : DecInterval :=
  {| itv := Interval.const_interval a b;
     dec := if eq a (B754_infinity true) || eq b (B754_infinity false) then Dac
            else Com |}.

(** [pub fn abs(self) -> Self] *)
Definition abs (self : DecInterval) : option DecInterval :=
  if is_nai self then Some self
  else
    let* x := Interval.abs (itv self) in
    Some (set_dec x (dec self)).

(** [pub fn max(self, rhs: Self) -> Self] and
    [pub fn min(self, rhs: Self) -> Self], where [self.d().min(rhs.d())] is
    [dec_min (dec self) (dec rhs)], with the [has_maximum] of
    [Interval.max] and [Interval.min] as an argument here too *)
Definition max (has_maximum : bool) (self rhs : DecInterval) : DecInterval :=
  if is_nai self then self
  else
    set_dec (Interval.max has_maximum (itv self) (itv rhs))
      (dec_min (dec self) (dec rhs)).
Definition min (has_maximum : bool) (self rhs : DecInterval) : DecInterval :=
  if is_nai self then self
  else
    set_dec (Interval.min has_maximum (itv self) (itv rhs))
      (dec_min (dec self) (dec rhs)).

(** The function that [impl_dec!(f, x, y, is_not_com)] in [src/integer.rs]
    defines is [impl_dec Interval.f (fun x y => is_not_com)]. *)
Definition impl_dec (f : Interval -> Interval)
    (is_not_com : Interval -> Interval -> bool) (self : DecInterval) :
    DecInterval :=
  if is_nai self then self
  else
    let x := itv self in
    let y := f x in
    let d :=
      if Interval.is_empty y then Trv
      else if negb (Interval.is_singleton y) then Def
      else if is_not_com x y then Dac
      else Com in
    set_dec y (dec_min d (dec self)).

(** [impl_dec!(ceil, x, y, x.sup_raw() == y.sup_raw())] *)
Definition ceil : DecInterval -> DecInterval :=
  impl_dec Interval.ceil
    (fun x y => eq (Interval.sup_raw x) (Interval.sup_raw y)).

(** [impl_dec!(floor, x, y, x.inf_raw() == y.inf_raw())] *)
Definition floor : DecInterval -> DecInterval :=
  impl_dec Interval.floor
    (fun x y => eq (Interval.inf_raw x) (Interval.inf_raw y)).

(** [impl_dec!(round, x, y, { ... })], whose block is
    [let abs_a = x.inf_raw().abs(); let abs_b = x.sup_raw().abs();
    (abs_a - abs_a.trunc() == 0.5) || (abs_b - abs_b.trunc() == 0.5)] *)
Definition round : DecInterval -> DecInterval :=
  impl_dec Interval.round
    (fun x y =>
       let abs_a := fabs (Interval.inf_raw x) in
       let abs_b := fabs (Interval.sup_raw x) in
       eq (sub abs_a (ftrunc abs_a)) half || eq (sub abs_b (ftrunc abs_b)) half).

(** [impl_dec!(round_ties_even, x, y, { ... })], with the same block as
    [round] *)
Definition round_ties_even : DecInterval -> DecInterval :=
  impl_dec Interval.round_ties_even
    (fun x y =>
       let abs_a := fabs (Interval.inf_raw x) in
       let abs_b := fabs (Interval.sup_raw x) in
       eq (sub abs_a (ftrunc abs_a)) half || eq (sub abs_b (ftrunc abs_b)) half).

(** [impl_dec!(sign, x, y, x.inf_raw() == 0.0)] *)
Definition sign : DecInterval -> DecInterval :=
  impl_dec Interval.sign (fun x y => eq (Interval.inf_raw x) zero).

(** [pub fn sqr_with<S: Simd>(self, s: S) -> Self] of [impl DecInterval],
    for an [s] whose backend is the portable one and for which
    [Interval.classify] transcribes [classify_with]: its body is the macro
    [dec_sqr_with_body!] with [self.x().sqr_with(s)] for the interval,
    which it evaluates only if [self] is not NaI, and with
    [Self::set_dec_impl], which [set_dec] transcribes, where
    [self.x().sqr_with(s)] is [Interval.sqr has_fma (itv self)], with the
    [has_fma] of [Interval.sqr] as an argument here too;
    [pub fn sqr(self) -> Self] expands the same macro with
    [self.x().sqr()], which is [self.x().sqr_with(CrateBaseline)], and with
    [Self::set_dec], which calls [Self::set_dec_impl]. *)
Definition sqr (has_fma : bool) (self : DecInterval) : option DecInterval :=
  if is_nai self then Some self
  else
    let* x := Interval.sqr has_fma (itv self) in
    Some (set_dec x (dec self)).

(** [pub fn sqrt_with<S: Simd>(self, s: S) -> Self] of [impl DecInterval],
    for an [s] whose backend is the portable one: its body is the macro
    [dec_sqrt_with_body!] with [self.x().sqrt_with(s)] for the interval,
    which it evaluates only if [self] is not NaI, and with
    [Self::set_dec_impl], which [set_dec] transcribes, where
    [self.x().sqrt_with(s)] is [Interval.sqrt has_fma (itv self)], with
    the [has_fma] of [Interval.sqrt] as an argument here too, and [0.0]
    is +0; [pub fn sqrt(self) -> Self] expands the same macro with
    [self.x().sqrt()], which is [self.x().sqrt_with(Baseline)], and with
    [Self::set_dec], which calls [Self::set_dec_impl]. *)
Definition sqrt (has_fma : bool) (self : DecInterval) : option DecInterval :=
  if is_nai self then Some self
  else
    let d := if lt (Interval.inf_raw (itv self)) zero then Trv else dec self in
    let* x := Interval.sqrt has_fma (itv self) in
    Some (set_dec x d).

(** [pub fn sqrt_with<S: Simd>(self, s: S) -> Self] of [impl DecInterval]
    and [pub fn sqrt(self) -> Self], as in [sqrt] above, in a build for
    [target_arch = "wasm32"]: the Rust text is the same, but there
    [self.x().sqrt_with(s)] is [Interval.sqrt_wasm32 has_fma (itv self)]. *)
Definition sqrt_wasm32 (has_fma : bool) (self : DecInterval) :
    option DecInterval :=
  if is_nai self then Some self
  else
    let d := if lt (Interval.inf_raw (itv self)) zero then Trv else dec self in
    let* x := Interval.sqrt_wasm32 has_fma (itv self) in
    Some (set_dec x d).

(** [impl_dec!(trunc, x, y, (x.inf_raw() != 0.0 && x.inf_raw() == y.inf_raw())
    || (x.sup_raw() != 0.0 && x.sup_raw() == y.sup_raw()))], where [a != b]
    is [!(a == b)] *)
Definition trunc : DecInterval -> DecInterval :=
  impl_dec Interval.trunc
    (fun x y =>
       (negb (eq (Interval.inf_raw x) zero) &&
        eq (Interval.inf_raw x) (Interval.inf_raw y)) ||
       (negb (eq (Interval.sup_raw x) zero) &&
        eq (Interval.sup_raw x) (Interval.sup_raw y))).

(** [fn neg(self) -> Self] of [impl Neg for DecInterval], where [-self.x()]
    is [Interval.neg (itv self)]. [neg], [add], [sub], [mul], [mul_add],
    [recip] and [div] come last, so that the [sub] in [round] and
    [round_ties_even] is still the one on floats, and [mul], [mul_add] and
    [div] shadow the ones on floats in no other definition. *)
Definition neg (self : DecInterval) : DecInterval :=
  if is_nai self then self
  else set_dec (Interval.neg (itv self)) (dec self).

(** [pub fn add_with<S: Simd>(self, s: S, rhs: Self) -> Self] of
    [impl DecInterval], for an [s] whose backend is the portable one: its
    body is the macro [dec_add_sub_mul_with_body!] with
    [self.x().add_with(s, rhs.x())] for the interval, which it evaluates
    only if neither [self] nor [rhs] is NaI, and with
    [Self::set_dec_impl], which [set_dec] transcribes, where
    [self.x().add_with(s, rhs.x())] is [Interval.add (itv self) (itv rhs)];
    [fn add(self, rhs: Self) -> Self] of [impl Add for DecInterval]
    expands the same macro with [self.x() + rhs.x()], which is
    [self.x().add_with(CrateBaseline, rhs.x())], and with
    [Self::set_dec], which calls [Self::set_dec_impl]. *)
Definition add (self rhs : DecInterval) : option DecInterval :=
  if is_nai self || is_nai rhs then Some NAI
  else
    let* x := Interval.add (itv self) (itv rhs) in
    Some (set_dec x (dec_min (dec self) (dec rhs))).

(** [pub fn sub_with<S: Simd>(self, s: S, rhs: Self) -> Self] of
    [impl DecInterval], for an [s] whose backend is the portable one: its
    body is the macro [dec_add_sub_mul_with_body!] with
    [self.x().sub_with(s, rhs.x())] for the interval, which it evaluates
    only if neither [self] nor [rhs] is NaI, and with
    [Self::set_dec_impl], which [set_dec] transcribes, where
    [self.x().sub_with(s, rhs.x())] is [Interval.sub (itv self) (itv rhs)];
    [fn sub(self, rhs: Self) -> Self] of [impl Sub for DecInterval]
    expands the same macro with [self.x() - rhs.x()], which is
    [self.x().sub_with(CrateBaseline, rhs.x())], and with
    [Self::set_dec], which calls [Self::set_dec_impl]. *)
Definition sub (self rhs : DecInterval) : option DecInterval :=
  if is_nai self || is_nai rhs then Some NAI
  else
    let* x := Interval.sub (itv self) (itv rhs) in
    Some (set_dec x (dec_min (dec self) (dec rhs))).

(** [pub fn mul_with<S: Simd>(self, s: S, rhs: Self) -> Self] of
    [impl DecInterval], for an [s] whose backend is the portable one and
    for which [Interval.classify] transcribes [classify_with]: its body is
    the macro [dec_add_sub_mul_with_body!] with
    [self.x().mul_with(s, rhs.x())] for the interval, which it evaluates
    only if neither [self] nor [rhs] is NaI, and with
    [Self::set_dec_impl], which [set_dec] transcribes, where
    [self.x().mul_with(s, rhs.x())] is
    [Interval.mul has_fma (itv self) (itv rhs)], with the [has_fma] of
    [Interval.mul] as an argument here too;
    [fn mul(self, rhs: Self) -> Self] of [impl Mul for DecInterval]
    expands the same macro with [self.x() * rhs.x()], which is the body
    of [self.x().mul_with(s, rhs.x())] with [CrateBaseline] for [s] (see
    [Interval.mul]), and with [Self::set_dec], which calls
    [Self::set_dec_impl]. *)
Definition mul (has_fma : bool) (self rhs : DecInterval) : option DecInterval :=
  if is_nai self || is_nai rhs then Some NAI
  else
    let* x := Interval.mul has_fma (itv self) (itv rhs) in
    Some (set_dec x (dec_min (dec self) (dec rhs))).

(** [pub fn mul_add_with<S: Simd>(self, s: S, rhs: Self, addend: Self) -> Self]
    of [impl DecInterval], for an [s] whose backend is the portable one
    and for which [Interval.classify] transcribes [classify_with]: its
    body is the macro [dec_mul_add_with_body!] with
    [self.x().mul_add_with(s, rhs.x(), addend.x())] for the interval,
    which it evaluates only if none of [self], [rhs] and [addend] is NaI,
    and with [Self::set_dec_impl], which [set_dec] transcribes, where
    [self.x().mul_add_with(s, rhs.x(), addend.x())] is
    [Interval.mul_add has_fma (itv self) (itv rhs) (itv addend)], with the
    [has_fma] of [Interval.mul_add] as an argument here too, and
    [self.d().min(rhs.d().min(addend.d()))] is
    [dec_min (dec self) (dec_min (dec rhs) (dec addend))];
    [pub fn mul_add(self, rhs: Self, addend: Self) -> Self] is a
    [cfg_if!] on [cfg(fushimi_generic_backend)], which build.rs sets with
    the [force-generic] feature and for a target other than [aarch64],
    [x86_64] with [sse4.2] and [wasm32] with [simd128]. Where it is set,
    [mul_add] expands the same macro with
    [self.x().mul_add(rhs.x(), addend.x())], which is
    [self.x().mul_add_with(CrateBaseline, rhs.x(), addend.x())]; elsewhere
    it expands it with that [mul_add_with] call written out. Both arms
    pass [Self::set_dec], which calls [Self::set_dec_impl]. *)
Definition mul_add (has_fma : bool) (self rhs addend : DecInterval) :
    option DecInterval :=
  if is_nai self || is_nai rhs || is_nai addend then Some NAI
  else
    let* x := Interval.mul_add has_fma (itv self) (itv rhs) (itv addend) in
    Some (set_dec x (dec_min (dec self) (dec_min (dec rhs) (dec addend)))).

(** [pub fn recip_with<S: Simd>(self, s: S) -> Self] of [impl DecInterval],
    for an [s] whose backend is the portable one and for which
    [Interval.classify] transcribes [classify_with]: its body is the macro
    [dec_recip_with_body!] with [self.x().recip_with(s)] for the interval,
    which it evaluates only if [self] is not NaI, and with
    [Self::set_dec_impl], which [set_dec] transcribes, where
    [self.x().recip_with(s)] is [Interval.recip has_fma (itv self)], with
    the [has_fma] of [Interval.recip] as an argument here too, and [0.0]
    is +0; [pub fn recip(self) -> Self] expands the same macro with
    [self.x().recip()], which is [self.x().recip_with(CrateBaseline)], and
    with [Self::set_dec], which calls [Self::set_dec_impl]. *)
Definition recip (has_fma : bool) (self : DecInterval) : option DecInterval :=
  if is_nai self then Some self
  else
    let d := if Interval.contains (itv self) zero then Trv else dec self in
    let* x := Interval.recip has_fma (itv self) in
    Some (set_dec x d).

(** [pub fn div_with<S: Simd>(self, s: S, rhs: Self) -> Self] of
    [impl DecInterval], for an [s] whose backend is the portable one and
    for which [Interval.classify] transcribes [classify_with]: its body is
    the macro [dec_div_with_body!] with
    [self.x().div_with(s, rhs.x())] for the interval, which it evaluates
    only if neither [self] nor [rhs] is NaI, and with
    [Self::set_dec_impl], which [set_dec] transcribes, where
    [self.x().div_with(s, rhs.x())] is
    [Interval.div has_fma (itv self) (itv rhs)], with the [has_fma] of
    [Interval.div] as an argument here too, and [0.0] is +0;
    [fn div(self, rhs: Self) -> Self] of [impl Div for DecInterval]
    expands the same macro with [self.x() / rhs.x()], which is
    [self.x().div_with(CrateBaseline, rhs.x())], and with [Self::set_dec],
    which calls [Self::set_dec_impl]. *)
Definition div (has_fma : bool) (self rhs : DecInterval) : option DecInterval :=
  if is_nai self || is_nai rhs then Some NAI
  else
    let d :=
      if Interval.contains (itv rhs) zero then Trv
      else dec_min (dec self) (dec rhs) in
    let* x := Interval.div has_fma (itv self) (itv rhs) in
    Some (set_dec x d).

(** [pub fn mul_rev_to_pair(self, numerator: Self) -> [Self; 2]], where
    [self.x().mul_rev_to_pair(numerator.x())] is
    [Interval.mul_rev_to_pair has_fma (itv self) (itv numerator)], with the
    [has_fma] of [Interval.mul_rev_to_pair] as an argument here too, the
    arrays as pairs, as there, [self.d().min(numerator.d())] as
    [dec_min (dec self) (dec numerator)], and [0.0] as +0. *)
Definition mul_rev_to_pair (has_fma : bool) (self numerator : DecInterval) :
    option (DecInterval * DecInterval) :=
  if is_nai self || is_nai numerator then Some (NAI, NAI)
  else
    let* (u, v) := Interval.mul_rev_to_pair has_fma (itv self) (itv numerator) in
    let d :=
      if Interval.contains (itv self) zero then Trv
      else dec_min (dec self) (dec numerator) in
    Some (set_dec u d, set_dec v Trv).

(** [pub fn cancel_minus(self, rhs: Self) -> Self] and
    [pub fn cancel_plus(self, rhs: Self) -> Self], where
    [self.x().cancel_minus(rhs.x())] is
    [Interval.cancel_minus (itv self) (itv rhs)], and the same for
    [cancel_plus]. *)
Definition cancel_minus (self rhs : DecInterval) : option DecInterval :=
  if is_nai self || is_nai rhs then Some NAI
  else
    let* x := Interval.cancel_minus (itv self) (itv rhs) in
    Some (set_dec x Trv).
Definition cancel_plus (self rhs : DecInterval) : option DecInterval :=
  if is_nai self || is_nai rhs then Some NAI
  else
    let* x := Interval.cancel_plus (itv self) (itv rhs) in
    Some (set_dec x Trv).

(** *** The elementary functions of [src/elementary.rs] *)

(** The function [$f] that [impl_dec!($f)] in [src/elementary.rs] defines,
    for [Interval::$f] as [f]. Unlike [impl_dec] above, which is the macro
    of [src/integer.rs], it does not test for NaI: [set_dec] returns NaI
    for the decoration [Ill]. *)
Definition elem_dec (f : Interval -> Interval) (self : DecInterval) :
    DecInterval :=
  set_dec (f (itv self)) (dec self).

(** The function [$f] that [impl_dec!($f, $f_impl)] in
    [src/elementary.rs] defines, for [Interval::$f_impl] as [f_impl]. *)
Definition elem_dec_impl (f_impl : Interval -> Interval * Decoration)
    (self : DecInterval) : DecInterval :=
  let '(y, d) := f_impl (itv self) in
  set_dec y (dec_min (dec self) d).

(** [impl_dec!(acos, acos_impl)] and the other uses of [impl_dec!] in
    [src/elementary.rs], but those for [cos], [sin] and [tan], which are
    after [cosh]. [pt] is as in [Interval], and [first] in [cosh] is that of
    [Interval.cosh]. *)
Definition acos (pt : point) := elem_dec_impl (Interval.acos_impl pt).
Definition acosh (pt : point) := elem_dec_impl (Interval.acosh_impl pt).
Definition asin (pt : point) := elem_dec_impl (Interval.asin_impl pt).
Definition asinh (pt : point) := elem_dec (Interval.asinh pt).
Definition atan (pt : point) := elem_dec (Interval.atan pt).
Definition atanh (pt : point) := elem_dec_impl (Interval.atanh_impl pt).
Definition cbrt (pt : point) := elem_dec (Interval.cbrt pt).
Definition cosh (pt : point) (first : bool) := elem_dec (Interval.cosh pt first).

(** [impl_dec!(cos)], [impl_dec!(sin)] and [impl_dec!(tan, tan_impl)], as
    [elem_dec] and [elem_dec_impl] but for interval functions that return
    an [option], with [has_fma] and [first] those of [Interval.cos] and
    [Interval.sin]. *)
Definition cos (pt : point) (has_fma first : bool) (self : DecInterval) :
    option DecInterval :=
  let* y := Interval.cos pt has_fma first (itv self) in
  Some (set_dec y (dec self)).
Definition sin (pt : point) (has_fma first : bool) (self : DecInterval) :
    option DecInterval :=
  let* y := Interval.sin pt has_fma first (itv self) in
  Some (set_dec y (dec self)).
Definition tan (pt : point) (has_fma : bool) (self : DecInterval) :
    option DecInterval :=
  let* p := Interval.tan_impl pt has_fma (itv self) in
  Some (set_dec (fst p) (dec_min (dec self) (snd p))).

Definition exp (pt : point) := elem_dec (Interval.exp pt).
Definition exp10 (pt : point) := elem_dec (Interval.exp10 pt).
Definition exp2 (pt : point) := elem_dec (Interval.exp2 pt).

(** [pub fn hypot(self, rhs: Self) -> Self], with an [option] as
    [Interval.hypot] returns one. *)
Definition hypot (pt : point) (self rhs : DecInterval) : option DecInterval :=
  if is_nai self || is_nai rhs then Some NAI
  else
    let* z := Interval.hypot pt (itv self) (itv rhs) in
    Some (set_dec z (dec_min (dec self) (dec rhs))).

Definition ln (pt : point) := elem_dec_impl (Interval.ln_impl pt).
Definition log10 (pt : point) := elem_dec_impl (Interval.log10_impl pt).
Definition log2 (pt : point) := elem_dec_impl (Interval.log2_impl pt).

(** The function [$f] that [impl_dec2!($f, $f_impl)] in
    [src/elementary.rs] defines, for [Interval::$f_impl] as [f_impl]. Like
    [elem_dec_impl], it does not test for NaI. *)
Definition elem_dec2_impl (f_impl : Interval -> Interval -> Interval * Decoration)
    (self rhs : DecInterval) : DecInterval :=
  let '(z, d) := f_impl (itv self) (itv rhs) in
  set_dec z (dec_min (dec self) (dec_min (dec rhs) d)).

(** [impl_dec2!(atan2, atan2_impl)], as [elem_dec2_impl] but for
    [Interval.atan2_impl], which returns an [option]. *)
Definition atan2 (pt : point) (self rhs : DecInterval) : option DecInterval :=
  let* p := Interval.atan2_impl pt (itv self) (itv rhs) in
  Some (set_dec (fst p) (dec_min (dec self) (dec_min (dec rhs) (snd p)))).

(** [impl_dec2!(pow, pow_impl)], with [first_min] and [first_max] those
    of [Interval.pow_impl]. *)
Definition pow (pt : point) (first_min first_max : bool) :=
  elem_dec2_impl (Interval.pow_impl pt first_min first_max).

(** [pub fn powi(self, rhs: i32) -> Self], with [rhs] as the integer [n],
    and an [option] as [Interval.powi_impl] returns one. *)
Definition powi (pt : point) (n : Z) (self : DecInterval) : option DecInterval :=
  let* p := Interval.powi_impl pt n (itv self) in
  Some (set_dec (fst p) (dec_min (dec self) (snd p))).
Definition sinh (pt : point) := elem_dec (Interval.sinh pt).
Definition tanh (pt : point) := elem_dec (Interval.tanh pt).

End DecInterval.
