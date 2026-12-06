# Working on the Rocq proofs

Read this before your first Rocq command. [README.md](README.md) says what is proved and, under "Building", how to
install Rocq, Flocq and Gappa or run CI's Docker image. It is over 600 KB and `theories/Model.v` over 450 KB: open
only what `where.sh` finds.

## Build
In `rocq/`:
- `make` builds the proofs, then checks the assumptions of `printed` in `Assumptions.v` (below) and runs
  `examples`, about 80 s on every `make`, even with nothing to rebuild. A clean build takes much longer: use
  `make -j<n>`. CI also runs `rocq/check-sites.sh`.
- One file and what it needs: `make -f RocqMakefile theories/X.vo COQEXTRAFLAGS='-w +default'` (warnings are
  errors; `RocqMakefile` alone omits the flag). Without `RocqMakefile`, `make RocqMakefile` writes it. The
  top-level `make` has no rule for a `.vo`: `make theories/X.vo` rebuilds nothing, even after an edit.
- A stall prints nothing: with `Set Default Timeout 8.` at the top of the file, the first command that runs longer
  fails with `Timeout!` at its line. Take it out before you commit.
- Run one `make` at a time in a `rocq/`: two write the same files.
- `lia`, `nia` and `nra` write their caches `.lia.cache`, `.nia.cache` and `.nra.cache` in the current directory,
  `rocq/` under `make`; `rocq/.gitignore` ignores them.

## A new theorem
- A theorem that README.md names goes into the tuple `printed` in `Assumptions.v` as a line `@name,`, or
  `@File.name,` if `Assumptions.v` requires its file without importing it. Import the file if the theorem
  quantifies over an MPFR. A new file also needs a line in `_CoqProject`. A lemma used only in proofs is not printed.
- If it quantifies over an MPFR, add `Example <name>_ideal := ltac:(mpfr_example <name>).` to
  `theories/MpfrExamples.v`; `make` names each one missing.
- Leave no `Admitted`, `Axiom` or `Unset Guard Checking`. `make` fails if a theorem in `printed` depends on an
  axiom outside `AXIOMS` in the `Makefile`, or on anything else that `Print Assumptions` reports, such as a
  fixpoint or inductive that Rocq did not fully check.

## Find, do not read whole
`rocq/where.sh <name|heading>` prints `<file>:<first>-<last>` for each declaration (Theorem, Lemma, Definition,
Inductive, Module, ...; not a constructor, record field or notation) of a name, also `File.name`, and for each
`##`/`###` heading of README.md that contains the text. `rocq/show.sh <name>` prints those lines, or of a long
match only its size (`rocq/show.sh --help` says how to print it).

## The trust surface
`theories/Model.v` transcribes the Rust that is proved. Rocq does not check it against the Rust; a reader does.
Its header names the Rust files and the other files checked by reading, such as `Ieee1788.v`. Change it with any
Rust it transcribes; most definitions keep the Rust names (`Generic.step_down` is `step_down` of
`src/simd/generic.rs`), and many such functions carry a comment "`rocq/theories/Model.v` transcribes this ...".

## Tactic traps (Rocq 9.1, Flocq 4.2.2)
- `simpl` or `injection` on a pair holding `Z.pos m - 2^52`, `m` a variable, stalls;
  `apply pair_equal_spec in H as [H1 H2]` splits it at once. `easy` and `now` can stall on large hypotheses.
- `apply ulp_le` and `apply error_le_half_ulp` leave `Valid_exp`/`Monotone_exp` goals, which `typeclasses eauto`
  solves; for an FLT format, `assert (P : Prec_gt_0 53) by (unfold Prec_gt_0; lia)` first.
- `From Flocq Require Import Plus_error`; `... Import Prop.Plus_error` is a syntax error (`Prop` is a keyword).
- Flocq proves a division's or square root's remainder a float only without subnormals (`div_error_FLX`,
  `sqrt_error_FLX_N`); `DivRemainder.v` and `SqrtRem.v` give the binary64 forms that the fast paths need.
- `F2R_mult` (from `Calc.Operations`, not `Core`) is `F2R (Fmult f1 f2) = F2R f1 * F2R f2`: `rewrite <- F2R_mult`
  folds a product of two `F2R`s into one, as in `MulRu.v`.
- `Pff2Flocq.Dekker` and `Pff2Flocq.Veltkamp` take no `Prec_gt_0`, but plain bounds such as `(4 <= prec)%Z`:
  pass `ltac:(lia)`. Their conclusions spell out each rounding: fold in the equations that name each step
  (`rewrite <- H in D`), innermost step first, after `change (53 - Z.div2 53)%Z with 27%Z` for Dekker, as
  `split_correct` and `two_prod_err_dekker` in `TwoProduct.v` do.
- `cbn [bpow radix_val radix2]` makes `bpow radix2 n` a constant that `lra` takes, even for `n` in the thousands,
  if `n` is a literal: `change (- (53 - 27) + 1)%Z with (-25)%Z` first. `lra` takes `x * y` as one atom.
- Do not `cbn` a hypothesis that you later rewrite into a Flocq statement: it then holds `IZR (Z.pow_pos 2 n)`
  (`/ IZR ...` if `n < 0`), which no lemma about `bpow` matches and `lra` does not relate to the `bpow` atoms
  that lemmas bring in. Prove the constants' relations in one
  `assert (HM : ...) by (cbn [bpow radix_val radix2]; lra)` instead, as `EmulatedFma.v` does.
- `lra` computes `IZR (2^53)` but not `IZR (2^53 - 1)`: `rewrite minus_IZR` first.
- `conj ltac:(lia) ltac:(lia)` fails with "Cannot find witness", even under `exact`, as `lia` runs on the goal `?A`
  (`conj`'s implicit `A`, not yet unified with the goal): use `split; lia` or `assert ... by lia`.
