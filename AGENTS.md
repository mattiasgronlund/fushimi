# Working in this repo (fushimi)

## Must pass before every commit (mirrors .github/workflows/ci-x86-64.yml)
CI runs with RUSTFLAGS="-Ctarget-cpu=haswell -Dwarnings", so warnings are errors.
`tools/gate.sh <worktree>` runs all of these but the repeat with new feature flags, and the
steps of CI that its header names, several at once, and prints one table of PASS, FAIL and
SKIP, with the tail of each failing step's log (`tools/gate.sh --help`).
- cargo fmt -- --check
- cargo clippy --all-targets
- cargo test --release
- cargo test --release --no-default-features --lib --tests
- cargo rustdoc   (docs must build without warnings)
- cargo check --no-default-features --all-targets
- cargo rustc --lib --all-features --profile check -- --cfg docsrs   (the docs.rs configuration must compile)
- rocq/check-sites.sh   (as in ci-rocq.yml; if it fails, update what its message names)
- In tools/no-panic-check, whose rust-toolchain.toml pins the Rust: cargo build --release --locked
  --target x86_64-unknown-linux-gnu --features avx512 with -Ctarget-cpu=haswell, x86-64-v2 and
  x86-64, then at haswell with --features avx512,force-generic and with -Ctarget-feature=+avx512f;
  cargo build --release --locked --target aarch64-unknown-linux-gnu (linker aarch64-linux-gnu-gcc)
  and --target i686-unknown-linux-gnu (gcc-multilib), in a container if the host has no such
  linker; cargo fmt -- --check; and cargo clippy --all-targets --locked --target
  x86_64-unknown-linux-gnu --features avx512 at haswell   (the no-panic check, as CI's `no-panic`
  and `no-panic-cross` jobs; see tools/no-panic-check/README.md). Its Cargo.lock records fushimi's
  version and dependencies: a commit that changes them also runs cargo update -p fushimi there,
  as --locked fails where the lock no longer fits
- cargo +1.85.0 check --all-targets   (the MSRV, as CI's `msrv` job; first copy any Cargo.lock
  aside and run cargo +stable --config 'resolver.incompatible-rust-versions="fallback"' generate-lockfile)
- cargo +1.89.0 check --all-targets --features avx512 --target x86_64-unknown-linux-gnu, and the
  same with clippy, with and without -Ctarget-feature=+avx512f   (the feature `avx512` needs Rust
  1.89, as CI's `avx512f` job)
Cargo before 1.91 ignores `build.build-dir`, so the last two build in CARGO_TARGET_DIR (default
`target/`).
If the machine has AVX-512F, also run clippy and tests with -Ctarget-cpu=native
(CI compiles every level's backend in every run, but tests `avx512f` only when its
runner has AVX-512F). Repeat everything with any new feature flags enabled.
Default rustfmt settings. Do not add rustfmt.toml or clippy.toml, and do not add
crate-wide `#[allow]`s. Local allows need a comment explaining why.

## Code style: match the neighbouring files
- New SIMD backends mirror the existing ones in `src/simd/`: same function order
  and names as `unimplemented.rs`, `pub(crate)` visibility, small functions, and a
  `macro_rules!` where the existing backends use one (`impl_op_round!`).
- Document semantics in the existing notation, e.g.
  `/// \`add_rn([x0, x1], [y0, y1]) = [x0 + y0, x1 + y1]\` rounded to nearest.`
  and keep the lane-layout comment convention from `src/simd.rs`.
- Explain every non-obvious numerical step with a short comment, and cite the
  paper/algorithm for error-free transformations.
- Use `cfg_if!` for target selection, as in `src/simd.rs` and `src/lib.rs`.
- Keep `unsafe` blocks minimal, as in the existing code.
- Every mismatch that a random test or a fuzzer finds goes into a `regressions()`
  list, with what it broke and where it was found: SIMD operations in
  `src/simd/differential_tests.rs`, literals (the parser) in `src/parse/diff_tests.rs`,
  formatted bounds in `src/format/diff_tests.rs`, operations of the dyadic kernel in
  `src/dyadic/tests.rs`, its exponentials and hyperbolic functions in
  `src/dyadic/exp/tests.rs`, its logarithms and inverse hyperbolic functions in
  `src/dyadic/log/tests.rs`, its inverse trigonometric functions in
  `src/dyadic/atan/tests.rs`, its trigonometric functions in
  `src/dyadic/trig/tests.rs`, its powers in `src/dyadic/pow/tests.rs`, and its roots
  (cbrt and hypot) in `src/dyadic/root/tests.rs`.

## The Rocq proofs
Read rocq/GUIDE.md before your first Rocq command: how to build one file, how to find a
declaration with rocq/where.sh and rocq/show.sh instead of reading the large files whole, and
the traps.

## Documentation to update alongside code
- README.md, "Supported Platforms": add new architectures in the same format,
  including any required RUSTFLAGS / target features.
- README.md, "Cargo Features": document any new feature in the same one-line style
  as `force-generic`.
- CHANGELOG.md: add entries under a new "## Unreleased" heading using the existing
  "### Added / ### Changed" sections. Mark breaking changes with ⚠️. Past-tense
  sentences, backticked identifiers, e.g.
  "- Added support for the wasm32 and riscv64 architectures."
- Public-facing docs live in `src/_docs/*.md`. Only touch them if user-visible
  behaviour changes.
- Don't bump the version or `rust-version` in Cargo.toml unless asked.

## Commits
Follow the style of `git log --oneline` in this repo: short, imperative,
capitalized subject with no trailing period, identifiers in backticks
(e.g. "Implement `Debug` by hand for Interval"). One logical change per commit.
