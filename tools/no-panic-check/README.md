# no-panic-check

A check, run in CI, that the operations of fushimi listed below, which do not reach its multi-precision kernel, contain no path to a panic that unwinds, in the code that the compiler makes of them in each of the configurations below. [`src/main.rs`](src/main.rs) puts each operation in a wrapper marked `#[no_panic]` (the [no-panic](https://crates.io/crates/no-panic) crate), and the link fails, naming the wrapper, if the optimizer has left in it a call that can unwind.

It is a check of the compiled code, not a proof. A pass says that the optimizer removed every such call from the wrappers of that build, with the toolchain, target, flags and profile of that build, and nothing about any other build. A program that uses fushimi is another build: there its operations are compiled with that program's toolchain, profile and flags, and often inlined into its code, where the optimizer can decide otherwise. The Rocq proofs in [`rocq/`](../../rocq/README.md) are about the source, as `Model.v` transcribes it: for the portable backend, a result `Some` there also means that a function does not panic, and the other backends' versions are among what is not proved yet.

The package is not published and is not a member of a workspace, so that fushimi gets no dependency, `cfg` or attribute for it.

## What it checks

### The wrappers

Each wrapper calls one operation on its arguments and returns its result. `#[no_panic]` names a wrapper by its function name alone, so each has a name of its own, with a prefix for its type or token: `iv_div` is `x / y` of `Interval`, `dec_div` that of `DecInterval`, `v3_iv_div` that of `Interval` at the token `V3`.

- `Interval` (prefix `iv_`, 51 wrappers): `x + y`, `x - y`, `x * y`, `x / y`, `-x`, `abs`, `max`, `min`, `mul_add`, `recip`, `sqr`, `sqrt`; `intersection`, `convex_hull`; `cancel_minus`, `cancel_plus`, `mul_rev_to_pair`; `ceil`, `floor`, `round`, `round_ties_even`, `sign`, `trunc`; `inf`, `sup`, `mag`, `mig`, `mid`, `rad`, `wid`; `contains`, `disjoint`, `interior`, `less`, `precedes`, `strict_less`, `strict_precedes`, `subset`, `is_common_interval`, `is_empty`, `is_entire`, `is_singleton`, `overlap`, `x == y`; `Interval::try_from((a, b))`, `to_be_bytes`, `to_le_bytes`, `to_ne_bytes`, `try_from_be_bytes`, `try_from_le_bytes` and `try_from_ne_bytes`.
- `DecInterval` (prefix `dec_`, 56 wrappers): the same 51 operations of `DecInterval`, and `DecInterval::new`, `DecInterval::set_dec`, `interval`, `decoration` and `is_nai`.
- `fushimi::cr` (prefix `cr_`, 3 wrappers): `sqrt_rn`, `sqrt_rd` and `sqrt_ru`.
- The tokens of `fushimi::simd` (16 wrappers per token): `add_with`, `sub_with`, `mul_with`, `div_with`, `mul_add_with`, `recip_with`, `sqr_with` and `sqrt_with` of `Interval` and of `DecInterval`, at `Baseline` (prefix `baseline_`) on every target, and on x86-64 at `V2` and `V3` (prefixes `v2_` and `v3_`) and, with the feature `avx512`, at `V4` (prefix `v4_`); and `V2::try_new` and `V3::try_new` on x86-64 and, with `avx512`, `V4::try_new`.

That makes 177 wrappers on x86-64, where every configuration below has the feature `avx512`, and 126 on aarch64 and i686. The compiler can merge wrappers whose compiled code is the same, such as `iv_to_le_bytes` and `iv_to_ne_bytes` on a little-endian target, so a binary can have fewer wrapper symbols than there are wrappers. The code of a wrapper that fails refers to a symbol of its own (see "How it works"), so it is never merged with another.

### The configurations

Every configuration is a `cargo build --release --locked`, run in this directory (see "Running it locally"), with the Rust that [`rust-toolchain.toml`](rust-toolchain.toml) pins and the profile `[profile.release]` of [`Cargo.toml`](Cargo.toml): `opt-level = 3`, `lto = "fat"`, `codegen-units = 1`, `panic = "unwind"`, `debug-assertions = false` and `overflow-checks = false`. The x86-64 configurations run in the job `no-panic` of [`ci-x86-64.yml`](../../.github/workflows/ci-x86-64.yml), with `T=x86_64-unknown-linux-gnu`, and the other two in the job `no-panic-cross` of [`ci-cross.yml`](../../.github/workflows/ci-cross.yml), one runner per target.

| Configuration | `RUSTFLAGS` | Target and features | Backend of `x + y` and of `Baseline` | Backends of `V2`, `V3`, `V4` |
|---|---|---|---|---|
| `haswell` | `-Ctarget-cpu=haswell -Dwarnings` | `--target $T --features avx512` | `fma` | `fma`, `fma`, `avx512f` |
| `x86-64-v2` | `-Ctarget-cpu=x86-64-v2 -Dwarnings` | `--target $T --features avx512` | `sse42` | `sse42`, `fma`, `avx512f` |
| `x86-64` | `-Ctarget-cpu=x86-64 -Dwarnings` | `--target $T --features avx512` | portable (see below) | `sse42`, `fma`, `avx512f` |
| `force-generic` | `-Ctarget-cpu=haswell -Dwarnings` | `--target $T --features avx512,force-generic` | portable, with the FMA | portable |
| `avx512f` | `-Ctarget-cpu=haswell -Dwarnings -Ctarget-feature=+avx512f` | `--target $T --features avx512` | `avx512f` | `avx512f` |
| aarch64 | `-Dwarnings` | `--target aarch64-unknown-linux-gnu` | `aarch64` | (no tokens but `Baseline`) |
| i686 | `-Dwarnings` | `--target i686-unknown-linux-gnu` | portable, 32-bit | (no tokens but `Baseline`) |

At `x86-64`, `Baseline` and the operations without a token run the portable backend but for the function that classifies an interval, which is that of the x86-64 backends and needs only SSE2. The backends of the tokens other than the build's are copies compiled with the token's target features, as `src/simd/token.rs` lays out. Before the `avx512f` configuration, the job checks that `rustc --print cfg` reports `target_feature="avx512f"` for its flags, so that it cannot check `fma` in its place. The x86-64 configurations pass `--target`, so that `RUSTFLAGS` reach neither the build scripts nor the `no-panic` proc macro, which run on the build machine: so the `avx512f` configuration builds on a CPU without AVX-512F, as the check only links and runs nothing. The job `no-panic` also runs `cargo fmt -- --check` and `cargo clippy` on this crate (see "Running it locally").

[`Cargo.lock`](Cargo.lock) is committed, so that new releases of the dependencies do not change what is checked, and every command takes `--locked`.

## How it works

`#[no_panic]` runs the function's body inside a closure, while a guard is alive whose `Drop` calls an external function that nothing defines, named by the message ``ERROR[no-panic]: detected panic in function `<name>` ``. On a return the guard is forgotten (`mem::forget`), so only an unwind out of the body runs its `Drop`. If the optimizer leaves in the compiled body any call that it cannot show does not unwind, the cleanup that runs the `Drop` stays, and the link fails on the undefined symbol, whose name names the wrapper. A panic that unwinds is such a call unless the optimizer removes the branch to it. So the check needs code that has been through the optimizer and the linker: `cargo check` sees nothing.

Each wrapper is `#[inline(never)]`, and the function `keep` of its module, which `main` calls, passes the wrapper's address to `black_box`. So each wrapper is compiled and linked, out of line, and the optimizer knows nothing of its arguments: it has to remove the paths to panics for every argument. A wrapper called with constants can pass where other arguments would fail, as a function that is not inlined can still be compiled for the constants of its only call: an earlier probe of this check called its wrappers from `main` with constants, and `cr::hypot_ru`, called as `cr_hypot_ru(0.5, 0.25)`, passed there, where in the form above it fails (see "What it does not see").

The check runs with fat LTO and one codegen unit, which the no-panic crate's documentation suggests to try where thin LTO is not enough for calls into other crates. With Cargo's default release profile (no LTO across crates, 16 codegen units), every wrapper of that probe failed at rustc 1.96.0, even `x + y`. Thin LTO (`lto = "thin"`), and fat LTO with more than one codegen unit, were not tried.

A failure says that the compiled code has a call that can unwind, not that some argument reaches a panic. `x / y`, `recip` and `mul_rev_to_pair` failed while the slow path of the division (`div1_ru_slow` in `src/simd/generic.rs`) divided by a `u128` that the Rocq proofs show is never zero, as the compiler kept its check for a division by zero; it now divides by a `NonZeroU128`, with the same results. `cancel_minus` and `cancel_plus` failed while they compared the two widths with `partial_cmp` and called `unreachable!()` in the arm for a comparison that gives no order, which is never taken, since the widths are not NaN there; they now compare the widths with `>` and `<`, which leaves no such arm, and the results are the same.

## What it does not see

- Panics that abort. `#[no_panic]` sees only panics that unwind, so with `panic = "abort"` every wrapper would pass. `src/main.rs` has `#[cfg(panic = "abort")] compile_error!(..)`, so such a build fails instead.
- Aborts (`std::process::abort`, and panics that cannot unwind, such as `core::panicking::panic_nounwind`), infinite loops and stack overflow.
- Other configurations: other versions of rustc, other targets, target CPUs and target features (also those that select a backend that a configuration above checks, such as `x86-64-v3` for `fma` or `nehalem` for `sse42`), other `cfg`s, and other profiles:
  - debug builds, which are not optimized and compile every `debug_assert!`, such as the one in `mul1_ru_tiny` of `src/simd/generic.rs`;
  - `overflow-checks = true`, which adds a panic on overflow to integer arithmetic, kept wherever the compiler does not see that the operation cannot overflow;
  - thin LTO or no LTO across crates (see "How it works").
- The multi-precision kernel (`src/dyadic`), and so every function that calls it: the elementary functions of `Interval` and `DecInterval` (`src/elementary.rs`) and every function of `fushimi::cr` but `sqrt_rn`, `sqrt_rd` and `sqrt_ru`. None of them is wrapped; a wrapper of `cr::exp_rd`, for one, fails the check.
- `cr::hypot_rn`, `cr::hypot_rd` and `cr::hypot_ru`. Where their fast path in `f64` does not settle the result, they call `hypot_odd` of the kernel (`src/dyadic/root.rs`), whose compiled code keeps calls to panics (among them index and slice checks, divisions by zero and an `expect`). Their wrappers fail the check, so they are left out.
- Parsing and formatting: `FromStr`, and with it `interval!` and `dec_interval!` of a literal (with two bounds, they call `try_from`, which is checked), and `Display`, `Debug`, `LowerExp` and `LowerHex`. `FromStr`, `Display`, `LowerExp` and `LowerHex` allocate, and growing a `Vec` or a `String` can panic on a capacity overflow; and every formatting trait, `Debug` among them, writes through the caller's `Formatter`, whose writer can panic.
- `dispatch`, `WithLevel` and the `vectorize` of the tokens: they run the caller's code, an implementation of `WithLevel` or a closure.
- `Hash`, which runs the caller's `Hasher`, and `IntervalError::kind`.
- The compound assignments (`x += y`) and the operators on references (`&x + &y`), which forward to the operators that are checked.
- wasm32: its targets default to `panic = "abort"` (`rustc --print cfg --target wasm32-unknown-unknown` prints `panic="abort"`), where `#[no_panic]` sees nothing, and the `compile_error!` above stops the build.
- riscv64: CI has no linker for it (it only builds the library there). It runs the portable backend, which the `force-generic` and i686 configurations check as compiled for their targets.
- macOS and Windows. The aarch64 configuration checks the backend `aarch64`, as compiled for Linux.

## When it fails

The link error names each wrapper that fails. At `haswell`, before the changes to `div1_ru_slow` and `cancel_minus` above, it read, for `x / y` of `Interval`:

```text
error: linking with `cc` failed: exit status: 1
  |
  = note:  "cc" "-m64" ...
  = note: some arguments are omitted. use `--verbose` to show all linker arguments
  = note: rust-lld: error: undefined symbol:

          ERROR[no-panic]: detected panic in function `iv_div`

          >>> referenced by fushimi_no_panic_check.f2ccd764578e4807-cgu.0
          >>>               ...:(fushimi_no_panic_check::interval::iv_div)
```

and the same for each other wrapper that failed. On x86-64, Rust links with its own `rust-lld`, which stops after 20 errors ("too many errors emitted, stopping now"). To see all of them, add `-Clink-arg=-Wl,--error-limit=0` to `RUSTFLAGS`: at commit ebfbb358, before those changes, the `haswell` configuration then listed 22, where it stopped at 20 without it. The linkers of the other targets word the error otherwise, but print the same `ERROR[no-panic]` line.

The error does not say where the path to the panic is. To find it, link a copy of the wrapper that the check does not stop, and read its machine code:

1. Make a copy of this directory, and point the `path` of its dependency `fushimi` at the checkout.
2. Replace its `src/main.rs` with the wrapper under another name, marked `#[no_mangle]` and `#[inline(never)]` in place of `#[no_panic]`, and a `main` that passes the wrapper's address to `black_box`:

   ```rust
   use fushimi::Interval;
   use std::hint::black_box;

   #[no_mangle]
   #[inline(never)]
   fn find_iv_div(x: Interval, y: Interval) -> Interval {
       x / y
   }

   fn main() {
       black_box(find_iv_div as fn(Interval, Interval) -> Interval);
   }
   ```

3. Build it with the command of the configuration that failed (Cargo warns that the dependency `no-panic` is unused).
4. Run `objdump -d -C` on the binary, `target/<target>/release/fushimi-no-panic-check`, start at `<find_iv_div>`, and follow the calls and jumps to the functions they reach, up to the calls of `core::panicking::*` (among them `panic_const::panic_const_div_by_zero`), `core::slice::index::*`, `core::panicking::panic_bounds_check` and `core::option::expect_failed`. Code that the optimizer inlined is in that of its caller, under the caller's symbol.

To see the source line of each call, build with `CARGO_PROFILE_RELEASE_DEBUG=line-tables-only` and add `-l` to `objdump`; for code inlined from another function, the line is that of the innermost one, often in `core`. For aarch64, use `aarch64-linux-gnu-objdump`. No tool that follows the calls is kept in the repository.

## Running it locally

Run every command in this directory: rustup takes the toolchain from a `rust-toolchain.toml` in the current directory or one above it, not from the directory of a `--manifest-path`, and the repository has no other such file. On x86-64 Linux, with a C compiler as `cc`:

```sh
cd tools/no-panic-check
rustup toolchain install   # the toolchain that rust-toolchain.toml names
T=x86_64-unknown-linux-gnu
RUSTFLAGS="-Ctarget-cpu=haswell -Dwarnings" cargo build --release --locked --target $T --features avx512
RUSTFLAGS="-Ctarget-cpu=x86-64-v2 -Dwarnings" cargo build --release --locked --target $T --features avx512
RUSTFLAGS="-Ctarget-cpu=x86-64 -Dwarnings" cargo build --release --locked --target $T --features avx512
RUSTFLAGS="-Ctarget-cpu=haswell -Dwarnings" cargo build --release --locked --target $T --features avx512,force-generic
rustc --print cfg -Ctarget-cpu=haswell -Ctarget-feature=+avx512f --target $T | grep -x 'target_feature="avx512f"'
RUSTFLAGS="-Ctarget-cpu=haswell -Dwarnings -Ctarget-feature=+avx512f" cargo build --release --locked --target $T --features avx512
cargo fmt -- --check
RUSTFLAGS="-Ctarget-cpu=haswell -Dwarnings" cargo clippy --all-targets --locked --target $T --features avx512
```

aarch64 and i686 need a linker for the target. On Ubuntu, that of aarch64 is in the packages `gcc-aarch64-linux-gnu` and `libc6-dev-arm64-cross`, and that of i686 in `gcc-multilib`. On Ubuntu 24.04, apt refuses to install `gcc-multilib` together with the two packages of aarch64, so each target needs a machine or container of its own, as each has a runner of its own in CI:

```sh
rustup target add aarch64-unknown-linux-gnu
CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=aarch64-linux-gnu-gcc RUSTFLAGS=-Dwarnings \
  cargo build --release --locked --target aarch64-unknown-linux-gnu

rustup target add i686-unknown-linux-gnu
RUSTFLAGS=-Dwarnings cargo build --release --locked --target i686-unknown-linux-gnu
```

## Bumping the toolchain

A new release of Rust can inline differently and turn a wrapper red with no change to fushimi, so the toolchain is pinned, and bumped by hand. Edit `channel` in `rust-toolchain.toml`, in a commit of its own, and run every configuration, `cargo fmt` and `cargo clippy`. If a wrapper fails, either change fushimi in that commit so that the optimizer removes the path again, with the same results, or keep the old pin and record the failure as an open item to fix. The same holds for `cargo update`, which changes `Cargo.lock`: run it in a commit of its own, and run every configuration. `Cargo.lock` also records the version of fushimi and the packages that it depends on, so a commit that changes that version, adds or removes a dependency of fushimi, or needs another version of one, makes every command here with `--locked` fail until the lock is updated: run `cargo update -p fushimi` here, in the same commit, and run every configuration.
