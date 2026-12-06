#!/usr/bin/env bash
# shellcheck disable=SC2329 # The steps' functions are called by name.
# Runs the checks that AGENTS.md lists under "Must pass before every commit",
# and the steps of CI that the list of steps in this file names, on a worktree
# of this repo, and prints one table: a line per step with PASS, FAIL or SKIP
# and its seconds, then the last lines of the log of each step that failed,
# as plain text: gate.sh removes the escape sequences (colours) and the
# shifts SO and SI that a log may hold, and the log keeps them.
#
# Usage: tools/gate.sh <worktree> [options]
#   --logs <dir>          where each step's full log goes (env GATE_LOG_DIR;
#                         default <target-base>/logs)
#   --target-base <dir>   the parent of the target dirs, one per toolchain and
#                         flag set (env GATE_TARGET_BASE; default
#                         <worktree>/target/gate)
#   --jobs <n>            groups of steps that run at once (env GATE_JOBS;
#                         default 4)
#   --only <s>[,<s>...]   run only these steps or groups; the others SKIP
#   --skip <s>[,<s>...]   turn these steps or groups off; they SKIP
#   --rocq                also run `make` in rocq/ (group rocq)
#   --rocq-clean          run `make clean` there first (implies --rocq)
#   --tail <n>            lines of each failing log to print (default 30)
#   --step-timeout <secs> seconds after which a step is killed (default 1800)
#   --list                print the steps, `<group> <step> <command>`, and exit
#   --help                print this and exit
# Also from the environment: GATE_NIGHTLY, the toolchain of the nightly clippy
# steps (default nightly); GATE_ROCQ_IMAGE, how --rocq runs `make` (unset: in
# CI's image, as ci-rocq.yml does; an image name: in that image, as the
# caller; `none`: on the host); GATE_CROSS, how the no-panic cross builds find
# a linker (auto, the default: the host's if it has one, else a container;
# native; docker). Options beat the environment.
#
# Exit status: 0 if no step failed, 1 if one did, 2 on a usage or setup error
# or when interrupted.
#
# A step that cannot run FAILS. For a missing Rust toolchain, component or
# target, wasmtime, Docker, a cross linker where Docker cannot stand in, or
# rocq with GATE_ROCQ_IMAGE=none, its line names what is missing and how to
# get it. Any other want (a C compiler, make, an image that Docker cannot
# pull) ends the step with its exit status on the line, and the tail of its
# log says why. gate.sh installs no toolchain, component, target or system
# package on the host: it sets RUSTUP_AUTO_INSTALL=0, which also keeps rustup
# from adding the components that a rust-toolchain.toml lists, Docker pulls
# an image that it lacks, and what a container installs stays in it and in
# <target-base>.
# A step SKIPs only when the options leave it out (--only, --skip, or
# rocq-make without --rocq), and the native steps also when the CPU has no
# AVX-512F, as AGENTS.md runs them only on such a machine. The table says
# why.
#
# Files: <logs>/<step>.log (its full output), <logs>/<step>.status (`PASS 12`,
# written when the step ends, so a caller can follow the run), and
# <logs>/table.txt (what stdout gets). An interrupt (INT, TERM or HUP) stops
# the steps that run, removes their containers, gives the caller back, with
# Docker, the files that a container running as root left in rocq/ or in the
# dirs of the no-panic cross builds under <target-base>, and exits 2 without
# a table: the steps that had not ended have no .status (a SKIP has one from
# the start), and one that had started keeps the log it had written. To stop
# a run in the background, send it TERM. INT stops a run in the foreground,
# but not one that a shell without job control (no `set -m`) started with &:
# such a shell starts it with SIGINT ignored, and a trap cannot undo an
# ignore inherited at the start.
#
# How it runs. Up to --jobs groups run at once, the steps of a group one
# after another, each under `timeout`. Each step that builds does so in a
# target dir of its own flag set under <target-base>, which it names in both
# CARGO_TARGET_DIR and CARGO_BUILD_BUILD_DIR, and sets RUSTDOCFLAGS to its
# RUSTFLAGS, as CI's steps that run rustdoc do. Before the groups start, if
# the worktree has no Cargo.lock and a step runs that calls Cargo in the
# worktree's top directory, `cargo fetch` writes one there, and, if a step
# of the group `old` runs, the files of the worktree that Git tracks or does
# not ignore, but for rocq/, are copied to <target-base>/old-src. The group
# `old` (Rust 1.85, the MSRV, and 1.89 for the feature `avx512`) runs there,
# after its step `fallback-lock` has written a Cargo.lock with the fallback
# resolver, as AGENTS.md says, so that resolver never writes the worktree's
# own Cargo.lock. With GATE_CROSS=auto,
# the no-panic cross builds use the host's linker when it has one and the
# Rust of tools/no-panic-check has the target; otherwise, they run in a
# container of CROSS_IMAGE below, which installs the linker and that Rust as
# CI's job `no-panic-cross` does, through this file's internal mode
# --container-cross. Each step's line says which way it took.
#
# CI. The steps cover the jobs build, baseline, msrv, avx512f and no-panic of
# ci-x86-64.yml, build and no-panic-cross of ci-cross.yml, and proofs of
# ci-rocq.yml (its `make` only with --rocq), each in the list of steps below.
# Where CI uses nightly, the format check, the tests, the docs and the wasm32
# and riscv64 builds run on the default Rust, as the commands of AGENTS.md
# do. Clippy runs on both at haswell, on nightly alone at nehalem and
# x86-64, as CI, and on the default Rust alone for wasm32 and at native, so
# a lint new in nightly can still fail CI there. The step cfg-inari-no-fma
# runs on the default Rust too, where CI's job msrv runs it on the MSRV; the
# check of build.rs that it tests acts the same on both.
# Left out, as each needs what this script neither assumes on the host nor
# brings in a container:
#   ci-x86-64 build, "V4 tests run, not skipped": a CPU with V4's features;
#   ci-x86-64 baseline, the three QEMU steps: qemu-x86_64;
#   ci-x86-64 coverage: cargo-llvm-cov, which reruns the tests instrumented;
#   ci-x86-64 windows: an MSVC runner;
#   ci-cross build, the i686 tests: gcc-multilib (np-i686's container has it,
#     but runs no tests);
#   ci-cross aarch64-qemu: qemu-user, and GMP and MPFR built for aarch64;
#   ci-aarch64: a macOS runner.
# Left out as covered: ci-x86-64 baseline's test with --no-default-features,
# which is test-x86-64 without the doc tests while Cargo.toml's `default`
# features are empty. Nor does it do what AGENTS.md leaves to the reader:
# repeating everything with a new feature flag.
set -euo pipefail

# The Rusts of the MSRV check and of the `avx512` checks, as in AGENTS.md and
# the jobs `msrv` and `avx512f` of ci-x86-64.yml: change them together.
MSRV=1.85.0
AVX512_RUST=1.89.0

# The image of the no-panic cross builds in a container, pinned by its digest.
# Docker pulls the image by its digest and ignores the tag. To update it, write
# the new tag and the Digest that `docker buildx imagetools inspect
# ubuntu:<tag>` prints. The packages hold the linkers, and on Ubuntu 24.04 apt
# refuses to install those of aarch64 together with gcc-multilib, so each
# target gets a container of its own, as each has a job of its own in CI.
CROSS_IMAGE=ubuntu:24.04@sha256:2198e4c65076e9cb0b3d695219df667c0e3b0072da64ca3c2648aca17dcecaf5
AARCH64_PACKAGES='gcc-aarch64-linux-gnu libc6-dev-arm64-cross'
I686_PACKAGES='gcc-multilib'

# CI's image of the proofs and what CI installs in it, as in ci-rocq.yml and in
# rocq/README.md, "Building": change them together.
ROCQ_CI_IMAGE=rocq/rocq-prover:9.1@sha256:9a1e969649a3cc3c6f310d5be5a842e2187384560337c6c0807aba9f8565efba
ROCQ_CI_APT=(libmpfr-dev libboost-dev)
ROCQ_CI_OPAM=(coq-flocq.4.2.2 gappa.1.6.0 coq-gappa.1.11.0)

T=x86_64-unknown-linux-gnu
H='-Ctarget-cpu=haswell -Dwarnings'
N='-Ctarget-cpu=nehalem -Dwarnings'
X='-Ctarget-cpu=x86-64 -Dwarnings'

# The steps, in the order of the table: <group> <step> <where AGENTS.md or CI
# has it>. A step runs the function step_<step>, with each - as _, below.
STEP_TABLE='
misc        fmt                     AGENTS; ci-x86-64 build
misc        rocq-sites              AGENTS; ci-rocq proofs
misc        rocq-where              ci-rocq proofs
h           clippy                  AGENTS; ci-x86-64 build
h           clippy-avx512           ci-x86-64 build
h           rustdoc                 AGENTS; ci-x86-64 build
h           rustdoc-avx512          ci-x86-64 build
h           check-no-default        AGENTS
h           docsrs                  AGENTS; ci-x86-64 build
h-test      test                    AGENTS; ci-x86-64 build
h-test      test-no-default         AGENTS; ci-x86-64 build
h-test-more test-avx512             ci-x86-64 build
h-test-more test-force-generic      ci-x86-64 build
n           test-nehalem            ci-x86-64 build
x           test-x86-64             ci-x86-64 baseline
x           test-x86-64-tokens      ci-x86-64 baseline
x-no-fma    test-no-fma             ci-x86-64 baseline
x-no-fma    cfg-inari-no-fma        ci-x86-64 msrv
nightly     nightly-clippy-haswell  ci-x86-64 build
nightly     nightly-clippy-nehalem  ci-x86-64 build
nightly     nightly-clippy-x86-64   ci-x86-64 baseline
old         fallback-lock           AGENTS; ci-x86-64 baseline, msrv, avx512f
old         msrv                    AGENTS; ci-x86-64 msrv
old         msrv-nehalem            ci-x86-64 msrv
old         msrv-no-default         ci-x86-64 msrv
old         msrv-x86-64             ci-x86-64 baseline
old         avx512-cfg              ci-x86-64 avx512f
old         avx512f-check           AGENTS; ci-x86-64 avx512f
old         avx512f-clippy          AGENTS; ci-x86-64 avx512f
old         avx512-check            AGENTS; ci-x86-64 avx512f
old         avx512-clippy           AGENTS; ci-x86-64 avx512f
np          np-haswell              AGENTS; ci-x86-64 no-panic
np          np-x86-64-v2            AGENTS; ci-x86-64 no-panic
np          np-x86-64               AGENTS; ci-x86-64 no-panic
np          np-force-generic        AGENTS; ci-x86-64 no-panic
np          np-avx512f              AGENTS; ci-x86-64 no-panic
np          np-fmt                  AGENTS; ci-x86-64 no-panic
np          np-clippy               AGENTS; ci-x86-64 no-panic
np-cross    np-aarch64              AGENTS; ci-cross no-panic-cross
np-cross    np-i686                 AGENTS; ci-cross no-panic-cross
native      native-clippy           AGENTS; ci-x86-64 build, with AVX-512F
native      native-test             AGENTS; ci-x86-64 build, with AVX-512F
cross       wasm32-build            ci-cross build
cross       riscv64-build           ci-cross build
cross       wasm32-clippy           ci-cross build
cross       wasm32-test             ci-cross build
cross-simd  wasm32-simd128-clippy   ci-cross build
cross-simd  wasm32-simd128-test     ci-cross build
rocq        rocq-make               ci-rocq proofs
'
# The order in which the groups start, the longest first, so that the run
# ends soon after its longest group; the first --jobs of them start at once.
# The two wasm32 tests, which take longer than any other step but a clean
# rocq-make, have a group each, so that they run at once. The groups'
# seconds in a full run without --rocq, on 24 threads of a Zen 2 with --jobs
# 4 (2026-12; 415 s in all): cross 412 and cross-simd 415 (the wasm32 tests
# 411 and 414), h-test 146, h-test-more 144, np-cross 110, x 95, n 64,
# x-no-fma 61, old 39, np 34, nightly 18, h 14 and misc 4. rocq, whose clean
# build took 524 s at -j24, comes third, so that it starts with the wasm32
# groups at --jobs 3 or more. x-no-fma's step cfg-inari-no-fma, added since,
# took 2 s alone with a fresh target dir.
START_ORDER=(cross cross-simd rocq h-test h-test-more np-cross x n x-no-fma old np nightly h misc native)

# ---------------------------------------------------------------------------
# Helpers of the steps. In --list mode (MODE=list) they only collect the
# commands for printing.

MODE=run OWNER='' END=0
LIST_LINE='' SHOW_CD='' SHOW_ENV='' NP_TC='' CUR='' STEP='' STEP_LOG='' DEADLINE=0

# The words of a command, quoted where a shell needs it.
quote() {
  local a out='' re='^[A-Za-z0-9_./:=+,@%-]+$'
  for a; do
    if [[ ! $a =~ $re ]]; then
      a="'${a//\'/\'\\\'\'}'"
    fi
    out+="${out:+ }$a"
  done
  printf '%s' "$out"
}

# note <text>: a note for the step's line in the table, also in its log.
note() {
  if [[ $MODE == list ]]; then return 0; fi
  printf '%s\n' "$*" >&3
  printf 'gate: %s\n' "$*"
}

# at <dir> <flags>: the step builds in <target-base>/<dir>, with RUSTFLAGS and
# RUSTDOCFLAGS <flags>. Cargo before 1.91 ignores CARGO_BUILD_BUILD_DIR and
# builds in CARGO_TARGET_DIR.
at() {
  if [[ $MODE == list ]]; then
    SHOW_ENV="RUSTFLAGS=$(quote "$2")"
    return 0
  fi
  export CARGO_TARGET_DIR=$TARGET_BASE/$1 CARGO_BUILD_BUILD_DIR=$TARGET_BASE/$1
  export RUSTFLAGS=$2 RUSTDOCFLAGS=$2
}

# setenv <name> <value>: an environment variable of the step's commands.
setenv() {
  if [[ $MODE == list ]]; then
    SHOW_ENV+="${SHOW_ENV:+ }$1=$(quote "$2")"
    return 0
  fi
  export "$1=$2"
}

# in_dir <dir>: the step runs in <dir> of the worktree.
in_dir() {
  if [[ $MODE == list ]]; then
    SHOW_CD="cd $1 && "
    return 0
  fi
  cd "$WT/$1"
}

# in_old: the step runs in the copy of the worktree that setup made.
in_old() {
  if [[ $MODE == list ]]; then
    SHOW_CD='cd <target-base>/old-src && '
    return 0
  fi
  cd "$TARGET_BASE/old-src"
}

# run <command>...: runs the command under `timeout`, in the background so
# that a TERM to the step can stop it, and notes a timeout.
run() {
  if [[ $MODE == list ]]; then
    LIST_LINE+="${LIST_LINE:+ && }${SHOW_ENV:+$SHOW_ENV }$(quote "$@")"
    return 0
  fi
  local left=$((DEADLINE - SECONDS)) rc=0
  if ((left < 1)); then
    note "timed out after $STEP_TIMEOUT s"
    return 124
  fi
  printf '\n+ %s\n  (in %s; RUSTFLAGS=%s; CARGO_TARGET_DIR=%s)\n' \
    "$(quote "$@")" "$PWD" "${RUSTFLAGS-}" "${CARGO_TARGET_DIR-}"
  timeout --kill-after=30 "$left" "$@" &
  CUR=$!
  wait "$CUR" || rc=$?
  CUR=''
  if ((rc != 0 && SECONDS >= DEADLINE)); then
    note "timed out after $STEP_TIMEOUT s"
  fi
  return "$rc"
}

# stop_cur: on a TERM to the step, stops the command that `run` runs.
# `timeout` passes the signal on to the command's process group, and kills
# it 30 s later if it is still there.
stop_cur() {
  if [[ -n $CUR ]]; then
    kill -TERM "$CUR" 2>/dev/null || true
    wait "$CUR" 2>/dev/null || true
  fi
}

# The checks that a step can run: each FAILS the step, with a note that says
# what is missing and how to get it.
need_tc() { # <toolchain>
  if [[ $MODE == list ]]; then return 0; fi
  if ! command -v rustup >/dev/null; then
    note "missing rustup, for Rust $1 (https://rustup.rs)"
    return 1
  fi
  if ! rustup run "$1" rustc --version >/dev/null 2>&1; then
    note "missing Rust $1 (rustup toolchain install $1 --profile minimal)"
    return 1
  fi
}

need_comp() { # <toolchain, or '' for the one rustup picks here> <clippy|rustfmt>
  if [[ $MODE == list ]]; then return 0; fi
  local sub=clippy
  if [[ $2 == rustfmt ]]; then sub=fmt; fi
  if ! cargo ${1:+"+$1"} "$sub" --version >/dev/null 2>&1; then
    note "missing $2${1:+ of Rust $1} (rustup component add $2${1:+ --toolchain $1})"
    return 1
  fi
}

need_target() { # <toolchain, or '' for the one rustup picks here> <target>
  if [[ $MODE == list ]]; then return 0; fi
  local have
  have=$(rustup target list --installed ${1:+--toolchain "$1"} 2>/dev/null || true)
  if ! grep -qx -- "$2" <<<"$have"; then
    note "missing the target $2${1:+ of Rust $1} (rustup target add $2${1:+ --toolchain $1})"
    return 1
  fi
}

need_cmd() { # <command> <how to get it>
  if [[ $MODE == list ]]; then return 0; fi
  if ! command -v "$1" >/dev/null; then
    note "missing $1 ($2)"
    return 1
  fi
}

need_file() { # <path in the worktree>
  if [[ $MODE == list ]]; then return 0; fi
  if [[ ! -e $WT/$1 ]]; then
    note "the worktree has no $1"
    return 1
  fi
}

need_docker() {
  if [[ $MODE == list ]]; then return 0; fi
  need_cmd docker 'https://docs.docker.com/engine/install/'
  if ! docker info >/dev/null 2>&1; then
    note 'Docker does not answer (docker info fails)'
    return 1
  fi
}

# cfg_avx512f <rustc's +toolchain, or ''> <flags>: rustc must report the
# target feature avx512f for $T with these flags, as CI checks before it
# builds the `avx512f` backend.
cfg_avx512f() {
  local -a fl
  read -ra fl <<<"$2"
  if [[ $MODE == list ]]; then
    LIST_LINE+="${LIST_LINE:+ && }$(quote rustc ${1:+"$1"} --print cfg "${fl[@]}" --target "$T") | grep -x 'target_feature=\"avx512f\"'"
    return 0
  fi
  run rustc ${1:+"$1"} --print cfg "${fl[@]}" --target "$T"
  if ! grep -qx 'target_feature="avx512f"' "$STEP_LOG"; then
    note 'rustc does not report target_feature="avx512f"'
    return 1
  fi
}

# docker_run <docker run arguments>...: runs a container named
# gate-<pid>-<step>, with this file at /gate.sh, and removes it when it ends,
# also when `timeout` stopped its client.
docker_run() {
  need_docker
  local name="gate-$$-$STEP" rc=0
  run docker run --rm --init --name "$name" -v "$SELF:/gate.sh:ro" "$@" || rc=$?
  docker rm -f "$name" >/dev/null 2>&1 || true
  case $STEP in
    rocq-make) give_back_rocq ;;
    np-aarch64 | np-i686) give_back_cross ;;
  esac
  return "$rc"
}

# give_back_rocq: once no container of rocq-make runs, gives rocq/ back to the
# caller if a file under it is someone else's. In CI's image the container
# runs as root and gives rocq/ back in its EXIT trap, which does not run when
# `docker rm -f` kills the container: when its client died before it passed
# a TERM on (killed, or by the `timeout --kill-after` around it). The image's
# entrypoint runs opam, which root cannot run without OPAMROOT, so this runs
# chown as the entrypoint.
give_back_rocq() {
  if [[ -n $ROCQ_IMAGE || -z $(find "$WT/rocq" ! -user "$(id -u)" -print -quit 2>/dev/null) ]]; then
    return 0
  fi
  printf 'gate: rocq/ holds files of another user; giving them back\n' >&2
  docker run --rm --user root --entrypoint chown -v "$WT/rocq:/w" "$ROCQ_CI_IMAGE" \
    -R "$(id -u):$(id -g)" /w >&2 || true
}

# give_back_cross: once no container of np-aarch64 or np-i686 runs, gives
# their dirs under <target-base> (np-cross-home and their target dirs) back
# to the caller if a file under them is someone else's. Their containers run
# as root, for apt, and give these dirs back in an EXIT trap, which a `docker
# rm -f` skips as it does rocq-make's (see give_back_rocq). CROSS_IMAGE has
# no entrypoint.
give_back_cross() {
  local d
  local -a v=()
  for d in np-cross-home np-aarch64 np-i686; do
    if [[ -n $(find "$TARGET_BASE/$d" ! -user "$(id -u)" -print -quit 2>/dev/null) ]]; then
      v+=(-v "$TARGET_BASE/$d:/x/$d")
    fi
  done
  if ((${#v[@]} == 0)); then return 0; fi
  printf 'gate: %s holds files of another user; giving them back\n' "$TARGET_BASE" >&2
  docker run --rm --user root "${v[@]}" "$CROSS_IMAGE" chown -R "$(id -u):$(id -g)" /x >&2 || true
}

# inner_secs: the seconds that a command inside a container gets, so that it
# ends before the `timeout` around the container's client does.
inner_secs() {
  local s=$((DEADLINE - SECONDS - 20))
  if ((s < 1)); then s=1; fi
  printf '%s' "$s"
}

# ---------------------------------------------------------------------------
# The steps.

step_fmt() {
  need_comp '' rustfmt
  run cargo fmt -- --check
}
step_rocq_sites() {
  need_file rocq/check-sites.sh
  run rocq/check-sites.sh
}
step_rocq_where() {
  need_file rocq/where-test.sh
  run rocq/where-test.sh
}

step_clippy() {
  at h "$H"
  need_comp '' clippy
  run cargo clippy --all-targets
}
step_clippy_avx512() {
  at h "$H"
  need_comp '' clippy
  run cargo clippy --all-targets --features avx512
}
step_rustdoc() {
  at h "$H"
  run cargo rustdoc
}
step_rustdoc_avx512() {
  at h "$H"
  run cargo rustdoc --features avx512
}
step_check_no_default() {
  at h "$H"
  run cargo check --no-default-features --all-targets
}
step_docsrs() {
  at h "$H"
  run cargo rustc --lib --all-features --profile check -- --cfg docsrs
}

step_test() {
  at h-release "$H"
  run cargo test --release
}
step_test_no_default() {
  at h-release "$H"
  run cargo test --release --no-default-features --lib --tests
}
step_test_avx512() {
  at h-release-2 "$H"
  run cargo test --release --features avx512
}
step_test_force_generic() {
  at h-release-2 "$H"
  run cargo test --release --features force-generic
}
step_test_nehalem() {
  at n-release "$N"
  run cargo test --release
}
step_test_x86_64() {
  at x-release "$X"
  run cargo test --release
}
step_test_x86_64_tokens() {
  at x-release "$X"
  run cargo test --release --features avx512 --lib simd
}
# `--cfg fushimi_force_no_fma` makes the kernel take its copies with Dekker's
# products on any CPU.
step_test_no_fma() {
  at x-no-fma '-Ctarget-cpu=x86-64 --cfg fushimi_force_no_fma -Dwarnings'
  run cargo test --release --lib dyadic
}
# build.rs stops a build that sets the old `--cfg inari_force_no_fma` without
# `--cfg fushimi_force_no_fma`, and lets one with both go on, as CI's job
# msrv checks too. Cargo hands build.rs the `--cfg`s of RUSTFLAGS, not those
# of RUSTDOCFLAGS, so the old cfg in RUSTDOCFLAGS alone is not caught:
# `RUSTDOCFLAGS='--cfg inari_force_no_fma' cargo rustdoc` exits 0.
step_cfg_inari_no_fma() {
  local rc=0
  at h-inari-cfg "$H --cfg inari_force_no_fma"
  run cargo check || rc=$?
  if [[ $MODE == list ]]; then
    LIST_LINE+=' (must exit 101 with the error of build.rs)'
  elif ((rc != 101)); then
    note "with --cfg inari_force_no_fma alone, cargo check exited $rc, not 101"
    return 1
  elif ! grep -qF 'is no longer read since the rename' "$STEP_LOG"; then
    note 'cargo check with --cfg inari_force_no_fma alone did not print the error of build.rs'
    return 1
  fi
  at h-inari-cfg "$H --cfg inari_force_no_fma --cfg fushimi_force_no_fma"
  run cargo check
}

nightly_clippy() { # <dir> <flags>
  at "$1" "$2"
  need_tc "$NIGHTLY"
  need_comp "$NIGHTLY" clippy
  run cargo "+$NIGHTLY" clippy --all-targets
  run cargo "+$NIGHTLY" clippy --all-targets --features avx512
}
step_nightly_clippy_haswell() { nightly_clippy nightly-h "$H"; }
step_nightly_clippy_nehalem() { nightly_clippy nightly-n "$N"; }
step_nightly_clippy_x86_64() { nightly_clippy nightly-x "$X"; }

# The newest versions of some dependencies can need a newer Rust than the
# MSRV or 1.89: pick the newest versions that support the `rust-version` in
# Cargo.toml.
step_fallback_lock() {
  in_old
  need_tc stable
  run cargo +stable --config 'resolver.incompatible-rust-versions="fallback"' generate-lockfile
}
msrv_check() { # <dir> <flags> <cargo check arguments>...
  in_old
  at "$1" "$2"
  need_tc "$MSRV"
  shift 2
  run cargo "+$MSRV" check "$@"
}
step_msrv() { msrv_check old-msrv-h "$H" --all-targets; }
step_msrv_nehalem() { msrv_check old-msrv-n "$N" --all-targets; }
step_msrv_no_default() { msrv_check old-msrv-h "$H" --no-default-features --all-targets; }
step_msrv_x86_64() { msrv_check old-msrv-x "$X" --all-targets; }

# These get `--target`, which keeps their RUSTFLAGS away from build scripts:
# built with `+avx512f`, a build script dies with SIGILL on a CPU without
# AVX-512F.
rust189() { # <dir> <flags> [clippy]
  in_old
  at "$1" "$2"
  need_tc "$AVX512_RUST"
  if [[ ${3-} == clippy ]]; then need_comp "$AVX512_RUST" clippy; fi
}
step_avx512_cfg() {
  in_old
  need_tc "$AVX512_RUST"
  cfg_avx512f "+$AVX512_RUST" "$H -Ctarget-feature=+avx512f"
}
step_avx512f_check() {
  rust189 old-1.89-f "$H -Ctarget-feature=+avx512f"
  run cargo "+$AVX512_RUST" check --all-targets --target "$T"
  run cargo "+$AVX512_RUST" check --all-targets --features avx512 --target "$T"
}
step_avx512f_clippy() {
  rust189 old-1.89-f "$H -Ctarget-feature=+avx512f" clippy
  run cargo "+$AVX512_RUST" clippy --all-targets --target "$T"
  run cargo "+$AVX512_RUST" clippy --all-targets --features avx512 --target "$T"
}
step_avx512_check() {
  rust189 old-1.89-h "$H"
  run cargo "+$AVX512_RUST" check --all-targets --features avx512 --target "$T"
}
step_avx512_clippy() {
  rust189 old-1.89-h "$H" clippy
  run cargo "+$AVX512_RUST" clippy --all-targets --features avx512 --target "$T"
}

# np_at <dir or ''> <flags>: in tools/no-panic-check, whose
# rust-toolchain.toml names the Rust that rustup picks there.
np_at() {
  in_dir tools/no-panic-check
  if [[ $MODE != list ]]; then
    NP_TC=$(sed -n 's/^channel *= *"\([^"]*\)".*/\1/p' rust-toolchain.toml 2>/dev/null || true)
    if [[ -z $NP_TC ]]; then
      note 'tools/no-panic-check/rust-toolchain.toml names no channel'
      return 1
    fi
    need_tc "$NP_TC"
  fi
  if [[ -n $1 ]]; then at "$1" "$2"; fi
}
np_build() { # <dir> <flags> <features>
  np_at "$1" "$2"
  run cargo build --release --locked --target "$T" --features "$3"
}
step_np_haswell() { np_build np-haswell "$H" avx512; }
step_np_x86_64_v2() { np_build np-x86-64-v2 '-Ctarget-cpu=x86-64-v2 -Dwarnings' avx512; }
step_np_x86_64() { np_build np-x86-64 "$X" avx512; }
step_np_force_generic() { np_build np-force-generic "$H" avx512,force-generic; }
step_np_avx512f() {
  np_at np-avx512f "$H -Ctarget-feature=+avx512f"
  cfg_avx512f '' "$H -Ctarget-feature=+avx512f"
  run cargo build --release --locked --target "$T" --features avx512
}
step_np_fmt() {
  np_at '' ''
  need_comp "$NP_TC" rustfmt
  run cargo fmt -- --check
}
step_np_clippy() {
  np_at np-haswell "$H"
  need_comp "$NP_TC" clippy
  run cargo clippy --all-targets --locked --target "$T" --features avx512
}

# np_cross <target> <linker, or '' for cc -m32> <apt packages>: the link of
# tools/no-panic-check for another target, as CI's job `no-panic-cross`.
np_cross() {
  local t=$1 linker=$2 pkgs=$3 how=$CROSS missing
  np_at "np-${t%%-*}" -Dwarnings
  if [[ $MODE == list ]]; then
    run cargo build --release --locked --target "$t"
    LIST_LINE+=" (GATE_CROSS: with the host's linker, or in Docker $CROSS_IMAGE with $pkgs)"
    return 0
  fi
  missing=$(cross_missing "$t" "$linker" "$pkgs")
  if [[ $how == auto ]]; then
    if [[ -z $missing ]]; then
      how=native
    elif command -v docker >/dev/null && docker info >/dev/null 2>&1; then
      how=docker
    else
      note "no Docker, and $missing"
      return 1
    fi
  fi
  if [[ $how == native ]]; then
    if [[ -n $missing ]]; then
      note "$missing"
      return 1
    fi
    note "with the host's linker"
    if [[ -n $linker ]]; then setenv CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER "$linker"; fi
    run cargo build --release --locked --target "$t"
  else
    need_docker
    note "in Docker ${CROSS_IMAGE%%@*}"
    mkdir -p "$TARGET_BASE/np-cross-home" "$CARGO_TARGET_DIR"
    local -a p
    read -ra p <<<"$pkgs"
    docker_run -v "$WT:/w:ro" -v "$TARGET_BASE/np-cross-home:/h" -v "$CARGO_TARGET_DIR:/t" \
      "$CROSS_IMAGE" bash /gate.sh --container-cross "$t" "$(id -u):$(id -g)" "$(inner_secs)" "${p[@]}"
  fi
}
# cross_missing <target> <linker> <packages>: what the host lacks for the
# link, or nothing.
cross_missing() {
  local t=$1 linker=$2 pkgs=$3 have
  if [[ -n $linker ]]; then
    if ! command -v "$linker" >/dev/null; then
      printf 'missing %s (apt install %s)' "$linker" "$pkgs"
      return 0
    fi
  elif ! printf 'int main(void) { return 0; }\n' | cc -m32 -x c - -o /dev/null >/dev/null 2>&1; then
    printf 'missing a 32-bit C library for cc -m32 (apt install %s)' "$pkgs"
    return 0
  fi
  have=$(rustup target list --installed --toolchain "$NP_TC" 2>/dev/null || true)
  if ! grep -qx -- "$t" <<<"$have"; then
    printf 'missing the target %s of Rust %s (rustup target add %s --toolchain %s)' "$t" "$NP_TC" "$t" "$NP_TC"
  fi
}
step_np_aarch64() { np_cross aarch64-unknown-linux-gnu aarch64-linux-gnu-gcc "$AARCH64_PACKAGES"; }
step_np_i686() { np_cross i686-unknown-linux-gnu '' "$I686_PACKAGES"; }

native_at() {
  at native '-Ctarget-cpu=native -Dwarnings'
}
step_native_clippy() {
  native_at
  need_comp '' clippy
  run cargo clippy --all-targets
  run cargo clippy --all-targets --features avx512
}
step_native_test() {
  native_at
  run cargo test --release
  run cargo test --release --features avx512
}

# GMP and MPFR are not available for these targets.
step_wasm32_build() {
  at cross -Dwarnings
  need_target '' wasm32-unknown-unknown
  run cargo build --release --no-default-features --target wasm32-unknown-unknown
}
step_riscv64_build() {
  at cross -Dwarnings
  need_target '' riscv64gc-unknown-linux-gnu
  run cargo build --release --no-default-features --target riscv64gc-unknown-linux-gnu
}
wasm32_clippy() {
  need_target '' wasm32-unknown-unknown
  need_comp '' clippy
  run cargo clippy --no-default-features --target wasm32-unknown-unknown
}
wasm32_test() {
  need_target '' wasm32-wasip1
  need_cmd wasmtime 'https://wasmtime.dev'
  setenv CARGO_TARGET_WASM32_WASIP1_RUNNER wasmtime
  run cargo test --release --no-default-features --lib --tests --target wasm32-wasip1
}
step_wasm32_clippy() {
  at cross -Dwarnings
  wasm32_clippy
}
step_wasm32_test() {
  at cross -Dwarnings
  wasm32_test
}
# The `wasm32` backend, which needs the `simd128` target feature.
step_wasm32_simd128_clippy() {
  at cross-simd128 '-Dwarnings -Ctarget-feature=+simd128'
  wasm32_clippy
}
step_wasm32_simd128_test() {
  at cross-simd128 '-Dwarnings -Ctarget-feature=+simd128'
  wasm32_test
}

step_rocq_make() {
  local jobs
  in_dir rocq
  if [[ $MODE == list ]]; then
    run make -j"$(nproc)"
    LIST_LINE+=" (make clean first with --rocq-clean; GATE_ROCQ_IMAGE: in Docker $ROCQ_CI_IMAGE after CI's installs, the default; in an image of that name; or none, on the host)"
    return 0
  fi
  need_file rocq/Makefile
  jobs=$(nproc)
  case $ROCQ_IMAGE in
    none)
      need_cmd rocq 'Rocq 9.1; see rocq/README.md, "Building"'
      note 'on the host'
      if ((ROCQ_CLEAN)); then run make clean; fi
      run make -j"$jobs"
      ;;
    '')
      # As ci-rocq.yml: as root, as apt installs MPFR and Boost, which Gappa
      # builds against; root then gives rocq/ back to the caller.
      note "in Docker ${ROCQ_CI_IMAGE%%@*}, as CI"
      docker_run --user root -e OPAMROOT=/home/rocq/.opam -e OPAMROOTISOK=1 -v "$WT/rocq:/w" -w /w \
        "$ROCQ_CI_IMAGE" bash /gate.sh --container-rocq "$(id -u):$(id -g)" "$(inner_secs)" "$ROCQ_CLEAN" "$jobs"
      ;;
    *)
      note "in Docker $ROCQ_IMAGE"
      docker_run --user "$(id -u):$(id -g)" -e OPAMROOT=/home/rocq/.opam -v "$WT/rocq:/w" -w /w \
        "$ROCQ_IMAGE" bash /gate.sh --container-rocq - "$(inner_secs)" "$ROCQ_CLEAN" "$jobs"
      ;;
  esac
}

# ---------------------------------------------------------------------------
# The internal modes, which run in a container that docker_run started.

# kill_at_end <command>...: the command, killed when the container's time is
# up.
kill_at_end() {
  local left=$((END - SECONDS))
  if ((left < 1)); then
    echo 'gate.sh: out of time' >&2
    return 124
  fi
  timeout -s KILL "$left" "$@"
}

# --container-cross <target> <uid:gid> <secs> <apt package>...: as root in
# CROSS_IMAGE, with the worktree at /w (read-only), the rustup and cargo homes
# at /h and the target dir at /t. Installs the linker, rustup and the Rust of
# tools/no-panic-check's rust-toolchain.toml with the target, builds, and gives
# /h and /t back to <uid:gid>.
container_cross() {
  local t=$1
  OWNER=$2 END=$((SECONDS + $3))
  shift 3
  export DEBIAN_FRONTEND=noninteractive RUSTUP_HOME=/h/rustup CARGO_HOME=/h/cargo
  export PATH=/h/cargo/bin:$PATH
  trap 'chown -R "$OWNER" /h /t' EXIT
  kill_at_end apt-get update -qq
  kill_at_end apt-get install --yes --no-install-recommends -qq ca-certificates curl gcc libc6-dev "$@" >/dev/null
  if [[ ! -x /h/cargo/bin/rustup ]]; then
    kill_at_end curl --proto '=https' --tlsv1.2 -sSf -o /tmp/rustup-init.sh https://sh.rustup.rs
    kill_at_end sh /tmp/rustup-init.sh -y --default-toolchain none --profile minimal --no-modify-path
  fi
  cd /w/tools/no-panic-check
  # With no argument, `rustup toolchain install` installs the toolchain that
  # rust-toolchain.toml names, with its components.
  kill_at_end rustup toolchain install
  kill_at_end rustup target add "$t"
  rustc --version
  kill_at_end env CARGO_TARGET_DIR=/t RUSTFLAGS=-Dwarnings \
    CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=aarch64-linux-gnu-gcc \
    cargo build --release --locked --target "$t"
}

# --container-rocq <uid:gid, or -> <secs> <clean: 0 or 1> <jobs>: in rocq/,
# mounted at /w. With <uid:gid>, as root in CI's image: CI's installs first,
# and rocq/ is given back to <uid:gid> at the end.
container_rocq() {
  OWNER=$1 END=$((SECONDS + $2))
  if [[ $OWNER != - ]]; then
    export DEBIAN_FRONTEND=noninteractive
    trap 'chown -R "$OWNER" /w' EXIT
    kill_at_end apt-get update -qq
    kill_at_end apt-get install -y -qq "${ROCQ_CI_APT[@]}" >/dev/null
    kill_at_end opam install -y "${ROCQ_CI_OPAM[@]}"
  fi
  if (($3)); then kill_at_end make clean; fi
  kill_at_end make -j"$4"
}

# ---------------------------------------------------------------------------
# The run.

usage_error() {
  printf 'gate.sh: %s\nUsage: tools/gate.sh <worktree> [options]; see tools/gate.sh --help\n' "$1" >&2
  exit 2
}
setup_error() {
  printf 'gate.sh: %s\n' "$1" >&2
  exit 2
}

# The header comment of this file, after the shellcheck directive.
print_help() {
  sed -n '3,/^[^#]/{/^#/{s/^# \{0,1\}//;p;};}' "$SELF"
}

list_steps() {
  local s
  MODE=list
  for s in "${STEPS[@]}"; do
    SHOW_CD='' SHOW_ENV='' LIST_LINE=''
    "step_${s//-/_}"
    printf '%-11s %-22s %s%s\n' "${GROUP_OF[$s]}" "$s" "$SHOW_CD" "$LIST_LINE"
  done
}

# skip_reason <step>: why the step SKIPs, or nothing.
skip_reason() {
  local s=$1 g=${GROUP_OF[$1]}
  if [[ -n ${SKIP_SET[$s]-}${SKIP_SET[$g]-} ]]; then
    echo '--skip'
  elif ((${#ONLY_SET[@]})) && [[ -z ${ONLY_SET[$s]-}${ONLY_SET[$g]-} ]]; then
    echo 'not in --only'
  elif [[ $g == rocq ]] && ((!ROCQ)); then
    echo 'not asked (--rocq)'
  elif [[ $g == native ]] && ((!HAS_AVX512F)); then
    echo 'the CPU has no AVX-512F'
  fi
}

write_status() { # <step> <PASS|FAIL|SKIP> <seconds> [<note>]
  local f=$LOGS/$1.status
  printf '%s %s%s\n' "$2" "$3" "${4:+ $4}" >"$f.tmp"
  mv -f "$f.tmp" "$f"
}

status_is() { # <step> <PASS|FAIL|SKIP>
  local st=''
  if [[ -e $LOGS/$1.status ]]; then read -r st _ <"$LOGS/$1.status"; fi
  [[ $st == "$2" ]]
}

progress() { # <step>
  printf 'gate: %-22s %s\n' "$1" "$(cat "$LOGS/$1.status")" >&2
}

# step_body <step>: the step, in a subshell whose stdout and stderr are its
# log and whose fd 3 takes its notes.
step_body() {
  STEP=$1 STEP_LOG=$LOGS/$1.log DEADLINE=$((SECONDS + STEP_TIMEOUT)) CUR=''
  trap 'stop_cur; exit 143' TERM
  cd "$WT"
  "step_${1//-/_}"
}

# run_group <group>: its steps, one after another, in a subshell. A TERM
# stops the step that runs, and the group.
run_group() {
  local s rc t0 nf l n
  STEP_PID=''
  trap 'if [[ -n $STEP_PID ]]; then kill -TERM "$STEP_PID" 2>/dev/null || true; wait "$STEP_PID" || true; fi; exit 143' TERM
  for s in ${GROUP_STEPS[$1]}; do
    if [[ -e $LOGS/$s.status ]]; then continue; fi
    if [[ $1 == old && $s != fallback-lock ]] && ! status_is fallback-lock PASS; then
      write_status "$s" FAIL 0 'needs fallback-lock, which did not pass'
      progress "$s"
      continue
    fi
    nf=$LOGS/.$s.note
    : >"$nf"
    t0=$SECONDS
    step_body "$s" >"$LOGS/$s.log" 2>&1 3>"$nf" &
    STEP_PID=$!
    rc=0
    wait "$STEP_PID" || rc=$?
    STEP_PID=''
    n=''
    while IFS= read -r l; do n+="${n:+; }$l"; done <"$nf"
    rm -f "$nf"
    if ((rc == 0)); then
      write_status "$s" PASS $((SECONDS - t0)) "$n"
    else
      write_status "$s" FAIL $((SECONDS - t0)) "${n:+$n; }exit $rc"
    fi
    progress "$s"
  done
}

remove_containers() {
  local s
  if ! command -v docker >/dev/null; then return 0; fi
  for s in np-aarch64 np-i686 rocq-make; do
    docker rm -f "gate-$$-$s" >/dev/null 2>&1 || true
  done
}

on_signal() {
  local p
  trap '' INT TERM HUP
  printf 'gate: interrupted; stopping the steps\n' >&2
  for p in ${SETUP_PID:+"$SETUP_PID"} ${GROUP_PIDS[@]+"${GROUP_PIDS[@]}"}; do
    kill -TERM "$p" 2>/dev/null || true
  done
  wait || true
  remove_containers
  if command -v docker >/dev/null; then
    if ((ROCQ)); then give_back_rocq; fi
    give_back_cross
  fi
  exit 2
}

# setup_run <command>...: a command of the setup, logged to <logs>/setup.log.
setup_run() {
  local rc=0
  printf '+ %s\n' "$(quote "$@")" >>"$LOGS/setup.log"
  timeout --kill-after=30 "$STEP_TIMEOUT" "$@" >>"$LOGS/setup.log" 2>&1 &
  SETUP_PID=$!
  wait "$SETUP_PID" || rc=$?
  SETUP_PID=''
  return "$rc"
}

# plain_tail <log>: the last $TAIL lines of the log, as plain text. A command
# may colour its output even into a file (rustfmt does when TERM names a
# terminal with colours); the log keeps the escape sequences as the command
# wrote them, but the table and the terminal get none. sed runs in the C
# locale, so that it reads bytes, not characters, and its ranges are byte
# ranges. Its patterns remove, in turn, with the syntax of ECMA-48 and
# ECMA-35: a control sequence, `ESC [`, parameter bytes 0x30-0x3F,
# intermediate bytes 0x20-0x2F and a final byte 0x40-0x7E (`ESC[31m`); a
# control string, `ESC` and one of `] P X ^ _`, up to its ST, `ESC \`, or a
# BEL (xterm also ends an OSC, `ESC ]`, with BEL); any other escape
# sequence, intermediate bytes 0x20-0x2F and a final byte 0x30-0x7E
# (`ESC(B`, which the sgr0 of xterm's terminfo entries sends before
# `ESC[m`); then any ESC that is left, and the shifts SO and SI (0x0E,
# 0x0F), as the sgr0 of screen's, tmux's and linux's entries is `ESC[m` and
# SI. Other controls (CR, BS, a BEL outside a control string) stay.
plain_tail() {
  local e=$'\e' bel=$'\a' so=$'\x0e' si=$'\x0f'
  tail -n "$TAIL" "$1" | LC_ALL=C sed -E \
    -e "s#${e}\\[[0-?]*[ -/]*[@-~]##g" \
    -e "s#${e}[]PX^_][^${bel}${e}]*(${bel}|${e}\\\\)##g" \
    -e "s#${e}[ -/]*[0-~]##g" \
    -e "s#[${e}${so}${si}]##g"
}

# The files of the worktree that Git tracks or does not ignore, but for
# rocq/, which the old steps do not read, with their times, so that Cargo
# rebuilds only what changed since the last run.
copy_old_src() {
  local dst=$TARGET_BASE/old-src
  rm -rf "$dst"
  mkdir -p "$dst"
  git ls-files -z --cached --others --exclude-standard -- . ':(exclude)rocq' |
    while IFS= read -r -d '' f; do
      if [[ -e $f || -L $f ]]; then printf '%s\0' "$f"; fi
    done |
    tar --null -T - -cf - | tar -C "$dst" -xf -
}

SELF=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)/$(basename -- "${BASH_SOURCE[0]}")

case ${1-} in
  --container-cross)
    shift
    container_cross "$@"
    exit
    ;;
  --container-rocq)
    shift
    container_rocq "$@"
    exit
    ;;
esac

STEPS=() GROUP_NAMES=()
declare -A GROUP_OF=() GROUP_STEPS=() ONLY_SET=() SKIP_SET=()
while read -r g s _; do
  if [[ -z $g ]]; then continue; fi
  STEPS+=("$s")
  GROUP_OF[$s]=$g
  if [[ -z ${GROUP_STEPS[$g]-} ]]; then GROUP_NAMES+=("$g"); fi
  GROUP_STEPS[$g]+="${GROUP_STEPS[$g]:+ }$s"
done <<<"$STEP_TABLE"

WT_ARG='' LIST=0 ROCQ=0 ROCQ_CLEAN=0 TAIL=30 STEP_TIMEOUT=1800
LOGS=${GATE_LOG_DIR-} TARGET_BASE=${GATE_TARGET_BASE-} JOBS=${GATE_JOBS:-4}
NIGHTLY=${GATE_NIGHTLY:-nightly} CROSS=${GATE_CROSS:-auto} ROCQ_IMAGE=${GATE_ROCQ_IMAGE-}
ONLY_ARGS=() SKIP_ARGS=()
while (($#)); do
  case $1 in
    --logs | --target-base | --jobs | --only | --skip | --tail | --step-timeout)
      if (($# < 2)); then usage_error "$1 needs a value"; fi
      case $1 in
        --logs) LOGS=$2 ;;
        --target-base) TARGET_BASE=$2 ;;
        --jobs) JOBS=$2 ;;
        --only) ONLY_ARGS+=("$2") ;;
        --skip) SKIP_ARGS+=("$2") ;;
        --tail) TAIL=$2 ;;
        --step-timeout) STEP_TIMEOUT=$2 ;;
      esac
      shift 2
      ;;
    --rocq) ROCQ=1 && shift ;;
    --rocq-clean) ROCQ=1 ROCQ_CLEAN=1 && shift ;;
    --list) LIST=1 && shift ;;
    --help | -h)
      print_help
      exit 0
      ;;
    -*) usage_error "unknown option $1" ;;
    *)
      if [[ -n $WT_ARG ]]; then usage_error "one worktree only, not also $1"; fi
      WT_ARG=$1
      shift
      ;;
  esac
done

if [[ ! $JOBS =~ ^[1-9][0-9]*$ ]]; then usage_error "--jobs or GATE_JOBS must be a positive number, not '$JOBS'"; fi
if [[ ! $TAIL =~ ^[0-9]+$ ]]; then usage_error "--tail must be a number, not '$TAIL'"; fi
if [[ ! $STEP_TIMEOUT =~ ^[1-9][0-9]*$ ]]; then usage_error "--step-timeout must be a positive number, not '$STEP_TIMEOUT'"; fi
case $CROSS in auto | native | docker) ;; *) usage_error "GATE_CROSS must be auto, native or docker, not '$CROSS'" ;; esac
for a in ${ONLY_ARGS[@]+"${ONLY_ARGS[@]}"} ${SKIP_ARGS[@]+"${SKIP_ARGS[@]}"}; do
  IFS=, read -ra names <<<"$a"
  if ((${#names[@]} == 0)); then usage_error "an empty list of steps"; fi
  for n in "${names[@]}"; do
    if [[ -z $n ]]; then usage_error "an empty name in the list '$a'"; fi
    if [[ -z ${GROUP_OF[$n]-} && -z ${GROUP_STEPS[$n]-} ]]; then
      usage_error "no step or group is named '$n'; see tools/gate.sh --list"
    fi
  done
done
for a in ${ONLY_ARGS[@]+"${ONLY_ARGS[@]}"}; do
  IFS=, read -ra names <<<"$a"
  for n in "${names[@]}"; do ONLY_SET[$n]=1; done
done
for a in ${SKIP_ARGS[@]+"${SKIP_ARGS[@]}"}; do
  IFS=, read -ra names <<<"$a"
  for n in "${names[@]}"; do SKIP_SET[$n]=1; done
done
for g in "${GROUP_NAMES[@]}"; do
  if [[ ! " ${START_ORDER[*]} " == *" $g "* ]]; then setup_error "internal: START_ORDER lacks the group $g"; fi
done

if ((LIST)); then
  list_steps
  exit 0
fi

if [[ -z $WT_ARG ]]; then usage_error 'no worktree given'; fi
if [[ ! -d $WT_ARG ]]; then setup_error "no directory $WT_ARG"; fi
WT=$(cd -- "$WT_ARG" && pwd -P)
top=$(git -C "$WT" rev-parse --show-toplevel 2>/dev/null) || setup_error "$WT is not in a git work tree"
if [[ $(cd -- "$top" && pwd -P) != "$WT" ]]; then setup_error "$WT is not the top of its git work tree, $top"; fi
if ! grep -qx 'name = "fushimi"' "$WT/Cargo.toml" 2>/dev/null; then setup_error "$WT/Cargo.toml does not name the package fushimi"; fi
TARGET_BASE=${TARGET_BASE:-$WT/target/gate}
mkdir -p -- "$TARGET_BASE" || setup_error "cannot make $TARGET_BASE"
TARGET_BASE=$(cd -- "$TARGET_BASE" && pwd -P)
LOGS=${LOGS:-$TARGET_BASE/logs}
mkdir -p -- "$LOGS" || setup_error "cannot make $LOGS"
LOGS=$(cd -- "$LOGS" && pwd -P)
if ! : >"$LOGS/setup.log" 2>/dev/null; then setup_error "cannot write in $LOGS"; fi
for s in "${STEPS[@]}"; do rm -f "$LOGS/$s.log" "$LOGS/$s.status" "$LOGS/.$s.note"; done
rm -f "$LOGS/table.txt"
cd "$WT"

# gate.sh installs nothing: a missing toolchain is an error, not a download.
# And the steps set their own flags, target dirs and toolchains, which these
# variables of the caller would beat.
export RUSTUP_AUTO_INSTALL=0
unset CARGO_ENCODED_RUSTFLAGS CARGO_ENCODED_RUSTDOCFLAGS RUSTFLAGS RUSTDOCFLAGS RUSTUP_TOOLCHAIN \
  CARGO_BUILD_TARGET CARGO_TARGET_DIR CARGO_BUILD_BUILD_DIR

HAS_AVX512F=0
if grep -qw avx512f /proc/cpuinfo 2>/dev/null; then HAS_AVX512F=1; fi

SETUP_PID='' GROUP_PIDS=()
trap on_signal INT TERM HUP
T0=$SECONDS
# The steps check the files as they are, not a commit, so a worktree with no
# commit yet, as a fresh `git init`, runs too, and this line says so.
if commit=$(git rev-parse --short --verify --quiet HEAD); then
  commit="at $commit"
else
  commit='with no commit'
fi
printf 'gate: %s %s, logs in %s\n' "$WT" "$commit" "$LOGS" >&2

declare -A REASON=()
for s in "${STEPS[@]}"; do REASON[$s]=$(skip_reason "$s"); done
# fallback-lock writes the lockfile of the other old steps, so --only one of
# them takes it too.
if [[ ${REASON[fallback-lock]} == 'not in --only' ]]; then
  for s in ${GROUP_STEPS[old]}; do
    if [[ $s != fallback-lock && -z ${REASON[$s]} ]]; then
      REASON[fallback-lock]=''
      break
    fi
  done
fi
needs_lock=0 needs_old=0
declare -A ACTIVE=()
for s in "${STEPS[@]}"; do
  if [[ -n ${REASON[$s]} ]]; then
    write_status "$s" SKIP 0 "${REASON[$s]}"
    continue
  fi
  ACTIVE[${GROUP_OF[$s]}]=1
  case ${GROUP_OF[$s]} in
    old) needs_old=1 ;;
    np | np-cross | rocq) ;;
    misc) if [[ $s == fmt ]]; then needs_lock=1; fi ;;
    *) needs_lock=1 ;;
  esac
done

if ((needs_lock)) && [[ ! -e Cargo.lock ]]; then
  printf 'gate: the worktree has no Cargo.lock; cargo fetch writes it\n' >&2
  if ! setup_run cargo fetch; then
    plain_tail "$LOGS/setup.log" >&2
    setup_error "cargo fetch failed; its log is $LOGS/setup.log"
  fi
fi
if ((needs_old)); then
  copy_old_src || setup_error "cannot copy the worktree to $TARGET_BASE/old-src"
fi

for g in "${START_ORDER[@]}"; do
  if [[ -z ${ACTIVE[$g]-} ]]; then continue; fi
  while (($(jobs -rp | wc -l) >= JOBS)); do wait -n || true; done
  run_group "$g" </dev/null &
  GROUP_PIDS+=("$!")
done
wait

width=0
for s in "${STEPS[@]}"; do
  if ((${#s} > width)); then width=${#s}; fi
done
pass=0 fail=0 skip=0
failed=()
{
  for s in "${STEPS[@]}"; do
    st=FAIL secs=0 nt='no status: gate.sh did not run it'
    if [[ -e $LOGS/$s.status ]]; then read -r st secs nt <"$LOGS/$s.status" || true; fi
    case $st in
      PASS) pass=$((pass + 1)) ;;
      SKIP) skip=$((skip + 1)) ;;
      *)
        fail=$((fail + 1))
        failed+=("$s")
        ;;
    esac
    printf '%-*s %-4s %5s%s\n' "$width" "$s" "$st" "$secs" "${nt:+  $nt}"
  done
  for s in ${failed[@]+"${failed[@]}"}; do
    printf -- '--- %s: last %s lines of %s\n' "$s" "$TAIL" "$LOGS/$s.log"
    if [[ -e $LOGS/$s.log ]]; then plain_tail "$LOGS/$s.log"; fi
  done
  printf 'gate: %d PASS, %d FAIL, %d SKIP, %d s\n' "$pass" "$fail" "$skip" $((SECONDS - T0))
} >"$LOGS/table.txt"
cat "$LOGS/table.txt"
if ((fail)); then exit 1; fi
exit 0
