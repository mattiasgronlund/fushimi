#!/usr/bin/env bash
# Tests rocq/where.sh and rocq/show.sh, without Rocq. Each name in the tuple
# `printed` of Assumptions.v must be found, and the first line of every match
# of it must declare it; a match that is a Theorem, a Lemma, a Corollary, a
# Proposition, a Fact, a Remark or a Property must end at a line that holds
# a `Qed.` or the like, and no earlier line of the match may start with one.
# A name that is not qualified must have a match outside any module in a
# file that Assumptions.v imports, as Rocq takes it from one: a match only
# in files that it requires without importing them, such as the lemma
# `round_correct` of DyRound.v, is not the theorem that it prints. The test
# cannot see a declaration that where.sh does not read: if Rocq takes a name
# from a file imported after another that declares it too, and where.sh
# cannot read the later one, the test still passes. The headings
# `What is proved`, `What is assumed`, `What is not proved yet` and
# `Building` of rocq/README.md must be found, at lines that start with
# `## `. A name that nothing declares must make where.sh exit 1 with a
# message, and show.sh must print a lemma through its `Qed.`, and print only
# the size of a match longer than its default limit.
#
# Usage: rocq/where-test.sh
# It prints `where-test: <n> names, 0 misses` and exits 0, or prints each
# failure and exits 1; it exits 2 if given an argument.
set -euo pipefail
export LC_ALL=C
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

if (($# > 0)); then
  echo 'usage: rocq/where-test.sh' >&2
  exit 2
fi

tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

failures=0
fail() {
  printf 'where-test: %s\n' "$*" >&2
  failures=$((failures + 1))
}

# The names of the tuple `printed`, one per line `  @<name>,`, from
# `Definition printed := (` to the line `  @<name>).`. Blank lines and
# comments between them are skipped. Any other line is a failure, not a
# name that the test skips.
tuple=$(
  cat <<'AWK'
/^Definition printed := \($/ { on = 1; next }
!on { next }
cmt || /^[ \t]*\(\*/ {
  cmt = 1
  if (!index($0, "*)")) next
  cmt = 0; t = $0; sub(/.*\*\)/, "", t)
  if (t ~ /[^ \t]/) print "BAD " FNR ": " $0
  next
}
/^[ \t]*$/ { next }
/^  @[A-Za-z_][A-Za-z0-9_.']*(,|\)\.)$/ {
  t = $0; sub(/^  @/, "", t); sub(/(,|\)\.)$/, "", t); print "NAME " t
  if ($0 ~ /\)\.$/) { done = 1; exit }
  next
}
{ print "BAD " FNR ": " $0 }
END { if (!done) print "NOEND" }
AWK
)
awk "$tuple" rocq/Assumptions.v >"$tmp/tuple"
while IFS= read -r line; do
  fail "cannot read this line of the tuple \`printed\` of rocq/Assumptions.v: ${line#BAD }"
done < <(grep '^BAD ' "$tmp/tuple" || true)
! grep -q '^NOEND' "$tmp/tuple" ||
  fail "found no line \`  @<name>).\` that ends the tuple \`printed\` of rocq/Assumptions.v"
mapfile -t names < <(sed -n 's/^NAME //p' "$tmp/tuple")
n=${#names[@]}
((n > 0)) || fail "found no names in the tuple \`printed\` of rocq/Assumptions.v"

# The files that Assumptions.v imports, the words of its sentences
# `From Fushimi Require Import <file>...`. A word that is not the name of a
# file is a failure, not a word that the test skips.
importer=$(
  cat <<'AWK'
/^From Fushimi Require Import / { on = 1; sub(/^From Fushimi Require Import /, "") }
!on { next }
{
  n = split($0, w, /[ \t]+/); bad = 0
  for (i = 1; i <= n; i++) {
    if (w[i] == "") continue
    t = w[i]; last = sub(/\.$/, "", t)
    if (t ~ /^[A-Za-z_][A-Za-z0-9_']*$/) print "FILE " t
    else if (!bad++) print "BAD " FNR ": " $0
    if (last) { on = 0; next }
  }
}
AWK
)
awk "$importer" rocq/Assumptions.v >"$tmp/imports"
while IFS= read -r line; do
  fail "cannot read this line of the imports of rocq/Assumptions.v: ${line#BAD }"
done < <(grep '^BAD ' "$tmp/imports" || true)
sed -n 's/^FILE //p' "$tmp/imports" >"$tmp/imported"
[[ -s $tmp/imported ]] ||
  fail "found no file that rocq/Assumptions.v imports with \`From Fushimi Require Import\`"

# All the names in one call of where.sh.
status=0
if ((n > 0)); then
  rocq/where.sh -- "${names[@]}" >"$tmp/found" 2>"$tmp/err" || status=$?
else
  : >"$tmp/found"
fi
if ((status != 0)); then
  fail "where.sh exited with $status on the names of \`printed\`; it printed:"
  cat -- "$tmp/err" >&2
fi

# The matches of each name: the lines of where.sh whose full name, from the
# path and the <name>, the last field, is the name or ends in `.` and the
# name. A name that is not qualified needs one whose full name is
# `Fushimi.<file>.<name>`, with <file> imported: where Rocq takes it from.
resolve=$(
  cat <<'AWK'
BEGIN { while ((getline f < imported) > 0) imp[f] = 1 }
NR == FNR { q[++nq] = $0; next }
!($0 in seen) {
  seen[$0] = 1
  split($1, a, ":"); path = a[1]; split(a[2], r, "-")
  stem = path; sub(/.*\//, "", stem); sub(/\.v$/, "", stem)
  full = (path ~ /\/theories\//) ? "Fushimi." stem "." $NF : stem "." $NF
  lp = $NF; sub(/.*\./, "", lp)
  m++; mpath[m] = path; mfirst[m] = r[1]; mlast[m] = r[2]; mkind[m] = $2
  mfull[m] = full; mstem[m] = stem
  if (lp in byl) byl[lp] = byl[lp] " " m
  else byl[lp] = m
}
END {
  for (i = 1; i <= nq; i++) {
    lp = q[i]; sub(/.*\./, "", lp); hit = 0; there = 0; at = ""
    n = (lp in byl) ? split(byl[lp], c, " ") : 0
    for (k = 1; k <= n; k++) {
      j = c[k]; f = mfull[j]
      if (f != q[i] && substr(f, length(f) - length(q[i])) != "." q[i]) continue
      hit = 1; at = at " " mpath[j] ":" mfirst[j]
      print mpath[j], mfirst[j], mlast[j], mkind[j], lp, q[i]
      if (f == "Fushimi." mstem[j] "." q[i] && (mstem[j] in imp)) there = 1
    }
    if (!hit) print "MISS", q[i]
    else if (q[i] !~ /\./ && !there) print "NOIMPORT", q[i] at
  }
}
AWK
)
printf '%s\n' "${names[@]}" |
  awk -v imported="$tmp/imported" "$resolve" - "$tmp/found" >"$tmp/matches"
misses=$(grep -cE '^(MISS|NOIMPORT) ' "$tmp/matches" || true)
while read -r _ name; do
  fail "where.sh printed no match for $name"
done < <(grep '^MISS ' "$tmp/matches" || true)
while read -r _ name at; do
  fail "where.sh found $name only in files that rocq/Assumptions.v does not import, so not the theorem that it prints: $at"
done < <(grep '^NOIMPORT ' "$tmp/matches" || true)

# The lines of each match in its file: the first one declares the name. A
# proof ends at its last line, which holds `Qed.` or the like, and at no
# line before it, where a line that starts with `Qed.` would show that the
# range runs into the next proof.
ranges=$(
  cat <<'AWK'
NR == FNR {
  if ($1 == "MISS" || $1 == "NOIMPORT") next
  k = $1 SUBSEP $2; want[k] = want[k] " " $5; who[k] = who[k] " " $6
  if ($4 ~ /^(Theorem|Lemma|Corollary|Proposition|Fact|Remark|Property)$/ && !(k in proof)) {
    proof[k] = 1
    nr++; rpath[nr] = $1; rfirst[nr] = $2; rlast[nr] = $3; rwho[nr] = $6
  }
  next
}
FNR == 1 {
  # The proofs in this file, as their file is read.
  nopen = 0
  for (i = 1; i <= nr; i++) if (rpath[i] == FILENAME) open[++nopen] = i
}
(FILENAME SUBSEP FNR) in want {
  k = FILENAME SUBSEP FNR; seen[k] = 1
  n = split(want[k], L, " "); split(who[k], W, " ")
  for (i = 1; i <= n; i++) {
    re = "(^|[^A-Za-z0-9_'])(Theorem|Lemma|Corollary|Proposition|Fact|Remark|Property|Example|Definition|Fixpoint|CoFixpoint|Instance|Let|Function|Inductive|CoInductive|Variant|Record|Structure|Class|Scheme)[ \t]+" L[i] "([^A-Za-z0-9_']|$)"
    if ($0 !~ re) print "the match of " W[i] " at " FILENAME ":" FNR " does not declare " L[i] ": " $0
  }
}
{
  for (j = 1; j <= nopen; j++) {
    i = open[j]
    if (FNR < rfirst[i] || FNR > rlast[i]) continue
    if (FNR == rlast[i]) {
      if ($0 !~ /(Qed|Defined|Admitted|Abort)\.|Save/)
        print "the proof of " rwho[i] " does not end at " FILENAME ":" FNR ", the last line of its match: " $0
    } else if ($0 ~ /^[ \t]*(Qed|Defined|Admitted|Abort)\./)
      print "the proof of " rwho[i] " ends at " FILENAME ":" FNR ", before the last line of its match, " rlast[i]
  }
}
END {
  for (k in want)
    if (!(k in seen)) {
      split(k, a, SUBSEP)
      print "the match of" who[k] " is past the end of " a[1] ": line " a[2]
    }
}
AWK
)
mapfile -t paths < <(awk '$1 != "MISS" && $1 != "NOIMPORT" { print $1 }' "$tmp/matches" | sort -u)
if ((${#paths[@]} > 0)); then
  while IFS= read -r line; do
    fail "$line"
  done < <(awk "$ranges" "$tmp/matches" "${paths[@]}")
fi

# The headings of the README, in one more call.
headings=('What is proved' 'What is assumed' 'What is not proved yet' 'Building')
status=0
rocq/where.sh -- "${headings[@]}" >"$tmp/headings" 2>"$tmp/err" || status=$?
if ((status != 0)); then
  fail "where.sh exited with $status on the headings; it printed:"
  cat -- "$tmp/err" >&2
fi
for heading in "${headings[@]}"; do
  hit=0
  while read -r loc _ text; do
    [[ $loc == rocq/README.md:* && ${text,,} == *"${heading,,}"* ]] || continue
    first=${loc##*:}
    first=${first%-*}
    line=$(sed -n "${first}p" rocq/README.md)
    if [[ $line == "## "* ]]; then
      hit=1
    else
      fail "the match $loc of the heading '$heading' starts at a line that is not a \`## \` heading: $line"
    fi
  done <"$tmp/headings"
  ((hit)) || fail "where.sh found no \`## \` heading '$heading' in rocq/README.md"
done

# A name that nothing declares.
unknown=no_such_name_q201
status=0
rocq/where.sh "$unknown" >"$tmp/out" 2>"$tmp/err" || status=$?
((status == 1)) || fail "where.sh exited with $status, not 1, on $unknown"
[[ ! -s $tmp/out ]] || fail "where.sh printed a match for $unknown: $(<"$tmp/out")"
expected="where.sh: no declaration or README heading matches '$unknown' (it does not look for constructors, record fields or notations)"
[[ $(<"$tmp/err") == "$expected" ]] ||
  fail "where.sh did not print \"$expected\" on $unknown, but: $(<"$tmp/err")"

# show.sh prints a lemma from its statement through its `Qed.`.
lemma=add_ru_correct
status=0
rocq/show.sh "$lemma" >"$tmp/show" 2>"$tmp/err" || status=$?
((status == 0)) || fail "show.sh exited with $status on $lemma: $(<"$tmp/err")"
header=$(head -n 1 "$tmp/show")
header_re="^== (rocq/theories/[A-Za-z0-9_]+\\.v):([0-9]+)-([0-9]+) (Theorem|Lemma) $lemma\$"
if [[ $header =~ $header_re ]]; then
  first=${BASH_REMATCH[2]}
  last=${BASH_REMATCH[3]}
  lines=$(wc -l <"$tmp/show")
  ((lines == last - first + 2)) ||
    fail "show.sh printed $((lines - 1)) lines of $lemma, not the $((last - first + 1)) of $header"
  sed -n 2p "$tmp/show" | grep -Eq "^(Theorem|Lemma)[[:space:]]+$lemma([^A-Za-z0-9_']|\$)" ||
    fail "the first line that show.sh printed does not declare $lemma: $(sed -n 2p "$tmp/show")"
  tail -n 1 "$tmp/show" | grep -q 'Qed\.' ||
    fail "the last line that show.sh printed of $lemma has no \`Qed.\`: $(tail -n 1 "$tmp/show")"
else
  fail "show.sh did not start with a line \`== <path>:<first>-<last> Theorem $lemma\`: $header"
fi

# show.sh prints only the size of a match longer than 200 lines, its default
# limit, such as the section `What is proved` of the README.
status=0
rocq/show.sh 'What is proved' >"$tmp/show" 2>"$tmp/err" || status=$?
((status == 0)) || fail "show.sh exited with $status on 'What is proved': $(<"$tmp/err")"
if [[ $(head -n 1 "$tmp/show") =~ ^==\ rocq/README\.md:([0-9]+)-([0-9]+)\ \#\#\ What\ is\ proved$ ]]; then
  lines=$((BASH_REMATCH[2] - BASH_REMATCH[1] + 1))
  expected="($lines lines; pass --max $lines to print them)"
  ((lines > 200)) || fail "the section 'What is proved' has $lines lines, too few to test the limit"
  [[ $(sed -n 2p "$tmp/show") == "$expected" && $(wc -l <"$tmp/show") -eq 2 ]] ||
    fail "show.sh did not print only \"$expected\" after the line == of 'What is proved'"
else
  fail "show.sh did not start with the line == of 'What is proved': $(head -n 1 "$tmp/show")"
fi

if ((failures > 0)); then
  echo "where-test: $n names, $misses misses, $failures failures"
  exit 1
fi
echo "where-test: $n names, 0 misses"
