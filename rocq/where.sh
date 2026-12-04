#!/usr/bin/env bash
# Prints where a Rocq name is declared, or where a heading of rocq/README.md
# is, so that a reader opens only those lines of a large file, such as
# theories/Model.v or the README, and not the whole of it. It reads the
# sources each time it runs and does not ask Rocq: it finds lines, and checks
# nothing about the proofs.
#
# Usage: rocq/where.sh [--] <query>...
# For each query, it prints one line per match:
#   <path>:<first>-<last> <kind> <name>
# with <path> relative to the root of the repo, for example
#   rocq/theories/Model.v:1522-1902 Module Dyadic
#   rocq/README.md:2328-2380 ## What is assumed
# The <name> of a declaration has the modules that enclose it in its file
# before it, such as `Dyadic.add` in Model.v.
# A query is a name, such as `add_correct`, which matches every declaration
# of it, in every file and module; a qualified name, which matches each
# declaration whose full name (`Fushimi.`, the file's name, the enclosing
# modules, then the name; without `Fushimi.` in Assumptions.v) is it or ends
# in `.` and it, such as `DyOps.add_correct`, `Dyadic.add` or
# `Fushimi.Model.Dyadic.add`; or text of a `##` or `###` heading of
# rocq/README.md, matched anywhere in the heading, ignoring case, so that a
# short name such as `RO` also matches each heading that contains it.
# The names are those that a declaration (Theorem, Lemma, Definition,
# Fixpoint, Inductive, Record, Section, Module, Variable, Ltac, ...) gives in
# rocq/theories/*.v and rocq/Assumptions.v, outside comments and strings. It
# does not look for the constructors of an Inductive or a Record, the fields
# of a Record, a `Notation`, the variables of a `Context` or in `{}` or `[]`,
# or a name that Rocq makes itself, such as `made_ind` or `Build_mpfr`.
# The range of a Theorem, a Lemma, a Definition, an Instance or another
# declaration that a proof can follow, when one does (its first sentence has
# no `:=`, or its next sentence is `Proof`), runs to the `Qed.`, `Defined.`,
# `Admitted.`, `Abort.` or `Save` that ends that proof; that of any other
# declaration, `Module X := M.` among them, to the end of its first
# sentence; and that of a Section or another Module to its `End`. So a proof
# with `:=` in its statement and no `Proof` before its tactics ends at its
# statement, and the obligations of a `Program` definition are outside its
# range. That of a heading runs to the next heading of the same or a higher
# level.
#
# Exit status: 0 if every query matched, 1 if one did not (stderr names it),
# 2 on a usage error.
set -euo pipefail
export LC_ALL=C
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

usage() {
  echo 'usage: rocq/where.sh [--] <query>...' >&2
  exit 2
}

case ${1-} in
  -h | --help)
    sed -n '2,/^set /{/^set /d;s/^# \{0,1\}//;p;}' rocq/where.sh
    exit 0
    ;;
  --) shift ;;
  -*) usage ;;
esac
(($# > 0)) || usage
for q in "$@"; do
  # The program below reads the queries one per line.
  [[ -n $q && $q != *$'\n'* ]] || usage
done

# One pass over the files. A .v file is read in sentences, which end at a
# `.` followed by white space, after its comments and strings are dropped as
# the STRIP of rocq/Makefile drops them: comments nest, and a string, in code
# or in a comment, runs to the next `"`. Here a comment or a string leaves a
# space, so that it still separates the words around it.
prog=$(
  cat <<'AWK'
BEGIN {
  while ((r = (getline line < "/dev/stdin")) > 0) Q[++nq] = line
  if (r < 0) { print "where.sh: cannot read the queries" > "/dev/stderr"; bad = 1; exit }
}

FILENAME != cur { endfile(); startfile() }
{ lastfnr = FNR }
readme { heading(); next }
{ strip() }

END {
  if (bad) exit 2
  endfile()
  for (i = 1; i <= nq; i++) {
    q = Q[i]; found = 0
    lp = q; sub(/.*\./, "", lp)
    if (lp in byname) {
      n = split(byname[lp], a, " ")
      for (k = 1; k <= n; k++) {
        id = a[k]; f = dfull[id]
        # A query matches a full name that is it or ends in `.` and it, as
        # a partly qualified name does in Rocq.
        if (f == q || (length(f) > length(q) && substr(f, length(f) - length(q)) == "." q)) {
          print dfile[id] ":" dfirst[id] "-" dlast[id] " " dkind[id] " " dq[id]
          found = 1
        }
      }
    }
    lq = tolower(q)
    for (k = 1; k <= nh; k++)
      if (index(tolower(htext[k]), lq)) {
        print hfile[k] ":" hfirst[k] "-" hlast[k] " " substr("###", 1, hlev[k]) " " htext[k]
        found = 1
      }
    if (!found) {
      printf "where.sh: no declaration or README heading matches '%s' (it does not look for constructors, record fields or notations)\n", q > "/dev/stderr"
      miss = 1
    }
  }
  exit miss
}

function startfile(   f) {
  cur = FILENAME
  f = FILENAME; sub(/.*\//, "", f)
  readme = (f == "README.md")
  sub(/\.v$/, "", f)
  # The full name of a declaration: the logical name of theories/
  # (`-R theories Fushimi` in rocq/_CoqProject), the file's name, then the
  # modules that enclose it. Assumptions.v is outside theories/.
  lpath = (FILENAME ~ /\/theories\//) ? "Fushimi." f "." : f "."
  d = 0; s = 0; sent = ""; sstart = 0; np = 0; nb = 0; mods = ""; aw = 0
  fence = 0; id0 = nd + 1; h0 = nh + 1
}

# What is still open at the end of a file runs to its last line.
function endfile(   i) {
  if (cur == "") return
  if (aw) close_decl(aw, awend)
  for (i = id0; i <= nd; i++) if (!dlast[i]) dlast[i] = lastfnr
  for (i = h0; i <= nh; i++) if (!hlast[i]) hlast[i] = lastfnr
}

# A heading of the README, outside fenced code, closes the open headings of
# its level and below.
function heading(   lev, i, t) {
  if ($0 ~ /^[ \t]*(```|~~~)/) { fence = !fence; return }
  if (fence || !match($0, /^#+[ \t]/)) return
  lev = RLENGTH - 1
  for (i = h0; i <= nh; i++) if (!hlast[i] && hlev[i] >= lev) hlast[i] = FNR - 1
  if (lev < 2 || lev > 3) return
  t = substr($0, RLENGTH + 1); sub(/[ \t]+$/, "", t)
  nh++; hfile[nh] = FILENAME; hfirst[nh] = FNR; hlast[nh] = 0; hlev[nh] = lev
  htext[nh] = t
}

# Drops the comments and strings of a line. `d`, the depth of comments, and
# `s`, 1 in a string, carry over from one line to the next.
function strip(   rest, code, t, p) {
  rest = $0; code = ""
  while (rest != "") {
    if (s) {
      if (!(p = index(rest, "\""))) break
      rest = substr(rest, p + 1); s = 0
      if (!d) code = code " "
    } else if (d) {
      if (!match(rest, /\(\*|\*\)|"/)) break
      t = substr(rest, RSTART, RLENGTH); rest = substr(rest, RSTART + RLENGTH)
      if (t == "\"") s = 1
      else if (t == "(*") d++
      else if (!--d) code = code " "
    } else {
      if (!match(rest, /\(\*|"/)) { code = code rest; break }
      code = code substr(rest, 1, RSTART - 1)
      t = substr(rest, RSTART, RLENGTH); rest = substr(rest, RSTART + RLENGTH)
      if (t == "\"") s = 1; else d = 1
    }
  }
  scan(code " ")
}

# Splits the code of a line at the ends of sentences: a `.` followed by
# white space, which is not the second `.` of a `..`.
function scan(code,   j) {
  while (match(code, /\.[ \t]/)) {
    j = RSTART
    if (j > 1 && substr(code, j - 1, 1) == ".") {
      add(substr(code, 1, j)); code = substr(code, j + 1); continue
    }
    add(substr(code, 1, j - 1)); code = substr(code, j + 1)
    if (sstart) sentence(sent, sstart, FNR)
    sent = ""; sstart = 0
  }
  add(code)
}

# Adds code to the sentence, with one newline for each line it spans, so
# that a line of the sentence is found from the line where it starts.
function add(piece) {
  if (!sstart) {
    sub(/^[ \t]+/, "", piece)
    if (piece == "") return
    sent = piece; sstart = sline = FNR
    return
  }
  while (sline < FNR) { sent = sent "\n"; sline++ }
  sent = sent piece
}

# A sentence `t` from line `first` to line `last`.
function sentence(t, first, last,   h, nl, n, w, rest, kl, id, k, name) {
  # Bullets and braces before a tactic, attributes such as `#[local]`, and
  # the prefixes that do not change the name that a command declares.
  h = t; nl = 0
  while (1) {
    if (match(h, /^[-+*{} \t\n]+/) ||
        match(h, /^(Local|Global|Program|Polymorphic|Monomorphic|Cumulative|NonCumulative|Private|Time)[ \t\n]/))
      n = RLENGTH
    else if (substr(h, 1, 2) != "#[" || !(n = index(h, "]")))
      break
    nl += nls(substr(h, 1, n)); h = substr(h, n + 1)
  }
  if (!match(h, /^[A-Za-z_][A-Za-z0-9_']*/)) w = ""
  else { w = substr(h, 1, RLENGTH); rest = substr(h, RLENGTH + 1) }
  kl = first + nl

  # A declaration with `:=` in its first sentence ends there, unless its
  # next sentence is `Proof`, as it is where the `:=` is that of a `let` or
  # a binder in a statement.
  if (aw) {
    if (w == "Proof") pp[++np] = aw
    else close_decl(aw, awend)
    aw = 0
  }
  if (w ~ /^(Qed|Defined|Admitted|Abort|Save)$/) {
    # `Abort All` ends every open proof; the others end the last one.
    k = (w == "Abort" && rest ~ /^[ \t\n]+All/) ? 1 : np
    for (; np > 0 && np >= k; np--) if (pp[np]) close_decl(pp[np], last)
    return
  }
  # Proofs that declare nothing.
  if (w == "Goal" || w == "Next" || w == "Obligation") { pp[++np] = 0; return }

  if (w ~ /^(Theorem|Lemma|Corollary|Proposition|Fact|Remark|Property|Example|Definition|Fixpoint|CoFixpoint|Instance|Let|Function)$/) {
    id = decl(w, rest, kl)
    if (w ~ /Fixpoint$/) mutual(id, w, t, first)
    # Without `:=`, its proof follows.
    if (!index(t, ":=")) pp[++np] = id
    else if (id) { aw = id; awend = last }
    return
  }
  if (w ~ /^(Inductive|CoInductive|Variant|Record|Structure|Class|Ltac|Scheme)$/) {
    id = decl(w, rest, kl)
    if (w != "Ltac") mutual(id, w, t, first)
    if (id) close_decl(id, last)
    return
  }
  if (w == "Combined" && match(rest, /^[ \t\n]+Scheme/)) {
    id = decl("Scheme", substr(rest, RLENGTH + 1), kl)
    if (id) close_decl(id, last)
    return
  }
  if (w ~ /^(Variables?|Hypothes[ie]s|Axioms?|Parameters?|Conjectures?)$/) {
    k = w
    if (k == "Hypotheses") k = "Hypothesis"
    else if (k != "Hypothesis") sub(/s$/, "", k)
    binders(k, rest, kl, last)
    return
  }
  if (w == "Section") {
    if ((id = decl(w, rest, kl))) { bn[++nb] = dname[id]; bid[nb] = id; bmod[nb] = 0 }
    return
  }
  if (w == "Module") {
    k = w
    if (match(rest, /^[ \t\n]+(Import|Export)[ \t\n]/)) rest = substr(rest, RLENGTH)
    else if (match(rest, /^[ \t\n]+Type[ \t\n]/)) { k = "Module Type"; rest = substr(rest, RLENGTH) }
    if (!(id = decl(k, rest, kl))) return
    # `Module X := M.` ends at its sentence.
    if (index(t, ":=")) close_decl(id, last)
    else { bn[++nb] = dname[id]; bid[nb] = id; bmod[nb] = 1; set_mods() }
    return
  }
  if (w == "End") {
    if (!match(rest, /^[ \t\n]+[A-Za-z_][A-Za-z0-9_']*/)) return
    name = substr(rest, 1, RLENGTH); sub(/^[ \t\n]+/, "", name)
    for (k = nb; k > 0 && bn[k] != name; k--) continue
    if (!k) return
    for (; nb >= k; nb--) close_decl(bid[nb], last)
    set_mods()
  }
}

function nls(s) { return gsub(/\n/, "", s) }

function set_mods(   k) {
  mods = ""
  for (k = 1; k <= nb; k++) if (bmod[k]) mods = mods bn[k] "."
}

# The name after the keyword, if there is one: an `Instance` may have none.
function decl(kind, rest, line,   name) {
  if (!match(rest, /^[ \t\n]+[A-Za-z_][A-Za-z0-9_']*/)) return 0
  name = substr(rest, 1, RLENGTH); sub(/^[ \t\n]+/, "", name)
  return newdecl(kind, name, line)
}

function newdecl(kind, name, line) {
  nd++
  dfile[nd] = FILENAME; dfirst[nd] = line; dlast[nd] = 0; dkind[nd] = kind
  dname[nd] = name; dq[nd] = mods name; dfull[nd] = lpath mods name
  if (name in byname) byname[name] = byname[name] " " nd
  else byname[name] = nd
  return nd
}

function close_decl(id, line,   n, a, i) {
  dlast[id] = line
  if (id in mut) {
    n = split(mut[id], a, " ")
    for (i = 1; i <= n; i++) dlast[a[i]] = line
  }
}

# The other names of a mutual definition, each on a line of its own that
# starts with `with <name>`, as `with dmade` in Valid.v. A line with `=>`
# is a branch of a `match ... with`.
function mutual(id, kind, t, first,   n, a, i, m, name) {
  if (!id) return
  n = split(t, a, "\n")
  for (i = 2; i <= n; i++) {
    if (!match(a[i], /^[ \t]*with[ \t]+[A-Za-z_][A-Za-z0-9_']*/) || index(a[i], "=>")) continue
    name = substr(a[i], 1, RLENGTH); sub(/^[ \t]*with[ \t]+/, "", name)
    m = newdecl(kind, name, first + i - 1)
    if (id in mut) mut[id] = mut[id] " " m
    else mut[id] = m
  }
}

# `Variables x y : T.` or `Variables (x y : T) (z : U).`, and the same for
# the other commands that declare several names.
function binders(kind, r, line, last,   i, c, depth, grp) {
  sub(/^[ \t\n]+/, "", r)
  if (substr(r, 1, 1) != "(") { names(kind, r, line, last); return }
  depth = 0
  for (i = 1; i <= length(r); i++) {
    c = substr(r, i, 1)
    if (c == "(") { if (depth++) grp = grp c; else grp = "" }
    else if (c == ")") { if (--depth) grp = grp c; else names(kind, grp, line, last) }
    else if (depth) grp = grp c
    else if (c !~ /[ \t\n]/) break
  }
}

function names(kind, g, line, last,   n, a, i) {
  if ((i = index(g, ":"))) g = substr(g, 1, i - 1)
  n = split(g, a, "[ \t\n]+")
  for (i = 1; i <= n; i++)
    if (a[i] ~ /^[A-Za-z_][A-Za-z0-9_']*$/) close_decl(newdecl(kind, a[i], line), last)
}
AWK
)

status=0
printf '%s\n' "$@" |
  awk "$prog" rocq/theories/*.v rocq/Assumptions.v rocq/README.md || status=$?
exit "$status"
