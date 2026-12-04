#!/usr/bin/env bash
# Prints the lines that rocq/where.sh finds for each query: for each match, a
# line `== ` followed by the line that where.sh prints, then the lines of the
# match themselves.
#
# Usage: rocq/show.sh [--max <n>] [--max-bytes <b>] [--] <query>...
# A match of more than <n> lines (default 200) or of more than <b> bytes
# (default 20000, 200 lines of 100 bytes) prints only its `== ` line and a
# line with its size and the options that print it when the command gives
# them these values (the last value of an option is the one it takes):
#   (<lines> lines; pass --max <lines> to print them)
# or, if it is over the limit on bytes and not on lines, or over both and
# the command gives --max-bytes,
#   (<lines> lines, <bytes> bytes; pass [--max <lines> ]--max-bytes <bytes> to print them)
# so that a query for a long section of rocq/README.md does not print all of
# it by mistake. The limit on bytes applies to every match, but is there for
# the README, which has each paragraph on one line, so that a section of few
# lines can be long. 0 sets no limit. --max without --max-bytes sets no limit
# on bytes, so that --max <n> prints every match of up to <n> lines, whatever
# its size, and the first message needs no --max-bytes.
#
# Exit status: as that of rocq/where.sh.
set -euo pipefail
export LC_ALL=C
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

usage() {
  echo 'usage: rocq/show.sh [--max <n>] [--max-bytes <b>] [--] <query>...' >&2
  exit 2
}

max=200
max_bytes=20000
max_given=0
bytes_given=0

# Sets the limit of option $1, --max or --max-bytes, to $2. At most 18
# digits, which bash reads without overflow; 10# reads a number with a
# leading 0 in base 10, not 8.
limit() {
  [[ $2 =~ ^[0-9]{1,18}$ ]] || usage
  if [[ $1 == --max ]]; then
    max=$((10#$2))
    max_given=1
  else
    max_bytes=$((10#$2))
    bytes_given=1
  fi
}

while (($# > 0)); do
  case $1 in
    -h | --help)
      sed -n '2,/^set /{/^set /d;s/^# \{0,1\}//;p;}' rocq/show.sh
      exit 0
      ;;
    --max | --max-bytes)
      (($# >= 2)) || usage
      limit "$1" "$2"
      shift 2
      ;;
    --max=* | --max-bytes=*)
      limit "${1%%=*}" "${1#*=}"
      shift
      ;;
    --)
      shift
      break
      ;;
    -*) usage ;;
    *) break ;;
  esac
done
(($# > 0)) || usage
if ((max_given && !bytes_given)); then
  max_bytes=0
fi

status=0
found=$(rocq/where.sh -- "$@") || status=$?
((status != 2)) || exit 2

# Each line of where.sh starts with `<path>:<first>-<last> `.
while IFS= read -r match; do
  [[ -n $match ]] || continue
  loc=${match%% *}
  path=${loc%:*}
  range=${loc##*:}
  first=${range%-*}
  last=${range#*-}
  lines=$((last - first + 1))
  bytes=0
  if ((max_bytes > 0)); then
    bytes=$(sed -n "${first},${last}p" -- "$path" | wc -c)
    # Some wc put spaces before the count.
    bytes=$((bytes))
  fi
  size="$lines lines"
  pass=
  if ((max > 0 && lines > max)); then
    pass="--max $lines"
  fi
  # A match over both limits names --max-bytes only if the command gives it:
  # otherwise the limit on bytes is the default, which the --max that the
  # message names turns off.
  if ((max_bytes > 0 && bytes > max_bytes)) && [[ $bytes_given == 1 || -z $pass ]]; then
    size+=", $bytes bytes"
    pass+="${pass:+ }--max-bytes $bytes"
  fi
  printf '== %s\n' "$match"
  if [[ -z $pass ]]; then
    sed -n "${first},${last}p" -- "$path"
  else
    printf '(%s; pass %s to print them)\n' "$size" "$pass"
  fi
done <<<"$found"
exit "$status"
