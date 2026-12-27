#!/bin/sh
# Makes a new src/pins.inc: the fingerprints of the built-in definitions of
# each Lean release, taken from the release itself.
#
# Each EXPORTER_DIR is a lean4export checkout built against one Lean toolchain
# (its lean-toolchain file names the release). The built-ins are exported from
# that toolchain's own Init and fingerprinted with `pluplu --print-pins`.
# The new table is OUTDIR/pins.inc. src/pins.inc stays as it is: the script says
# how the two differ, and whoever runs it decides.
#
#   tools/make-pins.sh PLUPLU OUTDIR EXPORTER_DIR...
#
# The exit code is 0 if the table is the same, 3 if it differs, and 1 if
# anything went wrong on the way.
set -eu
PLUPLU=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); OUT=$2; shift 2
HERE=$(cd "$(dirname "$0")/.." && pwd)
# The names that PIN_ROOTS in src/prelude.cpp lists.
ROOTS="Nat.div Nat.mod Nat.gcd Nat.land Nat.lor Nat.xor Nat.decidableBallLT List.get String ByteArray UInt8.ofNat ByteArray.size ByteArray.getAsNat!"
# What a release may lack. It has no row for that then.
MAY_LACK="ByteArray.getAsNat!"
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd)
fail() { echo "make-pins: $*" >&2; exit 1; }
[ $# -gt 0 ] || fail "no exporter given"
: > "$OUT/rows.txt"
for dir in "$@"; do
  dir=$(cd "$dir" && pwd)
  ver=$(sed 's/.*:v//' "$dir/lean-toolchain")
  export=$OUT/prelude-$ver.ndjson; log=$OUT/prelude-$ver.log
  (cd "$dir" && .lake/build/bin/lean4export Init -- $ROOTS) > "$export" 2> "$log" ||
    { tail -5 "$log" >&2; fail "the exporter of $ver failed, see $log"; }
  # It reports a name that is not there, goes on, and succeeds.
  lacks=$(sed -n 's/.*Constant \(.*\) not found in environment.*/\1/p' "$log")
  for name in $lacks; do
    case " $MAY_LACK " in *" $name "*) ;; *) fail "$ver has no $name";; esac
  done
  others=$(grep -c "PANIC" "$log" || true)
  [ "$others" -eq "$(echo $lacks | wc -w)" ] || fail "the exporter of $ver reports something else, see $log"
  "$PLUPLU" --print-pins "$ver" "$export" > "$OUT/pins-$ver.txt" || fail "no fingerprints for $ver"
  for name in $ROOTS; do
    case " $(echo $lacks) " in *" $name "*) want=0;; *) want=1;; esac
    have=$(grep -cF "{\"$name\", " "$OUT/pins-$ver.txt" || true)
    [ "$have" -eq "$want" ] || fail "$ver: $have rows for $name instead of $want"
  done
  [ "$(wc -l < "$OUT/pins-$ver.txt")" -eq "$(echo $ROOTS | wc -w)" ] || fail "$PLUPLU wants other names than these: $ROOTS"
  sed -e '/^\/\//d' -e 's|   // [0-9]* constants$||' "$OUT/pins-$ver.txt" >> "$OUT/rows.txt"
  echo "$ver: $(echo $ROOTS | wc -w | tr -d ' ') names${lacks:+, without} $(echo $lacks)" >&2
done
{
  echo "// Fingerprints of built-in definitions in Lean releases, made by tools/make-pins.sh"
  echo "// from each release's own toolchain. See src/prelude.h. A row shared by several"
  echo "// releases is listed under the first."
  awk -F'"' '!seen[$2 " " $4]++' "$OUT/rows.txt"
} > "$OUT/pins.inc"
if cmp -s "$OUT/pins.inc" "$HERE/src/pins.inc"; then
  echo "src/pins.inc is what these releases give" >&2
else
  diff "$HERE/src/pins.inc" "$OUT/pins.inc" || true
  echo "make-pins: src/pins.inc is not what these releases give. The new table is $OUT/pins.inc" >&2
  exit 3
fi
