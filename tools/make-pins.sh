#!/bin/sh
# Regenerates src/pins.inc: the fingerprints of the built-in definitions of
# each Lean release, taken from the release itself.
#
# Each EXPORTER_DIR is a lean4export checkout built against one Lean toolchain
# (its lean-toolchain file names the release). The built-ins are exported from
# that toolchain's own Init and fingerprinted with `pluplu --print-pins`.
# A release that lacks one of the names just has no row for it: the exporter
# reports the name as not found and goes on.
#
#   tools/make-pins.sh PLUPLU OUTDIR EXPORTER_DIR... > src/pins.inc
set -eu
PLUPLU=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); OUT=$2; shift 2
ROOTS="Nat.div Nat.mod Nat.gcd Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight Nat.pred Nat.decidableBallLT List.get String ByteArray UInt8.ofNat ByteArray.size ByteArray.getAsNat! String.ofList Char.ofNat"
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd)
echo "// Fingerprints of built-in definitions in Lean releases, made by tools/make-pins.sh"
echo "// from each release's own toolchain. See src/prelude.h. A row shared by several"
echo "// releases is listed under the first."
for dir in "$@"; do
  dir=$(cd "$dir" && pwd)
  ver=$(sed 's/.*:v//' "$dir/lean-toolchain")
  (cd "$dir" && .lake/build/bin/lean4export Init -- $ROOTS) > "$OUT/prelude-$ver.ndjson" 2> "$OUT/prelude-$ver.log" || true
  "$PLUPLU" --print-pins "$ver" "$OUT/prelude-$ver.ndjson" | grep -v '^//' | sed 's|   // [0-9]* constants$||'
done | awk -F'"' '!seen[$2 " " $4]++'
