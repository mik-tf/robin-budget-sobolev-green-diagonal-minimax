#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SRC="$DIR/certify_robin_sobolev.c"
OUT_O0="$DIR/certify_o0"
OUT_O2="$DIR/certify_o2"
OUT_SAN="$DIR/certify_san"
LOG_CODE="$DIR/c99_cert_report.txt"
LOG_RES="$DIR/../results/c99_cert_report.txt"

cleanup() {
    rm -f "$OUT_O0" "$OUT_O2" "$OUT_SAN" "$DIR/out_o0.txt" "$DIR/out_o2.txt"
}
trap cleanup EXIT

CFLAGS_COMMON="-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin"

gcc $CFLAGS_COMMON -O0 "$SRC" -o "$OUT_O0"
gcc $CFLAGS_COMMON -O2 "$SRC" -o "$OUT_O2"
gcc $CFLAGS_COMMON -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all "$SRC" -o "$OUT_SAN"

FMA_O0=$(objdump -d "$OUT_O0" | grep -Eic '\bv?fn?m(add|sub)' || true)
FMA_O2=$(objdump -d "$OUT_O2" | grep -Eic '\bv?fn?m(add|sub)' || true)

if [ "$FMA_O0" -ne 0 ] || [ "$FMA_O2" -ne 0 ]; then
    echo "FAIL: FMA instructions found (O0=$FMA_O0, O2=$FMA_O2)" >&2
    exit 1
fi

"$OUT_O0" > "$DIR/out_o0.txt"
"$OUT_O0" --selftest >> "$DIR/out_o0.txt"
"$OUT_O2" > "$DIR/out_o2.txt"
"$OUT_O2" --selftest >> "$DIR/out_o2.txt"
"$OUT_SAN" > /dev/null
"$OUT_SAN" --selftest > /dev/null

SHA_O0=$(sha256sum "$DIR/out_o0.txt" | awk '{print $1}')
SHA_O2=$(sha256sum "$DIR/out_o2.txt" | awk '{print $1}')

if [ "$SHA_O0" != "$SHA_O2" ]; then
    echo "FAIL: O0 and O2 output mismatch ($SHA_O0 vs $SHA_O2)" >&2
    exit 1
fi

{
    echo "Compiler: $(gcc --version | head -n 1)"
    echo "Flags: $CFLAGS_COMMON"
    echo "FMA=0 (O0=$FMA_O0, O2=$FMA_O2)"
    echo "-O0 == -O2 (sha256: $SHA_O0)"
    echo "UBSan+ASan: PASS (control + --selftest)"
    cat "$DIR/out_o0.txt"
} > "$LOG_CODE"

mkdir -p "$DIR/../results"
cp "$LOG_CODE" "$LOG_RES"
cat "$LOG_CODE"
