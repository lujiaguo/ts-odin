#!/bin/bash
# Compare `tsodin emit` with tools/ref_emit.js output.
#   tools/diff_emit.sh <libdir> <list> <refdir> <outdir> [k=v,...]
LIB=$1; LIST=$2; REF=$3; OUT=$4; FORCED=$5
mkdir -p "$OUT"
pass=0; fail=0; crash=0; i=0
: > "$OUT/fails.txt"
while read -r f; do
  timeout 20 ./tsodin ${CMD:-emit} "$LIB" "$f" "$FORCED" > "$OUT/$i.js" 2> "$OUT/$i.err"
  rc=$?
  if [ $rc -ne 0 ]; then crash=$((crash+1)); echo "$i CRASH($rc) $f" >> "$OUT/fails.txt";
  elif cmp -s "$OUT/$i.js" "$REF/$i.js"; then pass=$((pass+1));
  else fail=$((fail+1)); echo "$i DIFF $f" >> "$OUT/fails.txt"; fi
  i=$((i+1))
done < "$LIST"
echo "pass=$pass diff=$fail crash=$crash total=$i"
