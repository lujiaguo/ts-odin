#!/bin/bash
# Re-run only the failing entries of a previous diff_emit.sh run.
#   tools/rerun_emit_fails.sh <libdir> <refdir> <outdir> [k=v,...]
LIB=$1; REF=$2; OUT=$3; FORCED=$4
pass=0; fail=0
mv "$OUT/fails.txt" "$OUT/fails.prev"
: > "$OUT/fails.txt"
while read -r i kind f; do
  timeout 20 ./tsodin emit "$LIB" "$f" "$FORCED" > "$OUT/$i.js" 2> "$OUT/$i.err"
  rc=$?
  if [ $rc -ne 0 ]; then fail=$((fail+1)); echo "$i CRASH($rc) $f" >> "$OUT/fails.txt";
  elif cmp -s "$OUT/$i.js" "$REF/$i.js"; then pass=$((pass+1));
  else fail=$((fail+1)); echo "$i DIFF $f" >> "$OUT/fails.txt"; fi
done < "$OUT/fails.prev"
echo "fixed=$pass still=$fail"
