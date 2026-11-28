#!/bin/bash
# Compare `tsodin test` with tools/ref_check.js output.
#   tools/diff_check.sh <libdir> <list> <refdir> <outdir>
# Writes <outdir>/<i>.check and prints a summary.
LIB=$1; LIST=$2; REF=$3; OUT=$4
mkdir -p "$OUT"
pass=0; fail=0; crash=0; i=0
: > "$OUT/fails.txt"
while read -r f; do
  timeout 20 ./tsodin test "$LIB" "$f" > "$OUT/$i.check" 2> "$OUT/$i.err"
  rc=$?
  if [ $rc -ne 0 ]; then crash=$((crash+1)); echo "$i CRASH($rc) $f" >> "$OUT/fails.txt";
  elif cmp -s <(grep -v "^$" "$OUT/$i.check" | sort) <(grep -v "^$" "$REF/$i.check" | sort); then pass=$((pass+1));
  else fail=$((fail+1)); echo "$i DIFF $f" >> "$OUT/fails.txt"; fi
  i=$((i+1))
done < "$LIST"
echo "pass=$pass diff=$fail crash=$crash total=$i"
