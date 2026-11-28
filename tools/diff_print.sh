#!/bin/bash
# tools/diff_print.sh <list> <refdir> <outdir>: run `tsodin print` on each file
# (in parallel, isolated so crashes are per-file) and compare with refs.
list=$1; ref=$2; out=$3
mkdir -p "$out"
awk '{print NR-1 "\t" $0}' "$list" | xargs -P 8 -d '\n' -n 1 sh -c '
  i=$(printf "%s" "$1" | cut -f1); f=$(printf "%s" "$1" | cut -f2-)
  timeout 10 ./tsodin print "$f" > "'"$out"'/$i.js" 2>/dev/null || echo "CRASH $?" >> "'"$out"'/$i.js"
' _
pass=0; fail=0; : > fails.txt
n=$(wc -l < "$list")
for ((i=0;i<n;i++)); do
  if cmp -s "$ref/$i.js" "$out/$i.js"; then pass=$((pass+1)); else fail=$((fail+1)); echo "$i $(sed -n "$((i+1))p" "$list")" >> fails.txt; fi
done
echo "pass $pass fail $fail"
