#!/bin/bash
# Compare `tsodin` with `tsc` on project directories: stdout, exit status and
# the emitted files. Each project dir may hold a file `args` with the
# command-line arguments (default: none). Usage:
#   NODE_PATH=... tools/diff_cli.sh <tsc.js> <tsodin> <projdir>...
TSC=$1; TSODIN=$(readlink -f $2); shift 2
pass=0; fail=0
for d in "$@"; do
  work=$(mktemp -d)
  args=""; [ -f "$d/args" ] && args=$(cat "$d/args")
  # both run in the same directory, so absolute paths in messages agree
  cp -a "$d/." "$work/p"
  (cd "$work/p" && node "$TSC" $args > ../out_a.txt 2>&1; echo "exit=$?" >> ../out_a.txt)
  mv "$work/p" "$work/a"; cp -a "$d/." "$work/p"
  (cd "$work/p" && "$TSODIN" $args > ../out_b.txt 2>&1; echo "exit=$?" >> ../out_b.txt)
  mv "$work/p" "$work/b"
  if diff -q "$work/out_a.txt" "$work/out_b.txt" >/dev/null && diff -rq "$work/a" "$work/b" >/dev/null; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "== DIFF $d"
    diff "$work/out_a.txt" "$work/out_b.txt" | head -10
    diff -r "$work/a" "$work/b" | head -20
  fi
  rm -r "$work"
done
echo "pass=$pass diff=$fail"
