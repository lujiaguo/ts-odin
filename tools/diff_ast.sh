#!/usr/bin/env bash
# Compare `tsodin ast` with the official TypeScript parser on every .ts/.js
# file under the given directories (node positions and kinds, pre-order).
#   NODE_PATH=/path/to/node_modules tools/diff_ast.sh <dir>...
# Prints differing files to stdout as "<ts parse error count> <file>".
set -uo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
work="$(mktemp -d)"
odin build "$here/cmd/tsodin" -o:speed -out:"$work/tsodin" || exit 1
find "$@" \( -name '*.ts' -o -name '*.js' \) | sort > "$work/files"
mkdir -p "$work/ref"
node "$here/tools/ref_ast_batch.js" "$work/ref" < "$work/files"
n=0; fail=0
while IFS= read -r f; do
  if ! cmp -s "$work/ref/$n.ref" <(timeout 10 "$work/tsodin" ast "$f" 2>/dev/null); then
    fail=$((fail+1)); echo "$(cat "$work/ref/$n.referr") $f"
  fi
  n=$((n+1))
done < "$work/files"
echo "$n files, $fail differ" >&2
rm -rf "$work"
[ "$fail" -eq 0 ]
