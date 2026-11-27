#!/usr/bin/env bash
# Compare `tsodin tokens` with the official TypeScript scanner on every
# .ts/.js file under the given directories.
#   NODE_PATH=/path/to/node_modules tools/diff_scanner.sh <dir>...
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
bin="$(mktemp -d)/tsodin"
odin build "$here/cmd/tsodin" -o:speed -out:"$bin"
fail=0; n=0
while IFS= read -r -d '' f; do
  n=$((n+1))
  if ! cmp -s <(node "$here/tools/ref_tokens.js" "$f") <("$bin" tokens "$f" 2>/dev/null); then
    fail=$((fail+1)); echo "DIFF $f"
  fi
done < <(find "$@" \( -name '*.ts' -o -name '*.js' -o -name '*.tsx' -o -name '*.jsx' -o -name '*.mts' -o -name '*.cts' -o -name '*.mjs' -o -name '*.cjs' \) -print0)
echo "$n files, $fail differ"
[ "$fail" -eq 0 ]
