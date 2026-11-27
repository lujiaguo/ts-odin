#!/usr/bin/env bash
# Compare `tsodin bind` with TypeScript's binder on every file under the
# given directories (symbols, tables, flow graph, bind diagnostics).
#   NODE_PATH=/path/to/node_modules tools/diff_bind.sh [-o '<options json>' -a '<tsodin args>'] <dir>...
# Prints differing files to stdout.
set -uo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
opts="{}"; args=""
while getopts "o:a:x:" c; do case $c in o) opts="$OPTARG";; a) args="$OPTARG";; esac; done
shift $((OPTIND-1))
work="$(mktemp -d)"
odin build "$here/cmd/tsodin" -o:speed -out:"$work/tsodin" || exit 1
pat=(-name '*.ts' -o -name '*.tsx' -o -name '*.mts' -o -name '*.cts')
[ -n "${BIND_JS:-}" ] && pat=(-name '*.js' -o -name '*.jsx' -o -name '*.mjs' -o -name '*.cjs')
find "$@" \( "${pat[@]}" \) | sort | while read -r f; do realpath "$f"; done > "$work/files"
mkdir -p "$work/ref"
node "$here/tools/ref_bind_batch.js" "$work/ref" "$opts" < "$work/files"
n=0; fail=0
while IFS= read -r f; do
  # shellcheck disable=SC2086
  if ! cmp -s "$work/ref/$n.bind" <(timeout 10 "$work/tsodin" bind "$f" $args 2>/dev/null); then
    fail=$((fail+1)); echo "$f"
  fi
  n=$((n+1))
done < "$work/files"
echo "$n files, $fail differ" >&2
rm -rf "$work"
[ "$fail" -eq 0 ]
