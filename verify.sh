#!/usr/bin/env bash
# Run in a freshly extracted directory. Optional argument --fresh replays
# the whole transitive import closure in an empty Lean environment, too.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--fresh) ;;
  *) echo 'Usage: bash verify.sh [--fresh]' >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake_cmd=(lake)
if [[ -n "${NCG_LOCAL_PACKAGES:-}" ]]; then
  # Optional for an already provisioned machine, with the same pinned sources.
  lake_cmd+=(--packages="$NCG_LOCAL_PACKAGES")
else
  lake exe cache get
fi
"${lake_cmd[@]}" env lean --version
"${lake_cmd[@]}" build NCG DegreeDiameter
"${lake_cmd[@]}" env lean -DwarningAsError=true Audit.lean
"${lake_cmd[@]}" env lean -DwarningAsError=true checks/Algorithm.lean
"${lake_cmd[@]}" env lean -DwarningAsError=true checks/RuntimeExample.lean
LEAN_NUM_THREADS=1 "${lake_cmd[@]}" env leanchecker --verbose NCG DegreeDiameter
if [[ "${1:-}" == --fresh ]]; then
  LEAN_NUM_THREADS=1 "${lake_cmd[@]}" env leanchecker --fresh --verbose NCG
fi
printf '%s\n' 'Verification completed successfully.'
