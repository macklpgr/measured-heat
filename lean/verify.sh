#!/bin/sh
# Run with lake env ./verify.sh once the Mathlib imports are available.
set -eu
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
modules="Jump Pair Flow Endpoints Three Kernel Concavity Differential Finite Saglam Boundary"
out=$(mktemp -d)
cleanup() {
  for name in $modules; do
    if test -f "$out/$name.olean"; then unlink "$out/$name.olean"; fi
  done
  rmdir "$out"
}
trap cleanup EXIT
export LEAN_PATH="$out:$LEAN_PATH"
lean --version
for name in $modules; do
  echo "Checking $name.lean"
  lean -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
lean -DwarningAsError=true Audit.lean
./replay.sh
