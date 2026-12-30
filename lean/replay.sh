#!/bin/sh
# Run with lake env ./replay.sh after lake build.
set -eu
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
tmp=$(mktemp)
trap 'unlink "$tmp"' EXIT
targets=$(awk '/^#print axioms MeasuredHeat\./ {print $3}' Audit.lean)
test -n "$targets"
leanexport Boundary -- $targets > "$tmp"
leanchecker --from-export "$tmp"
