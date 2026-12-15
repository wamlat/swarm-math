#!/bin/sh
# Check the Lean project with the versions pinned here.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
python3 -B check_rows.py
lake env lean --version
# Each requested cache entry includes its mathlib dependencies.
modules=$(find Overlaps Subthree Overlaps.lean Subthree.lean Reduction.lean \
  -type f -name '*.lean' -exec awk \
  '/^import Mathlib\./ {print $2} /^public import Mathlib\./ {print $3}' {} + | sort -u)
test -n "$modules"
lake exe cache get $modules
lake env python3 -B build_local.py
python3 -B check_axioms.py
lake env leanchecker -v Overlaps Reduction Subthree
echo 'Lean checks completed.'
