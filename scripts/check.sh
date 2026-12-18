#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I scripts/verify.py | diff -u scripts/verification.txt -
python3 -I scripts/verify_more.py | diff -u scripts/verification_more.txt -
python3 -I scripts/compressed.py
python3 -I scripts/check_profiles.py
python3 -I scripts/barrier.py
python3 -I scripts/make_intervals.py | diff -u TSP/Intervals.lean -
if grep -Enw 'sorry|sorryAx|admit|axiom|native_decide|implemented_by' palomar/*/Solution.lean TSP.lean Parity.lean TSP/*.lean Parity/*.lean; then
  echo "Review proof placeholders or external computations." >&2
  exit 1
fi
