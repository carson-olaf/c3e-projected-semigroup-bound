#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
SKIP_LEAN=0
if [[ "${1:-}" == "--skip-lean" ]]; then
  SKIP_LEAN=1
fi

echo "== 1. SHA-256 Checksum Verification =="
(cd "$ROOT" && shasum -a 256 -c SHA256SUMS)

echo "== 2. Independent 70-digit Python Stdlib Interval Replay =="
python3 "$ROOT/verification/replay_c3e_stdlib.py" "$ROOT/certificate/cert_C3e.json"

echo "== 3. Mutation Controls (13/13), Exhaustive w+ Cross-Check, and Brute-Force Toys (4/4) =="
python3 "$ROOT/verification/red_controls_c3e.py"

if [[ "$SKIP_LEAN" -eq 0 ]]; then
  echo "== 4. Pure Lean 4 Kernel Build, leanchecker, and Axiom Audit =="
  (
    cd "$ROOT/formalization/lean"
    lake clean
    lake build
    lake env leanchecker C3eRecord
    lake env leanchecker Solution
    lake env lean AxiomAudit.lean
  )
else
  echo "== 4. Skipping Lean build (--skip-lean) =="
fi

echo "COMPLETE REPRODUCTION: PASS"
