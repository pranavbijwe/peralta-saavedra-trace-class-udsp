#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Running independent Python verification suite (SymPy + SVD + shift + Red-Beam) ==="
python3 -B verify/verify_peralta_10_11.py

echo ""
echo "=== 2. Type-checking standalone zero-Mathlib Lean 4 formalization ==="
if command -v lean >/dev/null 2>&1; then
    lean --version
    python3 verify/audit_lean.py lean/PeraltaTraceClassUDSP.lean --strict-warnings --require-autoimplicit-false
    echo "Lean 4 type-check + exhaustive axiom audit: PASS (0 warnings, 0 errors)"
else
    echo "ERROR: lean not found in PATH" >&2
    exit 1
fi

echo ""
echo "=== REPLAY COMPLETE: ALL CHECKS PASSED ==="
