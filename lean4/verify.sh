#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

echo "[1/3] Building Lean 4.19.0 library (80 modules, 5,029 theorems)..."
lake build

echo "[2/3] Running full declaration audit (AuditAllDecls.lean)..."
lake env lean AuditAllDecls.lean

echo "[3/3] Auditing axioms on all core theorems (VerifyAxioms.lean)..."
AXIOM_OUT="$(lake env lean VerifyAxioms.lean 2>&1)"
printf '%s\n' "$AXIOM_OUT"

if printf '%s\n' "$AXIOM_OUT" | grep -Eq 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'; then
  echo "[FAIL] Forbidden axiom detected in VerifyAxioms.lean output!" >&2
  exit 1
fi

echo "[PASS] Lean 4.19.0 build, declaration audit, and standard-axiom check succeeded."
