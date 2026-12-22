#!/usr/bin/env bash
cd "$(dirname "$0")"
set -euo pipefail
LC_ALL=C lake build GF1Unified
LEAN_PATH=.lake/build/lib/lean lake env lean CheckAxioms.lean
if grep -RInE '\b(sorry|axiom|ofReduceBool|trustCompiler|native_decide)\b' \
    --include='*.lean' GF1Unified.lean GF1Unified CheckAxioms.lean; then
  echo 'forbidden source token detected' >&2
  exit 1
fi
