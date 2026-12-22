#!/usr/bin/env bash
set -euo pipefail
# Self-contained pure-Fraction verification runner for the Occam Peak v1 suites (15 commands):
#   01: Unified zero-float kernel covering all 13 refactored core modules (159 negative controls)
#   02-15: All 14 standalone exact-rational peak suites covering every Theorem & Proposition
# Every check uses integer / fractions.Fraction arithmetic (0 float); suites 01-13 & 15 are
# verified bit-for-bit identical under `python -B` and `python -B -O` (suite 14, verify_f3v5.py,
# explicitly refuses `-O` by design and is run under `-B`).
DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

PY=""
for cand in python3.13 python3.12 python3.11 python3; do
  if command -v "$cand" >/dev/null 2>&1; then
    if "$cand" -c "import sys; raise SystemExit(0 if sys.version_info >= (3, 11) else 1)" 2>/dev/null; then
      PY="$cand"
      break
    fi
  fi
done
if [ -z "$PY" ]; then
  if command -v uv >/dev/null 2>&1; then
    PY="uv run --python 3.12 python"
  else
    echo "ERROR: requires Python >= 3.11" >&2
    exit 1
  fi
fi

run_pair() {
  local label="$1"
  local subdir="$2"
  shift 2
  echo "[$label] $subdir :: $*"
  (
    cd "$DIR/$subdir"
    $PY -B "$@" > "/tmp/gf1_occam_${label}_B.log"
    $PY -B -O "$@" > "/tmp/gf1_occam_${label}_BO.log"
    cmp -s "/tmp/gf1_occam_${label}_B.log" "/tmp/gf1_occam_${label}_BO.log"
  )
}

run_pair "01_15" "." verify_unified_occam.py
run_pair "02_15" "slice_sub001" verify_v58_slice_sub_001.py
run_pair "03_15" "slice_elementary_16_25" verify_v58_slice_16_25.py
run_pair "04_15" "ternary_upper_2401" verify_v59_k3_ub.py
run_pair "05_15" "ternary_outer_l32_11462" verify_v55_k3_r32.py
run_pair "06_15" "infinite_family_valleys" verify_v59_infinite_k_r.py
run_pair "07_15" "polybit_quantization" verify_v59_polybit.py
run_pair "08_15" "binary_bellman_dual" verify_v52_burkholder.py
run_pair "09_15" "multiclass_unification" verify_v4_f5.py
run_pair "10_15" "multiregime_6of6" verify_v54_multiregime.py
run_pair "11_15" "affine_duals" verify_v4_nongauss.py
run_pair "12_15" "logarithmic_factors" verify_v42_log.py
run_pair "13_15" "fractional_ternary_lb" verify_v52_f3a.py
echo "[14_15] short_binary_games :: verify_f3v5.py"
(cd "$DIR/short_binary_games" && $PY -B verify_f3v5.py > /tmp/gf1_occam_14_15_B.log)
run_pair "15_15" "short_binary_games" verify_grid.py

echo "ALL_15_GF1_OCCAM_SUITES_PASS"
