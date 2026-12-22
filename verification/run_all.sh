#!/usr/bin/env bash
set -euo pipefail
# Self-contained pure-Fraction verification runner for GF1 v2.1 (19 suites)
# Every verifier uses exact integer / fractions.Fraction arithmetic (0 float, 0 assert)
# and is verified to match bit-for-bit under `python -B` and `python -B -O`.
DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

# Pick Python >= 3.11 where available (needed by w24_p1, w26_p2, and newer suites)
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
    $PY -B "$@" > "/tmp/gf1_v21_${label}_B.log"
    $PY -B -O "$@" > "/tmp/gf1_v21_${label}_BO.log"
    cmp -s "/tmp/gf1_v21_${label}_B.log" "/tmp/gf1_v21_${label}_BO.log"
  )
}

echo "[01/19] Master verifier + 11 subverifiers (verify_all_v2.py)"
$PY -B verifiers/verify_all_v2.py --run-subverifiers verifiers/
$PY -B verifiers/verify_all_v2.py > /tmp/gf1_v21_01_B.log
$PY -B -O verifiers/verify_all_v2.py > /tmp/gf1_v21_01_BO.log
cmp -s /tmp/gf1_v21_01_B.log /tmp/gf1_v21_01_BO.log

run_pair "02_19" "verifiers_supplement/w26_p2" verify_w26_p2.py
run_pair "03_19" "verifiers_supplement/w23_p1" verify_k3_lower_new.py certificate.json
run_pair "04_19" "verifiers_supplement/w28_l3" verify_w28_l3.py
run_pair "05_19" "verifiers_supplement/w27_p5_k3_lower_past_065" verify_k3_lower_v2.py certificate.json
run_pair "06_19" "verifiers_supplement/w29_g1" verify_w29_g1.py
run_pair "07_19" "verifiers_supplement/w29_g3" verify_w29_g3.py
run_pair "08_19" "verifiers_supplement/w29_c1" verify_w29_c1.py
run_pair "09_19" "verifiers_supplement/w29_g4" verify_w29_g4.py
run_pair "10_19" "verifiers_supplement/w24_p2" verify_outer_lr.py
run_pair "11_19" "verifiers_supplement/w28_c1" verify_w28_c1.py
run_pair "12_19" "verifiers_supplement/w26_s4" verify.py
run_pair "13_19" "verifiers_supplement/w28_c2" verify_w28_c2.py
run_pair "14_19" "verifiers_supplement/w25_s4" verify_w25_s4.py
run_pair "15_19" "verifiers_supplement/w25_s3" verify_k3_upper_new.py
run_pair "16_19" "verifiers_supplement/w24_p1" verify_w24_p1.py
run_pair "17_19" "verifiers_supplement/w27_p2" verify_w27_p2.py
run_pair "18_19" "verifiers_supplement/w28_u1" verify_w28_u1.py
run_pair "19_19" "verifiers_supplement/w28_u2" verify_w28_u2.py

echo "ALL_19_GF1_V21_VERIFIERS_PASS (-B == -B -O)"
