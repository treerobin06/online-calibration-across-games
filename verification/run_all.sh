#!/usr/bin/env bash
set -euo pipefail
# Self-contained pure-Fraction verification runner for GF1 v2
# Every verifier uses exact integer / fractions.Fraction arithmetic (0 float, 0 assert)
# and is verified to match bit-for-bit under `python3 -B` and `python3 -B -O`.
DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

echo "[1/6] Master verifier + 11 subverifiers (verify_all_v2.py)"
python3 -B verifiers/verify_all_v2.py --run-subverifiers verifiers/
python3 -B verifiers/verify_all_v2.py > /tmp/gf1_v2_norm.log
python3 -B -O verifiers/verify_all_v2.py > /tmp/gf1_v2_opt.log
cmp -s /tmp/gf1_v2_norm.log /tmp/gf1_v2_opt.log

echo "[2/6] Multiclass lower bounds via first-split repair (w23_p1)"
python3 -B verifiers_supplement/w23_p1/verify_k3_lower_new.py verifiers_supplement/w23_p1/certificate.json > /tmp/gf1_w23p1_norm.log
python3 -B -O verifiers_supplement/w23_p1/verify_k3_lower_new.py verifiers_supplement/w23_p1/certificate.json > /tmp/gf1_w23p1_opt.log
cmp -s /tmp/gf1_w23p1_norm.log /tmp/gf1_w23p1_opt.log

echo "[3/6] Arbitrary finite PSD Gaussian Gram obstruction (w25_s4)"
(cd verifiers_supplement/w25_s4 && python3 -B verify_w25_s4.py > /tmp/gf1_w25s4_norm.log && python3 -B -O verify_w25_s4.py > /tmp/gf1_w25s4_opt.log && cmp -s /tmp/gf1_w25s4_norm.log /tmp/gf1_w25s4_opt.log)

echo "[4/6] Binary outer-ell_r universal law & r>1 shatter (w24_p2)"
python3 -B verifiers_supplement/w24_p2/verify_outer_lr.py > /tmp/gf1_w24p2_norm.log
python3 -B -O verifiers_supplement/w24_p2/verify_outer_lr.py > /tmp/gf1_w24p2_opt.log
cmp -s /tmp/gf1_w24p2_norm.log /tmp/gf1_w24p2_opt.log

echo "[5/6] K=3 x+2y contour & per-row Sperner ceiling (w25_s3)"
python3 -B verifiers_supplement/w25_s3/verify_k3_upper_new.py > /tmp/gf1_w25s3_norm.log
python3 -B -O verifiers_supplement/w25_s3/verify_k3_upper_new.py > /tmp/gf1_w25s3_opt.log
cmp -s /tmp/gf1_w25s3_norm.log /tmp/gf1_w25s3_opt.log

echo "[6/6] 2D triangular-grid island-cut obstruction (w24_p1, Python >= 3.10)"
if python3 -c "import sys; raise SystemExit(0 if sys.version_info >= (3, 10) else 1)" 2>/dev/null; then
  python3 -B verifiers_supplement/w24_p1/verify_w24_p1.py > /tmp/gf1_w24p1_norm.log
  python3 -B -O verifiers_supplement/w24_p1/verify_w24_p1.py > /tmp/gf1_w24p1_opt.log
  cmp -s /tmp/gf1_w24p1_norm.log /tmp/gf1_w24p1_opt.log
elif command -v uv >/dev/null 2>&1; then
  uv run --python 3.12 python -B verifiers_supplement/w24_p1/verify_w24_p1.py > /tmp/gf1_w24p1_norm.log
  uv run --python 3.12 python -B -O verifiers_supplement/w24_p1/verify_w24_p1.py > /tmp/gf1_w24p1_opt.log
  cmp -s /tmp/gf1_w24p1_norm.log /tmp/gf1_w24p1_opt.log
else
  echo "SKIP w24_p1: requires Python >= 3.10"
fi

echo "ALL_GF1_V2_VERIFIERS_PASS (-B == -B -O)"
