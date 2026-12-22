#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B verify_s23_k3_lb.py > test_normal.log
python3 -B -O verify_s23_k3_lb.py > test_optimized.log
cmp test_normal.log test_optimized.log
cat test_normal.log
rm -f test_normal.log test_optimized.log
