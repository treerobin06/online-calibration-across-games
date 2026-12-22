#!/usr/bin/env python3
"""Unified Occam runner: AST-audits the shared kernel + all 13 thin verifiers,
executes 100% of mathematical checks and negative controls with zero floats/asserts."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from gf1_exact_kernel import (
    Q, Rejected, audit_python_source, bernstein_1d_positive, need,
    run_negative_controls,
)
from refactored import (
    verify_p2_thin, verify_p4_thin, verify_s19_thin, verify_u14_thin,
    verify_u16_thin, verify_u22_thin, verify_u23_thin, verify_u32_thin,
    verify_u33_thin, verify_u34_thin, verify_u4_thin, verify_u7_thin,
    verify_u9_thin,
)

WRAPPERS = [
    ("P2_POISSON", verify_p2_thin),
    ("U34_MIXTURE_WALL", verify_u34_thin),
    ("U32_MULTICLASS_P2", verify_u32_thin),
    ("U33_BINARY_OUTER_L2", verify_u33_thin),
    ("P4_K3_UB", verify_p4_thin),
    ("U23_K3_LB_WALL", verify_u23_thin),
    ("U14_K3_R32_LB", verify_u14_thin),
    ("S19_K3_R32_UB", verify_s19_thin),
    ("U16_VALLEY_CEILING", verify_u16_thin),
    ("U9_O3_LT_V3_SEP", verify_u9_thin),
    ("U4_G4_UNCONDITIONAL", verify_u4_thin),
    ("U7_KR_CLOSED_FORM", verify_u7_thin),
    ("U22_P4_NO_GO_0700", verify_u22_thin),
]


def audit_all_sources():
    files = [ROOT.joinpath("gf1_exact_kernel.py"), Path(__file__).resolve()]
    files.extend(Path(mod.__file__).resolve() for _, mod in WRAPPERS)
    totals = {"files": 0, "float_const": 0, "bad_call": 0, "assert": 0, "div": 0}
    for path in files:
        res = audit_python_source(path, forbid_div=True)
        totals["files"] += 1
        for k, v in res.items():
            totals[k] += v
    need(totals["float_const"] == 0 and totals["bad_call"] == 0
         and totals["assert"] == 0 and totals["div"] == 0, "AST audit violation")
    return totals


def kernel_selftest():
    b1 = bernstein_1d_positive([Q(1), Q(-1), Q(1)], "quadratic_1d")
    need(b1["leaves"] >= 1, "1D Bernstein leaves")
    negs = run_negative_controls([
        ("bernstein_1d_negative_min", "corner nonpositive",
         lambda: bernstein_1d_positive([Q(1, 5), Q(-1), Q(1)], "bad_quad", max_depth=4)),
        ("bernstein_1d_negative_corner", "corner nonpositive",
         lambda: bernstein_1d_positive([Q(-1, 10), Q(1)], "bad_corner", max_depth=4)),
    ])
    return {"bernstein_1d": b1, "kernel_negative_controls": len(negs)}


def main():
    ast_totals = audit_all_sources()
    ktest = kernel_selftest()
    results = {}
    total_negatives = ktest["kernel_negative_controls"]
    for tag, mod in WRAPPERS:
        res = mod.verify()
        results[tag] = res
        total_negatives += res["negative_controls"]
    summary = {
        "status": "PASS_ALL_13_REFACTORED_VERIFIERS",
        "ast_audit": ast_totals,
        "kernel_selftest": ktest,
        "total_negative_controls_rejected": total_negatives,
        "modules": results,
    }
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (Rejected, ValueError, KeyError, TypeError, OSError, ArithmeticError) as exc:
        print("FAIL:", exc, file=sys.stderr)
        sys.exit(1)
