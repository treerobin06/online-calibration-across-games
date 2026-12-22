#!/usr/bin/env python3
"""Refactored thin verifier for 01_f2_p2_poisson_05895 (P2 binary Poisson valleys)."""
from pathlib import Path
import copy, sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path: sys.path.insert(0, str(ROOT))

from gf1_exact_kernel import (
    Q, V3_MODULES, floors, load_strict_json, need, poisson_charge_test,
    poisson_kernel_test, poisson_spec_test, poisson_truncation_test, quo,
    rational, run_cli, run_negative_controls,
)

DEFAULT_CERT = V3_MODULES.joinpath("01_f2_p2_poisson_05895", "RESULT.json")


def check(t):
    keys = "theorem H q p eta D kappa e gamma C c short long K_upper power_loss s g tiers".split()
    need(type(t) is dict and sorted(t) == sorted(keys) and t["theorem"] == "binary-word-poisson-valleys", "schema")
    H, q, p, eta, D, kappa, e, gamma, C, c, upper = [rational(t[k]) for k in keys[1:11] + ["K_upper"]]
    need(0 < p < 1 and min(C, gamma, c) > 0, "positive coefficients")
    need(all(type(t[k]) is list and len(t[k]) == 3 for k in ("short", "long")), "profile data")
    short, long_ = (tuple(map(rational, t[k])) for k in ("short", "long"))
    s, g = poisson_charge_test(t, H, p, eta, D, q, Q(36), {"0.5904", "0.5900", "0.588"})
    rho, packing = poisson_kernel_test(H, p, kappa, e, short, long_, upper, len_mode="fixed")
    lines, slack = poisson_truncation_test(e, gamma, C, c, quo(p * short[0], long_[0]), D, cut=Q(9, 20))
    leaves, level, spec, tail = poisson_spec_test(rho, p, gamma, C, c, short, long_, upper, H)
    return s, g, packing, lines, slack, leaves, level, spec, tail


def verify(cert_path=None):
    t = load_strict_json(cert_path or DEFAULT_CERT)
    s, g, packing, lines, slack, leaves, level, spec, tail = check(t)
    changes = [
        ("s", "7/16", "binary exponent"), ("g", "587/1000", "binary exponent"),
        ("eta", "1/10000000", "size-bias leakage"), ("D", "40", "size-bias leakage"),
        ("K_upper", "19/5", "kernel upper bound"), ("kappa", "53/125", "residual angle"),
        ("short", ["7/2", "73/100", "11/10"], "private kernel enclosure"),
        ("e", "19/125", "residual entropy factor"), ("gamma", "28/125", "normal entropy support lines"),
        ("c", "1/100", "frequency enclosure"), ("long", ["36", "51/100", "49/50"], "one-arm kernel minorant"),
        ("power_loss", "1/30000", "insertion accounting"),
    ]
    negs = run_negative_controls([(k, r, lambda k=k, v=v: check({**copy.deepcopy(t), k: v})) for k, v, r in changes])
    return {
        "module": "01_f2_p2_poisson_05895", "s": str(s), "g": str(g),
        "kernel_leaves": packing[0], "normal_segments": lines, "freq_leaves": leaves,
        "freq_slack_1e9": floors(spec), "tail_1e9": floors(tail), "negative_controls": len(negs),
    }


if __name__ == "__main__":
    run_cli(verify)
