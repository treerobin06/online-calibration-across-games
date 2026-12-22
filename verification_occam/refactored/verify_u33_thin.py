#!/usr/bin/env python3
"""Refactored thin verifier for 07_f4_u33_binary_outer_l2_03556 (U33 binary outer L2 P2)."""
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path: sys.path.insert(0, str(ROOT))

from gf1_exact_kernel import (
    PI, Q, V3_MODULES, bell_stirling, cos_iv, decimal_floor, exp_iv,
    load_strict_json, need, poisson_kernel_test, poisson_spec_test,
    poisson_truncation_test, quo, rational, run_cli, run_negative_controls,
)

DEFAULT_CERT = V3_MODULES.joinpath("07_f4_u33_binary_outer_l2_03556", "RESULT.json")


def charge(p, m, eta, D, L):
    need(type(m) is int and 2 <= m <= 32 and m - 1 < quo(1, 1 - p) <= m, "integer Holder moment")
    rate, weight = eta * exp_iv(-L - Q(1, 50)) * (1 - exp_iv(-3)), exp_iv(-p * D)
    need(rate.lo > 0 and weight.lo > 0, "Poisson rate")
    rows, bells = bell_stirling(m)
    extra = sum(comb(m, k) * (weight.hi**k) * sum(rows[k][j] * (rate.lo ** (j - k)) for j in range(1, k + 1))
                for k in range(1, m + 1))
    cost = quo(2 * (1 - p) * extra, L)
    need(cost < Q(1, 10**7), "size-bias leakage")
    return bells[-1], extra, cost


def check(t):
    keys = "r H d L a b A B kappa cut c C gamma D K_upper m gauss_lo pure eta delta tau s q p e u".split()
    need(type(t) is dict and set(keys) == set(t), "schema")
    (r, H, d, L, a, b, A, B, kappa, cut, c, C, gamma, D, upper, gl,
     pure, eta, delta, tau, s, q, p, e, u) = [rational(t[k]) for k in keys if k != "m"]
    need(r in (Q(3, 2), 2, 3) and Q(1, 4) < H < Q(1, 2), "radius and Hurst domain")
    need(s == H + delta and 0 < delta < 1, "word exponent")
    need(1 < q < 2 and q == 1 + quo(s, 2 * r), "critical moment")
    need(Q(1, 2) < p < 1 and p == quo(q, 2 * q - 1) and q == quo(p, 2 * p - 1), "point exponent")
    need(0 < e <= 1 - p and min(d, L, D, b, B, a, A, C, c, gamma, eta) > 0, "positive data")
    need(0 < tau < 1 and H * 20 - 2 > 3, "oscillation")
    p_t, m = p - (p - Q(1, 2)) * tau, t["m"]
    bell, _, cost = charge(p, m, eta, D, L)
    budget = (2 * p_t - 1) * delta - 2 * p_t * eta - Q(1, 10**6) - 10 * (q - (2 * q - 1) * p_t)
    need(budget > 0 and 50 > delta + 10 * q and 1 - 10 * (q - 1) <= s, "insertion budget")
    need(u == quo(r + s, r * (r + 1 + s)), "rooted exponent")
    need(0 < s < gl < Q(1, 2) and cos_iv(PI.lo * gl).lo - (PI.hi - PI.lo) * gl > quo(gl, 2 * r + gl), "Gaussian switch bracket")
    need(u < pure < quo(r + gl, r * (r + 1 + gl)) and (r != 2 or pure < Q(355769, 10**6)), "strict pure-power separation")
    G, alpha = r * u, quo(1, r + 1 + s)
    kap, g = quo(G, r + 1), 1 - quo(1, 2 * q)
    need(r * (2 * g - 1) == quo(s, 2 * q) and 1 - alpha == G and g * (1 + (r - 1) * alpha) == G
         and kap <= alpha <= 2 * kap and alpha < Q(1, 2) < G and (r - 1) * alpha <= 2 * r * kap, "outer scales")
    short, long_ = (d, a, b), (L, A, B)
    rho, packing = poisson_kernel_test(H, p, kappa, e, short, long_, upper, len_mode="range36")
    lines, slack = poisson_truncation_test(e, gamma, C, c, quo(p * d, L), D, cut=cut)
    leaves, level, spec, tail = poisson_spec_test(rho, p, gamma, C, c, short, long_, upper, H)
    return str(r), s, q, p, u, pure, m, bell, cost, budget, packing, lines, slack, leaves, level, spec, tail


def verify(cert_path=None):
    data = load_strict_json(cert_path or DEFAULT_CERT)
    need(type(data) is dict and set(data) == {"theorem", "cases"}
         and data["theorem"] == "S33_EXACT_P2_BINARY_OUTER", "document")
    rows = data["cases"]
    need(type(rows) is list and [r["r"] for r in rows] == ["2", "3/2", "3"], "required cases")
    summary = []
    for t in rows:
        r, s, q, p, u, pure, m, bell, cost, budget, _, _, _, leaves, _, _, _ = check(t)
        summary.append({"r": r, "s": str(s), "u": str(u), "pure": str(pure), "m": m, "bell": bell,
                        "cost_ceil_1e12": -decimal_floor(-cost), "budget_floor_1e12": decimal_floor(budget),
                        "freq_leaves": leaves})
    changes = [
        ("r", "7", "radius and Hurst domain"), ("H", "1/10", "radius and Hurst domain"),
        ("s", "1/2", "word exponent"), ("q", "1", "critical moment"), ("p", "9/10", "point exponent"),
        ("e", "1/5", "positive data"), ("tau", "1/5", "insertion budget"), ("m", 10, "integer Holder moment"),
        ("D", "35", "size-bias leakage"), ("eta", "1/10000", "insertion budget"), ("u", "7/20", "rooted exponent"),
        ("gauss_lo", ".49", "Gaussian switch bracket"), ("pure", "35577/100000", "strict pure-power separation"),
        ("kappa", "1/2", "residual angle"), ("K_upper", "19/5", "kernel upper bound"),
        ("b", "6/5", "private kernel"), ("B", "1", "one-arm kernel minorant"),
        ("c", "1/10", "truncation threshold"), ("gamma", "1/5", "large-score curvature"),
        ("c", "1/1000", "frequency enclosure"),
    ]
    t0 = rows[0]
    negs = run_negative_controls([(k, r, lambda k=k, v=v: check({**t0, k: v})) for k, v, r in changes])
    return {"module": "07_f4_u33_binary_outer_l2_03556", "cases": summary, "negative_controls": len(negs)}


if __name__ == "__main__":
    run_cli(verify)
