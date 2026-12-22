#!/usr/bin/env python3
"""Refactored thin verifier for 06_f4_u32_multiclass_k4_k5_13_16 (U32 multiclass P2)."""
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
import copy, sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path: sys.path.insert(0, str(ROOT))

from gf1_exact_kernel import (
    PI, Q, V3_MODULES, audit_python_source, ceil_q, down, floor_q,
    load_strict_json, need, poisson_moment_ub, quo, run_cli,
    run_negative_controls, up,
)

DEFAULT_CERT = V3_MODULES.joinpath("06_f4_u32_multiclass_k4_k5_13_16", "RESULT.json")
NAME = "U32_P2_MULTICLASS"
GS = {3: 451790309585169, 4: 381434952285221, 5: 333333333333333, 10: 221672522513862}
S21 = 10**21
PILO, PIHI = down(PI.lo, S21), up(PI.hi, S21)


@lru_cache(None)
def rho(H):
    need(0 < H <= Q(1, 2), "H domain")
    pol = lambda z, last: sum(quo((-1) ** j * z ** (2 * j), factorial(2 * j)) for j in range(last + 1))
    return down(pol(up(H * PIHI, S21), 11), S21), up(pol(down(H * PILO, S21), 12), S21)


def pure_bound(K, s): return 1 - quo(1, K + s)
def rhs(K, s, q): return K - 2 + 2 * s + min(s, quo(1 + s, 2 * q - s))


@lru_cache(None)
def gauss_bound(K):
    lo, hi = Q(GS[K], 10**15), Q(GS[K] + 1, 10**15)
    g = lambda h: tuple(2 * quo(1, 1 - r) - rhs(K, h, quo(1, 1 - r)) for r in rho(h))
    need(g(lo)[0] > 0 and g(hi)[1] < 0, "Gaussian bracket")
    return lo, hi


def certify(row):
    keys = ("K H s delta q_declared q_inner p pstar eta charge short long a b kappa gamma C c "
            "bin_power holder osc_excess bill_excess exponent log_power pure_power gaussian_lo gaussian_hi").split()
    need(set(row) == set(keys) and all(type(v) is str for v in row.values()), "schema")
    (K, H, s, delta, qd, q, p, ps, eta, D, l, L, a, b, k, g, C, c,
     B, h, eps, err, alpha, beta, power, gl, gh) = [Q(row[key]) for key in keys]
    need(K in GS and K.denominator == 1, "class count")
    K = int(K)
    need(0 < H < s < Q(1, 2) and s == H + delta and (gl, gh) == gauss_bound(K) and s < gl, "H/Gauss")
    rl, rh = rho(H)
    need(0 < rl <= rh < k < 1 and p * (1 + k * k) <= 1, "cosine/angle")
    need(1 < q < qd and Q(1, 2) < ps < p < 1 and ps == quo(q, 2 * q - 1) and p * (1 + rl) > 1, "power")
    need(2 * qd >= rhs(K, s, qd) and 2 * q < rhs(K, s, q), "rectangle")
    t, A = 2 * q - 1 - s, K - 2 + 3 * s - 2 * q
    need(t > 0 and max(0, quo(s * t - 1, t + 1)) < A <= 1 + s and 1 - quo(1, qd) < rho(s)[0], "shape")
    need(0 < eta < 1 and D > 0 and l == L and 3 <= l <= 36 and l.denominator == 1 and a == H, "band")
    need(0 < b <= H * (1 - quo(rh, k)) and l * a > 2 and 0 < c < 1 and 0 < g < C, "profile")
    e = 1 - p
    need(B.denominator == 1 and 2 * B * H >= 6 and g <= e and 9 * D * c * c * g <= quo(e, 50), "entropy")
    need(quo(4 * C * p, 9 * (p + C * c * c)) >= g, "displacement")
    z = quo(Q(49, 64) * b * (1 - quo(2, l * a)), a * a * (quo(1, H) + quo(1, 1 - H)))
    rnear = rl * (1 - quo(PIHI * PIHI, 2 * l * l))
    gap = g - C * max((1 - c * (1 + rnear)) ** 2, (1 - c * (1 + rh)) ** 2)
    need(gap > 0 and z * gap > (1 + rh) * max(0, p * (1 + rh) - 1), "low sym freq")
    need(1 - p * (1 + quo(rh, 1 + quo(PILO * PILO, 2 * l * l))) > C and (1 - rh) * e > C, "high/anti freq")
    need(h == ceil_q(quo(1, e)) and 2 <= h <= 20, "Holder order")
    hi = int(h)
    lam_lo = quo(eta, 2 ** (ceil_q(quo(3 * (l + 1), 2)) + 1))
    need(poisson_moment_ub(eta, hi) <= 2, "Poisson raw moments")
    wt = Q(1, 2 ** floor_q(quo(7 * p * D, 5)))
    cost = sum(2 * comb(hi, j) * quo(wt**j, lam_lo ** (j - 1)) for j in range(1, hi + 1))
    need(0 < quo(2 * e * cost, L) < eps <= Q(1, 10**7) and eps < err and (2 * ps - 1) * delta > 2 * ps * eta + err, "tilt")
    cutoff = quo(2, q - 1)
    need(1 - cutoff * (q - 1) <= s and delta + cutoff * q < 50, "cutoff")
    need(alpha == pure_bound(K, s) and beta == quo(2, K + s) and alpha < power < pure_bound(K, gl), "rate")
    if K == 5: need(power < Q(13, 16) and qd == 2, "K5 crossing")
    return K


def verify(cert_path=None):
    audit_python_source(__file__)
    need(2**7 < sum(Q(5**j, factorial(j)) for j in range(13)), "exp(5)")
    need(sum(Q(2**j, factorial(j)) for j in range(11)) + 2 * Q(2**11, factorial(11)) < 8, "exp(2)")
    data = load_strict_json(cert_path or DEFAULT_CERT)
    need(type(data) is dict and set(data) == {"theorem", "witnesses"} and data["theorem"] == NAME, "theorem")
    need([certify(row) for row in data["witnesses"]] == [3, 4, 5, 10], "class list")
    tests = [
        ("H", "1"), ("s", "1/2"), ("delta", "1/10"), ("p", "1/2"), ("pstar", "2/3"), ("kappa", "1"),
        ("b", "1"), ("bin_power", "1"), ("gamma", "1/2"), ("C", "99"), ("c", "1"), ("short", "2"),
        ("long", "3"), ("holder", "1"), ("charge", "1"), ("eta", "1/4"), ("osc_excess", "1/100"),
        ("bill_excess", "1/100"), ("q_inner", "2"), ("q_declared", "3/2"), ("gaussian_lo", "1/3"),
        ("pure_power", "13/16"), ("exponent", "13/16"), ("log_power", "1/2"),
    ]
    def _mk(k, v):
        def _run():
            bad = copy.deepcopy(data["witnesses"][2]); need(bad[k] != v, "inactive"); bad[k] = v; certify(bad)
        return _run
    negs = run_negative_controls([(k, None, _mk(k, v)) for k, v in tests])
    return {"module": "06_f4_u32_multiclass_k4_k5_13_16",
            "witnesses": [(r["K"], r["s"], r["pure_power"]) for r in data["witnesses"]],
            "negative_controls": len(negs)}


if __name__ == "__main__":
    run_cli(verify)
