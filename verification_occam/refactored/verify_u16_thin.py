#!/usr/bin/env python3
"""Refactored thin verifier for 10_f1_u16_valley_ceiling_05804 (U16 valley ceiling)."""
from collections import Counter
from copy import deepcopy
from functools import lru_cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from gf1_exact_kernel import (
    Q, V3_MODULES, audit_python_source, exact_match, load_strict_json, need,
    quo, run_cli, run_negative_controls,
)

DEFAULT_CERT = V3_MODULES.joinpath("10_f1_u16_valley_ceiling_05804", "RESULT.json")
Q_EXP = Q(1250, 1049)
S_EXP = 2 * (Q_EXP - 1)
A_EXP = Q(7, 4) - Q_EXP
UNIT = 1 << 18


def bit(mask, j): return (mask >> j) & 1
def peak(mask, i): return bit(mask, i - 1) and not bit(mask, i)
def trough(mask, i): return not bit(mask, i - 1) and bit(mask, i)


@lru_cache(None)
def children(n, m, i):
    need(peak(m, i), "entry not peak")
    w, out = m ^ (3 << (i - 1)), []
    for sign in (-1, 1):
        j = i + sign
        while 1 <= j <= n and not peak(w, j):
            j += sign
        out.append((w, j) if 1 <= j <= n else None)
    return tuple(out)


def parents(n, m, i):
    out = []
    for sign in (-1, 1):
        j = i + sign
        while 1 <= j <= n and not trough(m, j):
            j += sign
        if 1 <= j <= n:
            out.append((m ^ (3 << (j - 1)), j))
    return tuple(out)


@lru_cache(None)
def suffix(n, m, i, center, side):
    return quo(sum((Q(1) if kid is None else
                    suffix(n, *kid, center, side) if side * (kid[1] - center) > 0 else Q(0)
                    for kid in children(n, m, i)), Q(0)), 2)


def outbits(n, m, i, side):
    return (tuple(bit(m, j) for j in range(i + 1, n + 1)) if side == 1 else
            tuple(1 - bit(m, j) for j in range(i - 2, -1, -1)))


def surv(bits):
    counts = {1: 1}
    for x in bits:
        nxt = Counter()
        for k, w in counts.items():
            for y in (0, 1):
                if k + x - y > 0:
                    nxt[k + x - y] += w
        counts = nxt
    return Q(sum(counts.values()), 1 << len(bits))


@lru_cache(None)
def moment_bracket(f):
    if f in (0, 1):
        t = int(f) * UNIT
        return (t, t)
    num = (UNIT ** Q_EXP.denominator) * (f.numerator ** Q_EXP.numerator)
    den = f.denominator ** Q_EXP.numerator
    lo, hi = 0, UNIT
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (mid ** Q_EXP.denominator) * den <= num:
            lo = mid
        else:
            hi = mid
    return (lo, lo if (lo ** Q_EXP.denominator) * den == num else lo + 1)


@lru_cache(None)
def sums(n, m, i):
    f = suffix(n, m, i, i, 1) * suffix(n, m, i, i, -1)
    vals = [Q(v, UNIT) for v in moment_bracket(f)] + [Q(1)]
    for kid in children(n, m, i):
        if kid:
            for j, v in enumerate(sums(n, *kid)):
                vals[j] += quo(v, 2)
    return tuple(vals)


def bridge_ok(n, m, excursion):
    h = 0
    for j in range(n + 1):
        h += 2 * bit(m, j) - 1
        if excursion and h < 0:
            return False
    return h == 0


@lru_cache(None)
def levy(bits):
    if not bits:
        return Q(1)
    run = 1
    while run < len(bits) and bits[run] == bits[0]:
        run += 1
    val = Q(1, 2 * len(bits)) if run == len(bits) else Q(0)
    return val + sum((Q(1, 2 * j * (j + 1)) * levy(bits[j:])
                      for j in range(1, min(run, len(bits) - 1) + 1)), Q(0))


def decimal_bracket(lo, hi):
    sc = 10**6
    return [(lo.numerator * sc) // lo.denominator, -((-hi.numerator * sc) // hi.denominator)]


def joint_example():
    n, c = 5, 3
    weight, green = Counter(), {}
    for m in range(1 << (n + 1)):
        for i in range(1, n + 1):
            if peak(m, i):
                w = Q(int(i == c), 1 << (n - 1)) + weight[m, i]
                weight[m, i] = w
                green[m, i] = Q(int(i == c)) + sum((quo(green[p], 2) for p in parents(n, m, i)), Q(0))
                need(w * (1 << (n - 1)) == green[m, i], "Green mass mismatch")
                for ch in children(n, m, i):
                    if ch:
                        weight[ch] += quo(w, 2)
    m0 = a = b0 = ab = Q(0)
    for (m, i), w in weight.items():
        if i != c:
            continue
        p, mn = suffix(n, m, i, i, 1), suffix(n, m, i, i, -1)
        m0 += w; a += w * p; b0 += w * mn; ab += w * p * mn
    cov = quo(ab, m0) - quo(a * b0, m0 * m0)
    need(cov != 0, "unexpected independent arrival law")
    return {
        "n": n, "start": c, "condition_position": c, "expected_visits": str(m0),
        "E_p_plus": str(quo(a, m0)), "E_p_minus": str(quo(b0, m0)),
        "E_product": str(quo(ab, m0)), "covariance": str(cov),
    }


def compute_result():
    need(1 - quo(Q(1, 2), Q_EXP) == Q(1451, 2500) and S_EXP == Q(402, 1049), "threshold")
    need(2 * A_EXP == Q(3, 2) - S_EXP and Q(1, 2) < A_EXP < Q(3, 5), "exponent algebra")
    results = {}
    for n in (3, 5, 7, 9, 11, 13):
        c, mix, maxhi, maxlo, nstates = (n + 1) // 2, {}, Q(0), Q(0), 0
        for m in range(1 << (n + 1)):
            for i in range(1, n + 1):
                if not peak(m, i):
                    continue
                nstates += 1
                kids = children(n, m, i)
                for side in (-1, 1):
                    pred = Q(1) if kids[(1 - side) // 2] is None else quo(surv(outbits(n, m, i, side)), 2)
                    need(pred == suffix(n, m, i, i, side), f"wrong directional law n={n}")
                for kid in kids:
                    if kid:
                        need((m, i) in parents(n, *kid), "missing time-reversed edge")
                for prev in parents(n, m, i):
                    need((m, i) in children(n, *prev), "spurious time-reversed edge")
                lo, hi, _ = sums(n, m, i)
                maxhi, maxlo = max(maxhi, hi), max(maxlo, lo)
                if i != c:
                    continue
                left, right = outbits(n, m, i, -1), outbits(n, m, i, 1)
                weights = {
                    "fair": Q(1, 1 << (n - 1)),
                    "simple_bridge": Q(int(bridge_ok(n, m, False))),
                    "nonnegative_bridge": Q(int(bridge_ok(n, m, True))),
                    "levy_jump_embedding": levy(left) * levy(right),
                }
                if n == 5:
                    weights["fgn_two_signs"] = (Q(1, 3 if left[0] == left[1] else 6)
                                                * Q(1, 3 if right[0] == right[1] else 6))
                for name, w in weights.items():
                    row = mix.setdefault(name, [Q(0), Q(0), Q(0)])
                    row[0] += w * lo; row[1] += w * hi; row[2] += w
        need(nstates == n * (1 << (n - 1)), "incorrect state count")
        need(maxhi ** S_EXP.denominator < n ** S_EXP.numerator, "some finite profile not excluded")
        rows = {}
        for name, (lo, hi, total) in mix.items():
            need(total > 0, "empty mixture")
            if name not in ("simple_bridge", "nonnegative_bridge"):
                need(total == 1, "not normalized")
            rows[name] = decimal_bracket(quo(lo, total), quo(hi, total))
        results[str(n)] = {"states": nstates, "global_max_Z_micro": decimal_bracket(maxlo, maxhi), "center_Z_micro": rows}
    return {
        "schema": 1, "status": "PARTIAL_THEOREM",
        "analytic": {
            "dependency": "W17 section 8 kernel certificate as supplied",
            "public_iid": "limsup log sup_(start,deterministic cap) Z_s0(n)/log n <= 402/1049",
            "ordinary_bridge": "same rate bound, equal endpoint heights, natural exit only",
            "discrete_single_ray": "S_N(q0) <= N^(-2343/4196+o(1))",
            "all_n_threshold": "unresolved",
            "arbitrary_selected_start_or_hidden_profile": "not covered",
            "above_target_counterexample": False,
        },
        "q": str(Q_EXP), "s": str(S_EXP), "alpha": str(A_EXP), "g": str(Q(1451, 2500)),
        "unit": "integer endpoints divided by 1000000, outward rounding",
        "finite_checks": results, "normalized_arrival_example": joint_example(),
        "scope": "numerical tests are finite; the analytic result is an asymptotic upper bound for the public-iid fixed-interval construction, not an all-n nonviolation certificate",
    }


def verify(cert_path=None):
    audit_python_source(__file__)
    expect = compute_result()
    doc = load_strict_json(cert_path or DEFAULT_CERT)
    exact_match(expect, doc)
    def _tmp(fn):
        bad = deepcopy(doc); fn(bad); exact_match(expect, bad)
    negs = run_negative_controls([
        ("tamper_g", "wrong value", lambda: _tmp(lambda d: d.__setitem__("g", "1452/2500"))),
        ("tamper_bridge", "wrong value", lambda: _tmp(
            lambda d: d["finite_checks"]["5"]["center_Z_micro"]["simple_bridge"].__setitem__(
                1, d["finite_checks"]["5"]["center_Z_micro"]["simple_bridge"][1] - 1))),
        ("tamper_cov", "wrong value", lambda: _tmp(
            lambda d: d["normalized_arrival_example"].__setitem__("covariance", "0"))),
        ("tamper_status", "wrong value", lambda: _tmp(lambda d: d.__setitem__("status", "TAMPERED"))),
    ])
    total_states = sum(v["states"] for v in expect["finite_checks"].values())
    need(total_states == 67356, "total peak states")
    return {
        "module": "10_f1_u16_valley_ceiling_05804",
        "g": expect["g"],
        "peak_states": total_states,
        "negative_controls": len(negs),
    }


if __name__ == "__main__":
    run_cli(verify)
