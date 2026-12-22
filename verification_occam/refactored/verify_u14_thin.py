#!/usr/bin/env python3
"""Refactored thin verifier for 08_f4_u14_k3_r32_lb_05105 (U14 K=3 r=3/2 LB)."""
from collections import defaultdict
from itertools import product
from math import comb
from pathlib import Path
import copy, sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path: sys.path.insert(0, str(ROOT))

from gf1_exact_kernel import (
    Q, V3_MODULES, audit_python_source, floor_q, load_strict_json, need, quo,
    run_cli, run_negative_controls,
)

DEFAULT_CERT = V3_MODULES.joinpath("08_f4_u14_k3_r32_lb_05105", "RESULT.json")


def numeric_cert():
    rows, r = [], Q(3, 2); delta = quo(1, r) - Q(1, 2)
    for a in (1, 2, 7):
        k = floor_q(quo(1 + quo(a, 2 - r), r * delta)) + 1; m = 2**k
        A, t = a + Q(k, m), Q(1, m); b = 2 + quo(2 * (A - t), 2 - r)
        cap = quo(quo(b, 2) + quo(A - t, r), A + b)
        old = Q(1, 2) + quo(delta * a, a + 2 + quo(2 * a, 2 - r)); att = quo(old + cap, 2)
        need(cap > att > old, "mixed grid strict")
        rows.append({"K": a + 3, "k": k, "old": str(old), "limit_lower": str(cap),
                     "attained": str(att), "limit_increment": str(cap - old)})
    m, l = 65536, 6704; N = comb(m, l); n, P = N.bit_length() - 1, N << (m - l)
    B = (2 * m + 2) * P; k = (8 * B + 8).bit_length(); h, j = 3 * k, 3 * n - 2 * l
    g = Q(3 * h + 2 * j, 3 * (3 * (n + 1) + 2 * h))
    need(2**n < N < 2 ** (n + 1) and (2**k) > 8 * B + 8 and 2 * (3 * (n + 1) - 2 * l) <= h
         and g > Q(51, 100) > Q(270661, 535731), "K3 crossing")
    g1, c1, c = Q(64821, 100000), 2 - 3 * Q(561, 1000), Q(5, 3) - 3 * Q(511, 1000)
    need(quo(Q(2, 3), c1) == Q(2000, 951) and quo(Q(122, 1000), c1) == Q(122, 317)
         and 1000**951 < 233**951 * 2**2000 and 1000**317 < 767**317 * 2**122
         and quo(Q(4, 9), c) == Q(4000, 1203) and quo(Q(11, 500), c) == Q(66, 401)
         and 10**1203 < 2**4000 and 10**401 < 9**401 * 2**66
         and 2 - 3 * Q(3, 5) == 2 * Q(3, 5) - 1 and Q(2, 3) > 2 * Q(3, 5) - 1 and g1 > Q(3, 5), "ceilings")
    return {"m": m, "l": l, "floor_log2_N": n, "digit_base_log2": k, "log2_H": h, "log2_J_strict_lower": j,
            "attained_k3_r32": str(g), "target_k3_r32": "51/100", "r32_padded_cap_strict": "511/1000",
            "r1_padded_cap_strict": "561/1000", "r1_previous": "64821/100000", "r1_new_record": None, "mixed_grid": rows}


def scalar_shapes(m, l):
    if l in (0, m): return 1, [(0,)]
    c, cent = scalar_shapes(m - 1, l - 1); f, flank = scalar_shapes(m - 1, l); n = comb(m, l)
    return c + 2 * f + 2 * n, [tuple(x + f + n for x in C) + tuple(x + (f + 2 * n + c if hi else 0) for x in A)
                               for C, A in product(cent, flank) for hi in (False, True)]


def guards(boards, floors_):
    n, counts, pairs = len(boards[0]), defaultdict(lambda: [0, 0, 0, 0]), 0
    for b in boards:
        need(len(set(b)) == n, "distinct centers")
        for t, v in enumerate(b):
            need(sum(v) == 0, "tangent"); row = counts[b[:t + 1]]; row[0] += 1
            for i in range(3): row[i + 1] += int(all(w[i] >= v[i] + 1 for w in b[t + 1:]))
            pairs += 3 * (n - 1 - t)
    for row in counts.values():
        for i, fl in enumerate(floors_): need(Q(row[i + 1], row[0]) >= fl, "guard")
    return len(boards), len(counts), pairs


def finite_stats():
    def vecs(xs, anc):
        return tuple(tuple((t, x, -t - x)[(j - anc) % 3] for j in range(3)) for t, x in enumerate(xs))
    sums, cases = [0, 0, 0], 0
    for m in range(2, 6):
        for l in range(1, m):
            V, rows = scalar_shapes(m, l); N = comb(m, l)
            need(V <= (2 * m + 1) * N * (2 ** (m - l)) and len(rows) == 2 ** (N - 1), "shape bounds")
            for anc in range(3):
                fl = [Q(1, 2**l)] * 3; fl[anc] = Q(1)
                sums = [x + y for x, y in zip(sums, guards([vecs(r, anc) for r in rows], fl))]; cases += 1
    _, rows = scalar_shapes(2, 1); base = 2 ** ((8 * 24 + 8).bit_length())
    def macro(a):
        if a == 3: return [((0, 0, 0),)]
        kids = macro(a + 1)
        return [tuple(tuple(base ** (2 - a) * vv + ww for vv, ww in zip(v, w))
                      for v, ch in zip(vecs(row, a), chs) for w in ch)
                for row in rows for chs in product(kids, repeat=2)]
    ms = guards(macro(0), [Q(1, 4)] * 3)
    qs = recs = 0
    def mids(bits):
        lo, hi, out = 1, 7, []
        for bit in bits:
            j = (lo + hi) // 2; out.append(j); lo, hi = (j + 1, hi) if bit else (lo, j - 1)
        return out
    for bits in product((0, 1), repeat=12):
        rv, subs = mids(bits[:3]), [bits[(j + 1) * 3:(j + 2) * 3] for j in range(3)]
        time = [8 * rv[j] + xx for j in range(3) for xx in mids(subs[j])]
        need(len(set(time)) == 9, "leaves")
        for t, z in enumerate(time):
            i, j = divmod(t, 3)
            for sd in (0, 1):
                if bits[i] == sd and subs[i][j] == sd:
                    need(all((w > z) if sd else (w < z) for w in time[t + 1:]), "side"); qs += 1
            recs += 1
    need(Q(qs, 2 * recs) == Q(1, 4), "pooled guard")
    v, grid, sc = [Q(1), -Q(2), Q(0), Q(1)], [1, 0, 0, -1], [0, 1, 0, -1]
    dq = [Q(1, 100), Q(1, 100), -Q(3, 100), Q(1, 100)]
    dot = lambda x, y: sum(a * b for a, b in zip(x, y))
    need(sum(dq) == sum(v) == dot(v, dq) == dot(v, grid) == 0 and dot(v, sc) != 0, "orth")
    for u, s in product(range(-3, 4), repeat=2):
        need(dot(v, [q + Q(u, 100) * g + Q(s, 100) * b for q, g, b in zip(dq, grid, sc)]) == Q(s, 100) * dot(v, sc), "drift")
    return {"single_cases": cases, "single_realizations": sums[0], "single_prefixes": sums[1],
            "single_order_checks": sums[2], "macro_realizations": ms[0], "macro_prefixes": ms[1],
            "macro_order_checks": ms[2],
            "mixed_grid": {"geometry_realizations": 2**12, "ordinal_records": recs, "guarded_sides": qs, "projected_drifts": 49}}


def verify(cert_path=None):
    audit_python_source(__file__)
    rec, cert, stats = load_strict_json(cert_path or DEFAULT_CERT), numeric_cert(), finite_stats()
    def chk(d):
        need(d["certificate"] == cert, "certificate differs")
        need(d["finite_selftest"] == stats, "finite selftest differs")
        need(d["status"] == "CERTIFIED_K3_R32_GT_051_AND_STRICT_GRID_NO_R1_RECORD", "status differs")
    chk(rec)
    def tmp(fn): bad = copy.deepcopy(rec); fn(bad); chk(bad)
    negs = run_negative_controls([
        ("attained_k3_r32", "certificate differs", lambda: tmp(lambda d: d["certificate"].__setitem__("attained_k3_r32", "1/2"))),
        ("macro_prefixes", "finite selftest differs", lambda: tmp(lambda d: d["finite_selftest"].__setitem__("macro_prefixes", 0))),
        ("status", "status differs", lambda: tmp(lambda d: d.__setitem__("status", "TAMPERED"))),
    ])
    return {"module": "08_f4_u14_k3_r32_lb_05105", "attained_k3_r32": cert["attained_k3_r32"],
            "macro_realizations": stats["macro_realizations"], "negative_controls": len(negs)}


if __name__ == "__main__":
    run_cli(verify)
