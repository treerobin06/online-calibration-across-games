#!/usr/bin/env python3
"""Refactored thin verifier for 13_f4_u7_kr_closed_form_r2_nogo (U7 K,r closed-form & r=2 no-go)."""
from copy import deepcopy
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, isqrt
from pathlib import Path
import hashlib
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from gf1_exact_kernel import (
    Q, V3_MODULES, atan_series, audit_python_source, exact_match,
    load_strict_json, need, quo, run_cli, run_negative_controls,
)

MOD_DIR = V3_MODULES.joinpath("13_f4_u7_kr_closed_form_r2_nogo")
DEFAULT_CERT = MOD_DIR.joinpath("RESULT.json")
HALF = Q(1, 2)


def cubic_grid(K, r):
    a, d = K - 3, quo(1, r) - HALF
    beta = 2 + quo(2 * a, 2 - r)
    g, alt = HALF + quo(d * a, a + beta), quo(quo(a, r) + quo(beta, 2), a + beta)
    need(g == alt and quo(beta - (2 - r), r) == g * (a + beta), "grid balance")
    old = HALF + quo(d * d, quo(1, a) + quo(1, r) + d)
    need(g > old, "grid comparison")
    return str(g), str(old)


def allocation():
    m, l, r = 65536, 3072, Q(3, 2)
    N = comb(m, l); W = N * (2 ** (m - l)); J = Q(N, 2**l)
    hi, jlo, Hbits = (N - 1).bit_length(), N.bit_length() - 1 - l, (W - 1).bit_length()
    need((hi, jlo, Hbits) == (17883, 14810, 80347), "type coordinates")
    need((1 << (hi - 1)) < N < (1 << hi) and J > (1 << jlo), "strict logarithm bins")
    need(W < (1 << Hbits) and J * J < (1 << Hbits), "shell budget")
    g = quo(Hbits + quo(Q(jlo), r), hi + 2 * Hbits)
    need(Q(1178, 2355) < g < Q(51, 100), "ternary interval")
    need(25**41 < 2**200 and 100**41 < (2**6) * (91**41) and Q(1, 25) + Q(91, 100) < 1, "type ceiling")
    grid = {str(k): {"new": x, "old": y} for k in (4, 5, 10) for x, y in [cubic_grid(k, r)]}
    for rr in (Q(11, 10), Q(7, 5), r, Q(19, 10)):
        delta = quo(1, rr) - HALF; k = int(quo(1, delta)) + 1
        newH = k + 2 * (2**k) + quo(2 * (k - rr), 2 - rr)
        oldH = k + quo(2 * rr * (2**k), 2 - rr) + quo(2 * (k - rr), 2 - rr)
        need(0 < k * delta - 1 and newH < oldH, "median improves")
        for K in (4, 5, 10):
            cubic_grid(K, rr)
        if rr == r:
            for di in (Q(1, 2), Q(1, 3), Q(2, 3)):
                for n in (1, 2, 4, 8, 16, 27):
                    if n * di * di <= 1:
                        need(n**4 * di * di <= n**3, "small occupancy")
                    else:
                        need(n * n <= di * di * n**3, "large occupancy")
    return {
        "m": m, "ell": l, "log2_N_upper": hi, "log2_J_lower": jlo, "log2_H": Hbits,
        "attained_lower": str(g), "old_lower": "1178/2355",
        "padded_type_ceiling_test": "51/100", "grid_r_3_2": grid,
    }


def finite_guard():
    def build(m, l, nextid):
        if not (0 < l < m):
            return [(lambda signs: 0, ())], 1
        a, wa = build(m - 1, l - 1, nextid); b, wb = build(m - 1, l, nextid)
        k = len(nextid); nextid.append(k)
        A = [(lambda s, f=f, wb=wb: f(s) + wb, ids + (k,)) for f, ids in a]
        B = [(lambda s, f=f, k=k, wa=wa, wb=wb: f(s) + (0 if s[k] < 0 else wa + wb), ids) for f, ids in b]
        return A + B, wa + 2 * wb
    for m, l in ((3, 1), (3, 2), (4, 2)):
        ids = []; nodes, w = build(m, l, ids)
        need(len(nodes) == comb(m, l) and w <= comb(m, l) * (2 ** (m - l)), "size recurrence")
        for signs in product((-1, 1), repeat=len(ids)):
            pos = tuple(f(signs) for f, _ in nodes)
            need(len(set(pos)) == len(pos), "distinct positions")
            for j, (_, keys) in enumerate(nodes):
                need(len(keys) <= l, "guard length")
                for side in (-1, 1):
                    if all(signs[t] == side for t in keys):
                        need(all(side * (z - pos[j]) > 0 for z in pos[j + 1:]), "guard side")


def profile(s, t, w, u, v):
    buckets = [{} for _ in range(4)]
    for a, b, c in product((-1, 1), repeat=3):
        P = HALF * Q(u if a == b else 8 - u, 8) * Q(v if b == c else 8 - v, 8)
        z = (0, s * a, s * a + t * b, s * a + t * b + w * c)
        for j in range(4):
            k = z[:j + 1]; rec = buckets[j].setdefault(k, [Q(0), Q(0), Q(0)]); rec[0] += P
            if all(x > k[-1] for x in z[j + 1:]): rec[1] += P
            if all(x < k[-1] for x in z[j + 1:]): rec[2] += P
    out = []
    for grp in buckets:
        need(sum(x[0] for x in grp.values()) == 1, "prefix probabilities")
        for prefix, (reach, plus, minus) in grp.items():
            need(grp[tuple(-j for j in prefix)] == [reach, minus, plus], "prefix reflection")
        out.append((len({k[-1] for k in grp}), min(quo(min(p, m), r) for r, p, m in grp.values())))
    return tuple(out)


@lru_cache(None)
def upperweight(n, c):
    a = Q(1, n**13) * (c**350)
    if not a:
        return Q(0)
    S, lo, hi = 10**10, 0, 10**10
    while hi - lo > 1:
        z = (lo + hi) // 2
        if (z**100) * a.denominator >= (S**100) * a.numerator: hi = z
        else: lo = z
    need(Q(lo, S) ** 100 < a <= Q(hi, S) ** 100, "outward root")
    return Q(hi, S)


def binary():
    g = Q(33953, 100000); E = Q(3, 2) - 4 * g; A, B = quo(3 * g - 1, E), quo(1, 2 * E)
    pa, pb = Q(9131, 10000), Q(8692, 100000)
    need((pa ** A.denominator) * (2 ** A.numerator) < 1
         and (pb ** B.denominator) * (2 ** B.numerator) < 1 and pa + pb > 1, "binary root lower sign")
    need(A > Q(13, 100) and B > Q(7, 2), "pressure relaxation")
    pp = {profile(*h, *z) for h in product(range(1, 6), repeat=3) for z in product((2, 4, 6), repeat=2)}
    equality = ((1, HALF), (2, HALF), (4, HALF), (8, Q(1)))
    need(equality in pp, "missing graft")
    maximum, attainer = max((sum(upperweight(n, c) for n, c in p), p) for p in pp - {equality})
    need(maximum == Q(2434019303, 2500000000) < 1 and len(pp) == 175, "four-date cap")
    return {
        "walks": 5**3 * 3**2, "profiles": len(pp), "equality_profiles": 1,
        "other_profiles_upper": str(maximum),
        "relaxed_max_profile": [[n, str(c)] for n, c in attainer],
        "new_game_bound": False,
    }


def tangent():
    def sin_sum(x, n):
        term = y = x
        for k in range(1, n):
            term = quo(-term * x * x, (2 * k) * (2 * k + 1)); y += term
        return y
    pl = 16 * atan_series(Q(1, 5), 10).lo - 4 * atan_series(Q(1, 239), 9).lo
    pu = 16 * atan_series(Q(1, 5), 9).lo - 4 * atan_series(Q(1, 239), 10).lo
    s0, s1 = Q(4666819, 10**7), Q(4666820, 10**7)
    need(sin_sum(pl * (HALF - s0), 4) > quo(s0, 4 + s0)
         and sin_sum(pu * (HALF - s1), 5) < quo(s1, 4 + s1), "cosine root enclosure")
    q, sq, slope = 1 + quo(s1, 4), Q(1112, 1000), Q(255, 1000)
    need(q < Q(1117, 1000) and sq * sq > 2 * q - 1 and pu < Q(22, 7) and slope * Q(22, 7) * q * sq < 1, "tangent slope")
    qlo = Q(12205, 10000)
    s26 = Q(9802023574641397, 22173500000000000); q26 = 1 + quo(s26, 2)
    qfound, hfound = Q("1.221030157951"), Q(".44206031590142") - Q(".000000042")
    need(q26 > qlo and qfound - Q(".0005") > qlo and min(s26, hfound) > Q(".4420"), "transport interval")
    need(s1 - slope * (qlo - Q("1.117")) < Q(".441"), "tangent clearance")
    u0, u1 = quo(2 + s0, 2 * (3 + s0)), quo(2 + s1, 2 * (3 + s1))
    need(Q(3557698, 10**7) < u0 < u1 < Q(3557699, 10**7), "binary upper interval")
    return {
        "s2_lower": str(s0), "s2_upper": str(s1), "w26_moment_low": str(qlo),
        "tangent_height_upper": "441/1000", "w26_height_lower": "221/500", "interpolation_improvement": False,
    }


def geometry():
    return sorted({a for x in [(1, 1, 1), (1, 2, 2), (2, 2, 3), (1, 1, 2),
                               (1, 1, 3), (2, 3, 4), (1, 2, 3), (1, 2, 4)] for a in permutations(x)})


@lru_cache(None)
def nw(n):
    S, lo, hi = 10**8, -1, 10**8
    while hi - lo > 1:
        z = (lo + hi) // 2
        if (z**1000) * (n**131) >= S**1000: hi = z
        else: lo = z
    return Q(hi, S)


@lru_cache(None)
def cw(c):
    if not c:
        return Q(0)
    S = 10**8
    return Q(987, 1000) * (c**3) * Q(isqrt((S * S * c.numerator) // c.denominator) + 1, S)


def cp(a, b, c, p, u, v):
    return HALF * (p * (u + (1 - u) * (a + b > c)) + (1 - p) * (a > b) * (v * (a > b + c) + (1 - v) * (a + c > b)))


def maxmiddle(P, u, v, large):
    l, h = P
    if not large: return min(h, 1 - l, HALF)
    if u + v == 0: return Q(0)
    k = min(h, max(l, quo(v, u + v)))
    return min(u * k, v * (1 - k))


def interior_walks():
    stats, maxnumeric = [0, 0, 0, 0, 0], Q(0)
    for a, b, c in geometry():
        paths = list(product((-1, 1), repeat=3))
        ns = (1, 2, len({a * i + b * j for i, j, k in paths}), len({a * i + b * j + c * k for i, j, k in paths}))
        Box = ((Q(0), Q(1)), (Q(0), Q(1)), (Q(0), Q(1)))
        stats[0] += 1
        def walk(box, depth):
            nonlocal maxnumeric
            stats[4] = max(stats[4], depth)
            P, U, V = box
            ca = max(cp(a, b, c, p, u, v) for p, u, v in product(P, U, V))
            cb = maxmiddle(P, U[1], V[1], c >= b)
            cc = min(HALF, U[1], 1 - U[0], V[1], 1 - V[0])
            cs = (ca, cb, cc)
            slots = [ns[k] for k in range(3) if cs[k] > 0]
            if all(n >= 2**i for i, n in enumerate(slots)) and ns[3] >= 2 ** len(slots):
                stats[1] += 1; return
            val = nw(ns[3]) + sum(cw(t) * nw(n) for t, n in zip(cs, ns))
            if val < 1:
                maxnumeric = max(maxnumeric, val); stats[2] += 1; return
            need(depth < 27, "unresolved box")
            idx = max(range(3), key=lambda i: box[i][1] - box[i][0])
            z, h = box[idx]; mid = quo(z + h, 2)
            need(z != mid, "degenerate point")
            stats[3] += 1
            walk(box[:idx] + ((z, mid),) + box[idx + 1:], depth + 1)
            walk(box[:idx] + ((mid, h),) + box[idx + 1:], depth + 1)
        walk(Box, 0)
    return stats, maxnumeric


def symbolic(terms):
    pairs = []
    for n, c in terms:
        if c:
            if c.numerator != 1 or c.denominator & (c.denominator - 1):
                return False
            pairs.append((n.bit_length() - 1, c.denominator.bit_length() - 1))
    d = max(a + b for a, b in pairs); coeff = [0] * (d + 1)
    for a, b in pairs:
        for i in range(d - a - b + 1):
            coeff[a + i] += comb(d - a - b, i)
    return all(k <= comb(d, j) for j, k in enumerate(coeff))


def boundary():
    stats, mx, pp = [0, 0, 0], Q(0), set()
    for a, b, c in geometry():
        pos = [(0, a, a + b, a + b + c), (0, a, a + b, a + b - c),
               (0, a, a - b, a - b - c), (0, a, a - b, a - b + c)]
        for num in (1, 2, 3):
            for supp in combinations(range(4), num):
                ns = [len({side * pos[t][j] for t in supp for side in (-1, 1)}) for j in range(4)]
                for I, J in [(i, i) for i in supp] + list(combinations(supp, 2)):
                    x = [Q((I == i) + (J == i), 2) for i in range(4)]
                    ca = quo(sum((x[k] for k in range(4) if min(pos[k][1:]) > 0), Q(0)), 2)
                    cb = min(sum(x[k] for k in range(4) if min(pos[k][2:]) > a),
                             sum(x[k] for k in range(4) if max(pos[k][2:]) < a))
                    cc = min(x[supp[0]], x[supp[1]]) if supp in ((0, 1), (2, 3)) else Q(0)
                    pp.add(tuple(zip(ns, (ca, cb, cc, Q(1)))))
    for pf in pp:
        stats[0] += 1
        if symbolic(pf):
            stats[1] += 1; continue
        val = nw(pf[-1][0]) + sum(cw(t) * nw(n) for n, t in pf[:-1])
        need(val < 1, "boundary pressure")
        stats[2] += 1; mx = max(mx, val)
    return stats, mx


def continuous_walks():
    g = Q(33953, 100000); e = Q(3, 2) - 4 * g
    need(quo(3 * g - 1, e) > Q(131, 1000) and quo(1, 2 * e) > Q(88, 25)
         and Q(987, 1000) ** 50 > HALF, "continuum pressure relaxation")
    for n in range(1, 9):
        need((nw(n) ** 1000) * (n**131) >= 1, "upper site weight")
    stats, mx = interior_walks(); b, bmx = boundary()
    need(stats == [31, 12, 161, 142, 6]
         and mx == Q(20465431678768910952631, 20480000000000000000000) < 1, "continuum interior cover")
    need(b == [53, 53, 0] and bmx == 0, "degenerate symbolic coverage")
    return {
        "weak_order_triangle_types": 31, "interior_symbolic_leaves": 12,
        "interior_numeric_leaves": 161, "interior_splits": 142,
        "maximum_split_depth": 6, "largest_numeric_upper": str(mx),
        "boundary_profiles_symbolic": 53,
        "scope": "all positive fixed step lengths and reflection-symmetric joint sign laws; separate ordinal slot accounting",
    }


def adaptive_ledger():
    mu = (Q(1, 4), Q(1, 4), HALF, Q(0))
    prices = (mu, (Q(1, 3), Q(1, 3), Q(1, 3), Q(0)), (HALF, Q(1, 8), Q(1, 8), Q(1, 4)))
    vs, vari = [], []
    for q in prices:
        d = tuple(mu[i] - q[i] for i in range(3))
        z = (d[1] - d[2], d[2] - d[0], d[0] - d[1], Q(0)) if len(set(d)) > 1 else (Q(1), Q(-1), Q(0), Q(0))
        h = sum(mu[i] * z[i] for i in range(4))
        need(sum((mu[i] - q[i]) * z[i] for i in range(4)) == 0, "adaptive contrast")
        vs.append(z); vari.append(sum(mu[i] * ((z[i] - h) ** 2) for i in range(4)))
    L = R = mass = Q(0)
    for outcomes in product(range(3), repeat=5):
        wt, qvec, V, hist = Q(1), [Q(0)] * 3, Q(0), 0
        for t, y in enumerate(outcomes):
            j = (hist + t) % 3
            qvec[j] += vs[j][y] - sum(vs[j][i] * prices[j][i] for i in range(4))
            V += vari[j]; wt *= mu[y]; hist = 2 * hist + y
        L += wt * sum(z * z for z in qvec); R += wt * V; mass += wt
    need(mass == 1 and L == R and R > 0, "adaptive Hilbert energy")
    return {"paths": 3**5, "expected_projection_energy": str(R)}


def compute_result(base_dir):
    finite_guard()
    dig = lambda nm: hashlib.sha256(base_dir.joinpath(nm).read_bytes()).hexdigest()
    return {
        "status": "completed",
        "scope": "oblivious multiclass lower improved; binary tested classes did not improve",
        "multiclass": allocation(), "binary_correlated": binary(), "binary_transport": tangent(),
        "binary_continuous_walks": continuous_walks(), "finite_adaptive_energy": adaptive_ledger(),
        "files_sha256": {k: dig(k) for k in ("PROOFS.md", "scout_search.py", "verify_s7.py", "test_s7.py")},
    }


def verify(cert_path=None):
    audit_python_source(__file__)
    p = Path(cert_path) if cert_path else DEFAULT_CERT
    actual = load_strict_json(p)
    expected = compute_result(p.parent)
    exact_match(expected, actual)
    def _tmp(fn):
        bad = deepcopy(actual); fn(bad); exact_match(expected, bad)
    negs = run_negative_controls([
        ("tamper_k3_lower", "wrong value", lambda: _tmp(lambda d: d["multiclass"].__setitem__("attained_lower", "1/2"))),
        ("tamper_bin_cap", "wrong value", lambda: _tmp(
            lambda d: d["binary_correlated"].__setitem__("other_profiles_upper", "1"))),
        ("tamper_splits", "wrong value", lambda: _tmp(
            lambda d: d["binary_continuous_walks"].__setitem__("interior_splits", 141))),
        ("tamper_sha", "wrong value", lambda: _tmp(lambda d: d["files_sha256"].__setitem__("PROOFS.md", "0" * 64))),
    ])
    return {
        "module": "13_f4_u7_kr_closed_form_r2_nogo",
        "k3_attained_lower": expected["multiclass"]["attained_lower"],
        "profiles": expected["binary_correlated"]["profiles"],
        "interior_splits": expected["binary_continuous_walks"]["interior_splits"],
        "negative_controls": len(negs),
    }


if __name__ == "__main__":
    run_cli(verify)
