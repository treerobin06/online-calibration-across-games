#!/usr/bin/env python3
"""Refactored thin verifier for 03_f3b_p4_k3_ub_07064 (P4 K=3 upper bound)."""
from collections import defaultdict
from copy import deepcopy
from itertools import product
from math import factorial
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path: sys.path.insert(0, str(ROOT))

from gf1_exact_kernel import (
    Q, V3_MODULES, atan_series, ceil_q, check_keys, load_strict_json, need,
    quo, rational, run_cli, run_negative_controls,
)

DEFAULT_CERT = V3_MODULES.joinpath("03_f3b_p4_k3_ub_07064", "RESULT.json")


def trigonometry(h, moments):
    x, y = Q(1, 5), Q(1, 239)
    d = quo(2 * x, 1 - x * x)
    need(d < 1, "quadrant")
    z = quo(2 * d, 1 - d * d)
    need(z > y and quo(z - y, 1 + z * y) == 1, "Machin tangent")
    lo = 16 * atan_series(x, 12).lo - 4 * atan_series(y, 5).lo
    hi = 16 * atan_series(x, 13).lo - 4 * atan_series(y, 4).lo
    bound = Q(314159, 100000)
    w = h * bound
    need(3 < bound < lo < hi < Q(22, 7) and 0 < w < h * hi < Q(3, 2), "pi/cos")
    upper = sum(quo((-1) ** j * (w ** (2 * j)), factorial(2 * j)) for j in range(7))
    need(upper > 0, "positive cosine upper bound")
    gaps = []
    for alpha, gamma in moments:
        need(min(alpha, gamma) > 1 and abs(alpha - gamma) < 1, "moment domains")
        p_l, p_r = quo(alpha, alpha + gamma - 1), quo(gamma, alpha + gamma - 1)
        s = p_l + p_r
        need(Q(1, 2) < min(p_l, p_r) <= max(p_l, p_r) < 1 and quo(1, s) + quo(1, alpha + gamma) == 1
             and quo(p_l, s - 1) == alpha and quo(p_r, s - 1) == gamma, "insertion identity")
        factor = (quo(1, p_l) - 1) * (quo(1, p_r) - 1)
        need(factor == (1 - quo(1, alpha)) * (1 - quo(1, gamma)) > upper * upper, "angle condition")
        gaps.append(((factor - upper * upper) * 10**12) // 1)
    return gaps


def endpoint_rows(h, moments, knots, r):
    (q, q2), (a, gamma), (a_alt, gamma_alt) = moments
    c = 1 - h
    need(q == q2 and gamma == 2 and 1 <= r and c * r < 1 and c < r and quo(c, r) < r
         and 2 - gamma_alt + c * (quo(1, r) - 1) > 0, "moments/summability")
    rows = {}
    for mode in (1, 2, 3):
        for aspect, d, e, g in knots[mode - 1:mode + 1]:
            need(0 < d <= 1 + aspect <= g and 0 < e <= g, "width relations")
            key = f"{aspect}@{mode}"
            for w in (5 + aspect, 6 + aspect):
                n, widths, delta = (w - 1, w - 1 - aspect), (d, e), (-1, -1 - aspect)
                runs = lambda j, sp, pw: n[1 - j] + h * n[j] + c * sp - pw * delta[j]
                exc = lambda j: [runs(1 - j, s, a) - gamma * (widths[j] + delta[1 - j])
                                 for s in (widths[1 - j], -delta[j], g - widths[j])]
                own = lambda j: [n[j] + delta[j] + runs(j, widths[j], 2 * q), *[n[j] + x for x in exc(j)]]
                labels = [runs(0, d, 2 * q), *exc(0)]
                prices = [w - g + x for x in labels]
                prices += own(0) if mode == 1 else [n[0] + delta[0] + runs(0, 1 + aspect, 2 * q)]
                prices += own(1) if mode < 3 else [n[1] + x for x in labels]
                for j in (0, 1):
                    k, s = 1 - j, widths[j]
                    prices.append(n[j] + delta[j] - s + runs(j, g + quo(delta[j] + g - s, r), 2 * q))
                    need(g + n[k] - n[j] >= -delta[j], "wide spacing")
                    for sp in (widths[k] + g - s, g + n[k] - n[j]):
                        prices.append(w - s + runs(k, sp, a))
                    prices.append(w - s + runs(k, delta[k] + g + quo(g - s, r), a_alt))
                slack = [(2 + h) * w - cost for cost in prices]
                need(len(slack) == (20 if mode == 1 else 17) and min(slack) > 0, "shape budget")
                if key in rows: need(rows[key] == slack, "mesh mismatch")
                rows[key] = slack
    edge = knots[-1][0]
    budget = 3 + h - 2 * q + edge
    rows["large"] = [budget - c * (1 + edge), budget - (1 - edge) - c * (1 + edge)]
    need(min(rows["large"]) > 0 and max(c - 1, c - 2) < 0 and 0 < h < Q(1, 2), "large aspect")
    return rows


def db(z, w, b):
    fd = lambda v: (u * (2 * r - u), 2 * u) if (r := max(Q(0), v - quo(b, 4)), u := min(r, quo(7 * b, 4))) else (0, 0)
    val, deriv = fd(z)
    return fd(w)[0] - val - deriv * (w - z)


def martingale_checks():
    tested = filtered = 0
    for x, y in product([Q(i, 16) for i in range(-16, 17)], repeat=2):
        if x == y: continue
        b = Q(1)
        while b > max(abs(x), abs(y)): b = quo(b, 2)
        need(64 * (db(x, y, b) + db(-x, -y, b)) >= (x - y) ** 2, "martingale remainder")
        tested += 1
    root, stop, live, l1, l2, r = *map(Q, ["3/16", "0", "1/4", "-1/2", "1"]), Q(3, 4)
    need(root == (1 - r) * stop + r * live and live == quo(l1 + l2, 2), "posterior law")
    for b in (Q(1), Q(1, 2), Q(1, 4), Q(1, 8)):
        e = (1 - r) * db(root, stop, b) + r * (db(root, live, b) + quo(db(live, l1, b) + db(live, l2, b), 2))
        need(e + db(Q(0), root, b) == quo(r * (db(Q(0), l1, b) + db(Q(0), l2, b)), 2) and 0 <= e <= 4 * b * r, "stopped")
    for i, j in product(range(-32, 33), repeat=2):
        if i == j: continue
        x, y = Q(i, 32), Q(j, 32)
        sg = 1 if max(x, y) >= -min(x, y) else -1
        b = Q(1)
        while b > max(abs(x), abs(y)): b = quo(b, 2)
        need(64 * db(sg * x, sg * y, b) >= (x - y) ** 2, "oriented band")
        for m in range(6):
            delta = Q(1, 2**m)
            if abs(x - y) <= delta:
                need(b < 2 * delta or sg * x >= quo(b, 2), "filter")
                filtered += 1
    return [str(tested), str(filtered)]


def _p2c(v): need(type(v) is int and v >= 1, "pos int"); return 1 << (v - 1).bit_length()


def correction_example(k0, knots):
    aspect, d, e, g = knots[1]
    power = 400
    def lift(a): v = power * a; need(v.denominator == 1, "int exp"); return v.numerator
    u, v, M = 1 << power, 1 << lift(aspect), 1 << 1600
    n, D, G = (M // u, M // (u * v)), (k0 << lift(d), k0 << lift(e)), k0 << lift(g)
    origin, p = tuple(Q(n[j] // 4, n[j]) for j in (0, 1)), tuple(Q(n[j] // 4 - 1, n[j]) for j in (0, 1))
    delta, B, Br = (Q(n[0], M), Q(n[1], M)), 1 << 80, 1 << 100
    R = Br * D[0]
    need(B**5 == Br**4 and R % _p2c(D[0]) == 0 and R < G, "row")
    b = Q(1, 2)
    W = max(Br * D[1], Q(Br * D[0] * n[1], n[0]), B * delta[1] * G)
    P = _p2c(ceil_q(max(quo(2**12 * W, b), quo(k0, delta[0]))))
    w, nxt = (origin[0] + Q(R, n[0]), origin[1]), (origin[0] + Q(R, n[0]), origin[1] - Q(P, n[1]))
    drift = -(w[0] - p[0]) * delta[0] + (w[1] - p[1]) * b
    thresh = quo(Q(8 * B * G, M) + abs(nxt[0] - p[0]), p[1] - nxt[1])
    need(1024 * b <= R * delta[1] and R <= -16 * M * drift and -M * drift < G
         and abs(nxt[0] - p[0]) > Q(5, n[0]) and 0 < thresh < quo(b, 4), "transverse")
    for s, tr in product((-1, 1), repeat=2):
        need(-M * (quo(s * b, 4) * (-s * (p[1] - nxt[1])) + tr * (nxt[0] - p[0])) > 8 * B * G, "general")
    res = [power, M.bit_length() - 1, R.bit_length() - 1, B, P.bit_length() - 1, (thresh * 2**40) // 1]
    for j in (0, 1):
        k = 1 - j; exc, fut = list(origin), list(origin); exc[j] += Q(D[j], n[j])
        sep = _p2c(ceil_q(k0 * max(D[k], quo(1, delta[j]), Q(G, D[j]))))
        fut[j] = exc[j]; fut[k] -= Q(sep, n[k])
        angle, upper = quo(D[j] * delta[k], 1024), quo(Q(4 * G, M) + abs(fut[j] - p[j]), p[k] - fut[k])
        need(0 < 2 * angle < Q(1, 4) and 0 < upper <= quo(angle, 2)
             and all(0 < min(pt) and sum(pt) + max(pt) < 1 for pt in (origin, w, nxt, p, exc, fut)), "exc")
        res += [angle, (upper * 2**256) // 1]
    power = 500; u, M = 1 << power, 1 << 2000
    n0, D0, G0 = M // u, k0 << lift(knots[0][1]), k0 << lift(knots[0][3])
    B, R = 16, 32 * D0; P = _p2c(k0 * B * G0)
    upper = quo(Q(8 * B * G0, u) + 5, P - R - 5)
    need(B**5 == (R // D0) ** 4 and R * u < G0 and P + R + 5 < n0 // 8 and P % D0 == 0 and 0 < upper <= Q(1, 4 * u), "tgt")
    return list(map(str, res + [R.bit_length() - 1, P.bit_length() - 1, (upper * u * 2**40) // 1]))


def exact_response():
    M, sides, shapes = 256, list(product((-1, 1), repeat=2)), list(product((32, 64, 128, 256), repeat=2))
    cat, patterns = list(product(shapes, sides)), []
    for n in shapes:
        neigh = [r for r in shapes if all(max(m, s) <= 2 * min(m, s) for m, s in zip(n, r))]
        axes = [[(r, None) if r[j] == 32 else (r, (r, (-1, os) if j == 0 else (os, -1)))
                 for r in neigh for os in ([0] if r[j] == 32 else ([-1, -1, 1, 1] if r[j] < 128 else []))] for j in (0, 1)]
        for (r, p), (s, w) in product(*axes):
            if all(max(x, y) <= 2 * min(x, y) for x, y in zip(r, s)):
                patterns.extend(((n, sig), p, w) for sig in sides)
    prices = {p: tuple(Q(2 if sg < 0 else 0, n) for sg, n in zip(p[1], p[0])) for p in cat}
    sign_law = lambda pr: {p: tuple(1 - 2 * pr.get(p, Q(0)) if w else Q(1) for w in prices[p]) for p in cat}
    def draw(Z):
        wt, pl, neg = defaultdict(Q), {}, {}
        for p in cat:
            d = -sum(w * z for w, z in zip(prices[p], Z[p]))
            need(-M * d < 2**16, "gen corr")
            m = M * (d + sum(quo(abs(z), n) for z, n in zip(Z[p], p[0])))
            pl[p] = min(Q(1), max(Q(0), quo(48 - m, 24)))
            for j in (0, 1): neg[p, j] = min(Q(1), max(Q(0), quo(quo(-M * Z[p][j], p[0][j]) - 2, 2)))
        for p, v, w in patterns:
            q = min(pl[p], neg[v, 0] if v else Q(1), neg[w, 1] if w else Q(1))
            if q > Q(1, 2): wt[p] += quo(q - Q(1, 2), 2)
        tot = sum(wt.values()); need(tot > 0, "no pos")
        return {p: quo(val, tot) for p, val in wt.items()}
    first, seen, ec, hist = draw(sign_law({})), defaultdict(Q), Q(0), 0
    for old, pi in first.items():
        second = draw(sign_law({old: Q(1)})); used = {**second, old: Q(1)}
        need(draw(sign_law(used)) == second, "last fp")
        for p, val in used.items(): seen[p] += pi * val
        for new, pj in second.items():
            hist += 1; phys = defaultdict(lambda: [Q(0), Q(0), Q(0)])
            for p in (old, new):
                pr = prices[p] + (1 - sum(prices[p]),)
                for j in range(3): phys[pr][j] += int(j == 2) - pr[j]
            ec += pi * pj * sum(abs(v) for bal in phys.values() for v in bal)
    need(draw(sign_law(seen)) == first, "root fp")
    return list(map(str, [len(first), hist, ec]))


def validate(doc, slow):
    check_keys(doc, "model status parameters bound checks proof verifier")
    need(doc["model"] == "simultaneous_ternary_exact_price_vector_l1"
         and doc["proof"] == "PROOFS.md" and doc["verifier"] == "verify_f3b_63p.py", "artifacts")
    p, b, c = doc["parameters"], doc["bound"], doc["checks"]
    check_keys(p, "h h0 moments K0 knots r")
    check_keys(b, "power inner_power log_power inner_log_power power_floor_1e15 strict_tier_1_margin tier_thresholds tiers_proved")
    check_keys(c, "certificates martingale_pairs off_row_example fixed_point_example")
    h, h0, k0 = [rational(p[k], True) for k in ("h", "h0", "K0")]
    moments = [tuple(rational(v, True) for v in row) for row in p["moments"]]
    knots = [tuple(rational(v, True) for v in row) for row in p["knots"]]
    r = rational(p["r"], True)
    need(len(moments) == 3 and all(len(rw) == 2 for rw in moments) and len(knots) == 4 and all(len(rw) == 4 for rw in knots)
         and knots[0][0] == 0 < knots[1][0] < knots[2][0] < knots[3][0] < 1 and 0 < h0 < h < Q(1, 2), "domains")
    need(k0 == 2**16 and quo(1 - Q(5, k0), 8) - Q(5, 512) >= Q(1, 16) and 1 - Q(5, k0) - Q(40, 512) >= Q(1, 2)
         and quo(12 + Q(5, k0), 2**12 - Q(5, k0)) < Q(1, 4) and quo(5 + Q(5, k0), k0 - 5) <= Q(1, 2048)
         and Q(13, k0 - 6) <= Q(1, 4), "geometry")
    certs = {str(arg): {"squared_angle_margin_floor_1e12": list(map(str, trigonometry(arg, moments))),
                        "shape_slacks": {k: list(map(str, v)) for k, v in endpoint_rows(arg, moments, knots, r).items()}}
             for arg in (h, h0)}
    need(certs == c["certificates"] and h == Q(4061, 10000) and h0 == Q(40609, 100000) and r == Q(5, 4), "certs")
    need(moments == [(Q(141, 100), Q(141, 100)), (Q(301, 250), Q(2)), (Q(611, 500), Q(47, 25))]
         and knots == [(0, Q(493, 500), Q(493, 500), 2), (Q(1, 5), 1, Q(163, 200), Q(183, 100)),
                       (Q(29, 50), Q(49, 40), Q(14, 25), Q(79, 50)), (Q(18, 25), Q(43, 25), Q(43, 25), Q(43, 25))], "params")
    g = 1 - quo(1, 3 + h)
    thresholds = [Q(708, 1000), Q(7, 10), Q(69, 100)]
    need((2 + h) * (1 - g) == g == rational(b["power"], True) and (10**15 * g) // 1 == rational(b["power_floor_1e15"], True)
         and (10**15 * g).denominator > 1 and quo(2 + h0, 3 + h0) == rational(b["inner_power"], True) < g
         and rational(b["inner_log_power"], True) == 8 and rational(b["log_power"], True) == 0
         and b["tier_thresholds"] == list(map(str, thresholds))
         and thresholds[0] - g == rational(b["strict_tier_1_margin"], True) > 0
         and g < Q(70641, 100000) < Q(710295, 1000000)
         and ["yes" if g < v else "no" for v in thresholds] == b["tiers_proved"]
         and doc["status"] == "proved_tier_1", "bound")
    need(c["off_row_example"] == correction_example(k0.numerator, knots), "off-row")
    if slow:
        need(c["martingale_pairs"] == martingale_checks() and c["fixed_point_example"] == exact_response(), "slow")
    return g


def verify(cert_path=None):
    doc = load_strict_json(cert_path or DEFAULT_CERT, quoted_only=True)
    g = validate(doc, True)
    spec = [
        (("parameters", "h"), "1/3"), (("parameters", "moments", 0, 1), "13/10"),
        (("parameters", "moments", 1, 0), "119/100"), (("parameters", "moments", 2, 1), "19/10"),
        (("parameters", "h0"), "4061/10000"), (("bound", "inner_power"), "7/10"),
        (("parameters", "knots", 0, 1), "4/3"), (("parameters", "r"), "1"), (("parameters", "K0"), "16"),
        (("bound", "power"), "699/1000"), (("bound", "strict_tier_1_margin"), "1/5000"),
        (("bound", "tiers_proved", 1), "yes"),
        (("checks", "certificates", "4061/10000", "shape_slacks", "0@1", 3), "1/9999"),
        (("checks", "certificates", "40609/100000", "shape_slacks", "18/25@3", 4), "0"),
        (("checks", "certificates", "4061/10000", "squared_angle_margin_floor_1e12", 0), "0"),
        (("checks", "off_row_example", 3), "5"), (("checks", "fixed_point_example", 1), "320"),
        (("checks", "martingale_pairs", 0), "1055"),
    ]
    def _mk(p, w):
        def _run():
            cp = deepcopy(doc); node = cp
            for k in p[:-1]: node = node[k]
            need(node[p[-1]] != w, "inactive"); node[p[-1]] = w
            validate(cp, p[1] in ("fixed_point_example", "martingale_pairs"))
        return _run
    negs = run_negative_controls([(repr(p), None, _mk(p, w)) for p, w in spec])
    cnt = sum(len(row) for tbl in doc["checks"]["certificates"].values() for row in tbl["shape_slacks"].values())
    need(cnt == 220, "endpoint count")
    return {"module": "03_f3b_p4_k3_ub_07064", "power": str(g), "endpoint_margins": cnt, "negative_controls": len(negs)}


if __name__ == "__main__":
    run_cli(verify)
