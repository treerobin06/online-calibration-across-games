#!/usr/bin/env python3
"""Refactored thin verifier for 15_wall_u22_p4_no_go_0700 (U22 P4 0.700 wall no-go)."""
from copy import deepcopy
from itertools import product
from math import factorial
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from gf1_exact_kernel import (
    Q, V3_MODULES, audit_python_source, ceil_q, check_keys, load_strict_json,
    need, quo, rational, run_cli, run_negative_controls,
)
from refactored.verify_p4_thin import _p2c, db, exact_response, trigonometry

DEFAULT_CERT = V3_MODULES.joinpath("15_wall_u22_p4_no_go_0700", "RESULT.json")


def endpoint_rows(h, moments, knots, priorities):
    (q, q2), (a, gamma), (a_alt, gamma_alt) = moments
    need(q == q2 and gamma == 2, "symmetric and strong moments")
    c, rows = 1 - h, {}
    for i, p in enumerate(priorities):
        need(1 <= p <= Q(8, 5) and c * p < 1, "activation summability")
        for aspect, d, e, g in knots[i:i + 2]:
            need(d >= 1 + aspect and e > 0 and g - 1 <= d <= g and g - 1 - aspect <= e <= g
                 and g <= d + e, "knot bounds")
            key = f"{aspect}@{p}"
            for w in (5 + aspect, 6 + aspect):
                m = w - 1
                n, widths, expt = (m, m - aspect), (d, e), (Q(1), p)
                delta = (n[0] - w, n[1] - w)
                runs = lambda j, sp, pw: n[1 - j] + h * n[j] + c * sp - pw * delta[j]
                exc = lambda sp: runs(0, sp, a) - gamma * (delta[0] + e)
                prices = [n[j] + delta[j] + runs(j, widths[j], 2 * q) for j in (0, 1)]
                prices += [n[1] + exc(d), w - g + runs(0, d, 2 * q)]
                for j in (0, 1):
                    k = 1 - j
                    need(n[j] - widths[j] <= w - g, "targeted remainder")
                    ratio = quo(expt[k], expt[j])
                    alpha, beta = (a, gamma) if ratio >= 1 else (a_alt, gamma_alt)
                    for sp, sc in ((widths[k] + (g - widths[j]) * ratio, ratio), (g + n[k] - n[j], Q(1))):
                        need(2 - beta + c * (sc - 1) >= 0 and c * sc - expt[j] < 0, "posterior/source")
                        prices.append(w - widths[j] + runs(k, sp, alpha))
                prices.append(w - d + exc(g))
                slack = [(2 + h) * w - cost for cost in prices]
                need(min(slack) > 0, "shape budget exceeded")
                if key in rows:
                    need(rows[key] == slack, "mesh coefficient mismatch")
                rows[key] = slack
    edge = knots[-1][0]
    budget = 3 + h - 2 * q + edge
    rows["large"] = [budget - c * (1 + edge), budget - (1 - edge) - c * (1 + edge)]
    need(min(rows["large"]) > 0 and max(c - 1, c - 2) < 0 and 0 < h < Q(1, 2), "large aspect")
    return rows


def martingale_checks():
    tested = 0
    for x, y in product([Q(i, 16) for i in range(-16, 17)], repeat=2):
        if x == y:
            continue
        b = Q(1)
        while b > max(abs(x), abs(y)):
            b = quo(b, 2)
        need(64 * (db(x, y, b) + db(-x, -y, b)) >= (x - y) ** 2, "martingale remainder")
        tested += 1
    root, stop, live, l1, l2, r = *map(Q, ["3/16", "0", "1/4", "-1/2", "1"]), Q(3, 4)
    need(root == (1 - r) * stop + r * live and live == quo(l1 + l2, 2), "posterior law")
    for b in (Q(1), Q(1, 2), Q(1, 4), Q(1, 8)):
        e = (1 - r) * db(root, stop, b) + r * (db(root, live, b) + quo(db(live, l1, b) + db(live, l2, b), 2))
        need(e + db(Q(0), root, b) == quo(r * (db(Q(0), l1, b) + db(Q(0), l2, b)), 2) and 0 <= e <= 4 * b * r, "stopped")
    return tested


def _lift(power, a):
    v = power * a
    need(v.denominator == 1, "nonintegral exponent")
    return v.numerator


def correction_example(k0, knots):
    aspect, d, e, g = knots[1]; power = 400
    u, v, M = 1 << power, 1 << _lift(power, aspect), 1 << 1600
    n, D, G = (M // u, M // (u * v)), (k0 << _lift(power, d), k0 << _lift(power, e)), k0 << _lift(power, g)
    origin, p = tuple(Q(n[j] // 4, n[j]) for j in (0, 1)), tuple(Q(n[j] // 4 - 1, n[j]) for j in (0, 1))
    delta, R, b = (Q(n[0], M), Q(n[1], M)), 4 * D[0], Q(1, 2)
    need(R % _p2c(D[0]) == 0 and R < G, "small row test")
    B = R // D[0]
    W = max(B * D[1], Q(B * D[0] * n[1], n[0]))
    P = _p2c(ceil_q(quo(2**12 * W, b)))
    w, nxt = (origin[0] + Q(R, n[0]), origin[1]), (origin[0] + Q(R, n[0]), origin[1] - Q(P, n[1]))
    drift = -(w[0] - p[0]) * delta[0] + (w[1] - p[1]) * b
    thresh = quo(Q(8 * B * G, M) + abs(nxt[0] - p[0]), p[1] - nxt[1])
    need(1024 * b <= R * delta[1] and R <= -16 * M * drift and -M * drift < G
         and abs(nxt[0] - p[0]) > Q(5, n[0]) and 0 < thresh < quo(b, 4), "transverse")
    for s, tr in product((-1, 1), repeat=2):
        need(-M * (quo(s * b, 4) * (-s * (p[1] - nxt[1])) + tr * (nxt[0] - p[0])) > 8 * B * G, "general")
    r_exc = D[1]; exc = (origin[0], origin[1] + Q(r_exc, n[1]))
    fut = (exc[0] - Q(2**16 * D[0], n[0]), exc[1])
    angle, upper = Q(r_exc, 1024 * u), quo(Q(4 * G, M) + abs(fut[1] - p[1]), p[0] - fut[0])
    need(0 < 2 * angle < Q(1, 4) and 0 < upper <= quo(angle, 2)
         and all(0 < min(pt) and sum(pt) + max(pt) < 1 for pt in (origin, w, nxt, p, exc, fut)), "exc")
    return list(map(str, [power, M.bit_length() - 1, R.bit_length() - 1, B, P.bit_length() - 1,
                          (thresh * 2**40) // 1, angle, (upper * 2**80) // 1]))


def off_row_transfer_3_2(k0, knot):
    aspect, d, e, g = knot; power = 400
    u, v, M = 1 << power, 1 << _lift(power, aspect), 1 << 1600
    n, D, G = (M // u, M // (u * v)), (k0 << _lift(power, d), k0 << _lift(power, e)), k0 << _lift(power, g)
    origin, p = tuple(Q(n[j] // 4, n[j]) for j in (0, 1)), tuple(Q(n[j] // 4 - 1, n[j]) for j in (0, 1))
    b, R, Bpow = Q(1, 2), 4 * D[0], 8
    W = max(Bpow * D[1], Q(Bpow * D[0] * n[1], n[0]))
    P = _p2c(ceil_q(quo(2**12 * W, b)))
    need(Q(3, 2) * (1 - Q(2039, 5000)) < 1 and P >= 8 * Bpow * D[1]
         and P >= 8 * Bpow * D[0] * Q(n[1], n[0]), "3/2 spacing")
    w, nxt = (origin[0] + Q(R, n[0]), origin[1]), (origin[0] + Q(R, n[0]), origin[1] - Q(P, n[1]))
    thresh = quo(Q(8 * Bpow * G, M) + abs(nxt[0] - p[0]), p[1] - nxt[1])
    need(0 < thresh < quo(b, 4), "3/2 transverse exit")
    for s, tr in product((-1, 1), repeat=2):
        need(-M * (quo(s * b, 4) * (-s * (p[1] - nxt[1])) + tr * (nxt[0] - p[0])) > 8 * Bpow * G, "3/2 general")
    return list(map(str, [power, M.bit_length() - 1, R.bit_length() - 1, Bpow, P.bit_length() - 1, (thresh * 2**40) // 1]))


def poisson_valley_check(moments):
    q = moments[0][0]
    need(q > 1, "Poisson test requires q>1")
    num, den, m0 = q.numerator, q.denominator, 2
    need(pow(1 << (2 * (m0 + 1)), num) > pow(1 << (2 * m0 + 3), den) and 2 * num - 2 * den > 0, "Poisson valley")
    return [str(m0), str(num), str(den), "FAIL_UNIFORM_SUPERBILINEAR"]


def scalar_wall_check():
    h, x = Q(2, 5), Q(44, 35)
    lower = sum(quo((-1) ** j * (x ** (2 * j)), factorial(2 * j)) for j in range(6))
    need(lower > 0 and lower * lower > Q(2, 7) ** 2, "scalar wall witness")
    return [str(h), str(1 + h), str(lower), "NO_GO_H_LE_2_5"]


def validate(doc, slow):
    check_keys(doc, "model status parameters bound checks proof verifier")
    need(doc["model"] == "simultaneous_ternary_exact_price_vector_l1"
         and doc["proof"] == "PROOFS.md" and doc["verifier"] == "verify_s22.py", "artifacts")
    p, b, c = doc["parameters"], doc["bound"], doc["checks"]
    check_keys(p, "h h0 moments K0 knots priorities")
    check_keys(b, "power inner_power log_power inner_log_power power_floor_1e15 strict_tier_1_margin tier_thresholds tiers_proved")
    check_keys(c, "certificates martingale_pairs off_row_example off_row_transfer_3_2 poisson_valley scalar_wall fixed_point_example")
    h, h0, k0 = [rational(p[k], True) for k in ("h", "h0", "K0")]
    moments = [tuple(rational(v, True) for v in row) for row in p["moments"]]
    knots = [tuple(rational(v, True) for v in row) for row in p["knots"]]
    priorities = [rational(v, True) for v in p["priorities"]]
    need(len(moments) == 3 and all(len(rw) == 2 for rw in moments) and len(knots) == 6
         and all(len(rw) == 4 for rw in knots) and all(knots[i][0] < knots[i + 1][0] for i in range(5))
         and len(priorities) == 5 and 0 < h0 < h < Q(1, 2), "domains")
    need(k0 == 2**16 and quo(1 - Q(5, k0), 8) - Q(5, 512) >= Q(1, 16)
         and 1 - Q(5, k0) - Q(40, 512) >= Q(1, 2) and quo(12 + Q(5, k0), 2**12 - Q(5, k0)) < Q(1, 4)
         and quo(4 + quo(1 + Q(5, k0), k0), 2**16 - Q(5, k0)) <= Q(1, 2048), "geometry")
    certs = {str(arg): {"squared_angle_margin_floor_1e12": list(map(str, trigonometry(arg, moments))),
                        "shape_slacks": {k: list(map(str, v)) for k, v in endpoint_rows(arg, moments, knots, priorities).items()}}
             for arg in (h, h0)}
    need(certs == c["certificates"] and h == Q(2039, 5000) and h0 == Q(40779, 100000), "certs")
    need(moments == [(Q(7, 5), Q(7, 5)), (Q(299, 250), Q(2)), (Q(123, 100), Q(1777, 1000))]
         and knots == [(Q(0), Q(1), Q(1), Q(2)), (Q(7, 40), Q(47, 40), Q(363, 400), Q(383, 200)),
                       (Q(49, 160), Q(209, 160), Q(6559, 8000), Q(931, 500)),
                       (Q(7, 16), Q(23, 16), Q(2929, 4000), Q(1809, 1000)),
                       (Q(91, 160), Q(251, 160), Q(5157, 8000), Q(439, 250)),
                       (Q(7, 10), Q(17, 10), Q(557, 1000), Q(1703, 1000))]
         and priorities == [Q(1), Q(8, 5), Q(8, 5), Q(8, 5), Q(8, 5)], "params")
    g, thresholds = 1 - quo(1, 3 + h), [Q(708, 1000), Q(7, 10), Q(69, 100)]
    need((2 + h) * (1 - g) == g == rational(b["power"], True) and (10**15 * g) // 1 == rational(b["power_floor_1e15"], True)
         and (10**15 * g).denominator > 1 and quo(2 + h0, 3 + h0) == rational(b["inner_power"], True) < g
         and rational(b["inner_log_power"], True) == 8 and rational(b["log_power"], True) == 0
         and b["tier_thresholds"] == list(map(str, thresholds))
         and thresholds[0] - g == rational(b["strict_tier_1_margin"], True) > 0
         and g < Q(70656, 100000) < Q(710295, 1000000)
         and ["yes" if g < v else "no" for v in thresholds] == b["tiers_proved"]
         and doc["status"] == "audited_tier_1_no_improvement", "bound")
    need(c["off_row_example"] == correction_example(k0.numerator, knots)
         and c["off_row_transfer_3_2"] == off_row_transfer_3_2(k0.numerator, knots[1])
         and c["poisson_valley"] == poisson_valley_check(moments)
         and c["scalar_wall"] == scalar_wall_check(), "probes")
    if slow:
        need(c["martingale_pairs"] == str(martingale_checks()) and c["fixed_point_example"] == exact_response(), "slow")
    return g


def verify(cert_path=None):
    audit_python_source(__file__)
    doc = load_strict_json(cert_path or DEFAULT_CERT, quoted_only=True)
    g = validate(doc, True)
    spec = [
        (("parameters", "h"), "1/3"), (("parameters", "moments", 0, 1), "13/10"),
        (("parameters", "moments", 1, 0), "119/100"), (("parameters", "moments", 2, 1), "89/50"),
        (("parameters", "h0"), "2039/5000"), (("bound", "inner_power"), "7/10"),
        (("parameters", "knots", 0, 1), "4/3"), (("parameters", "knots", 3, 2), "1"),
        (("parameters", "priorities", 1), "1"), (("parameters", "K0"), "16"),
        (("bound", "power"), "699/1000"), (("bound", "strict_tier_1_margin"), "1/5000"),
        (("bound", "tiers_proved", 1), "yes"),
        (("checks", "certificates", "2039/5000", "shape_slacks", "0@1", 3), "1/9999"),
        (("checks", "certificates", "40779/100000", "shape_slacks", "7/10@8/5", 4), "0"),
        (("checks", "certificates", "2039/5000", "squared_angle_margin_floor_1e12", 0), "0"),
        (("checks", "off_row_example", 3), "5"), (("checks", "off_row_transfer_3_2", 3), "7"),
        (("checks", "poisson_valley", 3), "PASS"), (("checks", "scalar_wall", 3), "PASS"),
        (("checks", "fixed_point_example", 1), "320"), (("checks", "martingale_pairs"), "1055"),
    ]
    def _mk(p, w):
        def _run():
            cp = deepcopy(doc); node = cp
            for k in p[:-1]: node = node[k]
            need(node[p[-1]] != w, "inactive"); node[p[-1]] = w
            validate(cp, p[1] in ("fixed_point_example", "martingale_pairs"))
        return _run
    negs = run_negative_controls([(repr(p), None, _mk(p, w)) for p, w in spec])
    return {
        "module": "15_wall_u22_p4_no_go_0700",
        "power": str(g),
        "scalar_wall": doc["checks"]["scalar_wall"][-1],
        "negative_controls": len(negs),
    }


if __name__ == "__main__":
    run_cli(verify)
