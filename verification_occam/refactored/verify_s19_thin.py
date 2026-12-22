#!/usr/bin/env python3
"""Refactored thin verifier for 09_f4_s19_k3_r32_ub_46_81 (S19 K=3 r=3/2 UB 46/81)."""
from itertools import permutations, product
from pathlib import Path
import copy, sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path: sys.path.insert(0, str(ROOT))

from gf1_exact_kernel import (
    Q, V3_MODULES, audit_python_source, exact_match, load_strict_json, need,
    quo, run_cli, run_negative_controls,
)

DEFAULT_CERT = V3_MODULES.joinpath("09_f4_s19_k3_r32_ub_46_81", "CHECKS.json")
Z, ONE, R, C, QM, HM = Q(0), Q(1), Q(3, 2), Q(1, 2), Q(13, 8), Q(3, 8)
K, T = C * C, R * (2 * QM - 1) - HM
AP = 1 + 3 * HM - 2 * QM + 2 * QM * K


def reserve(a, b): return max(a + b, Q(3, 2) * a - Q(5, 3) * b)


def costs(a, b):
    D = reserve(a, b)
    sh = (-AP - C) * a - b + (1 - HM) * (D - 2 * a)
    return [sh + min(K * a + (T - C) * w, a - (1 + C) * w) for w in (Z, b)] + [(-AP + 2 * HM) * a - b - (HM + C) * D]


def raw(a, b, X):
    mf, D, unit = X - a, reserve(a, b), (2 + HM) * X
    ns = [mf, mf - b]; ld = [-(1 - K) * a - R * (mf - n) for n in ns]
    allrun = ns[1] + HM * ns[0] + (1 - HM) * D - 2 * QM * ld[0]
    return [min(ns[1 - j] + (HM + R) * ns[j] + (1 - HM) * D + (1 - 2 * QM) * ld[j] - C * X,
                allrun + R * ns[j] - C * X) - unit for j in (0, 1)] + [allrun + X - R * D - unit]


def game():
    first, fut = (Q(1, 3),) * 3, (Q(1, 6), Q(1, 2), Q(1, 3))
    P, v = [(Q(1, 4), Q(1, 4), Q(1, 2)), (Q(3, 10), Q(3, 10), Q(2, 5)), fut], (1, -1, 0)
    stats = dict.fromkeys(("mass", "end_abs", "terminal_signed", "signed_drift", "harm", "root_score", "miss", "tagged"), Z)
    for Y in product(range(3), repeat=4):
        Bmat, pr, dr, hm, ms, tg = [[Z] * 3 for _ in P], ONE, Z, Z, Z, Z
        for i, y in enumerate(Y):
            mu = first if i < 2 else fut
            if i == 0: j = 0
            elif i == 1: j = 0 if Y[0] == 0 else 1
            else:
                opts = [idx for idx, s in enumerate(ss) if s > 0]
                j = opts[0] if opts and (i == 2 or Y[2] != 0) else 2
                if j < 2:
                    dj = ss[j] * sum(v[a] * (mu[a] - P[j][a]) for a in range(3))
                    hm += max(Z, -dj); dr += dj; tg += 1
                else: ms += 1
            pr *= mu[y]
            for a in range(3): Bmat[j][a] += int(y == a) - P[j][a]
            if i == 1: ends = [B[0] - B[1] for B in Bmat[:2]]; ss = [(x > 0) - (x < 0) for x in ends]
        need(all(sum(B) == 0 for B in Bmat), "ledger")
        sg, sc = sum(s * (B[0] - B[1]) for s, B in zip(ss, Bmat)), sum(abs(x) for B in Bmat for x in B)
        need(sc >= sg, "dual norm")
        for nm, val in zip(stats, [ONE, sum(map(abs, ends)), sg, dr, hm, sc, ms, tg]): stats[nm] += pr * val
    need(stats["mass"] == 1 and stats["end_abs"] + stats["signed_drift"] == stats["terminal_signed"]
         and stats["harm"] == -stats["signed_drift"] > 0 and stats["miss"] + stats["tagged"] == 2
         and stats["root_score"] >= stats["end_abs"] - stats["harm"], "game")
    return {k: str(val) for k, val in stats.items()}


def compute_cert():
    b = 2 - 4 * (1 - quo(1, QM)) ** 2
    need(T == 3 and AP == -Q(5, 16) and b > 0 and b * b < 2, "params/pressure")
    rays = [[1, 0], [16, 3], [2, 1], [0, 1]]
    rc = [costs(Q(a), Q(bb)) for a, bb in rays]
    need(all(max(x) <= 0 for x in rc), "cone rays")
    x1, x2 = Q(3, 16), Q(1, 2)
    need(1 + x1 == Q(3, 2) - Q(5, 3) * x1 and K + (T - C) * x1 == 1 - (1 + C) * x1 and 1 - (1 + C) * x2 == K, "knots")
    cases = capcases = echecks = 0
    for X0 in range(5, 29):
        X = Q(X0)
        for m0 in range(5, X0 + 1):
            m, a = Q(m0), X - Q(m0); H = (2 - R) * X + R * m
            need(2 * m <= H <= X + m and R * m - C * X - H == -X, "capacity"); capcases += 1
            for n0 in range(5, m0 + 1):
                bb = m - n0; need(costs(a, bb) == raw(a, bb, X) and max(costs(a, bb)) <= 0, "raw bill"); cases += 1
                for n in (m, m - bb):
                    w = m - n
                    need(C * (H - X - n) == -K * a + C * w and -(1 - K) * a - R * w <= 0, "placement")
                    for ell in range(int(n) + 1): need(R * ell - C * X <= ell + C * (n - X), "coupon"); echecks += 1
    g = quo(1 - quo(2 - R, 3 + HM), R)
    xlo, xhi, s, tgt = Q(1269, 1394), Q(21, 23), Q(1, 200), Q(131, 200)
    zstar = quo(xlo - quo(2 * tgt - 1, 1 - tgt), 2)
    bounds, cond = [quo(1 + x, 2 + x) for x in (xlo, xhi)], quo(1 + xlo - 2 * s, 2 + xlo - 2 * s)
    need(g == Q(46, 81) and Q(11, 20) < g < Q(570099, 10**6) and zstar == Q(1133, 192372)
         and s < zstar and cond > tgt and max(bounds) < Q(2, 3), "rates")
    N, n, p1 = 16, 64, 1 - Q(1, 16)
    ps = [(p1, (1 - p1) * Q(i, N), (1 - p1) * (1 - Q(i, N))) for i in range(N)]
    ys = [n * sum(abs(int(k == 0) - a) for k, a in enumerate(x)) for x in ps]
    need(len(set(ps)) == N and all(sum(x) == 1 for x in ps) and ys == [8] * 16 and sum(x * x for x in ys) == N * n, "interp")
    corn = ((2, 0), (-1, 1), (-1, -1))
    laws = [(p, Q(1, 6)) for p in permutations(corn, 1)] + [(p, Q(1, 12)) for p in permutations(corn, 2)]
    dirs = [(i, j) for i in range(-12, 13) for j in range(-12, 13) if i or j]
    root = min(sum(w for a, w in laws if all(d[0] * x + d[1] * y > 0 for x, y in a)) for d in dirs)
    need(root == Q(1, 6), "planar guard")
    star = dict(paths=len(laws), directions=len(dirs), min_root_one_sided=str(root),
                mean_children=str(sum(w * (1 + len(a)) for a, w in laws)))
    return dict(pure_polynomial_endpoint_claimed=False, upper_limsup=str(g), angle_squared_slack=str(2 - b * b),
                cone_rays=rays, cone_costs=[[str(v) for v in row] for row in rc], dyadic_shapes=cases,
                capacities=capcases, coupon_checks=echecks, charge_floor="5/9", guard_threshold=str(zstar),
                hypothetical_power=str(cond), no_loss_range=list(map(str, bounds)), signed_paths=81,
                signed_witness=game(), star=star, exact_interp=dict(T=N * n, N=N, b=8))


def verify(cert_path=None):
    audit_python_source(__file__)
    ref, comp = load_strict_json(cert_path or DEFAULT_CERT), compute_cert()
    exact_match(comp, ref)
    def tmp(fn): bad = copy.deepcopy(ref); fn(bad); exact_match(comp, bad)
    negs = run_negative_controls([
        ("upper_limsup", "wrong value", lambda: tmp(lambda d: d.__setitem__("upper_limsup", "1/2"))),
        ("coupon_checks", "wrong value", lambda: tmp(lambda d: d.__setitem__("coupon_checks", 76049))),
        ("star_guard", "wrong value", lambda: tmp(lambda d: d["star"].__setitem__("min_root_one_sided", "1/5"))),
    ])
    return {"module": "09_f4_s19_k3_r32_ub_46_81", "upper_limsup": comp["upper_limsup"],
            "coupon_checks": comp["coupon_checks"], "negative_controls": len(negs)}


if __name__ == "__main__":
    run_cli(verify)
