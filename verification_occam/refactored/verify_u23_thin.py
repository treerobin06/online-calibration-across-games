#!/usr/bin/env python3
"""Refactored thin verifier for 05_f3a_u23_k3_lb_0649127_wall (U23 K=3 LB + wall)."""
from itertools import product
from math import factorial
from pathlib import Path
import json, sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path: sys.path.insert(0, str(ROOT))

from gf1_exact_kernel import (
    Poly2D, Q, Rejected, V3_MODULES, XVAR, YVAR, audit_python_source,
    bernstein_2d_positive, ceil_bound, decimal_reduced, exact_match,
    floor_bound, load_strict_json, log2_iv, log_iv, need, quo, run_cli,
    run_negative_controls,
)

MOD_DIR = V3_MODULES.joinpath("05_f3a_u23_k3_lb_0649127_wall")


def exp_numerator(sign, c):
    def mom(j):
        poly = sum((sign**k * Q(1, factorial(k)) * (YVAR**k) for k in range(j + 1)), Poly2D())
        return factorial(j) * (XVAR - poly) if sign == 1 else ((-1) ** j) * factorial(j) * (XVAR * poly - 1)
    a, b, d, h = map(mom, range(4))
    return (1 + c) * b * b * h - b * d * d - c * a * d * h


def check_skew(c, N=48):
    for sign in (1, -1):
        p = exp_numerator(sign, c)
        need(p.deg() == (3, 5), "unexpected exponential degree")
        for n in range(N + 1):
            term = sum(v * (j ** (n - k)) * (factorial(n) // factorial(n - k)) for (j, k), v in p.co.items() if k <= n)
            need(term == 0 if n < 8 else term > 0, f"truncated exponential {sign}/{n}")
        if sign == 1:
            need(all(k == 0 for j, k in p.co if j == 3), "leading exponential")
            lead = p.co[3, 0] * (3**N)
            cost = sum(-v * (j ** (N - k)) * (factorial(N) // factorial(N - k)) for (j, k), v in p.co.items() if j <= 2 and v < 0)
            need(lead > cost and 2 * (N + 1) < 3 * (N - 4), "positive tail")
        else:
            for j in (1, 2, 3):
                poly = Poly2D()
                for (a, k), v in p.co.items():
                    if a == j:
                        fac = Poly2D(v * (j ** (N - k)))
                        for b in range(k): fac = fac * (XVAR + N - b)
                        poly = poly + fac
                need(poly.co.get((0, 0), 0) > 0 and min(poly.co.values()) > 0, "negative tail")
    return N


def moment_polys(theta, c, drift, coeffs):
    d = len(coeffs) - 1
    phi = Poly2D({(i, j): Q(v, 10**6) for j, row in enumerate(coeffs) for i, v in enumerate(row)})
    dx, du = lambda p: (XVAR + 5) * p.deriv(0), lambda p: (YVAR + 3) * p.deriv(1)
    s, t = XVAR, YVAR
    a, b = 1 + s * s, 1 - c * s * s
    den, un = a * a * b, a * b
    xn = (1 - t) * a * a + t * b * (1 + 3 * s * s + 2 * (s**3))
    yn, zn = 4 * xn - 5 * den, 4 * un - 3 * den
    pull = lambda p: sum((v * (yn**i) * (zn**j) * (den ** (d - i - j)) for (i, j), v in p.co.items()), Poly2D())
    h, U, V = den * xn, un * xn, un * den; h2 = h * h
    ff = (2 + 2 * theta) * U * h - 2 * U * U + (Q(1, 2) - theta) * h2
    gg = (6 * U + 3 * theta * h) * V - Q(9, 2) * V * V + (Q(1, 2) - theta) * h2
    j, k, pu = 3 * V + h - 4 * U, 2 * (h - U), pull(du(phi))
    test = ((ff - drift * h2) * (den**d) + pull(dx(phi)) * (gg - 2 * ff) + pu * ((theta - Q(1, 2)) * h2 - ff)
            + Q(1, 2) * (pull(dx(dx(phi))) * j * j + pull(du(du(phi))) * k * k) + pull(dx(du(phi))) * j * k)
    return pu, test


def check_rate(goal, theta, drift, rows, precision=10**9):
    need(Q(1, 2) < theta < 1 and Q(811, 1250) < goal < 1, "strict lower power")
    (z0, g0), (z1, g1) = rows[0][-2:], rows[1][-2:]
    need(z0 < z1, "chord order")
    slope = quo(g1 - g0, z1 - z0); intercept = g0 - z0 * slope
    k0, k1 = quo(1, 2 + theta * theta), quo(1, 2 * drift)
    need(0 < k0 < k1 < Q(1, 2), "profile interval")
    pts = []
    for k in (k0, k1):
        a, e = Q(3, 2) - theta * theta * k, Q(3, 2) - (theta - Q(1, 2)) * k
        z = quo(a - 1, e)
        need(a > 1 and e > 1 and z0 <= z <= z1, "horizontal visits")
        u = quo(a, e) - 2 * (slope * z + intercept)
        need(u > 0 and 1 + u > goal * (2 + u), "lower power shortfall")
        pw = quo(1 + u, 2 + u)
        pts.append(dict(k=str(k), z=str(z), power_floor=str(floor_bound(pw, precision)),
                        margin_floor=str(floor_bound(pw - goal, 10**10))))
    return {"vertical": [list(map(str, row[:3])) for row in rows], "endpoints": pts}


def check_profile(depth=9):
    n = 0
    def visit(hist, d):
        nonlocal n; n += 1
        p, l, w, h = (sum(v * (i**k) for i, v in hist.items()) for k in range(4))
        b, u, x = Q(p, l), Q(l * l, p * w), Q(h * l, w * w)
        need(0 < b <= Q(1, 2) and Q(1, 2) <= u <= 1 and x >= 1
             and all(hist.get(i, 0) ** 2 >= hist.get(i - 2, 0) * hist.get(i + 2, 0) for i in range(2, max(hist) + 1, 2)), "profile")
        if d == 0: return
        for sig in (-1, 1):
            ch = {}
            for i, wt in hist.items():
                for step in (-1, 1):
                    if (g := i + sig - step) > 0: ch[g] = ch.get(g, 0) + wt
            cp, cl, cw, chh = (sum(v * (i**k) for i, v in ch.items()) for k in range(4))
            need(0 <= 1 - Q(cp, 2 * p) <= b and cl == 2 * (l + sig * p)
                 and cw == 2 * (w + 2 * sig * l + 2 * p) and chh == 2 * (h + 3 * sig * w + 6 * l + 4 * sig * p), "recurrence")
            visit(ch, d - 1)
    visit({2: 1}, depth)
    return n


def check_excursions(limit=8):
    cnt = 0
    for r in range(1, limit + 1):
        cache = {}
        def travel(slopes, pos, dr):
            while 0 <= pos + dr <= r and slopes[min(pos, pos + dr)] == dr: pos += dr
            if pos in (0, r): return Q(pos == r)
            if (slopes, pos) not in cache:
                need((slopes[pos - 1], slopes[pos]) == (1, -1), "peak")
                ch = slopes[:pos - 1] + (-1, 1) + slopes[pos + 1:]
                cache[slopes, pos] = quo(travel(ch, pos, 1) + travel(ch, pos, -1), 2)
            return cache[slopes, pos]
        for a in product((-1, 1), repeat=r - 1):
            surv = 0
            for other in product((-1, 1), repeat=r - 1):
                gap = 0
                for s, t in zip(a, other, strict=True):
                    gap += s - t
                    if gap < 0: break
                else: surv += 1
            need(quo(travel((1,) + a, 0, 1), 2) == Q(surv, 1 << r), "excursion")
            cnt += 1
    return cnt


def statepar(w):
    den, J, wi, jumps = w["ref"]; n, t = len(jumps) - 1, Q(wi, 100)
    need(0 < t <= Q(1, 2) and n >= 3 and J == max(jumps) and min(jumps) >= 0 and 2 * (n + J) < den, "state law invalid")
    return n, den, J, t, jumps


def move(i, s, w):
    n, den, _, _, js = statepar(w); p = i + s * js[abs(i)]; v = max(-n, min(n, p))
    alpha = 1 - quo(Q(abs(p - v), 1), Q(den, 2) - n)
    need(0 < alpha <= 1 and alpha * Q(v, den) + (1 - alpha) * Q(s, 2) == Q(p, den), "activation/return")
    return v, alpha


def check_kernel(w, skip=False, wrong_guard=False):
    n, den, J, t, jumps = statepar(w)
    def rec(d, i):
        if not d:
            return [(Q(1, 2) + s * Q(i, den), s, Q(0), Q(1), [((), Q(0), Q(1), Q(1, 2) + Q(i, den), Q(1, 2) - Q(i, den))]) for s in (-1, 1)]
        out, cl = [], quo(1 - t, 2)
        for a, (m, s, l, r, early) in enumerate(rec(d - 1, 0)):
            v, A = move(i, s, w)
            if skip: A = Q(1)
            L, R = (cl + t * r, Q(1)) if s == 1 else (Q(0), cl + t * l)
            W, j = R - L, jumps[abs(i)] + int(wrong_guard)
            tr = [((0,) + p, cl + t * x, cl + t * y, g * (Q(1, 2) + Q(j + i, den)), h * (Q(1, 2) + Q(j - i, den))) for p, x, y, g, h in early]
            if A < 1: out.append((m * (1 - A), s, quo(L + R, 2), quo(L + R, 2), tr))
            for m2, s2, l2, r2, later in rec(d - 1, v):
                out.append((m * A * m2, s2, L + W * l2, L + W * r2, tr + [((s, a) + p, L + x * W, L + y * W, g, h) for p, x, y, g, h in later]))
        return out
    cnt = hist = ghosts = 0
    for i in range(-n, n + 1):
        for d in (1, 2, 3):
            mass, mean, norm = {}, Q(0), Q(0)
            for p, s, l, r, entries in rec(d, i):
                norm += p; mean += p * s; cnt += 1; ghosts += int(l == r)
                for h, (path, a, b, gp, gm) in enumerate(entries):
                    need(0 <= a < b <= 1, "leaf")
                    z = mass.setdefault((path,), [Q(0), Q(0), Q(0), a, b, gp, gm])
                    need(z[3:] == [a, b, gp, gm], "leak"); z[0] += p
                    if s == 1 and r >= b and all(x[1] >= b for x in entries[h + 1:]): z[1] += p
                    if s == -1 and l <= a and all(x[2] <= a for x in entries[h + 1:]): z[2] += p
            need(norm == 1 and mean == 2 * Q(i, den), "return moment"); hist += len(mass)
            for m, p1, p2, _, _, g, h in mass.values(): need(p1 >= m * g and p2 >= m * h, "conditional guard")
    need(ghosts > 0, "no boundary")
    return dict(depths=[1, 2, 3], trees=cnt, histories=hist, ghosts=ghosts)


def stationary_rates(w, row):
    n, den, J, t, jumps = statepar(w)
    need(len(row) == 2 and len(row[0]) == len(row[1]) == n + 1, "row length")
    qs, mat = [], [[Q(0) for _ in range(n + 1)] for _ in range(n + 1)]
    for i, (iz, io) in enumerate(zip(*row, strict=True)):
        z, o = Q(iz, 10**6), Q(io, 10**6); u = 1 - z - o; qs.append((z, o, u))
        need(min(z, o, u) > 0 and (i != 0 or o == u), "auxiliary transitions")
        mat[i][0] += z
        for s, rt in ((1, o), (-1, u)): mat[i][abs(move(i, s, w)[0])] += rt
    eq = [[mat[i][j] - int(i == j) for i in range(n + 1)] + [Q(0)] for j in range(n)] + [[Q(1)] * (n + 2)]
    for i in range(n + 1):
        r = next((k for k in range(i, n + 1) if eq[k][i]), None); need(r is not None, "singular")
        eq[i], eq[r] = eq[r], eq[i]; v = eq[i][i]; eq[i] = [quo(f, v) for f in eq[i]]
        for k in range(n + 1):
            if k != i and (a := eq[k][i]): eq[k] = [x - a * y for x, y in zip(eq[k], eq[i], strict=True)]
    pi = [r[-1] for r in eq]
    need(min(pi) >= 0 and sum(pi) == 1 and [sum(pi[i] * mat[i][k] for i in range(n + 1)) for k in range(n + 1)] == pi, "stat")
    c = Q(2 * J, den); M = quo(1 + 2 * t * c, 3 - 2 * t * t)
    for _ in range(3): M = quo(1 + 2 * t * c + t * t * (M + M * M), 3)
    ln2 = log_iv(Q(2)); fl2 = lambda x: floor_bound(log2_iv(x).lo, 10**14); cl2 = lambda x: ceil_bound(log2_iv(x).hi, 10**14)
    Fcost = 1 + quo(t * c, ln2.lo) + M * (-fl2(1 - t) - quo(t, ln2.hi))
    W = R = S = Q(0)
    for i, (z, o, u) in enumerate(qs):
        if not pi[i]: continue
        cost = -z * cl2(z) + sum(f * fl2(quo(move(i, sd, w)[1], 2 * f)) for sd, f in ((1, o), (-1, u)))
        G = (Q(1, 2) + Q(jumps[i], den)) ** 2 - Q(i, den) ** 2
        W += pi[i] * cost; R += pi[i] * (-z * fl2(t) + (1 - z) * Fcost); S -= quo(pi[i] * z * fl2(G), 2)
    W, R, S = floor_bound(W, 10**12), ceil_bound(R, 10**12), ceil_bound(S, 10**12)
    need(0 < S < W < R, "rate signs")
    return W, R, S, quo(W, R + S), quo(S, R + S)


def _wall_quads(beta, g, b, label):
    D, E = quo(2 * beta - 1, 1 - beta) * (g - b) - 2 * b, g - b - 2
    qs = ((Q(3, 2) * D - quo(E, 2) - 2, -D, Q(7, 2) * D - 3 * E - 4), (quo(E, 2), -quo(D, 2), Q(7, 4) * D - Q(3, 2) * E - 2))
    disc = [B * B - 4 * A * C for A, B, C in qs]
    need(all(row[0] > 0 and ds < 0 for row, ds in zip(qs, disc, strict=True)), label)
    return list(map(str, disc))


def wall(beta=Q(64991, 100000), b=Q(3, 50), r=Q(1, 24)):
    need((1 + r) ** b.denominator < 2 ** b.numerator, "root multiplier")
    x = Q(1, 2) * XVAR
    cert = bernstein_2d_positive(Poly2D(r) + 4 * x * x - (Q(1, 2) + x) ** 5, "quintic")
    return dict(beta_strict_upper=str(beta), q="5/2", b=str(b), r=str(r), quintic=cert,
                discriminants=_wall_quads(beta, Q(5), b, "family quadratic"))


def wide_wall(beta=Q(6497, 10000), b=Q(81, 2000), r=Q(711, 25000)):
    need((1 + r) ** b.denominator < 2 ** b.numerator, "wide root multiplier")
    y = XVAR; H = (r + y * y) ** 2 - (1 + r) ** 2 * ((1 + y) * Q(1, 2)) ** 11
    co, tot = {}, Q(0)
    for i in range(11): tot += H.co.get((i, 0), 0); co[i, 0] = tot
    quot = Poly2D(co); need(not (quot * (1 - y) - H).co, "factor")
    return dict(beta_strict_upper=str(beta), q="11/4", b=str(b), r=str(r),
                discounted_row_quotient=bernstein_2d_positive(quot, "discounted row"),
                discriminants=_wall_quads(beta, Q(11, 2), b, "wide family quadratic"),
                scope="return-bias and product directional witness; center free, space covers active flank frequency; P3 peak-walk/ledger transfer only")


def verify(result_path=None, witness_path=None):
    audit_python_source(__file__)
    w = load_strict_json(witness_path or MOD_DIR.joinpath("witness.json"))
    result = load_strict_json(result_path or MOD_DIR.joinpath("RESULT.json"))
    t, d, c = Q(w["theta_hundredths"], 100), Q(w["drift_100000"], 100000), Q(29, 100)
    need(0 < c < Q(1, 3) and 1 - c + 2 - (1 + 3 * c) - 2 * c > 0
         and (1 + c) * Q(1, 16) - Q(1, 18) - c * Q(1, 12) > 0, "moment parameter")
    check_skew(c)
    u, p = moment_polys(t, c, d, w["potential"])
    pc = [bernstein_2d_positive(u, "monotonicity"), bernstein_2d_positive(p, "drift")]
    rows = [stationary_rates(w, row) for row in w["rows"]]; base = Q(649127, 10**6)
    rr = check_rate(base, t, d, rows, precision=10**10)
    lo = min(Q(r["power_floor"]) for r in rr["endpoints"]); need(lo > base, "strict interior")
    old = [(Q(2151619406, 10**10), Q(10706226151, 10**10), Q(331305327, 10**10)),
           (Q(2231481947, 10**10), Q(10722196762, 10**10), Q(346957102, 10**10))]
    orows = [(ww, rr0, ss, quo(ww, rr0 + ss), quo(ss, rr0 + ss)) for ww, rr0, ss in old]
    cons, prev = Q(649115, 10**6), Q(6491150905, 10**10)
    o, ab = check_rate(cons, t, Q(249, 200), orows, 10**10), check_rate(cons, t, d, orows, 10**10)
    need(min(Q(r["power_floor"]) for r in o["endpoints"]) == prev, "P3 rates")
    cp = moment_polys(t, c, Q(0), [[0, -17220, -10655, 2272], [4419, -1383, -2115], [-3136, -12725], [-6906]])[1].value(Q(0), Q(0))
    st = lambda x: dict(numerator=x.numerator, denominator=x.denominator, decimal=decimal_reduced(x))
    aar = {nm: st(min(Q(pt["power_floor"]) for pt in check_rate(Q(648800001, 10**9), t, d, [stationary_rates(law, r) for r in law["rows"]], 10**10)["endpoints"]))
           for nm, law in load_strict_json(MOD_DIR.joinpath("ablations.json")).items()}
    badpoly = [[-x for x in row] for row in w["potential"]]
    def alt_ref(): m = json.loads(json.dumps(w)); m["ref"][1] = 2; return m
    negs = run_negative_controls([
        ("skew", "truncated exponential", lambda: check_skew(Q(2, 5))),
        ("flip potential", "monotonicity corner", lambda: bernstein_2d_positive(moment_polys(t, c, d, badpoly)[0], "monotonicity")),
        ("inflate drift", "drift corner", lambda: bernstein_2d_positive(moment_polys(t, c, Q(13, 10), w["potential"])[1], "drift")),
        ("inflated conditional guard", "conditional guard", lambda: check_kernel(w, wrong_guard=True)),
        ("skip missing", "return moment", lambda: check_kernel(w, skip=True)),
        ("zero asymmetry", "auxiliary transitions", lambda: stationary_rates(w, [w["rows"][0][0], [7] + w["rows"][0][1][1:]])),
        ("jump exceeds cap", "state law invalid", lambda: statepar(alt_ref())),
        ("reverse chord", "chord order", lambda: check_rate(base, t, d, rows[::-1])),
        ("raise tier", "lower power shortfall", lambda: check_rate(Q(13, 20), t, d, rows)),
        ("false family floor", "family quadratic", lambda: wall(Q(6498, 10000))),
        ("overspend multiplier", "root multiplier", lambda: wall(r=Q(1, 20))),
        ("invalid quintic", "quintic corner", lambda: wall(r=Q(1, 32))),
        ("stronger wall overclaimed", "wide family quadratic", lambda: wide_wall(beta=Q(6496, 10000))),
        ("undercharged wide row", "discounted row corner", lambda: wide_wall(r=Q(1, 40))),
        ("overspend wide root", "wide root multiplier", lambda: wide_wall(r=Q(3, 100))),
        ("noninteger JSON", "noninteger", lambda: json.loads("0.25", parse_float=lambda _: (_ for _ in ()).throw(Rejected("noninteger")))),
    ])
    expected = dict(
        ablation_certified_liminf_floors=aar, status="PROVED_MODEST_IMPROVEMENT_AND_METHOD_WALL",
        all_horizon=st(base), liminf_lower=st(lo), all_horizon_gain_over_64907=st(base - Q(64907, 100000)),
        all_horizon_gain_over_6488=st(base - Q(811, 1250)), all_horizon_gain_over_latest_P3=st(base - cons),
        liminf_gain_over_latest_P3=st(lo - prev),
        P3=dict(latest_all_horizon=st(cons), latest_liminf=st(prev), unchanged_cubic_drift_upper_witness=str(cp),
                old_drift_headroom_at_most=str(cp - Q(249, 200)), old_rates=o["endpoints"], new_drift_only=ab["endpoints"]),
        witness=w, rates=rr,
        finite=dict(bernstein=pc, profile=check_profile(), excursions=check_excursions(), state_law=check_kernel(w)),
        coarse_wall=wall(), method_wall=wide_wall(), new_tiers={"13/20": False, "131/200": False, "2/3": False},
        gpu=dict(batch_cells=5940, physical_card=1, device="NVIDIA GeForce RTX 5090",
                 states=49, quantifier="discovery only, never a theorem"), negative_controls=negs,
    )
    exact_match(expected, result)
    return {"module": "05_f3a_u23_k3_lb_0649127_wall", "status": expected["status"],
            "all_horizon": expected["all_horizon"]["decimal"], "liminf": expected["liminf_lower"]["decimal"],
            "method_wall": expected["method_wall"]["beta_strict_upper"], "negative_controls": len(negs)}


if __name__ == "__main__":
    run_cli(verify)
