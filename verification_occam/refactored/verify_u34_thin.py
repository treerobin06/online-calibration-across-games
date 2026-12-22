#!/usr/bin/env python3
"""Refactored thin verifier for 02_f2_u34_mixture_058949_wall (U34 mixed profile + wall)."""
from functools import lru_cache
from pathlib import Path
import copy, sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path: sys.path.insert(0, str(ROOT))

from gf1_exact_kernel import (
    IV, PI, Profile, Q, V3_MODULES, cosh_iv, exp_iv, floors, iv,
    load_strict_json, log_iv, need, normal_knots, poisson_charge_test,
    poisson_kernel_test, poisson_spec_test, poisson_truncation_test, quo,
    rational, rho_box, run_cli, run_negative_controls, spectral_terms,
)

DEFAULT_CERT = V3_MODULES.joinpath("02_f2_u34_mixture_058949_wall", "CERT.json")


def check(t):
    keys = "theorem H q p eta D kappa e gamma C c short long K_upper power_loss s g tiers mix".split()
    need(type(t) is dict and sorted(t) == sorted(keys) and t["theorem"] == "binary-word-poisson-valleys", "schema")
    H, q, p, eta, D, kappa, e, gamma, C, c, upper = [rational(t[k]) for k in keys[1:11] + ["K_upper"]]
    need(0 < p < 1 and min(C, gamma, c) > 0, "positive coefficients")
    need(all(type(t[k]) is list and len(t[k]) == 3 for k in ("short", "long")), "profile data")
    need(type(t["mix"]) is list and len(t["mix"]) == 2, "blend data")
    short, long_, mix = tuple(map(rational, t["short"])), tuple(map(rational, t["long"])), tuple(map(rational, t["mix"]))
    s, g = poisson_charge_test(t, H, p, eta, D, q, long_[0], {"0.5895482568", "0.5893", "0.5890", "0.5880"})
    rho, packing = poisson_kernel_test(H, p, kappa, e, short, long_, upper, True, False, "range40")
    lines, slack = poisson_truncation_test(e, gamma, C, c, quo(p * short[0], long_[0]), D, None, Q(6), 241)
    leaves, level, spec, tail = poisson_spec_test(rho, p, gamma, C, c, short, long_, upper, H, mix, True)
    return s, g, packing, lines, slack, leaves, level, spec, tail


def negative_controls(orig):
    setv = lambda k, v: (lambda t: t.__setitem__(k, v))
    slot = lambda k, i, v: (lambda t: t[k].__setitem__(i, v))
    def edit_h(t):
        hh = Q("0.435"); ss = hh + rational(t["power_loss"])
        t.update(H=str(hh), q=str(1 + quo(hh, 2)), s=str(ss), g=str(quo(1 + ss, 2 + ss)))
    tests = [
        ("H coherent", edit_h, "power window"), ("q", setv("q", "6/5"), "moment"),
        ("p", setv("p", ".847"), "size-bias leakage"), ("eta", setv("eta", "1/10000000"), "size-bias leakage"),
        ("D", setv("D", "45"), "size-bias leakage"), ("kappa", setv("kappa", ".425"), "residual angle"),
        ("e", setv("e", ".18"), "residual entropy factor"), ("gamma", setv("gamma", ".31"), "large-score curvature"),
        ("C", setv("C", ".29"), "large-score curvature"), ("c", setv("c", ".005"), "frequency enclosure"),
        ("short.length", slot("short", 0, ".01"), "large-score curvature"),
        ("short.rate", slot("short", 1, ".69"), "private kernel enclosure"),
        ("short.weight", slot("short", 2, "1.12"), "private kernel"),
        ("long.length", slot("long", 0, "30"), "private bucket rate"),
        ("long.rate", slot("long", 1, ".46"), "private kernel enclosure"),
        ("long.weight", slot("long", 2, ".92"), "private kernel enclosure"),
        ("short.mix", slot("mix", 0, "1"), "frequency enclosure"),
        ("long.mix", slot("mix", 1, "1"), "frequency enclosure"),
        ("K_upper", setv("K_upper", "3.82"), "kernel upper bound"),
        ("power_loss", setv("power_loss", ".00003"), "insertion accounting"),
        ("s", setv("s", ".436"), "binary exponent"), ("g", setv("g", ".58901"), "binary exponent"),
    ]
    def _mk(fn):
        def _run():
            bad = copy.deepcopy(orig); fn(bad); check(bad)
        return _run
    return len(run_negative_controls([(n, r, _mk(f)) for n, f, r in tests]))


def floor_band(short, long_, mix, gamma, C, c, lo, hi):
    z, w = Profile(short, mix[0]).mass, Profile(long_, mix[1]).mass
    d, pmin, x = short[0], quo(1 + quo(lo, 2), 1 + lo), Q(2, 5)
    v = 1 + rho_box(x).lo
    coarse = quo(d, x) * v * (1 - pmin * v) + gamma * z.hi * z.hi
    need(pmin * v > 1 and coarse < 0, "coarse H near zero")
    stack, leaves, largest = [(x, lo, 0)], 0, coarse
    while stack:
        a, b, n = stack.pop()
        v = 1 + IV(rho_box(b).lo, rho_box(a).hi)
        k, coeff = quo(1, b), Q(1)
        for j in range(1, 65):
            coeff *= 2 * a if j == 1 else quo(j - 1 - 2 * b, j)
            k += quo(coeff, j - a)
        need(pmin * v.lo > 1, "DC sign")
        ub = d * k * v.lo * (1 - pmin * v.lo) + gamma * z.hi * z.hi - C * (z - c * w * v).sq().lo
        if ub < 0: leaves += 1; largest = max(largest, ub)
        else:
            need(n < 24, "uniform DC rectangle")
            m = quo(a + b, 2); stack.extend([(a, m, n + 1), (m, b, n + 1)])
    p = quo(1 + quo(hi, 2), 1 + hi)
    _, rem, kt = spectral_terms(hi, 16)
    need(kt + quo(rem, 17 - hi) < 4, "floor upper kernel")
    N, _, slack, tail = poisson_spec_test(rho_box(hi), p, gamma, C, c, short, long_, Q(4), hi, mix, True)
    return leaves, largest, N, slack, tail


def dc_only_counterexample():
    H, p, gamma, C, c = map(Q, [".4351", ".848409", ".16848", ".32008", ".045437"])
    short, long_ = tuple(map(Q, ["3.682", ".737", "1.1002"])), tuple(map(Q, ["104.995", ".4793", ".8933"]))
    z, w, rh, (terms, rem, _) = Profile(short), Profile(long_), rho_box(H), spectral_terms(H, 16)
    out = []
    for f in (Q(0), Q(".075")):
        Z, W = (z.transform(f, Q(0)), w.transform(f, Q(0))) if f else (z.mass, w.mass)
        r = rh.div(IV(cosh_iv(PI.lo * f).lo, cosh_iv(PI.hi * f).hi)).round()
        k = sum(quo(wt, v * v + f * f) for wt, v in terms)
        v = 1 + r
        F = short[0] * IV(k, k + quo(rem, 17 - H)) * v * (1 - p * v) + gamma * Z.sq() - C * (Z - c * W * v).sq()
        need(F.lo > 0 if not f else F.hi < 0, "DC-only witness")
        out.append((str(f), floors(F.lo), str(-int(floors(-F.hi)))))
    return out


def universal_dc():
    g0, m, KMIN, hcut = Q("0.589"), Q(19, 40), Q(19, 5), Q(21, 50)
    hmax, p0 = quo(2 * g0 - 1, 1 - g0), quo(1, 2 * g0)
    knots = [normal_knots(Q(j, 40)) for j in range(-100, 241)]
    mn = min(min(quo(z.lo * z.lo, 2) + m * z.lo - h.hi, quo(v.lo * v.lo, 2) + m * v.lo - u.hi)
             - quo((v.hi - z.lo) ** 2, 8) for (z, h), (v, u) in zip(knots, knots[1:]))
    need(mn > 0 and Q(2, 5) < m, "universal normal chords")
    need(log_iv(((2 * PI).sqrt() * (6 + Q(1, 6))).hi).hi < m * 6 and Q(1, 6) < m, "large-t universal entropy")
    kap, rho = iv(quo(1 - p0, p0)).sqrt().hi, rho_box(hmax).lo
    const = (m * (1 - p0) * iv(quo(14 * p0, 6 * KMIN)).sqrt()).hi
    need(p0 * (1 + rho_box(hcut).lo) - 1 > const and p0 * (1 + rho) - 1 > quo(const, 2), "universal DC")
    near = quo(1 + 2 * hcut, 2) * (1 - quo((1 - hcut) * Q(1, 4), 4))
    need(1 - near * near < Q(1, 4), "tiny-support bound")
    def coeffs(lo, hi, N=8):
        cs, l, u = [(Q(1, 2), Q(1, 2), lo, hi)], Q(1), Q(1)
        for j in range(1, N + 1):
            l *= 2 * lo if j == 1 else quo(j - 1 - 2 * hi, j)
            u *= 2 * hi if j == 1 else quo(j - 1 - 2 * lo, j)
            cs.append((quo(l, 2), quo(u, 2), j - hi, j - lo))
        return cs, 1 - sum(t[0] for t in cs), N + 1 - hi
    cs, tail, rt = coeffs(hcut, hmax)
    need(quo((sum(quo(2 * u, rl) for _, u, rl, _ in cs) + quo(2 * tail, rt)) * (1 - quo(rho, kap)), 9) < Q(1, 4), "long support")
    @lru_cache(maxsize=None)
    def moments(x):
        ex = exp_iv(-x)
        return ex, (1 - ex).div(x).round(), (2 * (x - 1 + ex)).div(x * x).round()
    bands, stack, leaves, worst = [Q(j, 40) for j in range(1, 13)], [(Q(1, 4), Q(9), hcut, hmax, 0)], 0, Q(0)
    while stack:
        dl, dh, hl, hh, lev = stack.pop()
        cs, tail, rt = coeffs(hl, hh)
        bins = [quo(sum(quo(2 * l * rl, rh * rh + v * v) for l, _, rl, rh in cs) * rho,
                    kap * cosh_iv(PI.hi * v).hi * 40 * PI.hi) for v in bands]
        e0, _, m20 = moments(rt * dl)
        Kd, I2 = tail * e0.hi, tail * m20.hi
        I1 = Q(0)
        for l, u, rl, rh in cs:
            e, _, m2 = moments(rl * dl); Kd += u * e.hi; I2 += u * m2.hi; I1 += l * moments(rh * dh)[1].lo
        beta = quo(2 * I1, 1 + Kd)
        res = sum(b * max(Q(0), 1 - quo((quo(v * dh, 2)) ** 2, 6) - beta) ** 2 for b, v in zip(bins, bands))
        bd = I2 - 2 * beta * I1 + quo(beta * beta * (1 + Kd), 2) - res
        if bd < Q(1, 4): leaves += 1; worst = max(worst, bd)
        else:
            need(lev < 20, "universal bridge box")
            if dh - dl > 12 * (hh - hl): m0 = quo(dl + dh, 2); kids = [(dl, m0, hl, hh), (m0, dh, hl, hh)]
            else: h0 = quo(hl + hh, 2); kids = [(dl, dh, hl, h0), (dl, dh, h0, hh)]
            stack.extend([(*a, lev + 1) for a in kids])
    return leaves, str(-int(floors(-worst))), floors(mn)


def verify(cert_path=None):
    t = load_strict_json(cert_path or DEFAULT_CERT)
    s, g, packing, lines, slack, leaves, level, spec, tail = check(t)
    count = negative_controls(t)
    old = (tuple(map(Q, ["3.5", ".73", "1.096"])), tuple(map(Q, ["36", ".508", ".928"])),
           (Q(0), Q(0)), Q(".223"), Q(".275"), Q(".045"), Q(".436246"), Q(".436252"))
    new = (tuple(map(Q, t["short"])), tuple(map(Q, t["long"])), tuple(map(Q, t["mix"])),
           rational(t["gamma"]), rational(t["C"]), rational(t["c"]), Q(".435950"), Q(".435957"))
    fb_old, fb_new = floor_band(*old), floor_band(*new)
    return {
        "module": "02_f2_u34_mixture_058949_wall", "s": str(s), "g": str(g),
        "kernel_leaves": packing[0], "normal_segments": lines, "freq_leaves": leaves,
        "negative_controls": count, "floor_old_dc": fb_old[0], "floor_new_dc": fb_new[0],
        "dc_witness": dc_only_counterexample(), "universal_bridge_boxes": universal_dc()[0],
    }


if __name__ == "__main__":
    run_cli(verify)
