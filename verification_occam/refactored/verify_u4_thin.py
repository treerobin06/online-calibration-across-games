#!/usr/bin/env python3
"""Refactored thin verifier for 12_f4_u4_g4_unconditional (U4 G4 unconditional)."""
from collections import defaultdict
from copy import deepcopy
from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from gf1_exact_kernel import (
    Q, V3_MODULES, audit_python_source, load_strict_json, need, quo,
    run_cli, run_negative_controls,
)

MOD_DIR = V3_MODULES.joinpath("12_f4_u4_g4_unconditional")


def arithmetic():
    for s in (Q(0), Q(1, 2), Q(1)):
        a, g = 1 + quo(s, 2), quo(1 + s, 2 + s)
        need(2 - quo(1, a) == 2 * g and 2 + quo(s, a) == 4 * g, "paired gain exponents")
        need(quo(3 + s, 2 + s) == 2 - g and 2 - g + 3 * (1 - g) == 5 - 4 * g, "transfer exponents")
        need(1 - g == quo(1, 2 + s) and quo(2 * a, 2 + s) == 1, "critical powers")
    need(10 * Q(1, 3) > 3, "filler cancellation for s<=1")
    need(Q(7**4 * 8**2, 1024**2) < 1, "cap budget at maximal H'")
    need(Q(17, 96) ** 2 - Q(1, 32) == Q(1, 9216), "near/far worst endpoint")
    need(quo(Q(1, 8), 12) == Q(1, 96), "far-only cutoff")
    need(1 - 6 * Q(3, 16) < 0 and quo(Q(3, 16), 3) == Q(1, 4) ** 2, "block noise")
    s = Q(6701828486521, 17514956816800)
    g = quo(1 + s, 2 + s)
    need(g == Q(24216785303321, 41731742120121), "W17 parameter")
    q = 5 - 4 * g
    need(q == Q(111791569387321, 41731742120121) and q < Q("2.678814"), "strict decimal exponent")
    for t in range(1, 10001):
        j = t.bit_length(); N = t * j**3; D = N.bit_length()
        need(j <= D <= 4 * j and t * D**3 <= 64 * N and N <= t * D**3, "finite horizon inflation")
    return str(q)


def reroot():
    n, k = 64, 4
    law = {(): Q(1, 2), **{tuple(range(ln)): Q(1, 4 * (n - 1)) for ln in range(1, n)}, tuple(range(n)): Q(1, 4)}
    exp_len = lambda w: sum(len(a) * p for a, p in w.items())
    def suffix(w, pre, cap=None):
        out, total = defaultdict(Q), Q(0)
        for a, p in w.items():
            if a[:len(pre)] != pre:
                continue
            total += p; v = a[len(pre):]; out[v if cap is None else v[:cap]] += p
        return {a: quo(p, total) for a, p in out.items()}
    def floor_guard(w):
        prefs = {a[:m] for a in w for m in range(1, len(a) + 1)}
        return min(min(sum(p for a, p in suffix(w, h).items() if all(d * (v - h[-1]) > 0 for v in a))
                       for d in (-1, 1)) for h in prefs)
    old = floor_guard(law)
    need(old > 0 and sum(law.values()) == 1 and exp_len(law) >= 4 * k, "rare-law premise")
    root, r = exp_len(suffix(law, (), k)), suffix(law, tuple(range(k)), k)
    need(root < Q(k, 2) and exp_len(r) >= Q(k, 2) and floor_guard(r) >= old, "prefix re-root feasibility")
    return str(root), str(exp_len(r))


def pair():
    law = {(1, 0): Q(1, 4), (1, 2): Q(1, 4), (1,): Q(1, 4), (): Q(1, 4)}
    ty = lambda x: int(x == 1)
    cnt = {u: sum(q * sum(ty(x) == u for x in a) for a, q in law.items()) for u in (0, 1)}
    out = defaultdict(Q)
    for a, p in law.items():
        for inner in product(law.items(), repeat=len(a)):
            new, mass = [], p
            for x, (b, q) in zip(a, inner):
                mass *= q; new.extend(3 * x + 2 - y for y in b if ty(y) == ty(x))
            out[tuple(new)] += mass
    ez = sum(len(a) * p for a, p in out.items())
    need(sum(out.values()) == 1 and ez == sum(v * v for v in cnt.values()), "pair law")
    need(ez >= Q(1, 2) * (sum(cnt.values()) ** 2), "matching Cauchy")
    asym, aout = {(1, 0): Q(1, 2), (1, 2): Q(1, 4), (1,): Q(1, 4)}, defaultdict(Q)
    for a, p in asym.items():
        for inner in product(asym.items(), repeat=len(a)):
            new, mass = [], p
            for x, (b, q) in zip(a, inner):
                mass *= q; new.extend(3 * x + 2 - y for y in b)
            aout[tuple(new)] += mass
    tot4 = sum(p for w, p in aout.items() if w and w[0] == 4)
    gp4 = quo(sum(p for w, p in aout.items() if w and w[0] == 4 and all(v > 4 for v in w[1:])), tot4)
    gm4 = quo(sum(p for w, p in aout.items() if w and w[0] == 4 and all(v < 4 for v in w[1:])), tot4)
    need(gp4 == Q(3, 8) and gm4 == Q(3, 8), "reflected guard balancing")
    return str(ez), str(gp4)


def check_finite(facts, data):
    exact = {
        7: Q(62325344088585936279956156303834328099331, 37377359114203002417511304116188175479058),
        8: Q(371665466132667813430371414730077144484440591153393285396661927843599186160644074227,
             204949617685330841867026453256252726462949606474710325869770556982783321032839073920),
    }
    ends = {7: ("1.6674624", "1.6674625", "1.6803848", "1.8325857"),
            8: ("1.8134479", "1.8134480", "1.8270874", "2.0027239")}
    priorF = {7: Q(3225647, 2000000), 8: Q(28116687, 16000000)}
    expected = {7: Q(12902585923, 8000000000), 8: Q(1405834217, 800000000)}
    need(len(facts) == 4, "pdf digit extract must have 4 rows")
    need(set(data) == {"7", "8"}, "policy scope")
    out = {}
    for t in (7, 8):
        oo, lv = exact[t], ends[t]
        need(facts[t - 7] == [str(t), *lv] and facts[t - 5] == [str(t), str(oo.numerator), str(oo.denominator)],
             "Appendix E digits")
        p = data[str(t)]; z, S = p["weights"], p["total"]
        need(type(S) is int and S == 10**9 and len(z) == 2**t - 1, "policy shape")
        for row in z:
            need(len(row) == 9 and all(type(w) is int and w >= 0 for w in row) and sum(row) == S, "policy weights")
        worst = Q(0)
        for bits in product((0, 1), repeat=t):
            B, idx = [Q(0)] * 9, 0
            for y in bits:
                for j, w in enumerate(z[idx]):
                    B[j] += Q(w, S) * (y - Q(j, 8))
                idx = 2 * idx + 1 + y
            sc = sum(map(abs, B))
            if sc > worst:
                worst = sc
        lo, hi, va, va_hi = map(Q, lv)
        need(worst == expected[t] and worst < priorF[t] < lo <= oo <= hi < va <= va_hi, "finite strict chain")
        out[f"T{t}"] = str(worst)
    return out


def verify(cert_dir=None):
    audit_python_source(__file__)
    base = Path(cert_dir) if cert_dir else MOD_DIR
    q_exp = arithmetic()
    reroot()
    pair()
    facts = [x.split() for x in base.joinpath("appendix_e_digits.txt").read_text(encoding="utf-8").splitlines()]
    data = load_strict_json(base.joinpath("finite_policies.json"))
    fin = check_finite(facts, data)
    def _tmp_data(fn):
        bad = deepcopy(data); fn(bad); check_finite(facts, bad)
    def _tmp_facts(fn):
        bad = deepcopy(facts); fn(bad); check_finite(bad, data)
    negs = run_negative_controls([
        ("bad_total", "policy shape", lambda: _tmp_data(lambda d: d["7"].__setitem__("total", 10**9 + 1))),
        ("bad_weight_sum", "policy weights", lambda: _tmp_data(
            lambda d: d["7"]["weights"][0].__setitem__(0, d["7"]["weights"][0][0] + 1))),
        ("bad_neg_weight", "policy weights", lambda: _tmp_data(
            lambda d: (d["7"]["weights"][0].__setitem__(0, -1),
                       d["7"]["weights"][0].__setitem__(1, d["7"]["weights"][0][1] + d["7"]["weights"][0][0] + 2)))),
        ("bad_appendix_digit", "Appendix E digits", lambda: _tmp_facts(lambda f: f[0].__setitem__(1, "1.6674623"))),
    ])
    return {
        "module": "12_f4_u4_g4_unconditional",
        "q_exp": q_exp,
        "finite_T7_T8": fin,
        "negative_controls": len(negs),
    }


if __name__ == "__main__":
    run_cli(verify)
