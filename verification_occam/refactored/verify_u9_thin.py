#!/usr/bin/env python3
"""Refactored thin verifier for 11_f4_u9_o3_lt_v3_separation (U9 O(T) payoff-tree oracle)."""
from copy import deepcopy
from functools import lru_cache
from itertools import product
from math import lcm
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from gf1_exact_kernel import (
    Q, V3_MODULES, audit_python_source, load_strict_json, need, quo,
    run_cli, run_negative_controls,
)

MOD_DIR = V3_MODULES.joinpath("11_f4_u9_o3_lt_v3_separation")
GRID = [(i, j, 12 - i - j) for i in range(13) for j in range(13 - i)]


def orbit(t):
    u = []
    for j in t:
        if j not in u:
            u.append(j)
    return "".join(str(u.index(j)) for j in t)


def verify_ob(d):
    T, oracle = d["T"], Q(d["O"])
    seq, orbs = list(product(range(3), repeat=T)), d["orbits"]
    ids = [orbs.index(orbit(w)) for w in seq]
    nobs = [ids.count(i) for i in range(len(orbs))]
    p = [Q(x) for x in d["prior"]]
    need(sum(p) == 1 and min(p) >= 0, "prior")
    weights = [quo(p[j], nobs[j]) for j in ids]
    sc = lcm(*(x.denominator for x in weights))
    w = [int(x * sc) for x in weights]
    ds = [[k for k, v in enumerate(GRID) if sum(any(n * c % 12 == 0 for n in range(1, h + 1)) for c in v) >= 2]
          for h in range(T + 1)]

    @lru_cache(None)
    def score(ledger):
        return sum(sum(abs(12 * c[k] - sum(c) * GRID[j][k]) for k in range(3)) for j, *c in ledger)

    @lru_cache(None)
    def transitions(s, q):
        old = {i: tuple(c) for i, *c in s}
        c = old.get(q, (0, 0, 0))
        out = []
        for y in range(3):
            z = list(c); z[y] += 1; a = dict(old); a[q] = z
            out.append(tuple(sorted((i, *c1) for i, c1 in a.items())))
        return out

    @lru_cache(None)
    def dp(s, r, z):
        if not r:
            return w[z] * score(s)
        cand = set(ds[r]) | {k for k, *c in s}
        if r == 1:
            base = score(s)
            fresh = min(sum(w[3 * z + y] * (base + 24 * (h != y)) for y in range(3)) for h in range(3))
            return min([fresh] + [sum(w[3 * z + y] * score(st) for y, st in enumerate(transitions(s, q))) for q, *c in s])
        return min(sum(dp(st, r - 1, 3 * z + y) for y, st in enumerate(transitions(s, q))) for q in cand)

    low = Q(dp((), T, 0), 12 * sc)
    need(low == oracle == Q(d["prior_BR"]), "exact Bayes lower mismatch")
    upper, su = [Q(0)] * len(orbs), Q(0)
    for elem in d["primal_support"]:
        p0, mass = elem["policy"], Q(elem["mass"])
        need(mass >= 0, "negative mixture")
        su += mass
        if p0 is None:
            r = [Q(4 * T, 3)] * len(orbs)
        else:
            need(len(p0) == (3**T - 1) // 2, "broken deterministic policy")
            cnt = [0] * len(orbs)
            for seqid, ss in enumerate(seq):
                off = z = 0; ledger = ()
                for y in ss:
                    q = p0[off + z]
                    need(type(q) is int and 0 <= q < len(GRID), "bad forecast id")
                    ledger = transitions(ledger, q)[y]
                    off = 3 * off + 1; z = 3 * z + y
                cnt[ids[seqid]] += score(ledger)
            r = [Q(x, 12 * n) for x, n in zip(cnt, nobs)]
        need(r == [Q(x) for x in elem["row"]], "policy payoff vector mismatch")
        for i, x in enumerate(r):
            upper[i] += mass * x
    need(su == 1 and max(upper) == oracle, "upper max mismatch")
    return {"O": str(low), "support": len(d["primal_support"]), "dp_calls": dp.cache_info().currsize}


def verify(cert_dir=None):
    audit_python_source(__file__)
    base = Path(cert_dir) if cert_dir else MOD_DIR
    oracles = {}
    docs = {}
    for t in (2, 3, 4):
        d = load_strict_json(base.joinpath(f"O{t}.json"))
        docs[t] = d
        oracles[f"O{t}"] = verify_ob(d)
    def _tmp(fn):
        bad = deepcopy(docs[2]); fn(bad); verify_ob(bad)
    negs = run_negative_controls([
        ("bad_O", "exact Bayes lower mismatch", lambda: _tmp(lambda e: e.update(O="3"))),
        ("bad_prior", "prior", lambda: _tmp(lambda e: e["prior"].__setitem__(0, "3/4"))),
        ("bad_row", "policy payoff vector mismatch", lambda: _tmp(lambda e: e["primal_support"][0]["row"].__setitem__(0, "99"))),
        ("bad_mass", "upper max mismatch", lambda: _tmp(lambda e: e["primal_support"][0].update(mass="0"))),
        ("bad_policy", "bad forecast id", lambda: _tmp(lambda e: e["primal_support"][0]["policy"].__setitem__(0, -1))),
    ])
    return {
        "module": "11_f4_u9_o3_lt_v3_separation",
        "oracles": oracles,
        "negative_controls": len(negs),
    }


if __name__ == "__main__":
    run_cli(verify)
