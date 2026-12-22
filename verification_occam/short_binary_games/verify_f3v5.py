#!/usr/bin/env python3
"""Exact, offline verification of the two unrestricted game values."""
import ast
import json
import sys
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
from time import monotonic_ns

HERE = Path(__file__).resolve().parent
LIB = HERE / "certlib"
sys.path.insert(0, str(LIB))
import fractional as f
import previous as v
import crosscheck as fresh


def strict_json(path):
    def obj(pairs):
        d = dict(pairs)
        v.need(len(d) == len(pairs), "duplicate JSON key")
        return d
    def bad(s):
        raise ValueError("non-integer JSON literal: " + s)
    return json.loads(path.read_text(), parse_float=bad, parse_constant=bad, object_pairs_hook=obj)


def main():
    v.need(__debug__, "requires Python without -O")
    for name in ("fractional.py", "previous.py", "crosscheck.py"):
        tree = ast.parse((LIB / name).read_text())
        v.need(not any(isinstance(n, ast.Div) or
                       isinstance(n, ast.Constant) and type(n.value) in (float, complex)
                       for n in ast.walk(tree)), "nonexact proof arithmetic")
    start = monotonic_ns()
    ref = strict_json(LIB / "certificates/F3_EXACT.json")
    poly = f.value_poly()
    octic = (2278,5952,-5529,-20418,-17799,-8948,-2072,80,288)
    v.need(tuple(f.prim(f.C)) == octic, "published octic")
    prior = v.fractional(v.load("F", 3))
    actual, fractional, neg = f.fcheck(ref, poly, prior)
    v.need(actual["isolator"] == [str(Q(i, 10**24)) for i in
           (927334759960289736618699,927334759960289736618700)], "published isolator")
    print("F3: degree 32, 7 unit-mass nodes, 8 equal-cost leaves, 11 prices;",
          "48 continuum word inequalities, 14 endpoint inequalities, 102 positivity regions.", flush=True)
    print("F3: 15 x 13 contact system has rank 13. Sealed policy, prior and node duals agree.", flush=True)
    fresh.fractional(ref, f)
    c = v.load("A", 5)
    nleaves, active = fresh.adaptive(c, v)
    print("Independent forward checks: F3 all leaves; V5", nleaves, "leaves,", active, "positive-probability leaves under one best response.", flush=True)
    exact_target = v.K(Q(150355421391646127017,88548137135958320912),
                       Q(-7839042574940151,88548137135958320912))
    v.need(2512**2 < v.R < 2513**2 and v.R == 6312385, "radicand")
    def bind(d):
        v.need(v.exact(d["upper"]) == v.exact(d["lower"]) == exact_target, "published radical")
    bind(c)
    v.single_label()
    roots = v.parallel_roots(c)
    lo, hi, inner = v.adaptive(c, roots)
    v.need(lo == hi == exact_target and len(roots) == 74, "matching continuum game")
    prices = {v.exact(p) for row in c["policy"] for p, *_ in row}
    x = v.K(Q(2861,21528), Q(1,21528))
    half = {Q(0),Q(1,4),Q(13,54),Q(1,2),x}
    v.need(prices == half | {1-p for p in half} and len(prices) == 9, "policy dictionary")
    v.need(c["policy"][0][0][:2] == ["1/2","1"] and c["dual"][-1][3] == "1/2", "root witnesses")
    nouter = sum(n for _, n in roots.values())
    print("V5: primal and continuum dual coincide at", str(lo), flush=True)
    print("V5:", len(c["policy"]), "policy records,", len(c["dual"]), "dual nodes,",
          len(roots), "outer root boxes,", nouter, "outer and", inner, "inner cached states.", flush=True)
    def reject(label, fn):
        try:
            fn()
        except ValueError:
            neg.append(label)
            return
        raise ValueError("tamper accepted: " + label)
    def changed(chg, label, test):
        d = deepcopy(c)
        chg(d)
        reject(label, lambda: test(d))
    replay = lambda d: v.adaptive(d, roots)
    changed(lambda d: d["policy"][0][0].__setitem__(1,"1/2"),
            "V5-policy-mass", replay)
    changed(lambda d: d["dual"][-1][-1].pop(0), "V5-root-gap", replay)
    changed(lambda d: d["dual"][-1].__setitem__(3,"2/3"), "V5-root-prior", replay)
    changed(lambda d: d["dual"][85].__setitem__(3,"1/2"), "V5-adaptive-prior", replay)
    changed(lambda d: d["dual"][85][5].__setitem__(0,"1"), "V5-affine-prior", replay)
    changed(lambda d: d.__setitem__("lower",str(lo+v.K(0,Q(1,10**60)))),
            "V5-claimed-radical", bind)
    def sealed_change(key, alter):
        data = deepcopy(ref)
        alter(data)
        reject(key, lambda: v.need(data == actual, "reconstructed exact certificate mismatch"))
    sealed_change("F3-encoded-mass",lambda d: d["policy"][0][0][1].__setitem__(1, 0))
    sealed_change("F3-encoded-prior",lambda d: d["leaf_prior"][0].__setitem__(1, 0))
    print("REJECTED", len(neg), "tamper tests:", ", ".join(neg), flush=True)
    payload = {"status":"EXACT_BOTH", "job_id":"gf1-w5-f3v5",
               "F3":{"game":"fractional fixed-string", "minimal_polynomial_low_first":list(poly),
                     "isolator_open":ref["isolator"], "witness":"certlib/certificates/F3_EXACT.json",
                     "value_power_basis":actual["value"], "checks":fractional},
               "V5":{"game":"adaptive point, simultaneous current round",
                     "radicand":v.R,"value_a_plus_b_sqrt":[str(lo.a), str(lo.b)],
                     "witness":"certlib/certificates/A5.json","policy_records":len(c["policy"]),
                     "dual_nodes":len(c["dual"]),"prices":len(prices),"ordinary_root_boxes":len(roots),
                     "primal_leaves":nleaves, "best_response_positive_leaves":active,
                     "outer_state_count":nouter,"inner_state_count":inner},
               "tamper_rejections":neg, "verification":"exact integer, Fraction and ordered algebraic arithmetic"}
    if sys.argv[1:] == ["--emit"]:
        (HERE/"RESULT.json").write_text(json.dumps(payload,indent=2)+"\n")
    else:
        v.need(not sys.argv[1:], "usage: verify_f3v5.py [--emit]")
        v.need(payload == strict_json(HERE/"RESULT.json"), "published result mismatch")
    print("PASS BOTH EXACT; elapsed_ms =", (monotonic_ns()-start)//10**6, flush=True)


if __name__ == "__main__":
    main()
