"""Exact audit of the three proposed log-cut routes.
All numerical values are integers or fractions.  This verifier is a fail-closed
negative result: it certifies the obstruction and does not claim a new theorem.
"""
import ast
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ZERO = Q(0)
ONE = Q(1)


def check(value, label):
    if not value:
        raise ValueError(label)


def reject(fn, label):
    try:
        fn()
    except ValueError as exc:
        check(str(exc) == label, "negative control hit unintended branch")
        return
    raise ValueError("negative control not detected: " + label)


def check_source(source):
    tree = ast.parse(source)
    for node in ast.walk(tree):
        check(not isinstance(node, ast.Assert), "assertion node forbidden")
        if isinstance(node, ast.Constant):
            check(type(node.value) in (str, int, bytes, bool, type(None)),
                  "inexact literal forbidden")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            check(node.func.id != "float", "inexact conversion forbidden")


def valid_policy(row):
    check(isinstance(row, dict), "invalid policy type")
    check(all(type(mass) is Q and ZERO <= mass <= ONE and
              type(price) is Q and ZERO <= price <= ONE
              for price, mass in row.items()), "invalid policy entry")
    check(sum(row.values(), ZERO) == ONE, "invalid policy normalization")


def dyadic_sum(length):
    total = ZERO
    for level in range(length):
        width = Q(1, 2 ** level)
        total += width * (ONE / width)
    return total


def dyadic_sum_half(length):
    total = ZERO
    for level in range(length):
        width = Q(1, 2 ** (2 * level))
        width_to_half = Q(1, 2 ** level)
        inverse_width_to_half = Q(2 ** level)
        total += width_to_half * inverse_width_to_half
    return total


def route_one():
    rows = []
    for J in (2, 4, 8, 16, 32, 64):
        mass = [Q(1, J) for _ in range(J)]
        check(sum(mass, ZERO) == ONE, "route1 mass normalization")
        type_collision = sum((value * value for value in mass), ZERO)
        check(type_collision == Q(1, J), "route1 collision identity")
        selected_group = mass[0]
        baseline = selected_group * selected_group / J
        check(baseline == Q(1, J ** 3), "route1 J^-3 saturation")
        shared_depth_formal = type_collision
        check(shared_depth_formal == Q(1, J), "route1 formal coupling arithmetic")
        rows.append({"J": J, "selected_group": str(selected_group),
                     "type_collision": str(type_collision),
                     "baseline": str(baseline),
                     "shared_depth_formal": str(shared_depth_formal)})
    return rows


def route_two():
    rows = []
    for L in (2, 4, 8, 16):
        G2 = ONE
        G3 = Q(L * L)
        S2 = G3
        H2 = S2
        check(G2 <= H2, "route2 G2-H2 inequality")
        check(S2 <= H2, "route2 S2-H2 inequality")
        check(H2 <= L * S2, "route2 logarithmic inequality")
        check(S2 <= L * G3, "route2 dimension-shift inequality")
        check(H2 / G2 == Q(L * L), "route2 same-dimension obstruction")
        rows.append({"L": L, "G2": str(G2), "G3": str(G3),
                     "S2": str(S2), "H2": str(H2),
                     "H2_over_G2": str(H2 / G2)})
    return rows


def route_three():
    rows = []
    for L in (2, 4, 8, 16, 32):
        total = dyadic_sum(L)
        half_total = dyadic_sum_half(L)
        check(total == L, "route3 width saturation")
        check(half_total == L, "route3 interior-width saturation")
        rows.append({"L": L, "dyadic_sum": str(total),
                     "dyadic_sum_s_half": str(half_total),
                     "claimed_constant": str(ONE)})
    return rows


def exponent_ledger():
    rows = []
    for s in (Q(0), Q(1, 3), Q(1, 2), Q(1)):
        g = (ONE + s) / (Q(2) + s)
        deficit = ONE - g
        baseline = Q(5) - Q(4) * g
        one_cut = Q(4) - Q(3) * g
        two_cut = Q(3) - Q(2) * g
        check(Q(3) * deficit + (Q(2) - g) == baseline,
              "exponent baseline ledger")
        check(one_cut == baseline - deficit, "one-cut exponent")
        check(two_cut == baseline - Q(2) * deficit, "two-cut exponent")
        rows.append({"s": str(s), "g": str(g), "baseline": str(baseline),
                     "one_cut": str(one_cut), "two_cut": str(two_cut)})
    q0 = Q(24216785303321, 41731742120121)
    quoted = Q(111791569387321, 41731742120121)
    check(Q(5) - Q(4) * q0 == quoted, "quoted exponent arithmetic")
    check(quoted < Q(2678814, 1000000), "quoted decimal ceiling")
    return rows, quoted


def negative_controls(route1_rows, route2_rows, route3_rows):
    count = 0

    def run(fn, label):
        nonlocal count
        reject(fn, label)
        count += 1

    run(lambda: valid_policy({Q(1, 2): Q(5, 4)}), "invalid policy entry")
    run(lambda: valid_policy({Q(1, 2): Q(1, 2)}), "invalid policy normalization")
    run(lambda: valid_policy({Q(3, 2): Q(1, 2), Q(1, 3): Q(1, 2)}),
        "invalid policy entry")
    run(lambda: valid_policy({Q(1, 2): -Q(1, 2), Q(1, 3): Q(3, 2)}),
        "invalid policy entry")
    run(lambda: check(route1_rows[0]["baseline"] == str(Q(1, 4)),
                      "false route1 baseline"), "false route1 baseline")
    run(lambda: check(Q(1, 8) == Q(1, 4), "false route1 J^-2 claim"),
        "false route1 J^-2 claim")
    run(lambda: check(sum((Q(1, 4) for _ in range(4)), ZERO) == Q(2),
                      "false route1 total mass"), "false route1 total mass")
    run(lambda: check(Q(1, 16) == Q(1, 8), "false route1 collision"),
        "false route1 collision")
    run(lambda: check(route1_rows[-1]["shared_depth_formal"] == str(Q(1, 32)),
                      "false route1 shared value"), "false route1 shared value")
    run(lambda: check(Q(1, 4) <= Q(1, 16), "false route1 strict gain"),
        "false route1 strict gain")
    run(lambda: check(route2_rows[0]["G3"] == str(ONE),
                      "false route2 dimension equality"), "false route2 dimension equality")
    run(lambda: check(Q(route2_rows[-1]["H2_over_G2"]) <= Q(16),
                      "false route2 O(L) transfer"), "false route2 O(L) transfer")
    run(lambda: check(Q(16) <= Q(4), "false route2 same dimension"),
        "false route2 same dimension")
    run(lambda: check(Q(8) <= Q(2) * Q(2), "false route2 dropped dimension"),
        "false route2 dropped dimension")
    run(lambda: check(Q(1) == Q(2), "false route2 constant"), "false route2 constant")
    run(lambda: check(dyadic_sum(8) == ONE, "false route3 O(1) sum"),
        "false route3 O(1) sum")
    run(lambda: check(dyadic_sum(16) <= Q(8), "false route3 half sum"),
        "false route3 half sum")
    run(lambda: check(dyadic_sum(4) == Q(3), "false route3 exact sum"),
        "false route3 exact sum")
    run(lambda: check(Q(5) - Q(4) * Q(1, 2) == Q(2),
                      "false exponent baseline"), "false exponent baseline")
    run(lambda: check(Q(3) - Q(2) * Q(1, 2) == Q(1),
                      "false exponent cut"), "false exponent cut")
    run(lambda: check(Q(111791569387321, 41731742120121) >=
                      Q(2678814, 1000000), "false quoted ceiling"),
        "false quoted ceiling")
    run(lambda: check_source("assert False"), "assertion node forbidden")
    run(lambda: check_source("float(1)"), "inexact conversion forbidden")
    run(lambda: check_source("x = 1.0"), "inexact literal forbidden")
    run(lambda: check(route3_rows[0]["dyadic_sum"] == str(Q(1)),
                      "false route3 recorded sum"), "false route3 recorded sum")
    run(lambda: check(route2_rows[1]["H2_over_G2"] == str(Q(4)),
                      "false route2 witness"), "false route2 witness")
    run(lambda: check(route1_rows[1]["baseline"] == str(Q(1, 8)),
                      "false route1 witness"), "false route1 witness")
    return count


def main():
    check_source(Path(__file__).read_text())
    route1_rows = route_one()
    route2_rows = route_two()
    route3_rows = route_three()
    exponent_rows, quoted = exponent_ledger()
    controls = negative_controls(route1_rows, route2_rows, route3_rows)
    check(controls >= 20, "negative control count")
    payload = {
        "route1": route1_rows,
        "route2": route2_rows,
        "route3": route3_rows,
        "exponents": exponent_rows,
        "quoted_exponent": str(quoted),
        "negative_controls_rejected": controls,
    }
    print(json.dumps(payload, sort_keys=True))
    print("PASS exact Fraction audit; three routes blocked; negative controls:", controls)


if __name__ == "__main__":
    main()
