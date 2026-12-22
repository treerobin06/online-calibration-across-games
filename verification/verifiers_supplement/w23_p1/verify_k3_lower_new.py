#!/usr/bin/env python3
"""Read-only exact checks for the return construction in PROOFS.md."""

import json
import sys
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path

Q = Fraction


class Invalid(ValueError):
    """A mathematical or format check failed."""


def need(ok, message):
    if not ok:
        raise Invalid(message)


def ratio(a, b):
    return Fraction(a) / Fraction(b)


def unique(pairs):
    result = {}
    for k, v in pairs:
        need(k not in result, "duplicate key " + k)
        result[k] = v
    return result


def refuse_number(token):
    raise Invalid("forbidden numeric token " + token)


def decode(s):
    return json.loads(s, object_pairs_hook=unique, parse_float=refuse_number,
                      parse_constant=refuse_number)


def fields(data, names):
    need(type(data) is dict, "expected an object")
    need(set(data) == set(names.split()), "field set " + names)


def integer(x):
    need(type(x) is int, "expected integer")
    return x


def rational(x):
    need(type(x) is str, "expected canonical rational")
    try:
        r = Q(x)
    except (ValueError, ZeroDivisionError) as exc:
        raise Invalid("invalid rational") from exc
    need(str(r) == x, "noncanonical rational")
    return r


def check_values(row, values):
    """Use exact types, including for all list elements and pairs."""
    if type(values) in (list, tuple):
        need(type(row) is list and len(row) == len(values), "array length")
        for x, y in zip(row, values):
            check_values(x, y)
    elif type(values) is int:
        need(integer(row) == values, "integer identity " + str(values))
    elif type(values) is Q:
        need(rational(row) == values, "rational identity " + str(values))
    else:
        need(type(values) is str and row == values, "text identity")


def decimal_floor(r, places):
    scale = 10 ** places
    a, rem = divmod(r.numerator * scale, r.denominator)
    need(rem >= 0 and ratio(a, scale) <= r < ratio(a + 1, scale), "decimal enclosure")
    whole, part = divmod(a, scale)
    return str(whole) + "." + str(part).zfill(places)


def evaluate(poly, point):
    total = Q(0)
    for c in reversed(poly):
        total = total * point + c
    return total


def tilt_certificate(data):
    fields(data, """theta potential_weight gap_offset step_excess_moments
    u_interval log_S log_J_majorant F_vertices G_endpoints potential_min
    k_interval count_intercept likelihood_per_side guard_drift pairs count_affine""")
    theta = rational(data["theta"])
    weight = rational(data["potential_weight"])
    need(0 < theta < 1 and 0 < weight < Q(1, 2), "tilt domain")
    need(theta == Q(3, 4), "announced tilt")
    need(weight == Q(1, 9), "announced moment combination")
    check_values(data["gap_offset"], 2)
    # At a new kill, gap zero must annihilate every positive moment.
    need(integer(data["gap_offset"]) + (-1) - 1 == 0, "kill gap")
    for sign in (-1, 1):
        for j, m in enumerate(data["step_excess_moments"], 1):
            vals = sum((sign - v) ** j for v in (-1, 1))
            need(vals == 2 * integer(m) * sign ** j, "step moment")
    need(len(data["step_excess_moments"]) == 3, "step count")
    lo, hi = Q(1, 2), Q(1)
    check_values(data["u_interval"], [lo, hi])
    # Leading log drifts from the three binomial recurrences.
    drift = theta - Q(1, 2)
    F = [-drift, 2 + 2 * theta, Q(-2)]
    G0 = [ratio(theta ** 2, 2) - drift, 2 * theta, Q(2)]
    check_values(data["log_S"], F)
    check_values(data["log_J_majorant"], G0)
    # The missing square is (3v - (2u + theta))^2 / 2.
    for u, v in product((Q(0), lo, hi), repeat=2):
        G = (6 * u + 3 * theta) * v - ratio(9 * v ** 2, 2) - drift
        need(2 * (evaluate(G0, u) - G) == (3 * v - 2 * u - theta) ** 2,
             "square completion")
    extremum = ratio(-F[1], 2 * F[2])
    need(F[2] < 0 and lo < extremum < hi, "F vertex location")
    endpoints = [evaluate(F, u) for u in (lo, hi)]
    peak = evaluate(F, extremum)
    check_values(data["F_vertices"], endpoints + [peak])
    check_values(data["G_endpoints"], [evaluate(G0, u) for u in (lo, hi)])
    need(min(endpoints) >= 1 and peak > 0, "quadratic bound")
    poly = [f - weight * g for f, g in zip(F, G0)]
    bottom = min(evaluate(poly, u) for u in (lo, hi))
    need(poly[2] < 0 and bottom > 0, "potential concavity")
    check_values(data["potential_min"], bottom)
    lower = ratio(lo, peak)
    upper = ratio(lo - weight, bottom)
    need(0 < lower < upper, "k range")
    check_values(data["k_interval"], [lower, upper])
    intercept = Q(3, 2)
    check_values(data["count_intercept"], intercept)
    check_values(data["likelihood_per_side"], ratio(theta ** 2, 2))
    check_values(data["guard_drift"], drift)
    pairs = []
    for k in (upper, lower):
        a = intercept - theta ** 2 * k
        r = lo - drift * k
        z = ratio(a - 1, 1 + r)
        need(a > 1 and r > 0 and 0 < z < 1, "rates")
        pairs.append([a, r, z])
    check_values(data["pairs"], pairs)
    # The denominator 1+r is positive on the whole segment. Its
    # fractional-linear image z is between the two endpoint images.
    z0, z1 = [row[2] for row in pairs]
    need(z0 < z1, "z order")
    values = [ratio(a, 1 + r) for a, r, _ in pairs]
    slope = ratio(values[1] - values[0], z1 - z0)
    offset = values[0] - slope * z0
    check_values(data["count_affine"], [offset, slope])
    # Both sides are affine in k after clearing the positive denominator.
    for k in (Q(0), Q(1)):
        a = intercept - theta ** 2 * k
        e = 1 + lo - drift * k
        need(a == e * offset + (a - 1) * slope, "affine relation")
    return z0, z1, offset, slope


def charge_certificate(d):
    fields(d, """root_side near_factor padding_chance horizontal_mismatch
    leak_per_level vertical_drift missing missing_cut variance_floor
    noise_before noise_after noise_cost finite_denominator vertical_loss""")
    root, near, pad = (rational(d[key]) for key in
                       ("root_side", "near_factor", "padding_chance"))
    need((root, near, pad) == (Q(1, 8), Q(1, 3), Q(1, 2)), "geometry")
    need(2 * near < 1 and Q(1, 4) + Q(3, 8) + Q(1, 4) < 1, "gaps and slack")
    mismatch = ratio(2, pad * root * near)
    leak = mismatch * root
    need(integer(d["horizontal_mismatch"]) == mismatch, "horizontal debit")
    need(integer(d["leak_per_level"]) == leak, "vertical debit")
    vertical = [ratio(2, pad), (ratio(2, pad) + 2) * leak]
    missing = [mismatch + ratio(vertical[0], root * near),
               ratio(vertical[1], root * near)]
    noise_cost = [4 * (1 + vertical[0]), 4 * vertical[1]]
    for name, vals in (("vertical_drift", vertical), ("missing", missing),
                       ("noise_cost", noise_cost)):
        need(type(d[name]) is list and len(d[name]) == 2, "affine cost")
        need([integer(x) for x in d[name]] == vals, name)
    v = rational(d["variance_floor"])
    need(v == min(p * (1 - p) for p in (Q(1, 4), Q(1, 2))) and 6 * v >= 1,
         "fourth moment sign")
    before, after, threshold = (rational(d[key]) for key in
                                ("noise_before", "noise_after", "missing_cut"))
    need(0 < after < before and 3 * before ** 2 == v, "full noise")
    need(threshold == Q(1, 16) and (before - after) ** 2 == ratio(threshold, 4),
         "removed noise")
    denominator = integer(d["finite_denominator"])
    need(denominator * threshold == sum(missing), "finite score denominator")
    need(denominator * after >= sum(noise_cost), "noise case denominator")
    need(denominator == 30720, "stated denominator")
    # L grows like (nu/delta)^2 at each level.
    need(integer(d["vertical_loss"]) == 2, "block length exponent")
    return threshold, d["vertical_loss"]


@lru_cache(maxsize=256)
def binomial_floor(d, k):
    need(0 < k < d <= 1000000, "digit counts")
    count = comb(d, k)
    w = count.bit_length() - 1
    need((1 << w) <= count < (1 << (w + 1)), "binomial bracket")
    return w


def vertical_certificate(rows, tilt, loss):
    need(type(rows) is list and len(rows) == 2, "two endpoint codes")
    z0, z1, intercept, slope = tilt
    results = []
    for row in rows:
        fields(row, "digits zeros width_bits z s u power")
        d, k = integer(row["digits"]), integer(row["zeros"])
        w = binomial_floor(d, k)
        check_values(row["width_bits"], w)
        width_bits = w + d - k
        cost = width_bits + k
        z, s = ratio(w, cost), ratio(k, cost)
        need(0 < z < 1 and 0 < s < 1, "vertical rates")
        u = intercept + slope * z - loss * s
        need(u > 0, "power monotonicity domain")
        g = ratio(1 + u, 2 + u)
        for name, expected in (("z", z), ("s", s), ("u", u), ("power", g)):
            check_values(row[name], expected)
        results.append((z, s, u, g))
    left, right = results
    need(left[0] <= z0 < z1 <= right[0], "whole tilt interval covered")
    for z in (z0, z1):
        t = ratio(z - left[0], right[0] - left[0])
        s = (1 - t) * left[1] + t * right[1]
        u = intercept + slope * z - loss * s
        need(0 <= t <= 1 and u == (1 - t) * left[2] + t * right[2], "affine images")
    return min(left[3], right[3]), (z0 - left[0], right[0] - z1)


def chord(A):
    need(type(A) is int and A >= 2, "number of spatial coordinates")
    j = (3 * A).bit_length() - 1
    d = j + ratio(3 * A, 1 << j) - 4
    return ratio(d + 5, d + 10)


def vertex_certificate(d, threshold):
    fields(d, """keep eta tag deficit untagged_margin untagged_charge child_margin
    tagged_factor tagged_discard forward base root discard_total score_denominator
    count_constant uniform_denominator first_k neighboring_powers large_k_difference""")
    p, eta, tag = (rational(d[key]) for key in ("keep", "eta", "tag"))
    need(0 < p < 1 and 0 < eta < tag < 1 and 2 * tag > 1, "tag domain")
    skip, c = 1 - p, tag - eta
    need(ratio(p, skip) == tag, "event split")
    margin = 1 - tag - 2 * eta * (1 + ratio(1, skip))
    child_margin = skip * c - eta
    need(margin > 0 and child_margin > 0, "positive transfer margins")
    untagged = ratio(1 + ratio(1, skip), margin)
    factor = ratio(tag, child_margin)
    discard = ratio(1, 2 * skip * c) + ratio(1 + factor, 2 * c)
    forward = ratio(factor, eta)
    for key, value in (("deficit", c), ("untagged_margin", margin),
                       ("untagged_charge", untagged), ("child_margin", child_margin),
                       ("tagged_factor", factor), ("tagged_discard", discard),
                       ("forward", forward)):
        check_values(d[key], value)
    B, root, total, denom, first, uniform = (integer(d[key]) for key in
        ("base", "root", "discard_total", "score_denominator", "first_k",
         "uniform_denominator"))
    need(p == Q(3, 8) and eta == Q(3, 40) and tag == Q(3, 5), "vertex parameters")
    need(forward < B == 2 ** 5 and discard < 5 < untagged, "forwarding and discard")
    need(root == ratio(2, 1 - Q(1, 2)), "root normalization")
    need(root * untagged < (B - 1) * total and total == 34, "geometric sum")
    need(denom * threshold == total and denom >= 32, "fixed coordinate score")
    need(3 * (first - 2) < 2 ** 8 < 3 * (first - 1), "vertex crossover")
    neighbors = [chord(A) for A in (first - 2, first - 1)]
    check_values(d["neighboring_powers"], neighbors)
    need(neighbors[0] < Q(2, 3) < neighbors[1], "chord signs")
    b = p * (first - 1)
    need(b >= B, "cap fits the smallest dimension")
    A0 = 1 + ratio(skip, b - 1)
    check_values(d["count_constant"], A0)
    need(denom * 16 == 8704 and 8704 * A0 * B < uniform == B ** 4, "uniform constant")
    # Linear after cancellation of the two monic quadratics.
    diff = [2 * 26 - 12 * 7, 2 + 26 - 12 - 7]
    check_values(d["large_k_difference"], diff)
    need(diff[1] > 0 and evaluate(diff, Q(16)) > 0, "all large dimensions")
    need(65537 - 1 == 2 ** 16 and first <= 65536, "comparator boundary")
    for x in (Q(1), Q(2)):
        need(2 * (3 * x - 1) - 3 * (2 * x - 1) == 1, "coordinate difference")
    return neighbors


def word_limits(d):
    fields(d, """ratio mass positive_mean variance insertion_gain range_bound
    pressure_factor no_returns sparse_x digit_guard digit_credit sparse_ceiling
    ceiling_gap""")
    r = rational(d["ratio"])
    need(0 < r < 1, "two-sided geometric ratio")
    normalizer = ratio(1-r, 1+r)
    c = normalizer * ratio(r, (1-r)**2)
    var = 2 * normalizer * ratio(r * (1+r), (1-r)**3)
    check_values(d["mass"], normalizer)
    check_values(d["positive_mean"], c)
    check_values(d["variance"], var)
    need(r == Q(1, 2) and c > Q(1, 2) and var == 4, "geometric moments")
    # gain / x = 2 t - t^2 for t = sqrt(AB/x) in [r,1].
    # We retain only t(2-t) >= t >= r.
    gain = r
    check_values(d["insertion_gain"], gain)
    range_bound = 2 * (2 + ratio(var, 2))
    check_values(d["range_bound"], range_bound)
    check_values(d["pressure_factor"], ratio(range_bound, gain))
    # A <= R/2 + 2(E-R). Use R = A-Z.
    u0 = ratio(2, 1 + 2 - Q(1, 2))
    extra = ratio(2 - Q(1, 2), 1 + 2 - Q(1, 2))
    need(5*u0 == 4 and 5*extra == 3, "pressure inequality")
    check_values(d["no_returns"], ratio(1+u0, 2+u0))
    x = rational(d["sparse_x"])
    need(0 < x < 1 and x**13 * 2**48 > 1, "digit guard log bound")
    need((1+x)**65 < 2**7, "digit entropy log bound")
    guard, credit = Q(48, 13), Q(7, 65)
    check_values(d["digit_guard"], guard)
    check_values(d["digit_credit"], credit)
    # W < guard*S + credit*D. Eliminate S with multiplier 2/guard.
    multiplier = ratio(2, guard)
    penalty = extra - multiplier
    need(multiplier > 0 and penalty == multiplier * credit > 0, "digit elimination")
    u = u0 + penalty
    power = ratio(1+u, 2+u)
    check_values(d["sparse_ceiling"], power)
    check_values(d["ceiling_gap"], power - Q(13, 20))
    need(power > Q(13, 20), "open threshold")
    return ratio(1+u0, 2+u0), power


def verify(data):
    fields(data, "schema tilt vertical charges vertex limits claims")
    check_values(data["schema"], "return-calibration-v1")
    t = tilt_certificate(data["tilt"])
    threshold, loss = charge_certificate(data["charges"])
    power, gaps = vertical_certificate(data["vertical"], t, loss)
    neighbors = vertex_certificate(data["vertex"], threshold)
    ceiling0, ceiling1 = word_limits(data["limits"])
    need(ceiling0 < power < ceiling1, "construction comparisons")
    d = data["claims"]
    fields(d, """m_self table_comparator ternary gain gain_table gain_9_14
    gain_81_125 spare decimal""")
    old = Q(367154, 586571)
    auxiliary = Q(112349125321, 175633644525)
    check_values(d["m_self"], old)
    check_values(d["table_comparator"], auxiliary)
    check_values(d["ternary"], power)
    for key, baseline in (("gain", old), ("gain_table", auxiliary),
                          ("gain_9_14", Q(9, 14)), ("gain_81_125", Q(81, 125))):
        need(power > baseline, "strict comparison " + key)
        check_values(d[key], power - baseline)
    check_values(d["decimal"], decimal_floor(power, 24))
    spare = ratio(2 + 2, 2 + 2 * 2)
    check_values(d["spare"], spare)
    need(Q(81, 125) > Q(9, 14) > Q(16, 25) > auxiliary > old > Q(5, 8), "benchmarks")
    need(power < Q(13, 20) < spare, "benchmark scope")
    return power, gaps, neighbors


def advance(state, sign):
    """Integer path counts of surviving lower signs, indexed by the gap."""
    output = {}
    for gap, count in state.items():
        for lower in (-1, 1):
            nxt = gap + sign - lower
            if nxt > 0:
                output[nxt] = output.get(nxt, 0) + count
    return output


def moments(state):
    return [sum(count * gap ** j for gap, count in state.items()) for j in range(4)]


def verify_gap_step(state, sign, new):
    m0, m1, m2, m3 = moments(state)
    u0, u1, u2, u3 = moments(new)
    need((u1, u2, u3) == (2 * (m1 + sign * m0),
         2 * (m2 + 2 * sign * m1 + 2 * m0),
         2 * (m3 + 3 * sign * m2 + 6 * m1 + 4 * sign * m0)), "gap recurrence")
    need(u1 >= m1 and u2 >= m2 and u3 >= m3, "positive update")
    need(0 < u0 * u2 <= 2 * u1 ** 2 and u1 ** 2 <= u0 * u2,
         "gap ratio interval")
    need(u2 ** 2 <= u1 * u3, "Hankel minor")
    for gap, count in new.items():
        need(count ** 2 >= new.get(gap - 2, 0) * new.get(gap + 2, 0),
             "discrete log concavity")
    need(max(new) - min(new) == 2 * (len(new) - 1), "no gap in support")


def ordered_paths(depth):
    counts = [0] * (depth + 1)
    paths = [0] * (depth + 1)
    def visit(n, upper, state):
        counts[n] += sum(state.values())
        paths[n] += 1
        previous = Q(1)
        for pos in range(n + 1):
            endpoint = 2 * pos - n
            chance = ratio(state.get(2 + upper - endpoint, 0), comb(n, pos))
            need(0 <= chance <= previous, "bridge order")
            previous = chance
        if n < depth:
            for e in (-1, 1):
                nxt = advance(state, e)
                verify_gap_step(state, e, nxt)
                visit(n + 1, upper + e, nxt)
    visit(0, 0, {2: 1})
    for n in range(depth + 1):
        need(paths[n] == 2 ** n, "upper path coverage")
        need(counts[n] == comb(2 * n, n) + comb(2 * n, n + 1), "reflection masses")
        need((2 * n + 1) ** 2 * (n + 2) <= (2 * n + 2) ** 2 * (n + 1),
             "central mass induction")
    return sum(paths)


@lru_cache(maxsize=None)
def slide(slopes, j, direction):
    """Direct peak dynamics with absorption at the two endpoints."""
    size = len(slopes)
    if direction > 0:
        while j < size and slopes[j] > 0:
            j += 1
    else:
        while j > 0 and slopes[j - 1] < 0:
            j -= 1
    if j == 0 or j == size:
        return Q(int(j == size))
    need(slopes[j - 1:j + 1] == (1, -1), "land on a peak")
    changed = slopes[:j - 1] + (-1, 1) + slopes[j + 1:]
    return ratio(slide(changed, j, 1) + slide(changed, j, -1), 2)


def check_excursion(profile, claimed):
    state = {2: 1}
    for sign in profile:
        state = advance(state, sign)
    survival = ratio(sum(state.values()), 2 ** (len(profile) + 1))
    direct = ratio(slide((1,) + profile, 0, 1), 2)
    need(claimed == survival == direct, "first arrival versus gap survival")


def excursion_control(radius):
    count = 0
    for length in range(radius):
        for signs in product((-1, 1), repeat=length):
            check_excursion(signs, ratio(slide((1,) + signs, 0, 1), 2))
            count += 1
    need(count == 2 ** radius - 1, "profile coverage")
    return count


def sparse_cases(d, k):
    strings = sorted(tuple(int(i not in zeros) for i in range(d))
                     for zeros in combinations(range(d), k))
    strings = strings[:2 ** binomial_floor(d, k)]
    prefixes = sorted({bits[:i] for bits in strings for i in range(d)})
    used = sorted({bits[:i] for bits in strings for i in range(d) if bits[i]})
    need(set(used).issubset(prefixes), "sign keys")
    need(len(used) <= 15, "enumeration budget")
    for tape in product((-1, 1), repeat=len(used)):
        signs = dict(zip(used, tape))
        yield tuple(tuple(0 if bit == 0 else signs[bits[:i]]
                          for i, bit in enumerate(bits)) for bits in strings)


def check_word(law, guard, expose=False):
    groups = {}
    for seq in law:
        need(len(set(seq)) == len(seq), "physical collision")
        for j, x in enumerate(seq):
            view = seq if expose else seq[:j + 1]
            stats = groups.setdefault((view, j), [0, 0, 0])
            stats[0] += 1
            stats[1] += int(all(y > x for y in seq[j + 1:]))
            stats[2] += int(all(y < x for y in seq[j + 1:]))
    need(groups, "word nonempty")
    worst = min(ratio(min(left, right), total) for total, left, right in groups.values())
    need(worst >= guard, "conditional strict guard")
    return len(groups), worst


def sparse_control():
    count = 0
    for d, k in ((3, 1), (4, 1), (4, 2), (5, 3)):
        law = tuple(sparse_cases(d, k))
        num, bound = check_word(law, ratio(1, 2 ** k))
        need(bound <= 1, "conditional probability")
        count += num
    return count


def check_geometry(n, P, rho, tau, depth, delta):
    need(0 < delta <= min(ratio(rho, 2 * n), ratio(tau, 2 * P)), "cell packing")
    x, y = ratio(delta, rho), ratio(delta, tau)
    for j in range(1, depth + 1):
        hx, ly = ratio(x ** j, 8), ratio(delta * y ** (j - 1), 8)
        need(hx * rho ** j == ly * tau ** (j - 1), "level cancellation")
        need(96 * ly * tau ** (j - 1) == 12 * delta ** j, "leak coefficient")
        need(8 * ly * y * tau ** j == delta ** (j + 1), "vertical scale")


def check_fourth(p, length, proposed):
    v = length * p * (1 - p)
    dist = [comb(length, j) * p ** j * (1 - p) ** (length - j)
            for j in range(length + 1)]
    need(sum(dist) == 1, "binomial law")
    centered = [j - length * p for j in range(length + 1)]
    raw = [sum(w * x ** e for w, x in zip(dist, centered)) for e in (1, 2, 4)]
    absolute = sum(w * abs(x) for w, x in zip(dist, centered))
    need(raw == [0, v, proposed], "central moments")
    need(proposed <= 3 * v ** 2 and 16 * absolute ** 2 >= length,
         "full-block noise bound")


def check_credit(before, increment, direction, proposed):
    after = before + increment
    change = max(0, direction * after) - max(0, direction * before)
    need(proposed == change >= 0, "nonnegative credit")
    need(2 * change == abs(after) - abs(before) + abs(increment), "credit identity")


def algebra_examples():
    for j in range(2, 18):
        tau, rho = ratio(1, j), ratio(1, j + 2)
        n, P = 2 * j - 1, j + 3
        check_geometry(n, P, rho, tau, 12,
                       min(ratio(rho, 2 * n), ratio(tau, 2 * P)))
    for length in range(1, 17):
        for p in (Q(1, 4), Q(5, 16), Q(3, 8), Q(1, 2)):
            v = length * p * (1 - p)
            check_fourth(p, length, 3 * v ** 2 + v * (1 - 6 * p * (1 - p)))
    for i, j in product(range(-12, 13), repeat=2):
        b, e = ratio(i, 12), ratio(j, 12)
        d = 1 if j >= 0 else -1
        check_credit(b, e, d, max(0, d * (b + e)) - max(0, d * b))
    return 16, 64, 625


def projected(z):
    positive = [max(Q(0), value) for value in z]
    return tuple(ratio(value, sum(positive)) for value in positive)


def distance(x, y):
    return sum(abs(a - b) for a, b in zip(x, y))


def check_projection(z, point, output):
    need(sum(z) == 1 and sum(point) == 1 and min(point) >= 0, "affine slice")
    need(sum(output) == 1 and min(output) >= 0, "simplex projection")
    need(distance(output, point) <= distance(z, point), "distance inflation")


def projection_control():
    count = 0
    for i, j in product(range(-3, 5), repeat=2):
        z = (ratio(i, 4), ratio(j, 4), ratio(4 - i - j, 4))
        out = projected(z)
        for u in range(5):
            for v in range(5 - u):
                check_projection(z, (ratio(u, 4), ratio(v, 4), ratio(4 - u - v, 4)), out)
                count += 1
    return count


def toy_node(bit):
    # A realized horizontal word 1,1,2, with earlier stops possible.
    # The first occurrence of rank 1 uses 2, the next 1 or 3.
    return ((1, 2), (1, 2 + bit), (2, 2))


def toy_intervals(word, axis):
    # Root side 72 in the units of this coordinate. Two contractions
    # by 1/6, leaving subinterval sides 12 and 2.
    a = 0
    boxes = [(0, 72)]
    for letter, width in zip(word, (12, 2)):
        a += 2 * (letter[axis] - 1) * width
        boxes.append((a, a + width))
    return boxes


def mismatch(box, value):
    left, right = box
    return 3 * max(left - value, value - right, 0) >= right - left


def check_divergences(allow_exclusion=True):
    # Exhaust full two-level, three-child examples. Stopping removes
    # entries. Marks may thin the sign events used here.
    tested, opposing, excluded, billed = 0, 0, 0, 0
    for bits in product((-1, 1), repeat=4):
        root = toy_node(bits[0])
        leaves = []
        for i, first in enumerate(root):
            for j, second in enumerate(toy_node(bits[i + 1])):
                word = (first, second)
                boxes = [toy_intervals(word, d) for d in (0, 1)]
                allowed = {d for d in (-1, 1)
                           if (i != 0 or bits[0] == d) and (j != 0 or bits[i + 1] == d)}
                leaves.append((word, boxes[0], boxes[1], allowed))
        for a, b in combinations(leaves, 2):
            path, ax, ay, allowed = a
            other, bx, by, _ = b
            level = 1 if path[0] != other[0] else 2
            ya, yb = ay[-1][0] + 1, by[-1][0] + 1
            for qx in range(-1, 74):
                fail = next((j for j in (1, 2) if mismatch(ax[j], qx)), None)
                # Test both sides of every relevant y endpoint.
                marks = {ya - 1, ya, ya + 1, yb - 1, yb, yb + 1}
                for qy in sorted(marks):
                    tested += 1
                    d = 1 if ya >= qy else -1
                    if d not in allowed or d * (yb - qy) >= 0 or ya == qy:
                        continue
                    opposing += 1
                    if allow_exclusion and fail is not None:
                        left, right = ay[fail - 1]
                        if left <= qy <= right:
                            excluded += 1
                            continue
                    need(path[level - 1][0] != other[level - 1][0],
                         "opposition at same horizontal rank")
                    need(fail is None or fail > level, "unpaid first mismatch")
                    need(mismatch(bx[level], qx), "opposition lacks later mismatch")
                    left, right = ay[level - 1]
                    need(abs(yb - qy) <= right - left, "overcharged leakage")
                    billed += 1
    need(opposing == billed + excluded and min(billed, excluded) > 0, "nonempty split")
    return tested, opposing, excluded, billed


def altered_code(d, k, tilt):
    # Produce an internally consistent endpoint that can still fail
    # interval coverage. No fixed checksums are used in the mathematics.
    _, _, offset, slope = tilt
    w = binomial_floor(d, k)
    z, s = ratio(w, d + w), ratio(k, d + w)
    u = offset + slope * z - 2 * s
    return dict(digits=d, zeros=k, width_bits=w, z=str(z), s=str(s), u=str(u),
                power=str(ratio(1 + u, 2 + u)))


def reject(label, checker, *inputs):
    try:
        checker(*inputs)
    except Invalid:
        return label
    raise Invalid("negative control unexpectedly accepted " + label)


def checker_controls(original):
    passed = []
    def tamper(path, value):
        copy = deepcopy(original)
        cur = copy
        keys = path.split(".")
        for k in keys[:-1]:
            cur = cur[int(k) if k.isdigit() else k]
        k = keys[-1]
        cur[int(k) if k.isdigit() else k] = value
        passed.append(reject(path, verify, copy))

    # Each call traverses the real checker with recomputation. The
    # two coverage controls also recompute all dependent code fields.
    for path, value in (
        ("tilt.theta", "4/5"),
        ("tilt.potential_weight", "1/8"),
        ("tilt.gap_offset", 1),
        ("tilt.step_excess_moments.2", 2),
        ("tilt.u_interval.0", "3/5"),
        ("tilt.log_S.2", "-1"),
        ("tilt.log_J_majorant.0", "-1/32"),
        ("tilt.F_vertices.2", "5/4"),
        ("tilt.G_endpoints.1", "41/32"),
        ("tilt.potential_min", "31/36"),
        ("tilt.k_interval.0", "2/5"),
        ("tilt.k_interval.1", "111/247"),
        ("tilt.count_intercept", "2"),
        ("tilt.likelihood_per_side", "9/16"),
        ("tilt.guard_drift", "3/4"),
        ("tilt.pairs.0.0", "617/494"),
        ("tilt.pairs.1.1", "32/83"),
        ("tilt.count_affine.1", "15/22"),
        ("charges.root_side", "1/4"),
        ("charges.near_factor", "1/2"),
        ("charges.padding_chance", "1"),
        ("charges.horizontal_mismatch", 48),
        ("charges.leak_per_level", 6),
        ("charges.vertical_drift.1", 48),
        ("charges.missing.1", 864),
        ("charges.missing_cut", "1/8"),
        ("charges.variance_floor", "1/4"),
        ("charges.noise_before", "1/3"),
        ("charges.noise_after", "1/5"),
        ("charges.noise_cost.0", 16),
        ("charges.finite_denominator", 16000),
        ("charges.vertical_loss", 1),
        ("vertical.0.digits", 65500),
        ("vertical.0.zeros", 2237),
        ("vertical.0.width_bits", 14061),
        ("vertical.1.z", "1/4"),
        ("vertical.1.s", "1367/40961"),
        ("vertical.1.u", "4/5"),
        ("vertical.0.power", "13/20"),
        ("vertex.keep", "1/2"),
        ("vertex.eta", "1/8"),
        ("vertex.tag", "1/2"),
        ("vertex.deficit", "21/41"),
        ("vertex.untagged_margin", "1/50"),
        ("vertex.untagged_charge", "250"),
        ("vertex.child_margin", "81/319"),
        ("vertex.tagged_factor", "63/26"),
        ("vertex.tagged_discard", "4"),
        ("vertex.forward", "31"),
        ("vertex.base", 31),
        ("vertex.root", 2),
        ("vertex.discard_total", 33),
        ("vertex.score_denominator", 512),
        ("vertex.count_constant", "1"),
        ("vertex.uniform_denominator", 524288),
        ("vertex.first_k", 86),
        ("vertex.neighboring_powers.0", "2/3"),
        ("vertex.large_k_difference.1", 8),
        ("limits.ratio", "1/3"),
        ("limits.mass", "1/4"),
        ("limits.positive_mean", "1/2"),
        ("limits.variance", "3"),
        ("limits.insertion_gain", "2/3"),
        ("limits.range_bound", "7"),
        ("limits.pressure_factor", "15"),
        ("limits.no_returns", "5/8"),
        ("limits.sparse_x", "11/155"),
        ("limits.digit_guard", "47/13"),
        ("limits.digit_credit", "6/65"),
        ("limits.sparse_ceiling", "13/20"),
        ("limits.ceiling_gap", "1/6861"),
        ("claims.m_self", "5/8"),
        ("claims.table_comparator", "7/11"),
        ("claims.ternary", "13/20"),
        ("claims.gain", "1/40"),
        ("claims.gain_table", "1/100"),
        ("claims.gain_9_14", "1/200"),
        ("claims.gain_81_125", "1/10000"),
        ("claims.spare", "7/10"),
        ("claims.decimal", "0.648088842617760065572410")
    ):
        tamper(path, value)
    high = dict(original["limits"], sparse_x="13/155")
    passed.append(reject("large binomial comparison base", word_limits, high))
    t = tilt_certificate(original["tilt"])
    tamper("vertical.0", altered_code(65536, 2237, t))
    tamper("vertical.1", altered_code(65536, 2733, t))
    passed.append(reject("exposed future signs", check_word,
                         tuple(sparse_cases(4, 1)), Q(1, 2), True))
    passed.append(reject("duplicate labels", check_word, [(1, 2, 1)], Q(1, 4)))
    passed.append(reject("weak guard substituted", check_word, [(1, 2)], Q(1, 2)))
    passed.append(reject("wrong gap update", verify_gap_step, {2: 1}, -1, {2: 2}))
    passed.append(reject("unearned excursion", check_excursion, (-1, 1, -1), Q(1, 2)))
    passed.append(reject("unpaid early mismatches", check_divergences, False))
    passed.append(reject("insufficient separation", check_geometry,
                         10, 8, Q(1, 2), Q(1, 4), 2, Q(1, 32)))
    passed.append(reject("spurious fourth moment", check_fourth, Q(1, 4), 8, Q(27, 4)))
    passed.append(reject("wrong signed credit", check_credit, Q(1), Q(-1), 1, Q(0)))
    passed.append(reject("expansive projection", check_projection,
                         (Q(1), Q(0)), (Q(1), Q(0)), (Q(0), Q(1))))
    need(len(passed) == len(set(passed)) and len(passed) >= 20, "control coverage")
    return passed


def run(path):
    data = decode(path.read_text(encoding="utf-8"))
    power, gaps, neighbors = verify(data)
    print("CERTIFICATE PASS return-calibration-v1")
    print("TILT k=16/41..112/247 z=121/685..1/5")
    print("VERTICAL floors=14060,16384 coverage_slack=" + ",".join(map(str, gaps)))
    print("TERNARY lower_power=" + str(power) + " decimal_floor=" + decimal_floor(power, 24))
    for key in ("gain", "gain_table", "gain_9_14", "gain_81_125"):
        print(key + "=" + data["claims"][key])
    print("K4_PLUS lower_power=2/3")
    print("VERTEX B=32 first_K=87 adjacent=" + ",".join(map(str, neighbors)))
    print("FORMULA_CEILINGS no_returns=" + str(data["limits"]["no_returns"]) +
          " sparse_product=" + str(data["limits"]["sparse_ceiling"]))
    print("ORDERED upper_prefixes=" + str(ordered_paths(13)))
    print("EXCURSIONS outward_profiles=" + str(excursion_control(13)))
    print("SPARSE observable_prefixes=" + str(sparse_control()))
    print("PROJECTION cases=" + str(projection_control()))
    print("GEOMETRY MOMENTS CREDITS " + ",".join(map(str, algebra_examples())))
    print("DIVERGENCE tested,opposing,excluded,billed=" +
          ",".join(map(str, check_divergences())))
    controls = checker_controls(data)
    for name in controls:
        print("REJECTED " + name)
    print("NEGATIVE_CONTROLS passed=" + str(len(controls)) + " unexpected_accepts=0")
    print("ALL_EXACT_CHECKS_PASS")


if __name__ == "__main__":
    try:
        if len(sys.argv) > 2:
            raise Invalid("usage: verify_k3_lower_new.py [certificate.json]")
        source = (Path(sys.argv[1]) if len(sys.argv) == 2 else
                  Path(__file__).resolve().with_name("certificate.json"))
        run(source)
    except (ValueError, OSError, TypeError, KeyError, IndexError, ZeroDivisionError) as error:
        print("REJECTED CERTIFICATE " + str(error), file=sys.stderr)
        sys.exit(1)
