#!/usr/bin/env python3
"""Exact finite witnesses for PROOFS.md. Run under ordinary and optimized Python."""
import ast
import itertools
import json
import math
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

ZERO = F(0)
ONE = F(1)
checks = {}


def need(label, ok, *context):
    if not ok:
        raise ArithmeticError((label, context))
    checks[label] = checks.get(label, 0) + 1


def same(label, left, right):
    need(label, left == right, left, right)


def lg(n):
    return (n - 1).bit_length()


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def norm(x):
    return sum(map(abs, x))


def pos(x):
    return max(0, x)


def sg(x):
    return 1 if x >= 0 else -1


def unit(k, i):
    return tuple(int(j == i) for j in range(k))


def point(k, i):
    return tuple(F(v) for v in unit(k, i))


def partitions(k, total, cap):
    if k == 1:
        if total <= cap:
            yield (total,)
        return
    for v in range((total + k - 1) // k, min(cap, total) + 1):
        for tail in partitions(k - 1, total - v, v):
            yield (v,) + tail


def simplex(k, m, ordered=True):
    if ordered:
        for counts in partitions(k, m, m):
            yield tuple(F(v, m) for v in counts)
    else:
        for counts in partitions(k, m, m):
            for row in sorted(set(itertools.permutations(counts))):
                yield tuple(F(v, m) for v in row)


def rounded(p, m):
    a = [int(v * m) for v in p]
    for j in sorted(range(len(p)), key=lambda i: (a[i] - m * p[i], i))[:m - sum(a)]:
        a[j] += 1
    return tuple(F(v, m) for v in a)


def project_floor(p, floor):
    a = [max(v, floor) for v in p]
    excess = sum(a) - 1
    for j in range(len(p)):
        take = min(excess, a[j] - floor)
        a[j] -= take
        excess -= take
    same("projected sum", sum(a), 1)
    return tuple(a)


def pair_cost(p, i, q, j):
    if p == q:
        return norm(tuple(int(i == h) + int(j == h) - 2 * x
                          for h, x in enumerate(p)))
    return 2 * (2 - p[i] - q[j])


def pair_bounds(k, p):
    n = k - 1
    alpha = F(1, 2 * n + 1)
    c0 = 1 + F(2, k)
    delta = [v - F(1, k) for v in p]
    spread = dot(delta, delta)
    w0 = F(4 * n, k + 1)
    w1 = F(4 * (k * k - 1), k * (k + 2))
    ssi = ssj = old = adv = adv_obl = ZERO
    for i in range(k):
        u = 1 - p[i]
        m = F(u, n)
        c = 1 + 2 * m
        s = sum((p[j] - m) ** 2 for j in range(k) if i != j)
        same("two-round variance", s, spread - F(k, n) * delta[i] ** 2)
        d = F(u + 2 * alpha * s, c)
        b = [1 - d if i == j else F(d, n) + alpha * (m - p[j])
             for j in range(k)]
        same("adaptive probability", sum(b), 1)
        need("adaptive feasibility", min(b) >= 0 and max(b) == b[i], p, i, b)
        repeated = [pair_cost(p, i, p, j) for j in range(k)]
        fixed = [F(1 + int(i == j), k + 1) for j in range(k)]
        lower = min(dot(b, repeated), 2 * u + 2 * (1 - max(b)))
        lower_fixed = min(dot(fixed, repeated), 2 * u + 2 * (1 - max(fixed)))
        need("adaptive repeat or new", lower >= 2 * (u + d), p, i)
        need("fixed repeat or new", lower_fixed >= F(4 * k * u, k + 1), p, i)
        ssi += F(s, c)
        ssj += F(delta[i] ** 2, c)
        old += F(u, c)
        adv += lower
        adv_obl += lower_fixed
    same("Jensen deficit", F(k * n, k + 2) - old, F(2 * ssj, n * c0 ** 2))
    need("variance pays deficit", alpha * ssi >= F(ssj, n * c0 ** 2), p)
    need("O2 lower", adv_obl >= k * w0, k, p)
    need("V2 lower", adv >= k * w1, k, p)
    if k == 3:
        a = sum(x * y for x, y in itertools.combinations(p, 2))
        bprod = math.prod(p)
        inv = sum(F(1, 2 - x) for x in p)
        same("ternary identity", inv, F(8 + a, 4 + 2 * a - bprod))
        need("ternary cubic", a * (1 - a) >= 6 * bprod)
        check_fractional_three(p)


def check_fractional_three(p):
    low = []
    for i in range(3):
        x = p[i]
        candidates = {ONE}
        if x > 0:
            candidates.add(F(1, x))
        for j in range(3):
            if j != i and p[j] < 1:
                candidates.add(F(1, 1 - p[j]))
        candidates.add(1 + max(candidates))
        values = []
        for t in sorted(candidates):
            g = 2 + F(3 - 7 * x, 2) * t + 2 * pos(t * x - 1)
            g += sum(pos(1 - t * (1 - p[j])) for j in range(3) if j != i)
            actual = ZERO
            for j in range(3):
                row = [int(r == i) + (t - 1) * int(r == j) - t * p[r]
                       for r in range(3)]
                actual += F(5 if j == i else 2, 18) * norm(row)
            same("fractional ternary piece", g, F(9, 2) * (actual - F(4, 9) * (t - 1)))
            if max(p) <= F(3, 7):
                need("ternary Jensen minorant", g >= F(5 * (1 - x), 1 + x))
            else:
                need("ternary affine minorant", g >= F(9, 2) - 6 * x)
            values.append(g)
        low.append(min(values))
    need("fractional ternary certificate", sum(low) >= F(15, 2), p, low)


def pair_policies(k):
    n = k - 1
    a = F(2, k + 1)
    w0 = F(4 * n, k + 1)
    w1 = F(4 * (k * k - 1), k * (k + 2))
    same("two-round difference", w1 - w0, F(4 * n, k * (k + 1) * (k + 2)))
    lam = F(k * (k - 3), (k - 2) * (k + 1))
    u = (F(1, k),) * k
    e = point(k, 0)
    edge = [tuple(F(int(h in pair), 2) for h in range(k))
            for pair in itertools.combinations(range(k), 2)]
    costs = []
    for j in (0, 1):
        v0 = sum(pair_cost(p, 0, p if p[0] else e, j) for p in edge)
        v1 = sum(pair_cost(p, 0, p, j) for p in edge)
        costs.append((F(v0, len(edge)), F(v1, len(edge))))
        same("edge strategy", F((1 - lam) * v0 + lam * v1, len(edge)), w0)
        val = F(k * pair_cost(u, 0, u, j) + 2 * pair_cost(u, 0, e, j), k + 2)
        same("uniform strategy", val, w1)
    for h in range(2):
        same("support prior", a * costs[0][h] + (1 - a) * costs[1][h], w0)
    if k == 3:
        return
    prices = [tuple(F(1, 3) if r == h else F(2, 3 * n) for r in range(k))
              for h in range(k)]
    z = [F(2, k)] + [F(1, 2 * k)] * n
    rest = F(k - 3, 2 * k)
    same("star probability", sum(z) + rest, 1)
    star = []
    for j in (0, 1):
        value = 2 * rest * int(j != 0)
        for p, s in zip(prices, z):
            value += norm(tuple(F(int(i == 0) - p[i], k) + s * (int(j == i) - p[i])
                                for i in range(k)))
        star.append(value)
    same("star direct", star, [3 - F(1, k), F(4 * k - 11 + F(5, k), n)])
    same("star gain", w0 - dot(star, (a, 1 - a)), F(k - 3, k * (k + 1)))
    diff = [costs[0][h] - costs[1][h] for h in (0, 1)]
    need("edge crossing", diff[0] < 0 < diff[1])
    ds = star[0] - star[1]
    weight = F(1, 2)
    while True:
        h1 = F(-(1 - weight) * diff[0] - weight * ds, diff[1] - diff[0])
        h0 = 1 - weight - h1
        if h0 > 0 and h1 > 0:
            break
        weight *= F(1, 2)
    upper = [dot(row, (h0, h1)) + weight * st for row, st in zip(costs, star)]
    same("mixed star equalization", upper[0], upper[1])
    need("strict fractional gain", upper[0] < w0)


def finite_pair_tests(T):
    for k in range(3, 8):
        for p in simplex(k, 2 * T):
            pair_bounds(k, p)
            q = rounded(p, T + 1)
            same("rounded sum", sum(q), 1)
            need("round distance", norm(sub(q, p)) <= F(k, T + 1))
        pair_policies(k + T - 2)



def suffix_constants(k):
    d = k - 1
    eps = F(1, k * (3 * d - 1))
    kappa = F(eps, 6 * d)
    gamma = F((2 * d - 1) * (d - 1) * eps, d)
    return eps, kappa, gamma, F(kappa * gamma, 4 * k)


def suffix_tests(k, T):
    d = k - 1
    u = F(1, k)
    eps, kappa, gamma, constant = suffix_constants(k)
    q = (u,) * k
    w = u + 2 * d * eps
    same("marker mean", gamma, F(d * w - 1, d))
    need("dimension switch", (constant > 0) == (k >= 3))
    if k == 2:
        return
    centers = [tuple(u + kappa * (int(h == j) - u) for h in range(k))
               for j in range(k)]
    # For each orientation invert the simplex of suffix means. Positivity
    # at every extreme early center checks the entire smaller simplex.
    for i in range(k):
        other = [j for j in range(k) if j != i]
        A = {j: tuple(q[h] + eps * (int(h == i) - int(h == j))
                      for h in range(k)) for j in other}
        for l in other:
            c = {j: 2 * d if j == l else 1 for j in other}
            C = tuple(0 if h == i else w if h == l else u + eps
                      for h in range(k))
            same("suffix probabilities", sum(C), 1)
            same("suffix expansion", C, tuple(q[h] - sum(
                c[j] * (A[j][h] - q[h]) for j in other) for h in range(k)))
            for y in centers:
                a = {j: F(u - y[j], eps) for j in other}
                last = F(1 - sum(a.values()), 3 * d)
                bary = {j: last * c[j] + a[j] for j in other}
                need("strict hull", min([last] + list(bary.values())) > 0)
                same("barycentric inverse", y, tuple(last * C[h] + sum(
                    bary[j] * A[j][h] for j in other) for h in range(k)))
            # For all level-set contrasts with entries in {0, 1/T, 1}
            # modulo relabeling of equally weighted basis vectors.
            for v in itertools.product((0, 1, T), repeat=k):
                if min(v) or max(v) < T:
                    continue
                values = [v[i] - v[j] for j in other]
                values.append(-sum(c[j] * (v[i] - v[j]) for j in other))
                need("suffix contrast margin", 3 * d * min(values) <= -T
                     and 3 * d * max(values) >= T)
    # Scalar identities in the extension, evaluated for all price types
    # below, including the exact clipping thresholds.
    special = [q, point(k, 0), centers[0], (u + eps, u - eps) + (u,) * (k - 2),
               (u + 2 * eps, u - 2 * eps) + (u,) * (k - 2)]
    if k == 3:
        special += list(simplex(k, T))
    for p in special:
        floor = u * (1 - kappa)
        bstar = project_floor(p, floor)
        old = tuple(F(v - floor, kappa) for v in bstar)
        same("old price", sum(old), 1)
        s = tuple(1 if x < floor else -1 for x in p)
        z0 = tuple(F(((j + T) % 3) - 1) for j in range(k))
        zeta = tuple(F(v + a, 2) for v, a in zip(z0, s))
        t = tuple(F(1 + v, 2) if x <= u + eps else 0 for v, x in zip(zeta, p))
        post = [ZERO] * k
        for i in range(k):
            conditional = [ZERO] * k
            for l in range(k):
                if i == l:
                    continue
                Z = [ZERO] * k
                Z[i] = t[i] * (w - p[l])
                Z[l] = t[i] * p[i]
                need("terminal cube", max(map(abs, Z)) <= 1)
                same("second marker", dot(Z, sub(unit(k, l), p)), t[i] * p[i] * (1 - w))
                same("last drift", -p[i] * Z[i] + (w - p[l]) * Z[l], 0)
                for j in (i, l):
                    conditional[j] += F(Z[j], d)
            same("posterior field", conditional, [
                t[i] * (gamma * int(i == j) + F(p[i], d)) for j in range(k)])
            need("first marker", t[i] * gamma * (1 - p[i]) >= 0)
            need("basis drift", t[i] * gamma * (u + eps - p[i]) >= 0)
            for j in range(k):
                post[j] += F(conditional[j], k)
        for h, y in enumerate(centers):
            need("nearest support", dot(s, sub(y, p)) >= norm(sub(p, bstar)))
            need("transplant", dot(post, sub(y, p)) >= constant * dot(z0, sub(unit(k, h), old)),
                 k, h, p)


def public_projection(T):
    # The optimal-signal prefix here is a uniform repeated class. Check
    # the conditional inequalities on actual public atoms by exact
    # likelihoods, retaining no latent initial label in the conditioning.
    k = 3
    eps, a, gamma, c = suffix_constants(k)
    u = F(1, k)
    y = [tuple(u + a * (int(i == j) - u) for j in range(k)) for i in range(k)]
    prices = [point(k, 0), (u,) * k, y[1], (u + eps, u - eps, u)]
    weighted = []
    for p in prices:
        floor = u * (1 - a)
        s = tuple(1 if x < floor else -1 for x in p)
        p0 = project_floor(p, floor)
        b = tuple(F(v - floor, a) for v in p0)
        gains = []
        for i in range(k):
            z = [1 if j == i else -1 for j in range(k)]
            t = [F(2 + z[j] + s[j], 4) if p[j] <= u + eps else 0 for j in range(k)]
            # Conditional on the old string, integrate out both markers.
            premium = F(gamma * dot(t, sub(y[i], p)), k)
            gains.append(premium - 2 * c * (1 - b[i]))
        weighted.append(gains)
    # Relative likelihood numerator counts, combined over permutations of
    # equal public prefixes. The number of omitted orderings is multinomial.
    for n in range(T):
        total = ZERO
        for counts in itertools.product(range(n + 1), repeat=k):
            if sum(counts) != n:
                continue
            likelihood = [math.prod(y[i][j] ** counts[j] for j in range(k))
                          for i in range(k)]
            mult = math.factorial(n) // math.prod(math.factorial(h) for h in counts)
            total += F(mult * sum(likelihood), k)
            for g in weighted:
                need("visible conditional transfer", dot(g, likelihood) >= 0)
        same("visible prefix mass", total, 1)


def sign_counterexamples(T):
    k = 3
    u = F(1, 3)
    p = (u,) * 3
    q = (F(1, 2), F(1, 4), F(1, 4))
    # Prefix rounds use a distinct vertex and do not affect these accounts.
    tape = [unit(k, 0)] * (T - 1)
    need("fresh terminal prices", p not in tape and q not in tape)
    v = ZERO
    common = [ZERO, ZERO]
    for j in range(k):
        for chosen in range(2):
            for r, price in enumerate((p, q)):
                z = [(2 * int(i == j) - 1) * (1 if chosen == r else -1) for i in range(k)]
                value = F(dot(z, sub(unit(k, j), price)), 6)
                common[r] += value
                if chosen == r:
                    v += value
    same("opposed fields", common, [0, 0])
    same("point selection value", v, F(4, 3))
    # Incorrect conditional averaging for a price policy: a random first
    # draw from (3/4,1/4), then the deterministic second label, then padding.
    initial = (F(3, 4), F(1, 4))
    real = virtual = ZERO
    for i in range(2):
        first = (F(1, 2),) * 2
        second = first if i == 0 else point(2, 1)
        real += initial[i] * pair_cost(first, i, second, 1)
        programmed = sub(initial, first)
        extra = sub(point(2, 1), second)
        virtual += initial[i] * norm(tuple(x + z for x, z in zip(programmed, extra)))
    same("actual point score", real, F(1, 4))
    same("virtual point score", virtual, F(1, 2))
    # Legal padding by correct vertices has zero increment in either game.
    same("padding", sum(norm(sub(point(2, 1), point(2, 1))) for _ in range(T - 2)), 0)



def penalty(v, T):
    return min([v] + [F(2 ** j + F(v, 2 ** j), 2) for j in range(lg(T) + 1)])


@lru_cache(None)
def bellman(remaining, balances):
    # Three vertices and the uniform price, in units of 1/3.
    # A vertex adds a known loss, only the uniform ledger needs a state.
    if not remaining:
        return F(norm(balances))
    base = bellman(remaining - 1, balances)
    vals = sorted([bellman(remaining - 1, tuple(sorted(
        x + 3 * int(i == h) - 1 for h, x in enumerate(balances))))
        for i in range(3)], reverse=True)
    caps = {F(1, 3), F(1, 2), ONE}
    for r in (1, 2):
        slope = sum(vals[:r]) - r * vals[r]
        x = F(base + 6 - vals[r], 6 + slope)
        if F(1, r + 1) <= x <= F(1, r):
            caps.add(x)
    candidates = []
    for x in sorted(caps):
        dist = [x, min(x, 1 - x), pos(1 - 2 * x)]
        same("kernel total", sum(dist), 1)
        candidates.append((min(dot(dist, vals), base + 6 * (1 - x)), dist))
    value, dist = max(candidates)
    need("Bellman lower for each row",
         min([dot(dist, vals)] + [base + 6 * (1 - z) for z in dist]) >= value)
    # Separate primal certificate for all three outcomes. The scalar
    # probability of using the uniform price is constrained by each
    # subset of the labels. Sort the uniform continuation values first.
    lo = ZERO
    hi = ONE
    for r in (1, 2, 3):
        coef = sum(vals[:r]) - r * (base + 6) + 6
        rhs = 6 - r * (base + 6 - value)
        if coef > 0:
            hi = min(hi, F(rhs, coef))
        elif coef < 0:
            lo = max(lo, F(rhs, coef))
        else:
            need("Bellman constant", rhs >= 0)
    need("Bellman feasible", 0 <= lo <= hi <= 1, vals, base)
    mass = [F(pos(lo * z + (1 - lo) * (base + 6) - value), 6) for z in vals]
    need("Bellman fresh mass", sum(mass) <= 1 - lo)
    mass[0] += 1 - lo - sum(mass)
    need("Bellman point upper", max(
        lo * z + (1 - lo) * (base + 6) - 6 * t
        for z, t in zip(vals, mass)) <= value)
    same("Bellman revealed price", min(dot(vals, dist), base + 6 * (1 - max(dist))), value)
    return value


def matrix_tests(T):
    # Exact common matrix for a vertex dictionary. At vertex prices all
    # updates have fixed coordinate signs, even for fractional masses.
    # Uniform requests force 4/3 per round against every row, and a pure
    # maximizing-coordinate reply suffices for every revealed request.
    for x in simplex(3, 3 * T, False):
        best = max(range(3), key=lambda j: x[j])
        need("vertex pure upper", 2 * (1 - x[best]) <= F(4, 3))
        same("vertex mixed upper", sum(F(2 * (1 - z), 3) for z in x), F(4, 3))
        same("vertex universal lower", sum(F(4 * z, 3) for z in x), F(4, 3))
    for v in range(16 * T + 1):
        a = F(v, 16)
        f = penalty(a, T)
        if a <= 1:
            same("small variance", f, a)
        else:
            need("variance sandwich", a <= f ** 2 <= F(25, 16) * a)
    # Four equiprobable branches at each step. The next kernel depends
    # on the last sampled point and thus need not be a fixed string law.
    # All ledger units below are in sixths.
    prices = ((2, 2, 2), (3, 3, 0))
    point_total = virtual_total = charge_total = error_total = 0
    branch_count = 4 ** T
    # Allocation is half/half at a spread kernel, otherwise a point.
    # Its only nonzero variance per price and round is 1/4.
    f = [penalty(F(i, 4), T) for i in range(T + 1)]
    def visit(t, old_action, old_label, accum, num):
        nonlocal point_total, virtual_total, charge_total, error_total
        if t == T:
            point_total += sum(abs(x) for x in accum[:6])
            virtual_total += sum(abs(x) for x in accum[6:])
            error_total += sum(abs(accum[h] - accum[h + 6]) for h in range(6))
            charge_total += 12 * f[num]
            return
        # The public marker here is the support of x, so z can tell
        # which row to use solely from that marker and previous labels.
        support = (0, 1) if not old_action else (1, 2)
        spread = support[0] == 0 or old_label == 1
        weights = (1, 1) if spread else (0, 2)
        for sel, bit in itertools.product(range(2), repeat=2):
            p = sel if spread else 1
            y = support[bit]
            b = list(accum)
            for h in range(2):
                for j in range(3):
                    delta = 6 * int(y == j) - prices[h][j]
                    b[3 * h + j] += delta * int(p == h)
                    b[6 + 3 * h + j] += delta * weights[h] // 2
            visit(t + 1, p, y, b, num + int(spread))
    visit(0, 0, 0, [0] * 12, 0)
    need("causal point discrepancy", error_total <= 13 * charge_total)
    need("sample charge bound", point_total <= virtual_total + 13 * charge_total)
    need("actual max", point_total <= 12 * T * branch_count)
    return str(F(bellman(T, (0, 0, 0)), 3))


def martingale_tests(T):
    # Independent fair bits, stakes depend on all preceding bits. All
    # M are measured in sixths and all squared variations in 36ths.
    total_end = total_max = total_Q_upper = total_Q_lower = total_M_abs = 0
    count = 2 ** T
    scale = 10 ** 5
    div = 6 * scale
    maxima = []
    for signs in itertools.product((-1, 1), repeat=T):
        m = q = largest = 0
        for t, sign in enumerate(signs):
            stake = (t + 1 + m) % 4
            m += stake * sign
            largest = max(largest, abs(m))
            q += (2 * stake) ** 2
        root = math.isqrt(q * scale ** 2)
        total_Q_lower += root
        total_Q_upper += root + int(root ** 2 < q * scale ** 2)
        total_max += largest
        total_end += abs(m)
        total_M_abs += abs(m)
        maxima.append(largest)
    need("forward predictable", total_M_abs * scale <= 2 * total_Q_lower)
    need("reverse predictable", total_Q_upper <= 8 * total_max * scale)
    for a in range(1, max(maxima) + 1):
        need("first crossing", a * sum(x >= a for x in maxima) <= total_end)
    need("targeted Doob", total_max <= count + lg(6 * T) * total_end)
    need("scale used", div > scale and total_Q_lower > 0)
    # Stakes normalized on a geometric waiting time. One signal emits a
    # hit at every step until the first head. The count is capped at T.
    law = [(i, F(1, 2 ** i)) for i in range(1, T)] + [(T, F(1, 2 ** (T - 1)))]
    first = sum(i * p for i, p in law)
    second = sum(i * i * p for i, p in law)
    need("suffix energy", F(4, 9) * first <= 1)
    need("chronological pairs", second <= (1 + 2 * first) * first)
    cap = math.ceil(2 * (1 + 2 * first))
    need("count cap", cap <= 7 * first and sum(min(i, cap) * p for i, p in law) * 2 >= first)
    law2 = [(math.prod(F(1, 2) for _ in range(T)), sum(s))
            for s in itertools.product((-1, 1), repeat=T)]
    same("centered moment", sum(p * m ** 2 for p, m in law2), T)
    same("fourth moment", sum(p * m ** 4 for p, m in law2), 3 * T * T - 2 * T)
    need("absolute lower", 3 * sum(p * abs(m) for p, m in law2) ** 2 >= T)



def root_brackets(n):
    scale = 10 ** 5
    low = math.isqrt(n * scale * scale)
    return F(low, scale), F(low + int(low * low < n * scale * scale), scale)


def slice_tests(T):
    # Physical prices in eighths. The first and last project to the
    # same price, so this exercises actual merging.
    q = ((3, 1, 0, 4), (4, 2, 1, 1), (1, 1, 0, 6))
    proj = ((3, 1, 0, 4), (1, 2, 1, 4), (3, 1, 0, 4))
    for p, r in zip(q, proj):
        same("slice nearest", norm(sub(p, r)), 2 * abs(p[-1] - 4))
    for fractional in (False, True):
        true_total = noise = q_upper = q_lower = cost_word = 0
        final_m = [0] * 3
        last_costs = [0] * 3
        for path in itertools.product((0, 1), repeat=T):
            physical = [[0] * 4 for _ in range(3)]
            center = [[0] * 4 for _ in range(3)]
            word = [[0] * 3 for _ in range(3)]
            square = [0] * 3
            old = 1
            seen = [0] * 3
            for t, bit in enumerate(path):
                i = (old + t) % 3
                y = 3 if bit else i
                action = (old + 2 * t) % 3
                weights = [0] * 3
                weights[action] = 2
                if fractional and old != 0:
                    weights[action] = 1
                    weights[(action + 1) % 3] = 1
                old = y
                for pidx, mass in enumerate(weights):
                    seen[pidx] += mass
                    square[pidx] += mass ** 2
                    for j in range(4):
                        physical[pidx][j] += mass * (8 * int(y == j) - q[pidx][j])
                        center[pidx][j] += mass * (4 * int(j in (3, i)) - q[pidx][j])
                        if j < 3:
                            word[pidx][j] += mass * (8 * int(j == i) - 2 * proj[pidx][j])
            for h in range(3):
                need("slice center projection",
                     seen[h] * norm(sub(q[h], proj[h])) <= norm(center[h]))
                need("slice drift factor", norm(word[h]) <= 4 * norm(center[h]))
                true_total += norm(physical[h])
                noise += norm(sub(physical[h], center[h]))
                final_m[h] += abs(physical[h][-1] - center[h][-1])
                last_costs[h] += abs(physical[h][-1])
                low, high = root_brackets(square[h])
                q_upper += 8 * high
                q_lower += 8 * low
            cost_word += norm(tuple(a + b for a, b in zip(word[0], word[2]))) + norm(word[1])
        need("spare detects noise", all(m <= 2 * z for m, z in zip(final_m, last_costs)))
        need("slice forward noise", noise <= 5 * q_lower)
        need("slice lower cost", true_total >= 8 * (2 ** T))
        need("slice inverse noise", q_upper <= 8 * 16 * (2 ** T) + 8 * lg(3 * T) * true_total)
        need("word expectation", cost_word + q_upper <= 4 * true_total + 21 * q_upper)


def expected_sign(left, imbalance):
    return F(sum(math.comb(left, j) * sg(imbalance + 2 * j - left)
                 for j in range(left + 1)), 2 ** left)


def auxiliary_coins(v):
    # Output an unbiased sign and the centered innovation tested by v.
    k = len(v)
    avg = F(sum(v), k)
    i = max(range(k), key=lambda h: abs(v[h] - avg))
    result = []
    for s in itertools.product((-1, 1), repeat=k):
        offset = F(sum(s), k)
        U = [F(si - offset, 2) for si in s]
        same("auxiliary tangent", sum(U), 0)
        need("auxiliary range", max(map(abs, U)) <= 1)
        result.append((sg(v[i] - avg) * s[i], dot(v, U)))
    same("centered tilt", sum(z[0] for z in result), 0)
    same("shared innovation", sum(z[1] for z in result), 0)
    same("tilt identity", F(sum(a * b for a, b in result), 2 ** k),
         F(abs(v[i] - avg), 2))
    return result


def pressure_tests(T):
    k = 3
    m = k * T
    Q = (m + 1) ** k
    j = lg(4 * (k + 3) * T * Q)
    need("union loss", 2 * (k + 3) * T * Q <= 2 ** (j - 1))
    need("round loss", F(k * T, m) <= 1)
    # e^(8/3) >= 1 + 8/3 + (8/3)^2/2 > 4.
    need("stop tail", 1 + F(8, 3) + F(32, 9) > 4)
    need("residual constant", F(1, 2) + F(16, 3) < 6)
    b = F(1, math.isqrt(T - 1) + 1)
    need("bounded energy", T * b * b <= 1)
    total = 0
    # Price table over a binary edge. The first coordinate is
    # (sign of final noise + direction toward the center)/2.
    for t in range(T):
        left = T - t - 1
        for ups in range(t + 1):
            s = 2 * ups - t
            wt = F(math.comb(t, ups), 2 ** t)
            post = [expected_sign(left, s + 1), expected_sign(left, s - 1)]
            mean = F(sum(post), 2)
            same("tower posterior", mean, expected_sign(left + 1, s))
            floor = F(post[0] - post[1], 8)
            need("nonnegative price", floor >= 0)
            total += wt * floor
            for x in (F(1, 4), F(1, 2), F(3, 4)):
                z = [F(h + sg(F(1, 2) - x), 2) for h in post]
                price = F((1 - x) * z[0] - x * z[1], 2)
                need("fractional lower price", price >= floor)
                if x == F(1, 2):
                    same("tight conditional price", price, floor)
                # Actual point policy always uses the midpoint. Its
                # terminal sign is (s,-s,0), extended to every price.
                v = F(post[0] - post[1], 2)
                a = v + mean * (1 - 2 * x)
                h = pos(v - a)
                need("conditional surcharge", h <= 1 and v <= a + h)
                dist = (F(1, 2), F(1, 2), ZERO)
                virtual = ZERO
                for y in (0, 1):
                    law = [F(1 + int(y == i) - dist[i], k) for i in range(k)]
                    same("J law", sum(law), 1)
                    need("J feasible", min(law) >= 0)
                    for i in range(k):
                        same("J conditional", dist[i] + k * law[i] - 1, int(i == y))
                    virtual += F(z[y] * (dist[0] + k * law[0] - 1 - x), 2)
                same("uniform lift price", virtual, price)
    direct = F(sum(abs(2 * a - T) * math.comb(T, a) for a in range(T + 1)),
               4 * 2 ** T)
    same("sum of prices", total, direct)
    # Independent, genuinely two-dimensional transition and shared tilt.
    z = [(ONE, F(-1, 4), F(1, 2)), (F(-1, 2), ONE, F(-1, 4))]
    coins = [auxiliary_coins(v0) for v0 in z]
    eta = F(sum(max(v0) - min(v0) for v0 in z), 4)
    p = (F(1, 3),) * k
    price = F(sum(dot(sub(unit(k, r), p), z[r]) for r in range(2)), 2)
    for R in (1, T):
        for W in (F(1, 2), ONE, F(3, 2)):
            paid = ZERO
            after = [ZERO] * k
            for r in (0, 1):
                base = dot(sub(unit(k, r), p), z[r])
                for theta, test in coins[r]:
                    new = W + F(b * theta, 8 * j)
                    need("stopped cube", F(3, 8) <= new <= F(13, 8))
                    for i in range(k):
                        after[i] += F(new * z[r][i], 32)
                    paid += F(new * (base + 32 * j * R * test), 32)
            same("product martingale", after, [F(W * (a + v0), 4) for a, v0 in zip(*z)])
            need("relative coupon price", paid >= F(W * price + 2 * b * eta * R, 2))
            need("rescaled price", paid >= F(price + b * eta * R, 4))
    # The elementary information bound for the opposed-fields witness
    # uses one fair bit once the outcome is given. log 2 >= 2/3.
    need("action bit estimate", F(4, 3) ** 2 <= 8 * T * F(2, 3))
    return str(total)



def scalar_child_range(a, b, p, x, required):
    # Child a follows label zero, child b follows label one. Project
    # their rectangle cut by -(1-x)*p*u+x*(1-p)*v >= required.
    c, d = -(1 - x) * p, x * (1 - p)
    candidates = [(u, v) for u in a for v in b]
    if c:
        candidates.extend((F(required - d * v, c), v) for v in b)
    if d:
        candidates.extend((u, F(required - c * u, d)) for u in a)
    image = [(1 - x) * u + x * v for u, v in candidates
             if a[0] <= u <= a[1] and b[0] <= v <= b[1] and c * u + d * v >= required]
    return (min(image), max(image)) if image else None


def suffix_recursion_tests(T):
    ps = (F(1, 3), F(2, 3))
    paths = list(itertools.product((0, 1), repeat=T))
    masses = {}
    slopes = {}
    charges = {}
    signs = {}
    loss = ZERO
    for path in paths:
        z = tuple((F(1 + (t + sum(path[:t])) % 3, 4)) for t in range(T))
        masses[path] = (z, tuple(1 - u for u in z))
        slopes[path] = []
        charges[path] = []
        signs[path] = []
        for p, row in zip(ps, masses[path]):
            A = sum(w * (1 - w) for w in row)
            lines = [(ONE, ZERO)] + [(F(1, 2 ** (j + 1)), F(2 ** j, 2))
                                      for j in range(lg(T) + 1)]
            alpha, beta = min(lines, key=lambda ab: ab[0] * A + ab[1])
            base = beta + alpha * sum(w * w for w in row)
            slope = tuple(alpha * (1 - 2 * w) for w in row)
            same("tangent exact", base + dot(slope, row), penalty(A, T))
            other = tuple(1 - w for w in row)
            need("tangent bound", base + dot(slope, other) >= penalty(
                sum(w * (1 - w) for w in other), T))
            amount = sum(w * (y - p) for y, w in zip(path, row))
            loss += abs(amount) + penalty(A, T)
            slopes[path].append(slope)
            charges[path].append(base)
            signs[path].append(sg(amount))
    interpreted = sum(sum(charges[a]) for a in paths)
    for t in range(T):
        for prefix in itertools.product((0, 1), repeat=t):
            tails = [a for a in paths if a[:t] == prefix]
            values = [sum(slopes[a][idx][t] + (a[t] - p) * signs[a][idx] for a in tails)
                      for idx, p in enumerate(ps)]
            interpreted += min(values)
    for pi, p in enumerate(ps):
        intervals = {path: (-ONE, ONE) for path in paths}
        for t in reversed(range(T)):
            for prefix in itertools.product((0, 1), repeat=t):
                tails = [a for a in paths if a[:t] == prefix]
                values = [sum(slopes[a][idx][t] + (a[t] - q) * signs[a][idx]
                              for a in tails) for idx, q in enumerate(ps)]
                cut = F(min(values) - sum(slopes[a][pi][t] for a in tails), len(tails))
                a, b = [intervals[prefix + (y,)] for y in (0, 1)]
                region = scalar_child_range(a, b, p, F(1, 2), cut)
                posterior = F(sum(signs[a][pi] for a in tails), len(tails))
                need("suffix projection", region is not None and region[0] <= posterior <= region[1])
                intervals[prefix] = region
        need("impossible floor",
             scalar_child_range((-1, 1), (-1, 1), p, F(1, 2), 1) is None)
    need("suffix dual weak inequality", interpreted <= loss)
    # Drift-only scalar feasibility, with future ties included or killed.
    for strict in (False, True):
        def request(h):
            return (len(h) + sum(h)) % 3 - 1
        def reachable(h):
            if len(h) == T:
                return -ONE, ONE
            a, b = reachable(h + (0,)), reachable(h + (1,))
            lo, hi = F(a[0] + b[0], 2), F(a[1] + b[1], 2)
            x = request(h)
            if x > 0 or (strict and not x):
                lo = 0
            if x < 0 or (strict and not x):
                hi = 0
            return lo, hi
        direct = []
        for sign in (-1, 1):
            threshold = int(strict)
            good = sum(all(sign * request(a[:t]) >= threshold for t in range(T))
                       for a in paths)
            direct.append(F(sign * good, len(paths)))
        same("scalar suffix endpoints", reachable(()), tuple(direct))


def continuation_tests(T):
    # Latent prior on two response-independent columns, identical before
    # time T-1. Work with integer weights throughout the disintegration.
    data = []
    for seed in (0, 1):
        for y in itertools.product((0, 1), repeat=T):
            x, prob = [], 1
            for t, bit in enumerate(y):
                mass = 2 if t < T - 2 else 1 + 2 * ((seed + sum(y[:t])) % 2)
                x.append(mass)
                prob *= mass if bit else 4 - mass
            data.append((tuple(x), y, prob))
    same("two-table law", sum(row[2] for row in data), 2 * 4 ** T)
    for pointwise in (False, True):
        all_g, means, modes = [], [], []
        for x, y, prob in data:
            g = [int((x[t] + y[-1] + sum(y[t:])) % 2) for t in range(T)]
            g = [4 * a if pointwise else 1 + 2 * a for a in g]
            all_g.append(g)
            means.append([])
            modes.append([])
        variation = mean_error = mode_error = ZERO
        for t in range(T):
            groups = {}
            for i, (x, y, weight) in enumerate(data):
                groups.setdefault((x[:t + 1], y[:t]), []).append(i)
            for key, members in groups.items():
                acc = {}
                for i in members:
                    a = all_g[i][t]
                    acc[a] = acc.get(a, 0) + data[i][2]
                total = sum(acc.values())
                same("visible next law",
                     4 * sum(data[i][2] * data[i][1][t] for i in members), total * key[0][-1])
                mean = F(sum(a * w for a, w in acc.items()), total)
                mode = 4 if mean >= 2 else 0
                pair = F(sum(wa * wb * abs(a - b) for a, wa in acc.items()
                             for b, wb in acc.items()), total)
                err = sum(w * abs(a - mean) for a, w in acc.items())
                need("conditional copy", err <= pair)
                variation += pair
                mean_error += err
                mode_error += sum(w * abs(a - mode) for a, w in acc.items())
                for i in members:
                    means[i].append(mean)
                    modes[i].append(mode)
        need("copy aggregation", mean_error <= variation)
        if pointwise:
            need("deterministic decoding", mode_error <= 2 * variation)
        def account(row, y):
            return sum(abs(sum((z if h == 0 else 4 - z) * (3 * bit - h - 1)
                               for z, bit in zip(row, y))) for h in range(2))
        difference = sum(w * (account((modes if pointwise else means)[i], y)
                              - account(all_g[i], y))
                         for i, (_, y, w) in enumerate(data))
        # Account is in twelfths of a scalar ledger, the two-coordinate
        # norm is twice that, and the assignment difference is in halves.
        need("two-continuation upper", difference <= 12 * variation)


def exponent_tests(T):
    # (18)-(19), the elementary grid exponent, and norm conversion.
    for k in range(2, 9):
        g = F(k, k + 1)
        p = F(1, 1 - g)
        same("conjugate count power", p, k + 1)
        same("mesh noise power", F(1 + (k - 1) * (1 - g), 2), g)
        same("mesh drift power", 1 - F(1, k + 1), g)
        L = 1 + lg(2 * T)
        m = k * T
        Q = (m + 1) ** k
        j = lg(4 * (k + 3) * T * Q)
        need("single log", j <= (k + 4 + lg(k + 3) + k * lg(k + 1)) * L)
        D = ((k + 1) * T + 1) ** (k + 1)
        need("slice log", lg(T * D) <= (k + 2 + (k + 1) * lg(k + 2)) * L)
        # Compare the scaled transfer and the dyadic power bound with
        # the same budget R=L^a measured in each tested degree a.
        for degree in (0, 1, 2, 3):
            budget = L ** degree
            coeff = F(32 * k, 3 * (k - 1)) * (1 + k * (1 + 32 * j * budget))
            base = F(32 * k, 3 * (k - 1)) * (1 + k * (1 + 32 * j))
            need("scaled transfer", base <= coeff <= base * budget)
            grid_kernel = k * T ** 2 * (T + 1)
            grid_price = k * T * (T + 1)
            grid_row = 2 * Q * T * (T + 1)
            same("finite matrix grid error",
                 F(k * T ** 2, grid_kernel) + F(k * T, grid_price) + F(2 * Q * T, grid_row),
                 F(3, T + 1))
    for g in (F(1, 2), F(3, 5), F(9, 14), F(2, 3)):
        p = F(1, 1 - g)
        same("tail inversion", 1 - F(1, p), g)
        same("integral factor", F(p, p - 1), F(1, g))

def slice_exponent_tests(T):
    # Sections 12-14: constants of (48), (53), (56) and three pathwise steps.
    root = F(1414213, 10 ** 6)
    need("sqrt two bracket", root ** 2 < 2 < (root + F(1, 10 ** 6)) ** 2)
    need("slice exponent lower", F(14 - 3 * root, 24 - 6 * root) > F(6289, 10000))
    same("slice exponent upper", F(1 + F(4, 5), 2 + F(4, 5)), F(9, 14))
    widths = 3 + lg(T)
    need("word upper constant", 1 + 12 * widths + 128 * widths ** 2 <= 141 * widths ** 2)
    for b, M in itertools.product(range(1, 4 * T), repeat=2):
        need("capped length", F(b * M, 2 * (b + 1 + 2 * M)) >= F(min(b, M), 8))
        same("segment square", 5 * (b * b + M * M) - (b + 2 * M) ** 2, (2 * b - M) ** 2)
    # (54) on the word 1,2,... that stops with probability 1/T, so eta = 1/T.
    prices = [F(j, 4 * T) for j in range(4 * T + 1)]
    left = [ZERO] * len(prices)
    right = [ZERO] * len(prices)
    for length in range(1, T + 1):
        mass = F(T - 1, T) ** (length - 1) * (F(1, T) if length < T else 1)
        for fill in (0, 1):
            word = [F(1, 4) + F(i, 2 * T) for i in range(1, length + 1)]
            word += [F(fill)] * (T + 2 - length)
            drift = [ZERO] * len(prices)
            for t, x in enumerate(word):
                spot = int(x * 4 * T)
                for h in (spot, (5 * t + 3 * spot + 1) % len(prices)):
                    drift[h] += F(x - prices[h], 2)
                    if t < length:
                        right[h] += F(mass * abs(x - prices[h]), 4)
            for h, v in enumerate(drift):
                left[h] += F(mass * abs(v), 2)
    for v, w in zip(left, right):
        need("block drift", v >= F(w, 4 * T))
    # Section 12.3: balances of arbitrary placements with forced corrections.
    top = widths - 1
    state = T
    balance, placed, issued = {}, [], []
    for _ in range(40 * T):
        state = (1103515245 * state + 12345) % 2 ** 31
        x = F((state >> 8) % (2 ** (top + 2) + 1), 2 ** (top + 2))
        fix = [o for o, v in balance.items() if v >= 1 and o[2] * (x - o[3]) < 0]
        if fix:
            balance[fix[0]] += fix[0][2] * (x - fix[0][3])
            need("correction stays nonnegative", balance[fix[0]] >= 0)
            continue
        cell = min(int(x * 2 ** top), 2 ** top - 1)
        w, sign = (state >> 20) % widths, 1 if (state >> 5) % 2 else -1
        i = cell >> (top - w)
        option = (w, i, sign, F(i + int(sign < 0), 2 ** w))
        balance[option] = balance.get(option, ZERO) + sign * (x - option[3])
        placed.append((len(issued), option))
        issued.append(cell)
    for option, v in balance.items():
        w, i, sign, _ = option
        alive = sum(all(sign * ((c >> (top - w)) - i) >= -1 for c in issued[s + 1:])
                    for s, o in placed if o == option)
        need("surviving placements pay", v <= 1 + F(alive, 2 ** w))


def excursion_tests():
    # Section 13.1: payments plus complete unblocked runs never exceed the
    # interior starts left of the cut plus the interior ends right of it.
    n = 5
    for thresholds in itertools.product((1, 2, 9), repeat=n - 2):
        for cut in range(n - 1):
            slack = []
            for height in itertools.product((0, 1, 2), repeat=n):
                used = resource = 0
                for a in range(n):
                    if not height[a] or (a and height[a - 1]):
                        continue
                    b = min(j for j in range(a, n) if j == n - 1 or not height[j + 1])
                    hit = [j for j in range(max(a, 1), min(b, n - 2) + 1)
                           if height[j] >= thresholds[j - 1]]
                    lo, hi = a > 0, b < n - 1
                    resource += int(lo and a <= cut) + int(hi and b > cut)
                    used += int(lo and hi and not hit)
                    used += int(bool(hit) and lo and hit[0] <= cut)
                    used += int(bool(hit) and hi and hit[-1] > cut)
                slack.append(resource - used)
            need("excursion resources", min(slack) >= 0)



def marker_point_tests(T):
    # Eq. (40), one period conditional inequality for exterior accounts
    # and the complete terminal sign identity in the central cube.
    for k in (3, 4):
        eps, a, gamma, _ = suffix_constants(k)
        u = F(1, k)
        for p in list(simplex(k, T)) + [(u,) * k, (u - eps, u + eps) + (u,) * (k - 2)]:
            t = tuple(int(v <= u + eps) for v in p)
            for j in range(k):
                mean = tuple(u + a * (int(i == j) - u) for i in range(k))
                if sum(t) < k:
                    need("exterior guarantee", dot(t, sub(mean, p)) >= eps - a)
                else:
                    ledger = tuple(T * (v - r) for v, r in zip(point(k, j), p))
                    mask = tuple(int(b > 0) for b in ledger)
                    same("interior recovery", 2 * dot(mask, ledger), norm(ledger))
            need("suffix overhead", gamma * (eps - a) > 0)
        # Independent exact ceiling/sum check for the interior radii.
        need("uniform tube", F(eps, 3 * (k - 1)) - a >= a)
    eps, a, gamma, c3 = suffix_constants(3)
    same("ternary compression", (eps, a, gamma, c3),
         (F(1, 15), F(1, 180), F(1, 10), F(1, 21600)))


def syntax_check():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value) not in (str, int, type(None), bool):
                raise TypeError((node.lineno, type(node.value)))
        if isinstance(node, (ast.Assert, ast.Div)):
            raise TypeError(type(node).__name__)


def run():
    syntax_check()
    result = {}
    excursion_tests()
    for T in range(2, 7):
        before = sum(checks.values())
        finite_pair_tests(T)
        for k in range(2, 6):
            suffix_tests(k, T)
        public_projection(T)
        marker_point_tests(T)
        sign_counterexamples(T)
        martingale_tests(T)
        slice_tests(T)
        pressure = pressure_tests(T)
        suffix_recursion_tests(T)
        continuation_tests(T)
        exponent_tests(T)
        slice_exponent_tests(T)
        adaptive = matrix_tests(T)
        result[str(T)] = {
            "checks": sum(checks.values()) - before,
            "pressure_witness": pressure,
            "V3_vertices_and_uniform_only": adaptive,
        }
    report = {
        "verified": True,
        "K3_T2_stated_in_PROOFS_section_7": {"F": "2", "B": "2", "O": "2", "V": "32/15"},
        "ternary_suffix_constant": str(suffix_constants(3)[-1]),
        "by_horizon": result,
        "check_count": sum(checks.values()),
        "families": len(checks),
        "detail": checks,
    }
    return report


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))

