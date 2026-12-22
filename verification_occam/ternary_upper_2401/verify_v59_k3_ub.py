#!/usr/bin/env python3
"""Read-only exact rational verifier for the K=3, r=1 pure-power upper bound
V_3(T) <= C * T^{2401/3401} via P4 (Occam 2-pair r=1 simplification + mode-1
width relaxation) + P2 symmetric Poisson valleys (Theorem II.4).

Uses only Python standard library int/Fraction arithmetic:
- 0 float literals or float() calls
- 0 assert statements
- 0 true-division (/) AST nodes
"""
from collections import defaultdict
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, comb, factorial, isqrt
from pathlib import Path
import hashlib
import json
import re
import sys


class Invalid(Exception):
    pass


def require(test, msg):
    if not test:
        raise Invalid(msg)


def qdiv(a, b):
    """Exact Fraction division without true-division operator."""
    qa = a if isinstance(a, Q) else Q(a)
    qb = b if isinstance(b, Q) else Q(b)
    require(qb != 0, "division by zero")
    return Q(qa.numerator * qb.denominator, qa.denominator * qb.numerator)


def unique(pairs):
    d = {}
    for k, v in pairs:
        require(k not in d, "duplicate key " + k)
        d[k] = v
    return d


def read_strict_json(path):
    p = Path(path)
    require(p.is_file(), "missing json file " + p.name)
    data = p.read_text(encoding="utf-8")
    skeleton = re.sub(r'"(?:[^"\\]|\\.)*"', "", data)
    require(
        re.fullmatch(r"[\s,\[\]{}:]*", skeleton) is not None,
        "only objects, arrays and quoted string values accepted",
    )
    return json.loads(data, object_pairs_hook=unique)


def rational(value):
    require(
        type(value) is str and re.fullmatch(r"-?\d+(?:/[1-9]\d*)?", value) is not None,
        "invalid rational",
    )
    q = Q(value)
    require(str(q) == value, "noncanonical rational " + value)
    return q


def keys(section, required):
    require(
        type(section) is dict and set(section) == set(required.split()),
        "unexpected keys, expected " + required,
    )


SCALE = 10 ** 32


def down(q):
    return Q((q.numerator * SCALE) // q.denominator, SCALE)


def up(q):
    return -down(-q)


class Box:
    """Closed rational interval with outward rounding on a 10^-32 grid."""

    __slots__ = ("lo", "hi")

    def __init__(self, left, right=None):
        self.lo = Q(left)
        self.hi = self.lo if right is None else Q(right)
        require(self.lo <= self.hi, "empty enclosure")

    def round(self):
        return Box(down(self.lo), up(self.hi))

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        other = box(other)
        return Box(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) + (-self)

    def __mul__(self, other):
        other = box(other)
        p = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return Box(min(p), max(p))

    __rmul__ = __mul__

    def sq(self):
        a, b = self.lo ** 2, self.hi ** 2
        return Box(Q(0) if self.lo <= 0 <= self.hi else min(a, b), max(a, b))

    def sqrt(self):
        require(self.lo >= 0, "negative radicand")
        a = isqrt((self.lo.numerator * SCALE ** 2) // self.lo.denominator)
        b = isqrt((self.hi.numerator * SCALE ** 2) // self.hi.denominator) + 1
        return Box(Q(a, SCALE), Q(b, SCALE))

    def pad(self, e):
        require(e >= 0, "negative radius")
        return Box(self.lo - e, self.hi + e)


def box(a):
    return a if isinstance(a, Box) else Box(a)


def bdiv(a, b):
    ba = box(a)
    bb = box(b)
    require(bb.lo > 0, "positive divisor needed")
    return ba * Box(qdiv(1, bb.hi), qdiv(1, bb.lo))


def pi_bounds():
    def atan(x):
        s = Q(0)
        for j in range(20):
            s += qdiv(((-1) ** j) * (x ** (2 * j + 1)), 2 * j + 1)
        return Box(s, s + qdiv(x ** 41, 41))

    return (16 * atan(Q(1, 5)) - 4 * atan(Q(1, 239))).round()


PI = pi_bounds()


@lru_cache(maxsize=None)
def exponential(x):
    x = Q(x)
    if x < 0:
        return bdiv(1, exponential(-x)).round()
    if x > 1:
        return exponential(qdiv(x, 2)).sq().round()
    term = Q(1)
    s = term
    for j in range(1, 26):
        term = qdiv(term * x, j)
        s += term
    return Box(s, s + qdiv(2 * term * x, 26)).round()


def log_bounds(x):
    def basic(y):
        z = qdiv(y - 1, y + 1)
        require(0 <= z <= Q(1, 3), "log reduction")
        v = z * z
        term = z
        s = Q(0)
        for j in range(24):
            s += qdiv(term, 2 * j + 1)
            term *= v
        rem = qdiv(qdiv(2 * term, 49), 1 - v)
        return Box(2 * s, 2 * s + rem).round()

    k = 0
    y = Q(x)
    require(y > 0, "nonpositive log argument")
    while y < 1:
        y *= 2
        k -= 1
    while y > 2:
        y = qdiv(y, 2)
        k += 1
    return basic(y) + k * basic(Q(2))


@lru_cache(maxsize=None)
def trig(x):
    """Taylor through degree 25 and angle doubling. Returns (sin, cos)."""
    x = Q(x)
    if abs(x) > 1:
        s, c = trig(qdiv(x, 2))
        return (2 * s * c).round(), (c.sq() - s.sq()).round()
    term = Q(1)
    s, c = Q(0), Q(1)
    for j in range(1, 26):
        term = qdiv(term * x, j)
        if j % 2:
            s += ((-1) ** (j // 2)) * term
        else:
            c += ((-1) ** (j // 2)) * term
    err = qdiv(abs(term * x), 26)
    return Box(s).pad(err).round(), Box(c).pad(err).round()


@lru_cache(maxsize=None)
def hyperbolic(x):
    t = exponential(x)
    return bdiv(t + bdiv(1, t), 2).round()


@lru_cache(maxsize=None)
def normal_knots_cached(step_num, step_den):
    """Cached exact normal Mills ratio and entropy knots on [-2, 6] at dyadic grid."""
    invroot = bdiv(1, (2 * PI).sqrt())
    require((2 * invroot * exponential(-2)).hi < Q(3, 25), "normal density at two")
    t = Q(step_num, step_den)
    term = t
    val = term
    for j in range(1, 110):
        term = qdiv(term * (-t * t), 2 * j)
        val += qdiv(term, 2 * j + 1)
    err = abs(qdiv(term * t * t, 220 * 221))
    sf = (Q(1, 2) - invroot * Box(val).pad(err)).round()
    z = bdiv(invroot * exponential(qdiv(-t * t, 2)), sf).round()
    h_val = Box(-log_bounds(sf.hi).hi, -log_bounds(sf.lo).lo)
    return z, h_val


def p2_truncation_test(e, gamma, C, c, d_ratio, D, cut, large):
    """Verify (V3): (1-p)*k_*(x) + p*(l/L)*(v^2/2 - D)_+ >= 0.5*(gamma*x^2 - C*(x-c*v)^2)."""
    require(cut > 0 and large > cut, "V3 cut/large ordering")
    require(2 * D * c * c <= cut ** 2, "V3 truncation threshold")
    ratio = 1 - qdiv(cut, large)
    require(C * d_ratio * (ratio ** 2) > gamma * (d_ratio + C * c * c), "V3 large-score curvature")
    require(d_ratio * box(2 * D).sqrt().lo >= C * c * large, "V3 small-score minimizer")
    require(e + gamma > C, "V3 convex piecewise test")
    require(qdiv(e + gamma, 2 * e) <= Q(3), "V3 small tail coefficient")
    invroot = bdiv(1, (2 * PI).sqrt())
    require((2 * invroot * exponential(-2)).hi < Q(3, 25), "V3 normal density at two")
    knots = [normal_knots_cached(j, 16) for j in range(-32, 97)]
    require(bdiv(invroot * exponential(-2), knots[0][0]).lo > Q(9, 10), "V3 one-sided probability")
    require(knots[-1][0].lo > large, "V3 knots cover middle")

    def target(z):
        diff = z - cut if z > cut else Q(0)
        return qdiv((e + gamma) * z * z - C * diff * diff, 2 * e)

    margin = Q(100)
    for j, ((z, h_v), (v, _)) in enumerate(zip(knots, knots[1:])):
        t = Q(j - 32, 16)
        require(v.lo > z.hi > t, "V3 positive Mills increments")
        a_val = h_v.lo - target(z.hi)
        b_val = h_v.lo + qdiv(v.lo - z.hi, z.hi - t) - target(v.hi)
        margin = min(margin, a_val, b_val)
    require(margin > 0, "V3 normal entropy support lines")
    return len(knots) - 1, margin


def p2_kernel_test(H, p, kappa, e, short, long_p, upper):
    """Verify (V1) and (V2) for Theorem II.4 without the obsolete r.hi < 1/5 cap."""
    require(0 < H < Q(1, 2), "V2 H interval")
    r = (trig(PI.lo * H)[1].pad((PI.hi - PI.lo) * H)).round()
    require(0 < r.lo, "V2 positive correlation")
    require(0 < e <= 1 - p, "V3 residual entropy factor")
    require(r.hi < kappa < 1 and p * (1 + kappa ** 2) <= 1, "V2 residual angle")
    l, a, b = short
    L, A, B = long_p
    require(l > 0 and L >= 3, "V1 profile lengths")
    require(a > 0 and b > 0, "V1 private kernel parameters")
    mass = H + 2 * H * (1 - H)
    moment = H ** 3 + 2 * H * ((1 - H) ** 3)
    require(0 < B <= mass and A > 0 and moment <= A * A * mass, "V1 one-arm kernel minorant")
    coef = Q(1)
    tail = Q(1)
    bound = qdiv(1, H)
    terms = [(H, H)]
    for j in range(1, 17):
        coef *= 2 * H if j == 1 else qdiv(j - 1 - 2 * H, j)
        tail -= coef
        bound += qdiv(coef, j - H)
        terms.append((coef * (j - H), j - H))
    require(tail >= 0 and bound + qdiv(tail, 17 - H) <= upper, "V1 kernel upper bound")

    def lower(lo, hi):
        value = Q(0)
        for weight, rate in terms:
            if rate >= a:
                value += weight * qdiv(a * a + lo ** 2, rate ** 2 + lo ** 2)
            elif hi is None:
                value += weight
            else:
                value += weight * qdiv(a * a + hi ** 2, rate ** 2 + hi ** 2)
        corr_ratio = qdiv(qdiv(r.hi, kappa), hyperbolic(PI.lo * lo).lo)
        return value * (1 - corr_ratio) - b

    margin = lower(Q(4), None)
    require(margin > 0, "V1 private kernel tail")
    stack = [(Q(0), Q(4), 0)]
    leaves, depth = 0, 0
    while stack:
        lo, hi, level = stack.pop()
        slack = lower(lo, hi)
        if slack > 0:
            leaves += 1
            depth = max(depth, level)
            margin = min(margin, slack)
        else:
            require(level < 16, "V1 private kernel enclosure at " + str(lo))
            mid = qdiv(lo + hi, 2)
            stack.extend([(lo, mid, level + 1), (mid, hi, level + 1)])
    return r, (leaves, depth, margin)


class Profile:
    def __init__(self, triple):
        l, a, b = triple
        self.radius = qdiv(l, 2)
        self.a = a
        ex = exponential(qdiv(l * a, 2))
        self.tanh = bdiv(ex.sq() - 1, ex.sq() + 1).round()
        size = l - bdiv(2 * self.tanh, a)
        self.scale = bdiv(b, a * a * size).sqrt()
        self.height = (self.scale * (1 - bdiv(2, ex + bdiv(1, ex)))).round()
        self.mass = (self.scale * size).round()

    def transform(self, x, radius):
        sn, cs = trig(self.radius * x)
        a = self.a
        num = 2 * self.scale * (bdiv(a * a * sn, x) - a * self.tanh * cs)
        t = bdiv(num, a * a + x * x)
        error = self.mass.hi * self.radius * radius * min(Q(1), (x + radius) * self.radius)
        return t.pad(error).round()


def p2_spec_test(rho, p, gamma, C, c, short, long_p, upper, H):
    """Verify (V4) on [0, 1] by exact Box subdivision and on [1, inf) by TV tail."""
    l = short[0]
    A, B = long_p[1], long_p[2]
    left, right = Profile(short), Profile(long_p)
    require(right.height.hi < 1, "V4 forced shift height")
    r1 = qdiv(rho.hi, hyperbolic(PI.lo).lo)
    coef = (1 - p * (1 + r1)) * (1 - r1)
    floor_val = qdiv(l * B, 1 + A * A) * coef
    require(C >= gamma, "V4 frequency tail signs")
    high_z = 2 * left.height.hi
    high_w = 2 * c * (1 + r1) * right.height.hi
    cost = (C - gamma) * (high_z ** 2) + C * (2 * high_z * high_w + high_w ** 2)
    require(floor_val > cost, "V4 frequency tail")
    stack = [(Q(0), Q(1), 0)]
    leaves, depth = 0, 0
    margin = Q(1)
    while stack:
        low, high, level = stack.pop()
        mid = qdiv(high + low, 2)
        half = qdiv(high - low, 2)
        z = left.transform(mid, half)
        w = right.transform(mid, half)
        r_box = bdiv(rho, Box(hyperbolic(PI.lo * low).lo, hyperbolic(PI.hi * high).hi)).round()
        t1 = qdiv(qdiv(1, H), H * H + low * low)
        t2 = qdiv(qdiv(2 * H, 1 - H), ((1 - H) ** 2) + low * low)
        delta_k = low * low * (t1 + t2)
        K_box = Box(qdiv(B, A * A + high * high), upper - delta_k)
        vals = []
        for sign in (-1, 1):
            s = 1 + sign * r_box
            bound = l * K_box * s * (1 - p * s) + gamma * z.sq() - C * (z - c * w * s).sq()
            vals.append(bound.lo)
        if min(vals) > 0:
            leaves += 1
            depth = max(level, depth)
            margin = min(margin, min(vals))
        else:
            require(level < 18, "V4 frequency enclosure at " + str(mid))
            stack.extend([(low, mid, level + 1), (mid, high, level + 1)])
    return leaves, depth, margin, floor_val - cost


def p2_payment_and_insertion(p2, h0):
    """Verify (V5) Bell-number Poisson payment and (V6) insertion accounting."""
    H = rational(p2["H"])
    delta = rational(p2["delta"])
    eta = rational(p2["eta"])
    q = rational(p2["q"])
    p = rational(p2["p"])
    p_star = rational(p2["p_star"])
    D = rational(p2["D"])
    L = rational(p2["long"][0])
    Lam = rational(p2["Lambda"])
    u0 = rational(p2["u0"])
    eps = rational(p2["eps"])
    eps_prime = rational(p2["eps_prime"])
    m_holder = rational(p2["m_holder"])
    s = rational(p2["s"])

    require(m_holder.denominator == 1 and m_holder >= 2, "V5 integer Holder order")
    m_int = m_holder.numerator
    require(qdiv(1, 1 - p) <= m_int, "V5 size-bias exponent")
    require(0 < eta and 0 < D and 0 < eps < eps_prime, "V5 positive parameters")
    require(Lam >= L + Q(301, 100), "V5 Lambda cutoff")
    rate = eta * exponential(-(L + Q(2, 100))) * (1 - exponential(-3))
    require(0 < rate.lo and rate.hi < Q(1), "V5 private bucket rate")
    bells = [1]
    for k in range(1, m_int + 1):
        bells.append(sum(comb(k - 1, j) * bells[j] for j in range(k)))
    require(1 + (bells[m_int] - 1) * rate.hi <= 2, "V5 Poisson moments")
    weight = exponential(-p * D).hi
    factor = Q(0)
    for k in range(1, m_int + 1):
        factor += qdiv(comb(m_int, k) * 2 * (weight ** k), rate.lo ** (k - 1))
    v5_lhs = qdiv(2 * (1 - p) * factor, L)
    require(v5_lhs < eps, "V5 size-bias leakage")

    require(p_star == qdiv(q, 2 * q - 1), "V6 p_star definition")
    require(Q(1, 2) < p_star < p < 1, "V6 power window")
    v6_margin = (2 * p_star - 1) * delta - 2 * p_star * eta - eps_prime
    require(v6_margin > 0, "V6 insertion accounting")
    require(1 - u0 * (q - 1) <= H + delta, "V6 skipped entries")
    require(delta + q * u0 < 50, "V6 tail exponent")
    require(s == H + delta and s <= h0, "V6 exponent handoff to h0")
    return v5_lhs, v6_margin


def atan_sum(x, n):
    total = Q(0)
    for i in range(n):
        total += qdiv(((-1) ** i) * (x ** (2 * i + 1)), 2 * i + 1)
    return total


def p4_bare_gaussian_trigonometry(h, asym_moments):
    """Verify P4 section 2.2 bare-Gaussian condition (1a) for asymmetric pair (a, 2)."""
    x, y = Q(1, 5), Q(1, 239)
    d = qdiv(2 * x, 1 - x * x)
    require(d < 1, "quadrant before doubling")
    z = qdiv(2 * d, 1 - d * d)
    require(z > y and qdiv(z - y, 1 + z * y) == 1, "Machin tangent")
    lo = 16 * atan_sum(x, 12) - 4 * atan_sum(y, 5)
    hi = 16 * atan_sum(x, 13) - 4 * atan_sum(y, 4)
    bound = Q(314159, 100000)
    require(3 < bound < lo < hi < Q(22, 7), "pi bracket")
    w = h * bound
    require(0 < w < h * hi < Q(3, 2), "cosine argument")
    upper = Q(0)
    for j in range(7):
        upper += qdiv(((-1) ** j) * (w ** (2 * j)), factorial(2 * j))
    require(upper > 0, "positive cosine upper bound")
    gaps = []
    for alpha, gamma in asym_moments:
        require(min(alpha, gamma) > 1 and abs(alpha - gamma) < 1, "moment domains")
        p_left = qdiv(alpha, alpha + gamma - 1)
        p_right = qdiv(gamma, alpha + gamma - 1)
        s = p_left + p_right
        require(
            Q(1, 2) < min(p_left, p_right) <= max(p_left, p_right) < 1,
            "excursion powers",
        )
        require(
            qdiv(1, s) + qdiv(1, alpha + gamma) == 1
            and qdiv(p_left, s - 1) == alpha
            and qdiv(p_right, s - 1) == gamma,
            "weighted insertion identity",
        )
        factor = (qdiv(1, p_left) - 1) * (qdiv(1, p_right) - 1)
        require(
            factor == (1 - qdiv(1, alpha)) * (1 - qdiv(1, gamma)) > upper ** 2,
            "angle condition",
        )
        gaps.append(((factor - upper ** 2) * (10 ** 12)) // 1)
    return gaps


def p4_endpoint_rows(h, moments, knots, r):
    """Compute all 110 P4 section 9 shape slacks at h under Occam 2-pair r=1
    simplification and mode-1 width relaxation."""
    (q, q2), (a, gamma) = moments
    require(q == q2 and q > 1 and gamma == 2, "symmetric and strong moments")
    require(r == 1, "occam r=1 activation exponent")
    c = 1 - h
    require(
        1 <= r and c * r < 1 and c < r and qdiv(c, r) < r,
        "activation summability",
    )
    require(
        2 - gamma == 0 and 2 - gamma + c * (qdiv(1, r) - 1) >= 0,
        "posterior bands",
    )
    for mode in [1, 2, 3]:
        for aspect, d, e, g in knots[mode - 1 : mode + 1]:
            require(
                0 < d <= g
                and 1 + aspect <= g
                and 0 < e <= g
                and (mode == 1 or d <= 1 + aspect),
                "width relations",
            )
    rows = {}
    for mode in [1, 2, 3]:
        for aspect, d, e, g in knots[mode - 1 : mode + 1]:
            key = str(aspect) + "@" + str(mode)
            for w in [5 + aspect, 6 + aspect]:
                n = (w - 1, w - 1 - aspect)
                widths = (d, e)
                delta = (n[0] - w, n[1] - w)

                def runs(j, spacing, power):
                    return n[1 - j] + h * n[j] + c * spacing - power * delta[j]

                def exceptional(j):
                    k = 1 - j
                    branches = (widths[k], -delta[j], g - widths[j])
                    return [
                        runs(k, s, a) - gamma * (widths[j] + delta[k])
                        for s in branches
                    ]

                def own(j):
                    return [
                        n[j] + delta[j] + runs(j, widths[j], 2 * q),
                        *[n[j] + ex for ex in exceptional(j)],
                    ]

                labels = [runs(0, d, 2 * q), *exceptional(0)]
                prices = [w - g + ex for ex in labels]
                if mode == 1:
                    prices += own(0)
                else:
                    prices.append(n[0] + delta[0] + runs(0, 1 + aspect, 2 * q))
                if mode < 3:
                    prices += own(1)
                else:
                    prices += [n[1] + ex for ex in labels]
                for j in [0, 1]:
                    k = 1 - j
                    s = widths[j]
                    max_B = qdiv(delta[j] + g - s, r)
                    prices.append(n[j] + delta[j] - s + runs(j, g + max_B, 2 * q))
                    require(g + n[k] - n[j] >= -delta[j], "wide spacing")
                    for spacing in (
                        widths[k] + g - s,
                        g + n[k] - n[j],
                        delta[k] + g + qdiv(g - s, r),
                    ):
                        prices.append(w - s + runs(k, spacing, a))
                slack = [(2 + h) * w - cost for cost in prices]
                require(len(slack) == (20 if mode == 1 else 17), "price list")
                require(min(slack) > 0, "shape budget exceeded")
                if key in rows:
                    require(rows[key] == slack, "mesh coefficient mismatch")
                rows[key] = slack
    edge = knots[-1][0]
    budget = 3 + h - 2 * q + edge
    rows["large"] = [budget - c * (1 + edge), budget - (1 - edge) - c * (1 + edge)]
    require(min(rows["large"]) > 0 and max(c - 1, c - 2) < 0, "large aspect bound")
    require(0 < h < Q(1, 2), "scalar range")
    return rows


def db(z, w, b):
    """Directed convex remainder in P4 (7)."""

    def fd(v):
        r = max(Q(0), v - qdiv(b, 4))
        u = min(r, qdiv(7 * b, 4))
        return u * (2 * r - u), 2 * u

    val, deriv = fd(z)
    return fd(w)[0] - val - deriv * (w - z)


def martingale_checks():
    domain = [Q(i, 16) for i in range(-16, 17)]
    tested = 0
    for x, y in product(domain, repeat=2):
        if x == y:
            continue
        b = Q(1)
        while b > max(abs(x), abs(y)):
            b = qdiv(b, 2)
        rem = db(x, y, b) + db(-x, -y, b)
        require(64 * rem >= (x - y) ** 2, "martingale remainder")
        tested += 1
    root, stop, live, leaf1, leaf2 = map(Q, ["3/16", "0", "1/4", "-1/2", "1"])
    r = Q(3, 4)
    require(
        root == (1 - r) * stop + r * live and live == qdiv(leaf1 + leaf2, 2),
        "posterior law",
    )
    for b in [Q(1), Q(1, 2), Q(1, 4), Q(1, 8)]:
        e_val = (1 - r) * db(root, stop, b) + r * (
            db(root, live, b) + qdiv(db(live, leaf1, b) + db(live, leaf2, b), 2)
        )
        left = e_val + db(Q(0), root, b)
        right = qdiv(r * (db(Q(0), leaf1, b) + db(Q(0), leaf2, b)), 2)
        require(left == right and 0 <= e_val <= 4 * b * r, "stopped identity")
    filtered = 0
    for i, j in product(range(-32, 33), repeat=2):
        if i == j:
            continue
        x, y = Q(i, 32), Q(j, 32)
        sign = 1 if max(x, y) >= -min(x, y) else -1
        b = Q(1)
        while b > max(abs(x), abs(y)):
            b = qdiv(b, 2)
        rem = db(sign * x, sign * y, b)
        require(64 * rem >= (x - y) ** 2, "oriented band")
        for m in range(6):
            delta = Q(1, 2 ** m)
            if abs(x - y) <= delta:
                require(b < 2 * delta or sign * x >= qdiv(b, 2), "filter omits a small jump")
                filtered += 1
    return [str(tested), str(filtered)]


def integer_power_ceil(value):
    require(type(value) is int and value >= 1, "positive integer needed")
    return 1 << (value - 1).bit_length()


def correction_example(k0, knots, r):
    """Displaced transverse stop and both exceptional axes at knots[1] with r=1."""
    aspect, d, e, g = knots[1]
    power = 10000

    def lift(val):
        v = power * val
        require(v.denominator == 1, "nonintegral exponent in example")
        return v.numerator

    u, v, M = 1 << power, 1 << lift(aspect), 1 << (4 * power)
    n = (M // u, M // (u * v))
    D = (k0 << lift(d), k0 << lift(e))
    G = k0 << lift(g)
    i = (n[0] // 4, n[1] // 4)
    origin = tuple(Q(i[j], n[j]) for j in [0, 1])
    p = tuple(Q(i[j] - 1, n[j]) for j in [0, 1])
    delta = (Q(n[0], M), Q(n[1], M))
    require(r == 1, "example r")
    B = 1 << 2500
    Br = B
    require(B == Br, "row exponent")
    R = Br * D[0]
    require(R % integer_power_ceil(D[0]) == 0 and R < G, "small row test")
    b = Q(1, 2)
    W = max(Br * D[1], Q(Br * D[0] * n[1], n[0]), B * delta[1] * G)
    P = integer_power_ceil(ceil(max(qdiv(2 ** 12 * W, b), qdiv(k0, delta[0]))))
    w = (origin[0] + Q(R, n[0]), origin[1])
    nxt = (w[0], w[1] - Q(P, n[1]))
    drift = -(w[0] - p[0]) * delta[0] + (w[1] - p[1]) * b
    require(1024 * b <= R * delta[1], "full row gate")
    require(R <= -16 * M * drift and -M * drift < G, "row discount")
    require(abs(nxt[0] - p[0]) > Q(5, n[0]), "genuine transverse offset")
    threshold = qdiv(Q(8 * B * G, M) + abs(nxt[0] - p[0]), p[1] - nxt[1])
    require(0 < threshold < qdiv(b, 4), "transverse exit")
    for s, trans in product([-1, 1], repeat=2):
        displacement = -s * (p[1] - nxt[1])
        cost = qdiv(s * b, 4) * displacement + trans * (nxt[0] - p[0])
        require(-M * cost > 8 * B * G, "missing general test")
    results = [
        power,
        M.bit_length() - 1,
        R.bit_length() - 1,
        B.bit_length() - 1,
        P.bit_length() - 1,
        threshold.denominator.bit_length() - threshold.numerator.bit_length(),
    ]
    for j in [0, 1]:
        k = 1 - j
        exc = list(origin)
        exc[j] += Q(D[j], n[j])
        H_v = max(D[k], qdiv(1, delta[j]), Q(G, D[j]))
        sep = integer_power_ceil(ceil(k0 * H_v))
        future = list(exc)
        future[k] -= Q(sep, n[k])
        angle = qdiv(D[j] * delta[k], 1024)
        require(0 < 2 * angle < Q(1, 4), "example not exceptional")
        upper = qdiv(Q(4 * G, M) + abs(future[j] - p[j]), p[k] - future[k])
        require(0 < upper <= qdiv(angle, 2), "exceptional suppression")
        for point in [origin, w, nxt, p, exc, future]:
            require(0 < min(point) and sum(point) + max(point) < 1, "interior chart")
        results += [
            angle.denominator.bit_length() - 1,
            upper.denominator.bit_length() - upper.numerator.bit_length(),
        ]
    # Also verify that (25a) short targeted range delta_j*G > D_j is empty at all knots.
    for aspect_k, d_k, e_k, g_k in knots:
        require(g_k - 1 < d_k and g_k - 1 - aspect_k < e_k, "empty (25a) range")
    return list(map(str, results))


def labels_and_profiles():
    sizes = [32, 64, 128, 256]
    sides = list(product([-1, 1], repeat=2))
    shapes = list(product(sizes, repeat=2))
    catalogue = list(product(shapes, sides))
    profiles = []
    for n in shapes:
        neigh = [
            r for r in shapes if all(max(m, s) <= 2 * min(m, s) for m, s in zip(n, r))
        ]
        axes = []
        for j in [0, 1]:
            opts = []
            for r in neigh:
                if r[j] == 32:
                    opts.append((r, None))
                elif r[j] < 128:
                    for other_sign, _ in product([-1, 1], repeat=2):
                        sig = (-1, other_sign) if j == 0 else (other_sign, -1)
                        opts.append((r, (r, sig)))
            axes.append(opts)
        for (r, p), (s, w) in product(*axes):
            if all(max(x, y) <= 2 * min(x, y) for x, y in zip(r, s)):
                for sig in sides:
                    profiles.append(((n, sig), p, w))
    return catalogue, profiles


def exact_response():
    M = 256
    catalogue, patterns = labels_and_profiles()
    prices = {
        p: tuple(Q(2 if sign < 0 else 0, n) for sign, n in zip(p[1], p[0]))
        for p in catalogue
    }

    def sign_law(probs):
        return {
            p: tuple(1 - 2 * probs.get(p, Q(0)) if w else Q(1) for w in prices[p])
            for p in catalogue
        }

    def draw(Z):
        weight = defaultdict(Q)
        placement = {}
        negative = {}
        for p in catalogue:
            d = -sum(w * z for w, z in zip(prices[p], Z[p]))
            require(-M * d < 2 ** 16, "unexpected general correction")
            m_val = M * (d + sum(qdiv(abs(z), n) for z, n in zip(Z[p], p[0])))
            placement[p] = min(Q(1), max(Q(0), qdiv(48 - m_val, 24)))
            for j in [0, 1]:
                negative[p, j] = min(
                    Q(1), max(Q(0), qdiv(qdiv(-M * Z[p][j], p[0][j]) - 2, 2))
                )
        for p, v, w in patterns:
            quality = min(
                placement[p],
                negative[v, 0] if v else Q(1),
                negative[w, 1] if w else Q(1),
            )
            if quality > Q(1, 2):
                weight[p] += qdiv(quality - Q(1, 2), 2)
        total = sum(weight.values())
        require(total > 0, "no positive pattern")
        return {p: qdiv(val, total) for p, val in weight.items()}

    first = draw(sign_law({}))
    seen = defaultdict(Q)
    ec = Q(0)
    histories = 0
    for old, pi in first.items():
        second = draw(sign_law({old: Q(1)}))
        used = dict(second)
        used[old] = Q(1)
        require(draw(sign_law(used)) == second, "incorrect last-stage fixed point")
        for p, val in used.items():
            seen[p] += pi * val
        for new, pj in second.items():
            histories += 1
            physical = defaultdict(lambda: [Q(0), Q(0), Q(0)])
            for p in [old, new]:
                price = prices[p] + (1 - sum(prices[p]),)
                for j in range(3):
                    physical[price][j] += int(j == 2) - price[j]
            ec += pi * pj * sum(abs(v) for bal in physical.values() for v in bal)
    require(draw(sign_law(seen)) == first, "incorrect root fixed point")
    return list(map(str, [len(first), histories, ec]))


def check_geometry(k0):
    require(k0 == 2 ** 16, "K0 mismatch")
    require(Q(1, 3) > Q(4, 32), "pivot is not positive")
    require(24 < 48 and 8 + 4 <= Q(24, 2), "corner quality")
    require(qdiv(1 - Q(5, k0), 8) - Q(5, 512) >= Q(1, 16), "row drift (16)")
    require(1 - Q(5, k0) - Q(40, 512) >= Q(1, 2), "row drift (24)")
    require(Q(9, 1000) < Q(1, 4), "targeted variation drift")
    require(Q(1, 64) <= Q(1, 32), "transverse drift")
    require(qdiv(12 + Q(5, k0), 2 ** 12 - Q(5, k0)) < Q(1, 4), "suppression (26)")
    require(qdiv(5 + Q(5, k0), k0 - 5) <= Q(1, 2048), "exceptional suppression")
    require(Q(8 + 5, k0 - 1 - 5) <= Q(1, 4), "targeted suppression")
    require(2 ** 5 < 4 ** 4 and 8 ** (4 + 5) < (2 ** 12) ** 4, "rank divisibility")
    require(Q(1, 8) ** 2 == Q(1, 64), "directed remainder segment")
    require((Q(1, 2) ** 4) * 2 == Q(1, 8), "departures")


def floor_1e9(x):
    return str((x.numerator * (10 ** 9)) // x.denominator)


def verify_upstream_hashes(doc, base_dir):
    up = doc["upstream_hashes"]
    keys(up, "p4_proof p2_proof")
    for label in ("p4_proof", "p2_proof"):
        entry = up[label]
        keys(entry, "path sha256")
        rel = entry["path"]
        expected = entry["sha256"]
        require(
            type(rel) is str
            and type(expected) is str
            and re.fullmatch(r"[0-9a-f]{64}", expected) is not None,
            "invalid upstream hash entry " + label,
        )
        target = base_dir.joinpath(rel).resolve()
        require(target.is_file(), "missing upstream file " + label)
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        require(actual == expected, "upstream sha256 mismatch " + label)


def validate(doc, slow, base_dir, check_p2_subdiv=True):
    keys(
        doc,
        "model status bound p2_valley_datum p4_ternary upstream_hashes checks proof verifier",
    )
    require(
        doc["model"] == "simultaneous_ternary_exact_price_vector_l1_poisson_valley_sym_2pair",
        "model",
    )
    require(
        doc["proof"] == "PROOFS.md" and doc["verifier"] == "verify_v59_k3_ub.py",
        "artifact names",
    )
    verify_upstream_hashes(doc, base_dir)

    b = doc["bound"]
    p2 = doc["p2_valley_datum"]
    p4 = doc["p4_ternary"]
    chk = doc["checks"]

    keys(
        b,
        "h h0 power inner_power inner_log_power log_power power_floor_1e15 "
        "sealed_p4_power previous_v57_power strict_improvement_over_p4 "
        "strict_improvement_over_v57 tier_thresholds tiers_proved",
    )
    keys(
        p2,
        "H delta eta q p p_star kappa e gamma C c D cut large Lambda u0 eps "
        "eps_prime m_holder short long K_upper s",
    )
    keys(p4, "h h0 moments K0 knots r")
    keys(
        chk,
        "p2_valley_summary p4_certificates martingale_pairs off_row_example fixed_point_example",
    )

    h = rational(p4["h"])
    h0 = rational(p4["h0"])
    k0 = rational(p4["K0"])
    r_p4 = rational(p4["r"])
    require(h == rational(b["h"]) and h0 == rational(b["h0"]), "bound/p4 h mismatch")
    require(0 < h0 < h < Q(1, 2), "h ordering")

    moments = [tuple(map(rational, row)) for row in p4["moments"]]
    require(len(moments) == 2 and all(len(row) == 2 for row in moments), "moment list")
    knots = [tuple(map(rational, row)) for row in p4["knots"]]
    require(len(knots) == 4 and all(len(row) == 4 for row in knots), "knot list")
    require(
        knots[0][0] == 0 < knots[1][0] < knots[2][0] < knots[3][0] < 1,
        "aspect ordering",
    )

    # Cross-link P2 symmetric valley q with P4 symmetric pair moments[0] = (q, q)
    H_p2 = rational(p2["H"])
    q_p2 = rational(p2["q"])
    p_p2 = rational(p2["p"])
    kappa = rational(p2["kappa"])
    e_p2 = rational(p2["e"])
    gamma_p2 = rational(p2["gamma"])
    C_p2 = rational(p2["C"])
    c_p2 = rational(p2["c"])
    D_p2 = rational(p2["D"])
    cut_p2 = rational(p2["cut"])
    large_p2 = rational(p2["large"])
    upper_p2 = rational(p2["K_upper"])
    require(moments[0] == (q_p2, q_p2), "P2/P4 symmetric q mismatch")
    require(0 < p_p2 < 1 and min(C_p2, gamma_p2, c_p2) > 0, "P2 positive coefficients")
    require(
        all(type(p2[k]) is list and len(p2[k]) == 3 for k in ("short", "long")),
        "P2 profile data",
    )
    short = tuple(map(rational, p2["short"]))
    long_p = tuple(map(rational, p2["long"]))

    # Fast exact checks first: P2 (V5)-(V6), P4 geometry, asymmetric bare-Gaussian (1a),
    # 220 endpoint slacks, pure-power balance, and off-row example.
    v5_lhs, v6_margin = p2_payment_and_insertion(p2, h0)
    check_geometry(k0)
    p4_certs = {}
    for arg in [h, h0]:
        gaps = p4_bare_gaussian_trigonometry(arg, moments[1:])
        expected = p4_endpoint_rows(arg, moments, knots, r_p4)
        p4_certs[str(arg)] = {
            "bare_gaussian_angle_margin_floor_1e12": list(map(str, gaps)),
            "shape_slacks": {
                key: list(map(str, val)) for key, val in expected.items()
            },
        }
    require(p4_certs == chk["p4_certificates"], "P4 angle and shape certificates")

    # Verify pure power and strict improvement over sealed P4 (24061/34061) and v57 (4807/6807)
    g = 1 - qdiv(1, 3 + h)
    g0 = 1 - qdiv(1, 3 + h0)
    require((2 + h) * (1 - g) == g == rational(b["power"]), "power balance")
    require(g0 == rational(b["inner_power"]) < g, "log absorption")
    require(
        rational(b["inner_log_power"]) == 8 and rational(b["log_power"]) == 0,
        "logarithmic exponents",
    )
    require(
        ((10 ** 15) * g) // 1 == rational(b["power_floor_1e15"])
        and ((10 ** 15) * g).denominator > 1,
        "strict decimal bracket",
    )
    sealed_p4 = Q(24061, 34061)
    prev_v57 = Q(4807, 6807)
    require(rational(b["sealed_p4_power"]) == sealed_p4, "sealed P4 reference")
    require(rational(b["previous_v57_power"]) == prev_v57, "previous v57 reference")
    require(
        sealed_p4 - g == rational(b["strict_improvement_over_p4"]) > Q(44, 100000),
        "strict improvement over sealed P4",
    )
    require(
        prev_v57 - g == rational(b["strict_improvement_over_v57"]) > Q(21, 100000),
        "strict improvement over v57",
    )
    require(g <= Q(2401, 3401) and g < Q(353, 500), "target <= 2401/3401 < 0.7060")
    thresholds = [Q(24061, 34061), Q(4807, 6807), Q(353, 500), Q(7, 10)]
    require(b["tier_thresholds"] == list(map(str, thresholds)), "target thresholds")
    tiers = ["yes" if g <= val else "no" for val in thresholds]
    require(
        tiers == b["tiers_proved"] and doc["status"] == "proved_sharpest_k3_r1_2pair",
        "claim status",
    )

    require(
        chk["off_row_example"] == correction_example(k0.numerator, knots, r_p4),
        "off-row example",
    )

    p2_summary = None
    if check_p2_subdiv:
        require(0 < e_p2 <= 1 - p_p2, "V3 residual entropy factor")
        d_ratio = qdiv(p_p2 * short[0], long_p[0])
        v3_segs, v3_margin = p2_truncation_test(
            e_p2, gamma_p2, C_p2, c_p2, d_ratio, D_p2, cut_p2, large_p2
        )
        rho, packing = p2_kernel_test(H_p2, p_p2, kappa, e_p2, short, long_p, upper_p2)
        v4_leaves, v4_depth, v4_margin, v4_tail = p2_spec_test(
            rho, p_p2, gamma_p2, C_p2, c_p2, short, long_p, upper_p2, H_p2
        )
        p2_summary = {
            "v1_leaves": str(packing[0]),
            "v1_depth": str(packing[1]),
            "v1_min_slack_1e9": floor_1e9(packing[2]),
            "v3_segments": str(v3_segs),
            "v3_min_slack_1e9": floor_1e9(v3_margin),
            "v4_leaves": str(v4_leaves),
            "v4_depth": str(v4_depth),
            "v4_min_slack_1e9": floor_1e9(v4_margin),
            "v4_tail_slack_1e9": floor_1e9(v4_tail),
            "v5_ok": "yes" if v5_lhs < rational(p2["eps"]) else "no",
            "v6_margin_1e9": floor_1e9(v6_margin),
        }
        require(p2_summary == chk["p2_valley_summary"], "P2 valley summary mismatch")

    if slow:
        require(chk["martingale_pairs"] == martingale_checks(), "variation examples")
        require(chk["fixed_point_example"] == exact_response(), "fixed-point example")
    return g, g0, p2_summary


def negatives(doc, base_dir):
    """36+ genuine semantic negative controls with exact rejection-reason checks."""
    cases = [
        # P2 (V1)-(V6) mathematical controls
        (("p2_valley_datum", "H"), "9/20", "V6 exponent handoff to h0"),
        (("p2_valley_datum", "delta"), "1/100000", "V6 insertion accounting"),
        (("p2_valley_datum", "eta"), "1/10000", "V6 insertion accounting"),
        (("p2_valley_datum", "q"), "7/5", "P2/P4 symmetric q mismatch"),
        (("p2_valley_datum", "p"), "7/10", "V5 size-bias leakage"),
        (("p2_valley_datum", "p_star"), "4/5", "V6 p_star definition"),
        (("p2_valley_datum", "kappa"), "3/5", "V2 residual angle"),
        (("p2_valley_datum", "kappa"), "1/4", "V2 residual angle"),
        (("p2_valley_datum", "e"), "1/5", "V3 normal entropy support lines"),
        (("p2_valley_datum", "e"), "1/4", "V3 residual entropy factor"),
        (("p2_valley_datum", "gamma"), "1/4", "V3 large-score curvature"),
        (("p2_valley_datum", "C"), "1/10", "V3 large-score curvature"),
        (("p2_valley_datum", "c"), "1/100", "V4 frequency enclosure"),
        (("p2_valley_datum", "D"), "40", "V5 size-bias leakage"),
        (("p2_valley_datum", "cut"), "1/2", "V3 truncation threshold"),
        (("p2_valley_datum", "large"), "4", "V3 large-score curvature"),
        (("p2_valley_datum", "short", 2), "6/5", "V1 private kernel"),
        (("p2_valley_datum", "long", 2), "9/10", "V1 one-arm kernel minorant"),
        (("p2_valley_datum", "K_upper"), "19/5", "V1 kernel upper bound"),
        (("p2_valley_datum", "Lambda"), "39", "V5 Lambda cutoff"),
        (("p2_valley_datum", "u0"), "1", "V6 skipped entries"),
        (("p2_valley_datum", "m_holder"), "4", "V5 size-bias exponent"),
        (("p2_valley_datum", "eps_prime"), "1/10000", "V6 insertion accounting"),
        # P4 Occam 2-pair, mode-2 width relation, angle, shape, and bound controls
        (("p4_ternary", "h"), "8019/20000", "bound/p4 h mismatch"),
        (("p4_ternary", "h0"), "2/5", "bound/p4 h mismatch"),
        (("p4_ternary", "moments", 1, 0), "6/5", "angle condition"),
        (("p4_ternary", "knots", 0, 1), "6/5", "shape budget exceeded"),
        (("p4_ternary", "knots", 1, 1), "13/10", "width relations"),
        (("p4_ternary", "knots", 0, 3), "199/100", "shape budget exceeded"),
        (("p4_ternary", "r"), "59/50", "occam r=1 activation exponent"),
        (("p4_ternary", "r"), "1/2", "occam r=1 activation exponent"),
        (("p4_ternary", "K0"), "16", "K0 mismatch"),
        (("bound", "power"), "7/10", "power balance"),
        (("bound", "inner_power"), "2401/3401", "log absorption"),
        # Certificate/upstream/auxiliary integrity controls
        (("upstream_hashes", "p4_proof", "sha256"), "0" * 64, "upstream sha256 mismatch"),
        (("upstream_hashes", "p2_proof", "sha256"), "0" * 64, "upstream sha256 mismatch"),
        (("checks", "p4_certificates", "401/1000", "shape_slacks", "0@1", 0), "0", "P4 angle and shape certificates"),
        (
            ("checks", "p4_certificates", "8019/20000", "bare_gaussian_angle_margin_floor_1e12", 0),
            "0",
            "P4 angle and shape certificates",
        ),
        (("checks", "off_row_example", 0), "999", "off-row example"),
        (("checks", "martingale_pairs", 0), "1055", "variation examples"),
        (("checks", "fixed_point_example", 1), "320", "fixed-point example"),
    ]
    for path, wrong, expected_prefix in cases:
        copy_doc = deepcopy(doc)
        node = copy_doc
        for key in path[:-1]:
            node = node[key]
        require(node[path[-1]] != wrong, "control does not modify input")
        node[path[-1]] = wrong
        slow_flag = path[0] == "checks" and path[1] in ("fixed_point_example", "martingale_pairs")
        need_p2 = path[0] == "p2_valley_datum"
        try:
            validate(copy_doc, slow_flag, base_dir, check_p2_subdiv=need_p2)
        except Invalid as exc:
            require(
                str(exc).startswith(expected_prefix),
                "unexpected rejection at " + repr(path) + ": " + str(exc),
            )
            continue
        raise Invalid("tamper accepted at " + repr(path))
    return len(cases)


def verify_result_consistency(cert_doc, res, power, inner_power):
    keys(
        res,
        "model status theorem h h0 power inner_power power_floor_1e15 "
        "sealed_p4_power previous_v57_power strict_improvement_over_p4 "
        "strict_improvement_over_v57 symmetric_q m_holder r_activation "
        "moment_pair_count cert proof verifier",
    )
    expected_theorem = (
        f"V_3(T) <= C * T^{{{power}}} (pure power, 0 log factor) "
        f"via inner V_3(T) <= C * T^{{{inner_power}}} * (1 + log 2T)^8"
    )
    require(res["theorem"] == expected_theorem, "result theorem mismatch")
    require(res["model"] == cert_doc["model"], "result model mismatch")
    require(res["status"] == cert_doc["status"], "result status mismatch")
    require(res["h"] == cert_doc["bound"]["h"], "result h mismatch")
    require(res["h0"] == cert_doc["bound"]["h0"], "result h0 mismatch")
    require(res["power"] == cert_doc["bound"]["power"], "result power mismatch")
    require(
        res["inner_power"] == cert_doc["bound"]["inner_power"],
        "result inner_power mismatch",
    )
    require(
        res["power_floor_1e15"] == cert_doc["bound"]["power_floor_1e15"],
        "result floor mismatch",
    )
    require(
        res["sealed_p4_power"] == cert_doc["bound"]["sealed_p4_power"],
        "result sealed_p4 mismatch",
    )
    require(
        res["previous_v57_power"] == cert_doc["bound"]["previous_v57_power"],
        "result previous_v57 mismatch",
    )
    require(
        res["strict_improvement_over_p4"]
        == cert_doc["bound"]["strict_improvement_over_p4"],
        "result improvement_p4 mismatch",
    )
    require(
        res["strict_improvement_over_v57"]
        == cert_doc["bound"]["strict_improvement_over_v57"],
        "result improvement_v57 mismatch",
    )
    require(
        res["symmetric_q"] == cert_doc["p2_valley_datum"]["q"],
        "result symmetric_q mismatch",
    )
    require(
        res["m_holder"] == cert_doc["p2_valley_datum"]["m_holder"],
        "result m_holder mismatch",
    )
    require(
        res["r_activation"] == cert_doc["p4_ternary"]["r"],
        "result r_activation mismatch",
    )
    require(
        res["moment_pair_count"] == str(len(cert_doc["p4_ternary"]["moments"])),
        "result moment_pair_count mismatch",
    )
    require(
        res["cert"] == "CERT.json"
        and res["proof"] == "PROOFS.md"
        and res["verifier"] == "verify_v59_k3_ub.py",
        "result artifact links",
    )


def negative_extra_integrity(doc, res, g, g0, base_dir):
    count = 0
    # 1. Tampered RESULT.json theorem
    wrong = "V_3(T) <= 0 for every horizon T."
    require(res["theorem"] != wrong, "control does not modify theorem")
    try:
        verify_result_consistency(doc, dict(res, theorem=wrong), g, g0)
    except Invalid as exc:
        require(str(exc) == "result theorem mismatch", "unexpected theorem rejection reason")
        count += 1
    else:
        raise Invalid("tampered RESULT theorem accepted")

    # 2. Missing CERT.json path
    missing_path = base_dir.joinpath("__NONEXISTENT_CERT_CONTROL__.json")
    require(not missing_path.exists(), "unexpected nonexistent control file")
    try:
        read_strict_json(missing_path)
    except Invalid as exc:
        require(str(exc).startswith("missing json file"), "unexpected missing cert rejection")
        count += 1
    else:
        raise Invalid("missing CERT.json accepted")
    return count


def main(args):
    require(len(args) <= 1, "usage: verify_v59_k3_ub.py [CERT.json]")
    base_dir = Path(__file__).resolve().parent
    cert_path = Path(args[0]) if args else base_dir.joinpath("CERT.json")
    result_path = base_dir.joinpath("RESULT.json")
    doc = read_strict_json(cert_path)
    g, g0, p2_sum = validate(doc, True, base_dir, check_p2_subdiv=True)
    res = read_strict_json(result_path)
    verify_result_consistency(doc, res, g, g0)
    n_neg = negatives(doc, base_dir) + negative_extra_integrity(doc, res, g, g0, base_dir)

    slacks = [
        min(Q(v) for row in tbl["shape_slacks"].values() for v in row)
        for tbl in doc["checks"]["p4_certificates"].values()
    ]
    count = sum(
        len(row)
        for tbl in doc["checks"]["p4_certificates"].values()
        for row in tbl["shape_slacks"].values()
    )
    require(count == 220, "endpoint comparison count")
    print("PASS pure power", g, "< 353/500 (0.7060) < 4807/6807 < 24061/34061")
    print("PASS inner power", g0, "with (1 + log 2T)^8 absorbed strictly into", g)
    print(
        "PASS P2 (V1)-(V6) symmetric valley q =",
        doc["p2_valley_datum"]["q"],
        "m =",
        doc["p2_valley_datum"]["m_holder"],
        "V1_leaves",
        p2_sum["v1_leaves"],
        "V3_segs",
        p2_sum["v3_segments"],
        "V4_leaves",
        p2_sum["v4_leaves"],
    )
    print(
        "PASS P2 min slacks x1e9 floored: V1",
        p2_sum["v1_min_slack_1e9"],
        "V3",
        p2_sum["v3_min_slack_1e9"],
        "V4",
        p2_sum["v4_min_slack_1e9"],
        "V4_tail",
        p2_sum["v4_tail_slack_1e9"],
        "V6",
        p2_sum["v6_margin_1e9"],
    )
    print(
        "PASS P4 Occam 2-pair r=1 bare-Gaussian (1a) +",
        count,
        "shape margins, minima",
        *slacks,
    )
    print("PASS martingale, off-row transverse stop (r=1), and 321-history fixed-point checks")
    print("PASS rejected", n_neg, "semantic negative controls")
    print("PASS CERT.json, RESULT.json, and upstream SHA-256 hashes cross-checked")
    print("Scope: finite exact-rational certificate. Uniform analytic arguments are in PROOFS.md.")


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (Invalid, KeyError, ValueError, TypeError, OSError, ZeroDivisionError) as exc:
        print("REJECT", exc, file=sys.stderr)
        raise SystemExit(1)
