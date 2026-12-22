#!/usr/bin/env python3
"""GF1 shared zero-float, zero-assert exact-arithmetic verification kernel.
Standard library only. Zero float/complex literals or ops, zero '/', zero assert."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial, isqrt
from pathlib import Path
import ast
import json
import re
import sys

SCALE = 10**32
V3_MODULES = Path(__file__).resolve().parents[1].joinpath("verification_v3", "modules")


class Rejected(ValueError):
    """Raised when any mathematical, structural, or audit invariant fails."""


def need(cond, label):
    if not cond:
        raise Rejected(label)


def quo(a, b): return Q(a, b)
def floor_q(x): x = Q(x); return x.numerator // x.denominator
def ceil_q(x): return -floor_q(-Q(x))
def down(q, scale=SCALE): q = Q(q); return Q((q.numerator * scale) // q.denominator, scale)
def up(q, scale=SCALE): return -down(-Q(q), scale)
def floors(x, scale=10**9): x = Q(x); return str((x.numerator * scale) // x.denominator)
def decimal_floor(x, den=10**12): x = Q(x); return (x.numerator * den) // x.denominator
def floor_bound(x, scale=10**10): x = Q(x); return Q((x * scale) // 1, scale)
def ceil_bound(x, scale=10**10): return -floor_bound(-Q(x), scale)


def decimal_reduced(fr):
    n, d, c = fr.numerator, fr.denominator, 0
    while (10**c) % d:
        c += 1
        need(c <= 25, "nonterminating decimal")
    val = (n * 10**c) // d
    return str(val) if c == 0 else f"{val // 10**c}.{val % 10**c:0{c}d}"


def rational(x, canonical=False):
    need(type(x) is str, "a rational must be a string")
    if canonical:
        need(re.fullmatch(r"-?\d+(?:/[1-9]\d*)?", x) is not None, "invalid rational")
    q = Q(x)
    if canonical:
        need(str(q) == x, "noncanonical rational " + x)
    return q


def _unique_pairs(items):
    out = {}
    for k, v in items:
        need(k not in out, "duplicate key " + str(k))
        out[k] = v
    return out


def _bad_json(_): raise Rejected("noninteger JSON number prohibited")


def load_strict_json(path, quoted_only=False):
    raw = Path(path).read_text(encoding="utf-8")
    if quoted_only:
        skel = re.sub(r'"(?:[^"\\]|\\.)*"', "", raw)
        need(re.fullmatch(r"[\s,\[\]{}:]*", skel) is not None,
             "only objects, arrays and quoted values accepted")
    return json.loads(raw, object_pairs_hook=_unique_pairs,
                      parse_float=_bad_json, parse_constant=_bad_json)


def check_keys(section, required):
    req = required.split() if isinstance(required, str) else list(required)
    need(type(section) is dict and set(section) == set(req), "unexpected keys")


def exact_match(want, got, path="result"):
    need(type(want) is type(got), f"wrong type at {path}")
    if type(want) is dict:
        need(want.keys() == got.keys(), f"wrong fields at {path}")
        for k, v in want.items():
            exact_match(v, got[k], f"{path}.{k}")
    elif type(want) is list:
        need(len(want) == len(got), f"wrong list length at {path}")
        for i, v in enumerate(want):
            exact_match(v, got[i], f"{path}[{i}]")
    else:
        need(type(want) in (int, bool, str) and want == got, f"wrong value at {path}")


class IV:
    """Closed exact rational interval [lo, hi] with explicit outward rounding."""
    __slots__ = ("lo", "hi")

    def __init__(self, left, right=None):
        self.lo = Q(left)
        self.hi = self.lo if right is None else Q(right)
        need(self.lo <= self.hi, "empty enclosure")

    def __eq__(self, o): return isinstance(o, IV) and self.lo == o.lo and self.hi == o.hi
    def __hash__(self): return hash((self.lo, self.hi))
    def round(self, scale=SCALE): return IV(down(self.lo, scale), up(self.hi, scale))
    def __neg__(self): return IV(-self.hi, -self.lo)
    def __add__(self, o): o = iv(o); return IV(self.lo + o.lo, self.hi + o.hi)
    __radd__ = __add__
    def __sub__(self, o): return self + (-iv(o))
    def __rsub__(self, o): return iv(o) + (-self)

    def __mul__(self, o):
        o = iv(o)
        p = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return IV(min(p), max(p))
    __rmul__ = __mul__

    def div(self, o):
        o = iv(o)
        need(o.lo > 0, "positive divisor needed")
        return self * IV(quo(1, o.hi), quo(1, o.lo))
    def __truediv__(self, o): return self.div(o)
    def __rtruediv__(self, o): return iv(o).div(self)

    def sq(self):
        a, b = self.lo * self.lo, self.hi * self.hi
        return IV(0 if self.lo <= 0 <= self.hi else min(a, b), max(a, b))

    def sqrt(self, scale=SCALE):
        need(self.lo >= 0, "negative radicand")
        s2 = scale * scale
        a = isqrt((self.lo.numerator * s2) // self.lo.denominator)
        b = isqrt((self.hi.numerator * s2) // self.hi.denominator) + 1
        return IV(Q(a, scale), Q(b, scale))

    def pad(self, e):
        need(e >= 0, "negative radius")
        return IV(self.lo - e, self.hi + e)


def iv(a): return a if isinstance(a, IV) else IV(a)
Box, box = IV, iv


def atan_series(x, terms=20):
    x = Q(x)
    s = sum(quo((-1) ** j * x ** (2 * j + 1), 2 * j + 1) for j in range(terms))
    return IV(s, s + quo(x ** (2 * terms + 1), 2 * terms + 1))


PI = (16 * atan_series(Q(1, 5), 20) - 4 * atan_series(Q(1, 239), 20)).round()
INV_SQRT_2PI = IV(1).div((2 * PI).sqrt())


@lru_cache(maxsize=None)
def exp_iv(x):
    x = Q(x)
    if x < 0: return IV(1).div(exp_iv(-x)).round()
    if x > 1: return exp_iv(quo(x, 2)).sq().round()
    term = s = Q(1)
    for j in range(1, 26):
        term = quo(term * x, j)
        s += term
    return IV(s, s + quo(2 * term * x, 26)).round()


def log_iv(x):
    def basic(y):
        z = quo(y - 1, y + 1)
        need(0 <= z <= Q(1, 3), "log reduction")
        v, term, s = z * z, z, Q(0)
        for j in range(24):
            s += quo(term, 2 * j + 1)
            term *= v
        return IV(2 * s, 2 * s + quo(2 * term, 49 * (1 - v))).round()
    if isinstance(x, IV): return IV(log_iv(x.lo).lo, log_iv(x.hi).hi)
    k, y = 0, Q(x)
    need(y > 0, "nonpositive log argument")
    while y < 1: y *= 2; k -= 1
    while y > 2: y = quo(y, 2); k += 1
    return basic(y) + k * basic(Q(2))


def log2_iv(x):
    y, shift = Q(x), 0
    need(y > 0, "nonpositive log argument")
    while y < 1: y *= 2; shift -= 1
    while y > 2: y = quo(y, 2); shift += 1
    ly, l2 = log_iv(y), log_iv(Q(2))
    return IV(shift + quo(ly.lo, l2.hi), shift + quo(ly.hi, l2.lo))


@lru_cache(maxsize=None)
def sincos_iv(x):
    x = Q(x)
    if abs(x) > 1:
        s, c = sincos_iv(quo(x, 2))
        return (2 * s * c).round(), (c.sq() - s.sq()).round()
    term, s, c = Q(1), Q(0), Q(1)
    for j in range(1, 26):
        term = quo(term * x, j)
        if j % 2: s += (-1) ** (j // 2) * term
        else: c += (-1) ** (j // 2) * term
    err = quo(abs(term * x), 26)
    return IV(s).pad(err).round(), IV(c).pad(err).round()


def sin_iv(x): return sincos_iv(x)[0]
def cos_iv(x): return sincos_iv(x)[1]
@lru_cache(maxsize=None)
def cosh_iv(x): t = exp_iv(x); return (t + IV(1).div(t)).div(2).round()
@lru_cache(maxsize=None)
def sinh_iv(x): t = exp_iv(x); return (t - IV(1).div(t)).div(2).round()
@lru_cache(maxsize=None)
def tanh_iv(x): e2 = exp_iv(x).sq(); return (e2 - 1).div(e2 + 1).round()
def sqrt_iv(x): return iv(x).sqrt()
@lru_cache(maxsize=None)
def rho_box(H): H = Q(H); return cos_iv(PI.lo * H).pad((PI.hi - PI.lo) * H).round()
@lru_cache(maxsize=None)
def normal_phi(t): t = Q(t); return (INV_SQRT_2PI * exp_iv(quo(-t * t, 2))).round()


@lru_cache(maxsize=None)
def normal_Q(t):
    t = Q(t)
    term = val = t
    for j in range(1, 96):
        term *= quo(-t * t, 2 * j)
        val += quo(term, 2 * j + 1)
    return (Q(1, 2) - INV_SQRT_2PI * IV(val).pad(abs(quo(term * t * t, 192 * 193)))).round()


@lru_cache(maxsize=None)
def normal_knots(t):
    sf = normal_Q(t)
    return normal_phi(t).div(sf).round(), IV(-log_iv(sf.hi).hi, -log_iv(sf.lo).lo)


def normal_h(t): return normal_knots(t)[1]
def normal_k_star(t): z, h = normal_knots(t); return (h - z.sq().div(2)).round()


@lru_cache(maxsize=None)
def bell_stirling(m):
    rows, bells = [[1]], [1]
    for k in range(1, m + 1):
        old = rows[-1]
        rows.append([0] + [old[j - 1] + (j * old[j] if j < len(old) else 0) for j in range(1, k + 1)])
        bells.append(sum(comb(k - 1, j) * bells[j] for j in range(k)))
    need(all(sum(r) == v for r, v in zip(rows, bells)), "Bell identity")
    return rows, bells


def bell_numbers(m): return bell_stirling(m)[1]
def poisson_moment_ub(lam_hi, m): return 1 + (bell_numbers(m)[-1] - 1) * Q(lam_hi)


@lru_cache(maxsize=None)
def spectral_terms(H, n=16):
    H, coef, tail, bound, terms = Q(H), Q(1), Q(1), quo(1, H), [(Q(H), Q(H))]
    for j in range(1, n + 1):
        coef *= 2 * H if j == 1 else quo(j - 1 - 2 * H, j)
        tail -= coef
        bound += quo(coef, j - H)
        terms.append((coef * (j - H), j - H))
    return tuple(terms), tail, bound


class Profile:
    """Compactly supported hyperbolic/cosine blended RKHS profile."""
    def __init__(self, triple, mix=Q(0)):
        l, a, b = triple
        self.radius, self.a, self.has_mix = quo(l, 2), a, bool(mix)
        ex, self.tanh = exp_iv(quo(l * a, 2)), tanh_iv(quo(l * a, 2))
        size = l - (2 * self.tanh).div(a)
        self.scale = iv(b).div(a * a * size).sqrt()
        self.height = (self.scale * (1 - IV(2).div(ex + IV(1).div(ex)))).round()
        self.mass = (self.scale * size).round()
        need(0 <= mix <= 1, "nonnegative convex profile")
        if self.has_mix:
            self.k = PI.div(l).round()
            self.cos_scale = iv(2 * b).div(l * (self.k.sq() + a * a)).sqrt()
            cmass = (2 * self.cos_scale).div(self.k).round()
            cross = ((self.scale * a * a).div(b) * cmass).round()
            norm = (iv((1 - mix) ** 2 + mix ** 2) + 2 * mix * (1 - mix) * cross).sqrt()
            self.f1, self.f2 = iv(1 - mix).div(norm).round(), iv(mix).div(norm).round()
            self.mass = (self.f1 * self.mass + self.f2 * cmass).round()
            self.height = (self.f1 * self.height + self.f2 * self.cos_scale).round()

    def transform(self, x, radius):
        sn, cs = sincos_iv(self.radius * x)
        a = self.a
        t = (2 * self.scale * ((a * a * sn).div(x) - a * self.tanh * cs)).div(a * a + x * x)
        if self.has_mix:
            den = (self.k.sq() - x * x).round()
            if den.lo > 0: co = (2 * self.k * self.cos_scale * cs).div(den)
            elif den.hi < 0: co = (-2 * self.k * self.cos_scale * cs).div(-den)
            else:
                dist = max(abs(x - self.k.lo), abs(x - self.k.hi))
                co = (self.radius * self.cos_scale).pad((2 * self.cos_scale).div(self.k).hi * self.radius * dist)
            t = self.f1 * t + self.f2 * co
        return t.pad(self.mass.hi * self.radius * radius * min(1, (x + radius) * self.radius)).round()


@lru_cache(maxsize=None)
def poisson_truncation_test(e, gamma, C, c, d, D, cut=None, large=Q(5), knot_hi=201):
    cut = (iv(2 * D).sqrt() * c).hi if cut is None else cut
    need(0 < cut < large and 2 * D * c * c <= cut * cut, "truncation threshold")
    need(C * d * (1 - quo(cut, large)) ** 2 > gamma * (d + C * c * c), "large-score curvature")
    need(d * iv(2 * D).sqrt().lo >= C * c * large, "small-score minimizer")
    need(e + gamma > C and quo(e + gamma, 2 * e) <= Q(3), "convex piecewise test")
    need((2 * normal_phi(Q(2))).hi < Q(3, 25), "normal density at two")
    knots = [normal_knots(Q(j, 40)) for j in range(-80, knot_hi)]
    need(normal_phi(Q(2)).div(knots[0][0]).lo > Q(9, 10) and knots[-1][0].lo > large, "knots cover middle")
    target = lambda z: quo((e + gamma) * z * z - C * max(z - cut, Q(0)) ** 2, 2 * e)
    margin = Q(100)
    for j, ((z, h), (v, _)) in enumerate(zip(knots, knots[1:])):
        t = Q(j - 80, 40)
        need(v.lo > z.hi > t, "positive Mills increments")
        margin = min(margin, h.lo - target(z.hi), h.lo + quo(v.lo - z.hi, z.hi - t) - target(v.hi))
    need(margin > 0, "normal entropy support lines")
    return len(knots) - 1, margin


@lru_cache(maxsize=None)
def poisson_kernel_test(H, p, kappa, e, short, long_, upper,
                        check_long_in_lower=False, one_arm_minorant=True, len_mode="fixed"):
    need(0 < H < Q(1, 2), "H interval")
    r = rho_box(H)
    need(0 < r.lo and r.hi < Q(1, 5), "correlation")
    need(0 < e <= 1 - p, "residual entropy factor")
    need(r.hi < kappa < 1 and p * (1 + kappa * kappa) <= 1, "residual angle")
    l, a, b = short
    L, A, B = long_
    if len_mode == "fixed": need(l == Q(7, 2) and L == 36, "profile lengths")
    elif len_mode == "range40": need(l > 0 and 3 < L < 40, "profile lengths")
    else: need(l > 0 and 3 <= L <= 36, "profile lengths")
    need(a > 0 and b > 0, "private kernel parameters")
    if one_arm_minorant:
        mass, moment = H + 2 * H * (1 - H), H**3 + 2 * H * (1 - H) ** 3
        need(0 < B <= mass and A > 0 and moment <= A * A * mass, "one-arm kernel minorant")
    else:
        need(B > 0 and A > 0, "one-arm parameters")
    terms, tail, bound = spectral_terms(H, 16)
    need(tail >= 0 and bound + quo(tail, 17 - H) <= upper, "kernel upper bound")
    def lower(lo, hi, aa, bb, priv):
        val = sum(quo(w * (aa * aa + lo * lo), rt * rt + lo * lo) if rt >= aa
                  else (w if hi is None else quo(w * (aa * aa + hi * hi), rt * rt + hi * hi))
                  for w, rt in terms)
        return val * (1 - quo(r.hi, kappa * cosh_iv(PI.lo * lo).lo) if priv else Q(1)) - bb
    packed = lambda lo, hi: (min(lower(lo, hi, a, b, True), lower(lo, hi, A, B, False))
                             if check_long_in_lower else lower(lo, hi, a, b, True))
    margin = packed(Q(4), None)
    need(margin > 0, "private kernel tail")
    stack, leaves, depth = [(Q(0), Q(4), 0)], 0, 0
    while stack:
        lo, hi, lev = stack.pop()
        slack = packed(lo, hi)
        if slack > 0: leaves += 1; depth = max(depth, lev); margin = min(margin, slack)
        else:
            need(lev < 16, "private kernel enclosure at " + str(lo))
            mid = quo(lo + hi, 2)
            stack.extend([(lo, mid, lev + 1), (mid, hi, lev + 1)])
    return r, (leaves, depth, margin)


@lru_cache(maxsize=None)
def poisson_spec_test(rho, p, gamma, C, c, short, long_, upper, H,
                      mix=(Q(0), Q(0)), use_spectral_16=False):
    l, (A, B) = short[0], long_[1:]
    left, right = Profile(short, mix[0]), Profile(long_, mix[1])
    need(right.height.hi < 1 and C >= gamma, "forced shift height")
    terms, rem, _ = spectral_terms(H, 16)
    s16 = lambda x: sum(quo(w, v * v + x * x) for w, v in terms)
    r1 = quo(rho.hi, cosh_iv(PI.lo).lo)
    floor_v = l * (s16(Q(1)) if use_spectral_16 else quo(B, 1 + A * A)) * (1 - p * (1 + r1)) * (1 - r1)
    hz, hw = 2 * left.height.hi, 2 * c * (1 + r1) * right.height.hi
    cost = (C - gamma) * hz * hz + C * (2 * hz * hw + hw * hw)
    need(floor_v > cost, "frequency tail")
    stack, leaves, depth, margin = [(Q(0), Q(1), 0)], 0, 0, Q(1)
    while stack:
        lo, hi, lev = stack.pop()
        mid, half = quo(hi + lo, 2), quo(hi - lo, 2)
        z, w = left.transform(mid, half), right.transform(mid, half)
        r = rho.div(IV(cosh_iv(PI.lo * lo).lo, cosh_iv(PI.hi * hi).hi)).round()
        delta = lo * lo * (quo(1, H * (H * H + lo * lo)) + quo(2 * H, (1 - H) * ((1 - H) ** 2 + lo * lo)))
        K = (IV(s16(hi), min(upper - delta, s16(lo) + quo(rem, 17 - H)))
             if use_spectral_16 else IV(quo(B, A * A + hi * hi), upper - delta))
        mv = min((l * K * (1 + sg * r) * (1 - p * (1 + sg * r)) + gamma * z.sq()
                  - C * (z - c * w * (1 + sg * r)).sq()).lo for sg in (-1, 1))
        if mv > 0: leaves += 1; depth = max(lev, depth); margin = min(margin, mv)
        else:
            need(lev < 18, "frequency enclosure at " + str(mid))
            stack.extend([(lo, mid, lev + 1), (mid, hi, lev + 1)])
    return leaves, depth, margin, floor_v - cost


def poisson_charge_test(t, H, p, eta, D, q, block, tier_keys):
    loss, s, g = [rational(t[k]) for k in ("power_loss", "s", "g")]
    need(q == 1 + quo(H, 2) and 1 < q < 2, "moment")
    need(0 < eta and 0 < D, "Poisson parameters")
    rate = eta * exp_iv(-block - Q(".02")) * (1 - exp_iv(-3))
    need(0 < rate.lo and rate.hi < Q(1, 10**19), "private bucket rate")
    need(quo(1, 1 - p) <= 7 and poisson_moment_ub(rate.hi, 7) <= 2, "Poisson moments")
    wt = exp_iv(-p * D).hi
    fac = sum(quo(comb(7, k) * 2 * (wt ** k), rate.lo ** (k - 1)) for k in range(1, 8))
    need(fac < Q(3, 10**6) and 2 * (1 - p) * quo(Q(3, 10**6), block) < Q(3, 10**8), "size-bias leakage")
    target = quo(q, 2 * q - 1)
    need(Q(1, 2) < target < p < 1, "power window")
    need(eta < loss and (2 * target - 1) * loss > 2 * target * eta + Q(1, 10**6), "insertion accounting")
    need(s == H + loss and g == quo(1 + s, 2 + s), "binary exponent")
    need(g < Q(59, 100) and type(t["tiers"]) is dict and set(t["tiers"]) == tier_keys, "target names")
    for k, flag in t["tiers"].items():
        need(flag is (g < Q(k)), "incorrect tier " + k)
    return s, g


class Poly2D:
    """Exact bivariate rational polynomial in power basis."""
    def __init__(self, v=0):
        if isinstance(v, dict): self.co = {k: c for k, c in v.items() if c}
        elif isinstance(v, Poly2D): self.co = v.co
        else: self.co = {(0, 0): Q(v)} if v else {}

    def __add__(self, o):
        co = self.co.copy()
        for k, v in Poly2D(o).co.items(): co[k] = co.get(k, Q(0)) + v
        return Poly2D(co)
    __radd__ = __add__
    def __neg__(self): return Poly2D({k: -v for k, v in self.co.items()})
    def __sub__(self, o): return self + (-Poly2D(o))
    def __rsub__(self, o): return Poly2D(o) - self

    def __mul__(self, o):
        out, terms = {}, Poly2D(o).co
        for (i, j), v in self.co.items():
            for (k, l), w in terms.items(): out[i + k, j + l] = out.get((i + k, j + l), Q(0)) + v * w
        return Poly2D(out)
    __rmul__ = __mul__

    def __pow__(self, n):
        need(type(n) is int and n >= 0, "invalid polynomial power")
        out = Poly2D(1)
        for _ in range(n): out = out * self
        return out

    def deriv(self, ax):
        return Poly2D({(i - 1 + ax, j - ax): (i, j)[ax] * v for (i, j), v in self.co.items() if (i, j)[ax]})
    def deg(self): return tuple(max((k[j] for k in self.co), default=0) for j in range(2))
    def value(self, s, t): return sum((v * (s**i) * (t**j) for (i, j), v in self.co.items()), Q(0))


XVAR, YVAR = Poly2D({(1, 0): Q(1)}), Poly2D({(0, 1): Q(1)})


def _dc_split(vec):
    h, l, r = list(vec), [], []
    while h:
        l.append(h[0]); r.append(h[-1])
        h = [quo(a + b, 2) for a, b in zip(h, h[1:])]
    return l, r[::-1]


def bernstein_1d(coeffs):
    d = len(coeffs) - 1
    return [sum((Q(coeffs[k]) * Q(comb(i, k), comb(d, k)) for k in range(i + 1)), Q(0)) for i in range(d + 1)]


def bernstein_1d_positive(coeffs, label, max_depth=16):
    def visit(vec, d):
        if min(vec) > 0: return 1, d
        need(vec[0] > 0 and vec[-1] > 0, f"{label} corner nonpositive at depth {d}")
        need(d < max_depth, f"{label} needs deeper subdivision")
        l, r = _dc_split(vec)
        c1, d1 = visit(l, d + 1); c2, d2 = visit(r, d + 1)
        return c1 + c2, max(d1, d2)
    leaves, depth = visit(bernstein_1d(coeffs), 0)
    return {"degree": len(coeffs) - 1, "leaves": leaves, "depth": depth}


def bernstein_2d(poly):
    a, b = poly.deg()
    return [[sum((c * Q(comb(i, k), comb(a, k)) * Q(comb(j, l), comb(b, l))
                  for (k, l), c in poly.co.items() if k <= i and l <= j), Q(0))
             for j in range(b + 1)] for i in range(a + 1)]


def bernstein_2d_positive(poly, label, max_depth=16):
    tr = lambda m: list(map(list, zip(*m)))
    sp = lambda m: ([x[0] for x in lr], [x[1] for x in lr]) if (lr := [_dc_split(r) for r in m]) else ([], [])
    def visit(net, d):
        if min(map(min, net)) > 0: return 1, d
        need(min(net[i][j] for i, j in product((0, -1), repeat=2)) > 0, f"{label} corner nonpositive at depth {d}")
        need(d < max_depth, f"{label} needs deeper subdivision")
        leaves = lev = 0
        for part in sp(net):
            for cell in sp(tr(part)):
                c, dp = visit(tr(cell), d + 1)
                leaves += c; lev = max(lev, dp)
        return leaves, lev
    leaves, depth = visit(bernstein_2d(poly), 0)
    return {"degree": list(poly.deg()), "leaves": leaves, "depth": depth}


def audit_python_source(path, forbid_div=True):
    tree = ast.parse(Path(path).read_text(encoding="utf-8"))
    cnt = {"float_const": 0, "bad_call": 0, "assert": 0, "div": 0}
    for n in ast.walk(tree):
        if isinstance(n, ast.Assert): cnt["assert"] += 1
        elif isinstance(n, ast.Div): cnt["div"] += 1
        elif isinstance(n, ast.Constant) and type(n.value) in (float, complex): cnt["float_const"] += 1
        elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("float", "complex", "eval", "exec"):
            cnt["bad_call"] += 1
    need(cnt["float_const"] == 0 and cnt["bad_call"] == 0 and cnt["assert"] == 0, f"AST audit failed: {cnt}")
    if forbid_div: need(cnt["div"] == 0, f"AST true-division audit failed: {cnt}")
    return cnt


def run_negative_controls(cases, verbose=False):
    rejected = []
    for name, reason, fn in cases:
        try: fn()
        except Rejected as exc:
            if reason is not None: need(reason in str(exc), f"wrong rejection for {name}: {exc}")
            if verbose: print("REJECT", name, ":", str(exc))
            rejected.append(name)
        else: raise Rejected("negative control accepted: " + name)
    return rejected


def run_cli(verify_fn):
    try:
        res = verify_fn(Path(sys.argv[1])) if len(sys.argv) == 2 else verify_fn()
        print(json.dumps(res, sort_keys=True))
    except (Rejected, ValueError, KeyError, TypeError, OSError, ArithmeticError) as exc:
        print("FAIL:", exc, file=sys.stderr)
        sys.exit(1)
