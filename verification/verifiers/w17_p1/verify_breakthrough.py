#!/usr/bin/env python3
"""Integer / rational verification of the translated Gaussian memory trial."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path
from copy import deepcopy
import json
import sys

PREVIOUS = Q(1608, 2771)
DEFAULT = Path(__file__).resolve().with_name("certificate.json")


class Rejection(ValueError):
    pass


def need(ok, msg):
    if not ok:
        raise Rejection(msg)


def bad_numeric(token):
    raise Rejection("nonintegral JSON token")


def unique(items):
    obj = dict(items)
    need(len(obj) == len(items), "repeated key")
    return obj


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique, parse_float=bad_numeric,
                      parse_constant=bad_numeric)


def integer(v):
    need(type(v) is int, "integer")
    return v


def positive(v):
    need(integer(v) > 0, "positive scale")
    return v


def fixed(v, n):
    need(type(v) is list and len(v) == n, "array shape")
    return tuple(map(integer, v))


def fraction(row):
    a, b = fixed(row, 2)
    need(b > 0, "positive denominator")
    t = Q(a, b)
    need(t.denominator == b, "unreduced rational")
    return t


def plus(*terms):
    out = [Q(0)] * max(map(len, terms))
    for term in terms:
        for j, v in enumerate(term):
            out[j] += v
    return out


def times(a, b):
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def scale(x, a):
    return [x*y for y in a]


def derivative(a):
    return [i*v for i, v in enumerate(a) if i]


def params(data):
    fields = "format ell sigma q s g scale delta H C h_scale h poly_scale poly"
    need(type(data) is dict and "format" in data, "schema")
    need(data["format"] in ("translated-gaussian-v1", "quadratic-pair-v2"), "formula")
    if data["format"] == "quadratic-pair-v2":
        fields += " L G rate_scale"
    need(set(data) == set(fields.split()), "schema")
    ell = integer(data["ell"])
    need(1 <= ell <= 12, "dimension")
    q, s, g, sig = (fraction(data[k]) for k in ("q", "s", "g", "sigma"))
    need(1 < q < Q(3, 2), "moment range")
    need(s == 2*q-2, "s identity")
    need(g == (1+s)/(2+s), "g identity")
    need(g > PREVIOUS, "old bound")
    need(sig > 0 and sig*sig == (q-1)/q, "variance")
    den = positive(data["scale"])
    positive(data["poly_scale"])
    d = [Q(x, den) for x in fixed(data["delta"], ell)]
    need(all(0 < x < 1 for x in d), "rate domain")
    need(all(x < y for x, y in zip(d, d[1:])), "rate ordering")
    need(type(data["H"]) is list and 2 <= len(data["H"]) <= 48, "profile degree")
    length = len(data["H"])
    H = [Q(x, den) for x in fixed(data["H"], length)]
    need(type(data["C"]) is list and len(data["C"]) == ell, "profile count")
    C = [[Q(x, den) for x in fixed(row, length)] for row in data["C"]]
    hden = positive(data["h_scale"])
    h = [Q(x, hden) for x in fixed(data["h"], 2*length-2)]
    need(h == unshift(H, C), "drift identity")
    return q, s, g, sig, d, H, C


def unshift(H, C):
    return plus(H, *(scale(-2, times(c, derivative(c))) for c in C))


def parse_rows(rows, n):
    need(type(rows) is list and 0 < len(rows) <= 500000, "polynomial size")
    out = []
    for row in rows:
        r = fixed(row, n+3)
        need(0 < r[-3] <= 100 and 0 <= r[-2] <= 100, "wall or spatial degree")
        need(all(0 <= k <= 50 for k in r[:-3]), "Hermite order")
        need(r[-1] != 0, "zero row")
        need(not out or out[-1][:-1] < r[:-1], "row ordering")
        out.append(r)
    return tuple(out)


def polynomials(tensor, n, m, order):
    need(type(tensor) is list and len(tensor) == n, "factor height")
    arr = []
    for row in tensor:
        need(type(row) is list and len(row) == m, "factor width")
        arr.append(tuple(fixed(entry, order) for entry in row))
    return tuple(arr)


@lru_cache(maxsize=3)
def gram_check(L, G):
    def inner(x, y):
        z = [0]*(2*len(x[0])-1)
        for a, b in zip(x, y):
            for i, u in enumerate(a):
                for j, v in enumerate(b):
                    z[i+j] += u*v
        return z
    out = [[inner(x, y) for y in L] for x in L]
    for i, x in enumerate(G):
        for j, y in enumerate(G[:i+1]):
            need(out[i][j] == inner(x, y), "matched Gram")
    return out


def rates(data, d, t, tt):
    n = len(d)
    ix = range(n)
    denom = [[u+v-2*u*v for v in d] for u in d]
    if data["format"] == "translated-gaussian-v1":
        A = [[scale(1/denom[i][j], tt[i][j]) for j in ix] for i in ix]
        return A, [[[Q(0)] for _ in ix] for _ in ix], [Q(0)]
    den = positive(data["rate_scale"])
    need(type(data["L"]) is list and len(data["L"]) == n, "factor height")
    need(type(data["L"][0]) is list and len(data["L"][0]) == n, "factor width")
    need(type(data["L"][0][0]) is list, "factor degree")
    m = len(data["L"][0][0])
    need(1 <= m <= 120, "factor degree")
    L = polynomials(data["L"], n, n, m)
    G = polynomials(data["G"], n, n+1, m)
    gram = gram_check(L, G)
    A = [[scale(Q(2, den*den), z) for z in row] for row in gram]
    B = [[plus(tt[i][j], scale(-denom[i][j], A[i][j])) for j in ix] for i in ix]
    penalty = [Q(0)]
    for i in ix:
        for j in range(n+1):
            y = t[i] if j == n else scale((1-2*d[i])/den, L[i][j])
            difference = plus(y, scale(Q(-1, den), G[i][j]))
            penalty = plus(penalty, times(difference, difference))
    return A, B, penalty


# Univariate multiplier for each contracted two-variable polynomial.
def multipliers(data, sig, d, H, C):
    n = len(d)
    ix = range(n)
    theta = sig*sig
    t = list(map(derivative, C))
    b = [scale(di, ci) for di, ci in zip(d, C)]
    tt = [[times(u, v) for v in t] for u in t]
    A, B, penalty = rates(data, d, t, tt)
    Ab = [plus(*(times(a, r) for a, r in zip(row, b))) for row in A]
    U = plus(scale(Q(1, 2), times(H, H)),
             *(scale(d[i]**2, A[i][i]) for i in ix),
             *(scale(4, times(u, v)) for u, v in zip(b, Ab)))
    yield plus(scale(theta, U), scale((1-theta)/2, penalty))
    yield [Q(1)]
    yield scale(-theta, H)
    for i in ix:
        yield scale(2*sig, plus(times(H, t[i]), scale(-2*(1-2*d[i]), Ab[i])))
        yield scale(-2*sig, t[i])
    for i in ix:
        for j in range(i+1):
            m = 1 if i == j else 2
            yield scale(m, plus(A[i][j], scale(theta, tt[i][j]), B[i][j]))
            yield scale(m, plus(B[i][j], scale(-theta, tt[i][j])))


# Encode a monomial R^i W^j by the integer 256*i+j.
# No two allowed input W degrees add to 256.
def product(dst, a, b, weight):
    if not a or not b:
        return
    for u, x in a.items():
        v = weight*x
        for w, y in b.items():
            k = u+w
            dst[k] = dst.get(k, 0) + v*y


def partial(p, axis):
    if axis == 0:
        return {k-256: (k//256)*v for k, v in p.items() if k >= 256}
    return {k-1: (k%256)*v for k, v in p.items() if k % 256}


def shifted(k, i, step):
    return k[:i]+(k[i]+step,)+k[i+1:]


def contractions(rows, n):
    p = {}
    for row in rows:
        k = row[:-3]
        r, w, v = row[-3:]
        p.setdefault(k, {})[256*r+w] = v
    indices = set(p)
    for k in p:
        for i, x in enumerate(k):
            if x:
                indices.add(shifted(k, i, -1))
    poly = [{} for _ in range(3+2*n+n*(n+1))]
    for k in indices:
        f = p.get(k, {})
        wt = 1
        for u in k:
            wt *= factorial(u)
        fr, fw = partial(f, 0), partial(f, 1)
        fx = fr.copy()
        for z, a in fw.items():
            fx[z] = fx.get(z, 0) + a
        product(poly[0], f, f, wt)
        product(poly[1], fr, fr, wt)
        product(poly[1], fw, fw, wt)
        product(poly[2], f, fx, wt)
        r = 3
        idx = [shifted(k, i, 1) for i in range(n)]
        for i in range(n):
            g = p.get(idx[i])
            product(poly[r], f, g, wt*(1+k[i]))
            product(poly[r+1], fx, g, wt*(1+k[i]))
            r += 2
        for i in range(n):
            for j in range(i+1):
                product(poly[r], p.get(idx[i]), p.get(idx[j]), wt*(1+k[i])*(1+k[j]))
                g = p.get(shifted(idx[i], j, 1))
                product(poly[r+1], f, g, wt*(1+k[i])*(1+idx[i][j]))
                r += 2
    return poly


@lru_cache(None)
def raw_r(i):
    if i % 2:
        return (1 << i)*factorial(i//2)
    return factorial(i)//factorial(i//2)


@lru_cache(None)
def mixed(i, j, k):
    # Moments of R^i W^j (R+W)^k, omitting 1/sqrt(pi) for odd total order.
    if k:
        return mixed(i+1, j, k-1)+mixed(i, j+1, k-1)
    return 0 if j % 2 else raw_r(i)*raw_r(j)


@lru_cache(maxsize=3)
def measure(rows, n, length):
    products = contractions(rows, n)
    ans = []
    for p in products:
        seq = []
        for k in range(length):
            v = [0, 0]
            for e, x in p.items():
                i, j = divmod(e, 256)
                v[(i+j+k) % 2] += x*mixed(i, j, k)
            seq.append(tuple(Q(z, 1 << k) for z in v))
        ans.append(seq)
    return ans


def atan_interval(x, n):
    # 2n terms end on the negative term.
    y = sum(Q(1 if j % 2 == 0 else -1, (2*j+1)*x**(2*j+1)) for j in range(2*n))
    return y, y+Q(1, (4*n+1)*x**(4*n+1))


@lru_cache(None)
def reciprocal_root_pi():
    # pi/4 = atan(1/2) + atan(1/3).
    a, b = atan_interval(2, 192)
    c, d = atan_interval(3, 128)
    lo, hi = 4*(a+c), 4*(b+d)
    need(3 < lo < hi < 4, "pi range")
    scale_pi = 10**220
    def low(v):
        return isqrt(scale_pi*scale_pi*v.denominator//v.numerator)
    return Q(low(hi), scale_pi), Q(1+low(lo), scale_pi)


def interval(pair):
    u, v = pair
    a, b = [u+v*t for t in reciprocal_root_pi()]
    return min(a, b), max(a, b)


def exact(data):
    q, s, g, sig, d, H, C = params(data)
    rows = parse_rows(data["poly"], len(d))
    coeffs = list(multipliers(data, sig, d, H, C))
    M = measure(rows, len(d), max(map(len, coeffs)))
    need(len(coeffs) == len(M), "contracted shapes")
    denlo, denhi = interval(M[0][0])
    need(denlo > 0, "norm")
    e = [sum((q*c*pair[axis] for row, terms in zip(coeffs, M)
              for c, pair in zip(row, terms)), Q(0)) for axis in (0, 1)]
    elo, ehi = interval(e)
    need(elo > 0, "energy")
    lower, upper = elo/denhi, ehi/denlo
    limit = Q(7, 4)-q
    need(upper < limit, "Rayleigh threshold")
    return dict(ell=len(d), terms=len(rows), q=q, s=s, g=g, sigma=sig, limit=limit,
                lower=lower, upper=upper, slack=limit-upper, delta=g-PREVIOUS)


def fixed_decimal(x, places=24, up=False):
    need(x >= 0, "decimal sign")
    y, r = divmod(x.numerator*10**places, x.denominator)
    if up and r:
        y += 1
    a, b = divmod(y, 10**places)
    return str(a)+"."+str(b).zfill(places)


def negatives(data):
    cases = []
    def change(field, new, reason):
        cases.append((dict(data, **{field: new}), reason))
    n = data["ell"]
    change("format", "scalar", "formula")
    change("extra", 1, "schema")
    change("ell", 0, "dimension")
    change("ell", True, "integer")
    change("scale", 0, "positive scale")
    change("poly_scale", -10, "positive scale")
    change("h_scale", 0, "positive scale")
    change("q", [1, 1], "moment range")
    change("q", [6, 5], "s identity")
    change("q", [1, -2], "positive denominator")
    change("s", [1, 3], "s identity")
    change("g", [7, 12], "g identity")
    change("sigma", [1, 2], "variance")
    change("sigma", [2, 4], "unreduced rational")
    cases.append((dict(data, q=[10, 9], s=[2, 9], g=[11, 20], sigma=[1, 5]), "old bound"))
    for j in range(n):
        for v in (0, data["scale"]):
            d = data["delta"].copy()
            d[j] = v
            change("delta", d, "rate domain")
    if n > 1:
        change("delta", data["delta"][::-1], "rate ordering")
    change("delta", data["delta"][:-1], "array shape")
    change("C", data["C"][:-1], "profile count")
    change("H", [0], "profile degree")
    change("h", [1+data["h"][0]]+data["h"][1:], "drift identity")
    change("poly", [], "polynomial size")
    lead = [0]*n
    row = lead+[1, 0, 1]
    change("poly", [lead+[0, 0, 1]], "wall or spatial degree")
    change("poly", [lead+[1, -1, 3]], "wall or spatial degree")
    change("poly", [lead+[1, 1, 0]], "zero row")
    change("poly", [row, row], "row ordering")
    change("poly", [[-1]+row[1:]], "Hermite order")
    change("poly", [lead+[1, 0, False]], "integer")
    change("poly", [row], "Rayleigh threshold")
    if data["format"] == "quadratic-pair-v2":
        change("rate_scale", -1, "positive scale")
        for name in ("L", "G"):
            changed = deepcopy(data[name])
            changed[0][0][0] += 1
            change(name, changed, "matched Gram")
        changed = deepcopy(data["G"])
        for factor_row in changed:
            factor_row[-1] = [-v for v in factor_row[-1]]
        change("G", changed, "Rayleigh threshold")
    for j in range(n):
        z = row.copy()
        z[j] = 1
        change("poly", [z], "Rayleigh threshold")
    # Preserve the h relation under sign changes. Change the strongest profile first.
    for i in range(min(n, 2)):
        c = deepcopy(data["C"])
        c[n-1-i] = [-v for v in c[n-1-i]]
        change("C", c, "Rayleigh threshold")
    scale_h = data["h_scale"]
    bias = data["H"].copy()
    bias[0] += data["scale"]
    h = data["h"].copy()
    h[0] += scale_h
    cases.append((dict(data, H=bias, h=h), "Rayleigh threshold"))
    failed_energy = 0
    # Run full-polynomial perturbations before the small tests evict the cache.
    for obj, reason in sorted(cases, key=lambda item: item[0]["poly"] is not data["poly"]):
        try:
            exact(obj)
        except Rejection as exc:
            need(str(exc) == reason, "wrong reason for "+reason+": "+str(exc))
            if reason == "Rayleigh threshold":
                failed_energy += 1
        else:
            raise Rejection("mutation accepted: "+reason)
    for token, reason in [(b'{"a":1,"a":7}', "repeated key"),
                          (b'{"q":3.1}', "nonintegral JSON token"),
                          (b'{"s":NaN}', "nonintegral JSON token")]:
        try:
            decode(token)
        except Rejection as exc:
            need(str(exc) == reason, "wrong parser rejection")
        else:
            raise Rejection("bad JSON accepted")
    need(len(cases) >= 20, "control count")
    return len(cases)+3, failed_energy


def main():
    need(len(sys.argv) <= 2, "expected zero or one path")
    obj = decode((Path(sys.argv[1]) if len(sys.argv) == 2 else DEFAULT).read_bytes())
    result = exact(obj)
    for k in ("ell", "terms", "sigma", "q", "s", "g", "delta", "limit"):
        print(k, result[k])
    print("qR interval", fixed_decimal(result["lower"]), fixed_decimal(result["upper"], up=True))
    print("slack at least", fixed_decimal(result["slack"]))
    print("g_* strictly above", fixed_decimal(result["g"]))
    controls, full = negatives(obj)
    print("negative controls rejected", controls, "including energy violations", full)
    print("PASS")


if __name__ == "__main__":
    main()
