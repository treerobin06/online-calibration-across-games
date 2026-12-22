#!/usr/bin/env python3
"""Independent verification by raw Gaussian moments and the unshifted generator."""
import json
import sys
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import factorial, comb, prod
from fractions import Fraction as Rat
from pathlib import Path


def check(flag, description):
    if not flag:
        raise ArithmeticError(description)


def parse(raw):
    def illegal(s):
        raise ArithmeticError("forbidden number")
    def collect(kvs):
        obj = {}
        for key, value in kvs:
            check(key not in obj, "duplicate key")
            obj[key] = value
        return obj
    return json.loads(raw, object_pairs_hook=collect, parse_constant=illegal, parse_float=illegal)


def rat(a, b=1):
    check(type(a) is int and type(b) is int and b > 0, "invalid rational")
    return Rat(a, b)


def path_value(p, x, k=0):
    u = Rat(0)
    for i in reversed(range(k, len(p))):
        u = x*u + p[i]*(factorial(i)//factorial(i-k))
    return u


def at_x(x):
    # Directly apply the generator to exp(integral h + C dot z + z^T D z / 2).
    c = [path_value(f, x) for f in profiles]
    dx = [path_value(f, x, 1) for f in profiles]
    dxx = [path_value(f, x, 2) for f in profiles]
    if quadratic:
        L = [[path_value(p, x) for p in row] for row in factors[0]]
        G = [[path_value(p, x) for p in row] for row in factors[1]]
        def inner(a, b):
            return sum(z*v for z, v in zip(a,b))
        gram = [[2*inner(v,w) for w in L] for v in L]
        for i, j in pairs:
            check(gram[i][j] == 2*inner(G[i], G[j]), "Gram identity")
        payment = sum(inner(G[i], [(1-2*delta[i])*u for u in L[i]]+[dx[i]])
                      -gram[i][i]/2 for i in axes)
    else:
        r = [u/(1-u) for u in delta]
        a = [v/(1-d) for v, d in zip(dx, delta)]
        gram = [[a[i]*a[j]/(r[i]+r[j]) for j in axes] for i in axes]
        payment = Rat(0)
    gg = path_value(h, x)
    gp = path_value(h, x, 1)
    check(path_value(center, x) == gg+2*sum(v*t for v,t in zip(c, dx)), "drift conversion")
    def potential(z):
        gx = gg + sum(dx[i]*v for i, v in z.items())
        gxx = gp + sum(dxx[i]*v for i, v in z.items())
        gz = [c[i]+delta[i]*z.get(i, 0) for i in axes]
        trace = sum(gram[i][i]*delta[i] for i in axes)
        zz = sum(gram[i][j]*(gz[i]-z.get(i, 0))*gz[j] for i in axes for j in axes)
        return ((x-gx)*gx-gxx)/2-trace-zz
    U = potential({})
    positive = [potential({i: 1}) for i in axes]
    negative = [potential({i: -1}) for i in axes]
    F = [(u-v)/2 for u,v in zip(positive,negative)]
    B = [[Rat(0)]*dim for _ in axes]
    for i, j in pairs:
        if i == j:
            B[i][i] = 2*U-positive[i]-negative[i]
        else:
            B[i][j] = B[j][i] = potential({i: 1, j: -1})+U-positive[i]-negative[j]
        if not quadratic:
            check(B[i][j] == 0, "quadratic not cancelled")
    sample = {i: (-1)**i*(i+1) for i in axes}
    expanded = U+sum(sample[i]*F[i] for i in axes)
    expanded -= sum(sample[i]*B[i][j]*sample[j] for i in axes for j in axes)/2
    check(expanded == potential(sample), "quadratic reconstruction")
    ac = [sum(u*v for u, v in zip(row, c)) for row in gram]
    bc = [sum(u*v for u, v in zip(row, c)) for row in B]
    scalar = theta*(sum((a-2*f)*b for a, b, f in zip(ac, c, F))-U)
    scalar += 2*theta*sum(u*v for u,v in zip(c,bc))-(1-theta)*payment
    yield scalar
    for i in axes:
        yield sigma*dx[i]
        yield 2*sigma*ac[i]
        yield sigma*(2*bc[i]-F[i])
    for i, j in pairs:
        k = 2 if i < j else 1
        yield k*theta*dx[i]*dx[j]/2
        yield k*gram[i][j]
        yield k*B[i][j]/2


def interpolate(ordinates):
    # Newton expansion in the falling factorials on 0, 1, 2, ...
    ans = [Rat(0)] * len(ordinates)
    poly = [Rat(1)]
    depth = 0
    while ordinates:
        for i, a in enumerate(poly):
            ans[i] += a*ordinates[0]
        ordinates = [b-a for a, b in zip(ordinates, ordinates[1:])]
        poly = [(b-depth*a)/(depth+1) for a,b in zip(poly+[Rat(0)], [Rat(0)]+poly)]
        depth += 1
    return ans


@cache
def ordinary(j, mode):
    # Ordinary coefficients. Modes 0, 1, 2, 3 apply I, d/dz, z-2d/dz, z respectively.
    if mode == 0:
        if j == 0:
            return (1,)
        if j == 1:
            return (0,1)
        arr = [0]+list(ordinary(j-1, 0))
        for i, v in enumerate(ordinary(j-2, 0)):
            arr[i] -= (j-1)*v
        return tuple(arr)
    arr = ordinary(j, 0)
    if mode == 1:
        return tuple(i*v for i,v in enumerate(arr) if i)
    b = [0]+list(arr)
    if mode == 2:
        for i, v in enumerate(ordinary(j, 1)):
            b[i] -= 2*v
    return tuple(b)


@cache
def z_moment(k):
    if k % 2:
        return 0
    if not k:
        return 1
    return (k-1)*z_moment(k-2)


@cache
def local(a, b, u, v):
    return sum(x*y*z_moment(i+j) for i,x in enumerate(ordinary(a,u))
               for j,y in enumerate(ordinary(b,v)) if x and y)


def spatial_data(rows):
    coeff = defaultdict(list)
    prev = None
    for row in rows:
        check(type(row) is list and len(row) == dim+3 and all(type(u) is int for u in row), "row")
        powers = tuple(row[:-1])
        check(prev is None or powers > prev, "noncanonical trial")
        prev = powers
        i, j, c = row[-3:]
        check(0 < i <= 100 and 0 <= j <= 100 and c != 0, "wall condition")
        check(all(0 <= t <= 50 for t in powers[:-2]), "polynomial degree")
        coeff[powers[:-2]].append((i,j,c))
    base = defaultdict(int)
    result = [defaultdict(int) for _ in range(1+3*dim+3*len(pairs))]
    # Tensor products are computed from ordinary powers before spatial expansion.
    for k, first in coeff.items():
        for l, second in coeff.items():
            z = [local(a, b, 0, 0) for a, b in zip(k,l)]
            zeros = [i for i in axes if z[i] == 0]
            if len(zeros) > 2:
                continue
            def joint(i, j, u, v):
                return prod(z[b] if b != i and b != j else
                            local(k[b], l[b], u if b == i else 0, v if b == j else 0)
                            for b in axes)
            spatial = []
            deriv = []
            wt = prod(z)
            if wt:
                spatial.append((result[0], wt))
            if len(zeros) <= 1:
                for i in axes:
                    if zeros and zeros[0] != i:
                        continue
                    op = joint(-1, i, 0, 2)
                    if op:
                        deriv.append((result[1+3*i], op))
                    for kind, axis_index in ((1,2),(3,3)):
                        value = joint(i, -1, kind, 0)
                        if value:
                            spatial.append((result[axis_index+3*i], value))
            for s, (i, j) in enumerate(pairs):
                if any(a != i and a != j for a in zeros):
                    continue
                for t, mode in enumerate((2, 1, 3)):
                    value = joint(i, j, mode, mode)
                    if value:
                        spatial.append((result[1+3*dim+3*s+t], value))
            if not spatial and not deriv:
                continue
            for u,v,w in first:
                for e,f,g in second:
                    m, p, h0 = u+e, v+f, w*g
                    for dest, mult in spatial:
                        dest[m,p] += h0*mult
                    for dest, mult in deriv:
                        dest[m-1,p] += u*h0*mult
                        if v:
                            dest[m,p-1] += v*h0*mult
                    if wt:
                        base[m-2,p] += wt*u*e*h0
                        if v and f:
                            base[m,p-2] += wt*v*f*h0
    return result, base


@cache
def half(n):
    if n == 0:
        return 1
    if n == 1:
        return 2
    return 2*(n-1)*half(n-2)


@cache
def expectation(i, j, h):
    return sum(comb(h, k)*half(i+h-k)*half(j+k) for k in range(j % 2, h+1, 2))


def integrate(block, factors):
    a = [Rat(0), Rat(0)]
    for h, w in enumerate(factors):
        if w:
            b = [0, 0]
            for (i,j), val in block.items():
                if val:
                    b[(i+j+h) % 2] += val*expectation(i, j, h)
            for side in (0, 1):
                a[side] += w*b[side]/(1 << h)
    return a


def machin():
    def arctan(b, j):
        total = Rat(0)
        for i in range(j):
            total += Rat((-1)**i, (2*i+1)*b**(2*i+1))
        return total
    p = 16*arctan(5, 164)-4*arctan(239, 51)
    u = 16*arctan(5, 165)-4*arctan(239, 50)
    check(3 < p < u < 4, "Machin interval")
    return p, u


def strict(x):
    # Sign of a+b/sqrt(pi) by comparing squares with the correct endpoint.
    a, b = x
    if a >= 0 and b >= 0:
        return a+b > 0
    if a <= 0 and b <= 0:
        return False
    if a > 0:
        return a*a*pi_low > b*b
    return a*a*pi_high < b*b


def gap(a, b, f):
    return [u-f*v for u,v in zip(a,b)]


if __name__ == "__main__":
    check(len(sys.argv) <= 2, "supply only one path")
    source = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parents[1]/"certificate.json"
    c = parse(source.read_bytes())
    check(c["format"] in ("translated-gaussian-v1","quadratic-pair-v2"), "convention")
    quadratic = c["format"] == "quadratic-pair-v2"
    fields = "C H delta ell format g h h_scale poly poly_scale q s scale sigma"
    if quadratic:
        fields += " G L rate_scale"
    check(sorted(c) == sorted(fields.split()), "keys")
    dim = c["ell"]
    check(type(dim) is int and 1 <= dim <= 12 and len(c["C"]) == len(c["delta"]) == dim, "dimension")
    axes = range(dim)
    pairs = list(combinations_with_replacement(axes, 2))
    for field in ["q","s","g","sigma"]:
        check(len(c[field]) == 2 and rat(*c[field]).denominator == c[field][1], "fraction")
    q,s,g,sigma = [rat(*c[t]) for t in ["q","s","g","sigma"]]
    theta = 1-1/q
    check(2*q == 2+s and 0 < s < 1 and (1-g)*2*q == 1 and 2771*g > 1608, "game exponent")
    check(sigma > 0 and sigma**2 == theta, "normalization")
    check(rat(c["poly_scale"]) > 0 and len(c["poly"]) > 0, "trial size")
    delta = [rat(u, c["scale"]) for u in c["delta"]]
    check(delta == sorted(set(delta)) and 0 < delta[0] <= delta[-1] < 1, "rates")
    h = [rat(u, c["h_scale"]) for u in c["h"]]
    center = [rat(u, c["scale"]) for u in c["H"]]
    profiles = [[rat(u, c["scale"]) for u in row] for row in c["C"]]
    length = len(center)
    check(2 <= length <= 48 and all(len(f) == length for f in profiles) and len(h) == 2*length-2, "drift degree")
    degree = 4*(length-1)-2
    if quadratic:
        factors = []
        width = len(c["L"][0][0])
        check(1 <= width <= 120, "degree")
        for a, name in enumerate(("L", "G")):
            check(len(c[name]) == dim and all(len(row) == dim+a for row in c[name]), "matrix size")
            check(all(len(p) == width for row in c[name] for p in row), "matrix entries")
            factors.append([[[rat(u,c["rate_scale"]) for u in p] for p in row] for row in c[name]])
        degree = max(degree, 2*(length+width-2))
    fields = [interpolate(v) for v in zip(*(at_x(j) for j in range(degree+1)))]
    check([path_value(row,-1) for row in fields] == list(at_x(-1)), "degree check")
    blocks, kinetic = spatial_data(c["poly"])
    check(len(blocks) == len(fields), "missing energy term")
    norm = integrate(blocks[0], [Rat(1)])
    energy = integrate(kinetic, [Rat(1)])
    for block, field in zip(blocks,fields):
        term = integrate(block,field)
        energy = [a+b for a,b in zip(energy,term)]
    pi_low, pi_high = machin()
    check(strict(norm) and strict(energy), "norm and energy")
    e = [q*u for u in energy]
    threshold = Rat(7,4)-q
    check(strict(gap([v*threshold for v in norm], e, 1)), "threshold")
    den = 10**24
    low, high = 0, den
    while high-low > 1:
        mid = (low+high)//2
        if strict(gap(e, norm, Rat(mid,den))):
            low = mid
        else:
            high = mid
    check(strict(gap(e, norm, Rat(low,den))), "lower enclosure")
    check(strict([Rat(high,den)*v-u for u,v in zip(e,norm)]), "upper enclosure")
    check(Rat(high,den) < threshold, "rounded enclosure")
    print("modes", dim, "terms", len(c["poly"]), "generator nodes", degree+1)
    print(low, "< qR times", den, "<", high)
    print("threshold", threshold, "g", g, "gain", g-Rat(1608,2771))
    print("PASS direct generator and Gaussian expansion")
