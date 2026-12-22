#!/usr/bin/env python3
"""Exact arithmetic certificate accompanying PROOFS.md. Uses only the standard library."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from pathlib import Path
import argparse
import copy
import json
import sys


class Rejected(ValueError):
    pass


def need(cond, label):
    if not cond:
        raise Rejected(label)


def rational(x):
    need(type(x) is str, "a rational must be a string")
    return Q(x)


def noninteger_token(x):
    raise Rejected("decimal JSON number prohibited")


def unique(items):
    result = dict(items)
    need(len(items) == len(result), "duplicate key")
    return result


SCALE = 10**32


def down(q):
    return Q((q.numerator*SCALE)//q.denominator, SCALE)


def up(q):
    return -down(-q)


class Box:
    """Closed rational interval. Only explicit round() enlarges to a fixed grid."""
    __slots__ = ("lo", "hi")

    def __init__(self, left, right=None):
        self.lo = Q(left)
        self.hi = self.lo if right is None else Q(right)
        need(self.lo <= self.hi, "empty enclosure")

    def round(self):
        return Box(down(self.lo), up(self.hi))

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        other = box(other)
        return Box(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) + (-self)

    def __mul__(self, other):
        other = box(other)
        p = (self.lo*other.lo, self.lo*other.hi, self.hi*other.lo, self.hi*other.hi)
        return Box(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = box(other)
        need(other.lo > 0, "positive divisor needed")
        return self * Box(1/other.hi, 1/other.lo)

    def __rtruediv__(self, other):
        return box(other) / self

    def sq(self):
        a, b = self.lo**2, self.hi**2
        return Box(0 if self.lo <= 0 <= self.hi else min(a,b), max(a,b))

    def sqrt(self):
        need(self.lo >= 0, "negative radicand")
        a = isqrt(self.lo.numerator*SCALE**2//self.lo.denominator)
        b = isqrt(self.hi.numerator*SCALE**2//self.hi.denominator)+1
        return Box(Q(a,SCALE), Q(b,SCALE))

    def pad(self, e):
        need(e >= 0, "negative radius")
        return Box(self.lo-e, self.hi+e)


def box(a):
    return a if isinstance(a,Box) else Box(a)


def pi_bounds():
    def atan(x):
        s = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(20))
        return Box(s, s+x**41/41)
    return (16*atan(Q(1,5))-4*atan(Q(1,239))).round()


PI = pi_bounds()


@lru_cache(maxsize=None)
def exponential(x):
    x = Q(x)
    if x < 0:
        return (1/exponential(-x)).round()
    if x > 1:
        return exponential(x/2).sq().round()
    term = Q(1)
    s = term
    for j in range(1,26):
        term = term*x/j
        s += term
    return Box(s, s+2*term*x/26).round()


def log_bounds(x):
    def basic(y):
        z = (y-1)/(y+1)
        need(0 <= z <= Q(1,3), "log reduction")
        v = z*z
        term = z
        s = Q(0)
        for j in range(24):
            s += term/(2*j+1)
            term *= v
        return Box(2*s, 2*s+2*term/49/(1-v)).round()
    k = 0
    y = Q(x)
    need(y > 0, "nonpositive log argument")
    while y < 1:
        y *= 2
        k -= 1
    while y > 2:
        y /= 2
        k += 1
    return basic(y)+k*basic(Q(2))


def trig(x):
    """Taylor through degree 25 and angle doubling. Returns sine, cosine."""
    x = Q(x)
    if abs(x) > 1:
        s, c = trig(x/2)
        return (2*s*c).round(), (c.sq()-s.sq()).round()
    term = Q(1)
    s, c = Q(0), Q(1)
    for j in range(1,26):
        term = term*x/j
        if j % 2:
            s += (-1)**(j//2)*term
        else:
            c += (-1)**(j//2)*term
    err = abs(term*x)/26
    return Box(s).pad(err).round(), Box(c).pad(err).round()


def normal_knots(t, invroot):
    # Integral of exp(-x^2/2) by Maclaurin integration with Lagrange remainder.
    term = Q(t)
    val = term
    for j in range(1,96):
        term *= -t*t/(2*j)
        val += term/(2*j+1)
    err = abs(term*t*t/(192*193))
    sf = (Q(1,2) - invroot*Box(val).pad(err)).round()
    z = (invroot * exponential(-t*t/2)/sf).round()
    h = Box(-log_bounds(sf.hi).hi, -log_bounds(sf.lo).lo)
    return z, h


def truncation_test(e, gamma, C, c, d, D):
    cut = Q(9,20)
    large = Q(5)
    need(2*D*c*c <= cut**2, "truncation threshold")
    need(C*d*(1-cut/large)**2 > gamma*(d+C*c*c), "large-score curvature")
    need(d*box(2*D).sqrt().lo >= C*c*large, "small-score minimizer")
    need(e+gamma > C, "convex piecewise test")
    need((e+gamma)/(2*e) <= Q(3), "small tail coefficient")
    invroot = 1/(2*PI).sqrt()
    need((2*invroot * exponential(-2)).hi < Q(3,25), "normal density at two")
    knots = [normal_knots(Q(j,40),invroot) for j in range(-80,201)]
    need((invroot*exponential(-2)/knots[0][0]).lo > Q(9,10), "one-sided probability")
    need(knots[-1][0].lo > large, "knots cover middle")
    def target(z):
        return ((e+gamma)*z*z - C*max(z-cut,0)**2)/(2*e)
    margin = Q(100)
    for j, ((z,h),(v,_)) in enumerate(zip(knots,knots[1:])):
        t = Q(j-80,40)
        need(v.lo > z.hi > t, "positive Mills increments")
        # A supporting line for h as a function of z at z(t).
        a = h.lo - target(z.hi)
        b = h.lo + (v.lo-z.hi)/(z.hi-t) - target(v.hi)
        margin = min(margin,a,b)
    need(margin > 0, "normal entropy support lines")
    return len(knots)-1, margin


def kernel_test(H, p, kappa, e, short, long, upper):
    need(0 < H < Q(1,2), "H interval")
    r = (trig(PI.lo*H)[1].pad((PI.hi-PI.lo)*H)).round()
    need(0 < r.lo and r.hi < Q(1,5), "correlation")
    need(0 < e <= 1-p, "residual entropy factor")
    need(r.hi < kappa < 1 and p*(1+kappa**2) <= 1, "residual angle")
    l, a, b = short
    L, A, B = long
    need(l == Q(7,2) and L == 36, "profile lengths")
    need(a > 0 and b > 0, "private kernel parameters")
    mass = H+2*H*(1-H)
    moment = H**3+2*H*(1-H)**3
    need(0 < B <= mass and A > 0 and moment <= A*A*mass, "one-arm kernel minorant")
    coef = Q(1)
    tail = Q(1)
    bound = 1/H
    terms = [(H,H)]
    for j in range(1,17):
        coef *= 2*H if j == 1 else (j-1-2*H)/j
        tail -= coef
        bound += coef/(j-H)
        terms.append((coef*(j-H),j-H))
    need(tail >= 0 and bound+tail/(17-H) <= upper, "kernel upper bound")
    # On [lo,hi], each term after multiplication by a^2+w^2 is
    # monotone. For [lo,infinity] use the limiting ratio one if decreasing.
    def lower(lo,hi):
        value = 0
        for weight, rate in terms:
            if rate >= a:
                value += weight*(a*a+lo**2)/(rate**2+lo**2)
            elif hi is None:
                value += weight
            else:
                value += weight*(a*a+hi**2)/(rate**2+hi**2)
        return value*(1-r.hi/kappa/hyperbolic(PI.lo*lo).lo)-b
    margin = lower(Q(4),None)
    need(margin > 0, "private kernel tail")
    stack = [(Q(0),Q(4),0)]
    leaves,depth = 0,0
    while stack:
        lo,hi,level = stack.pop()
        slack = lower(lo,hi)
        if slack > 0:
            leaves += 1
            depth = max(depth,level)
            margin = min(margin,slack)
        else:
            need(level < 16, "private kernel enclosure at "+str(lo))
            mid = (lo+hi)/2
            stack.extend([(lo,mid,level+1),(mid,hi,level+1)])
    return r,(leaves,depth,margin)


class Profile:
    def __init__(self, triple):
        l, a, b = triple
        self.radius, self.a = l/2, a
        ex = exponential(l*a/2)
        self.tanh = ((ex.sq()-1)/(ex.sq()+1)).round()
        size = l-2*self.tanh/a
        self.scale = (b/(a*a*size)).sqrt()
        self.height = (self.scale*(1-2/(ex+1/ex))).round()
        self.mass = (self.scale*size).round()

    def transform(self, x, radius):
        sn, cs = trig(self.radius*x)
        a = self.a
        t = 2*self.scale*(a*a*sn/x-a*self.tanh*cs)/(a*a+x*x)
        # |sin(omega u)| <= min(1, (x+radius)|u|).
        error = self.mass.hi*self.radius*radius*min(1,(x+radius)*self.radius)
        return t.pad(error).round()


@lru_cache(maxsize=None)
def hyperbolic(x):
    t = exponential(x)
    return ((t+1/t)/2).round()


def spec_test(rho, p, gamma, C, c, short, long, upper, H):
    l = short[0]
    A, B = long[1:]
    left, right = Profile(short), Profile(long)
    need(right.height.hi < 1, "forced shift height")
    # Both signs, |omega| >= 1, using total variation bounds.
    r1 = rho.hi/hyperbolic(PI.lo).lo
    coef = (1-p*(1+r1))*(1-r1)
    floor = l*B/(1+A*A)*coef
    need(C >= gamma, "frequency tail signs")
    high_z,high_w = 2*left.height.hi,2*c*(1+r1)*right.height.hi
    cost = (C-gamma)*high_z**2 + C*(2*high_z*high_w+high_w**2)
    need(floor > cost, "frequency tail")
    stack = [(Q(0),Q(1),0)]
    leaves, depth = 0, 0
    margin = Q(1)
    while stack:
        low, high, level = stack.pop()
        mid, half = (high+low)/2, (high-low)/2
        z = left.transform(mid,half)
        w = right.transform(mid,half)
        r = (rho/Box(hyperbolic(PI.lo*low).lo,hyperbolic(PI.hi*high).hi)).round()
        delta = low*low*(1/H/(H*H+low*low) + 2*H/(1-H)/((1-H)**2+low*low))
        K = Box(B/(A*A+high*high), upper-delta)
        vals = []
        for sign in (-1,1):
            s = 1+sign*r
            bound = l*K*s*(1-p*s) + gamma*z.sq() - C*(z-c*w*s).sq()
            vals.append(bound.lo)
        if min(vals) > 0:
            leaves += 1
            depth = max(level,depth)
            margin = min(margin, min(vals))
        else:
            need(level < 18, "frequency enclosure at "+str(mid))
            stack.extend([(low,mid,level+1),(mid,high,level+1)])
    return leaves, depth, margin, floor-cost


def charge_test(t, H, p, eta, D, q):
    loss, s, g = [rational(t[key]) for key in ("power_loss","s","g")]
    need(q == 1+H/2 and 1 < q < 2, "moment")
    need(0 < eta and 0 < D, "Poisson parameters")
    rate = eta*exponential(Q("-36.02"))*(1-exponential(-3))
    need(0 < rate.lo and rate.hi < Q(1,10**19), "private bucket rate")
    need(1/(1-p) <= 7, "size-bias exponent")
    # Raw Poisson moments of orders 1..7 are bounded by lambda times Bell numbers.
    moments = [1]
    from math import comb
    for k in range(1,8):
        moments.append(sum(comb(k-1,j)*moments[j] for j in range(k)))
    need(1+(moments[7]-1)*rate.hi <= 2, "Poisson moments")
    weight = exponential(-p*D).hi
    factor = sum(comb(7,k)*2*weight**k/rate.lo**(k-1) for k in range(1,8))
    need(factor < Q(3,10**6) and 2*(1-p)*Q(3,36*10**6) < Q(3,10**8),
         "size-bias leakage")
    target = q/(2*q-1)
    need(Q(1,2) < target < p < 1, "power window")
    need(eta < loss and (2*target-1)*loss > 2*target*eta+Q(1,10**6), "insertion accounting")
    need(s == H+loss and g == (1+s)/(2+s), "binary exponent")
    need(g < Q(59,100), "historical target")
    need(type(t["tiers"]) is dict and set(t["tiers"]) == {"0.5904","0.5900","0.588"}, "target names")
    for key,flag in t["tiers"].items():
        need(flag is (g < Q(key)), "incorrect tier "+key)
    return s,g


def check(t):
    keys = "theorem H q p eta D kappa e gamma C c short long K_upper power_loss s g tiers".split()
    need(type(t) is dict and sorted(t) == sorted(keys), "certificate schema")
    need(t["theorem"] == "binary-word-poisson-valleys", "theorem tag")
    H,q,p,eta,D,kappa,e,gamma,C,c,upper = [rational(t[k]) for k in keys[1:11]+["K_upper"]]
    need(0 < p < 1 and min(C,gamma,c)>0, "positive coefficients")
    need(all(type(t[k]) is list and len(t[k]) == 3 for k in ("short","long")), "profile data")
    short, long = (tuple(map(rational,t[key])) for key in ("short","long"))
    s,g = charge_test(t,H,p,eta,D,q)
    rho,packing = kernel_test(H,p,kappa,e,short,long,upper)
    lines,slack = truncation_test(e,gamma,C,c,p*short[0]/long[0],D)
    leaves,level,spec,tail = spec_test(rho,p,gamma,C,c,short,long,upper,H)
    return (s,g,packing,lines,slack,leaves,level,spec,tail)


def floors(x):
    return str((x.numerator*10**9)//x.denominator)


def negative_controls(original):
    changes = [
        ("s","7/16","binary exponent"),
        ("g","587/1000","binary exponent"),
        ("eta","1/10000000","size-bias leakage"),
        ("D","40","size-bias leakage"),
        ("K_upper","19/5","kernel upper bound"),
        ("kappa","53/125","residual angle"),
        ("short",["7/2","73/100","11/10"],"private kernel enclosure"),
        ("e","19/125","residual entropy factor"),
        ("gamma","28/125","normal entropy support lines"),
        ("c","1/100","frequency enclosure"),
        ("long",["36","51/100","49/50"],"one-arm kernel minorant"),
        ("power_loss","1/30000","insertion accounting"),
    ]
    for key,value,reason in changes:
        bad = copy.deepcopy(original)
        bad[key] = value
        try:
            check(bad)
        except Rejected as exc:
            need(reason in str(exc),"wrong failure for "+key+" ("+str(exc)+")")
        else:
            raise Rejected("negative control accepted for "+key)
    return len(changes)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cert",type=Path,default=Path(__file__).with_name("RESULT.json"))
    args = parser.parse_args()
    t = json.loads(args.cert.read_text(encoding="utf-8"),object_pairs_hook=unique,
                   parse_constant=noninteger_token,parse_float=noninteger_token)
    s,g,packing,lines,slack,leaves,level,spec,tail = check(t)
    count = negative_controls(t)
    print("PASS  kernel subintervals", packing[0], "max depth",packing[1],
          "min slack x1e9 floored",floors(packing[2]))
    print("PASS  normal tangent segments", lines, "min slack x1e9 floored",floors(slack))
    print("PASS  frequency subintervals", leaves, "max depth",level,
          "min slack x1e9 floored",floors(spec),"tail",floors(tail))
    print("PASS  negative controls",count)
    print("PASS  s =",s,"g =",g,"< 59/100")


if __name__ == "__main__":
    try:
        main()
    except (ValueError,ArithmeticError,TypeError,KeyError,OSError) as problem:
        print("FAIL",problem,file=sys.stderr)
        sys.exit(1)
