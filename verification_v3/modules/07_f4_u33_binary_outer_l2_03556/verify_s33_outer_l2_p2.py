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


@lru_cache(maxsize=None)
def truncation_test(e, gamma, C, c, d, D, cut):
    need(0 < cut < 5, "cut range")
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


@lru_cache(maxsize=None)
def kernel_test(H, p, kappa, e, short, long, upper):
    need(0 < H < Q(1,2), "H interval")
    r = (trig(PI.lo*H)[1].pad((PI.hi-PI.lo)*H)).round()
    need(0 < r.lo and r.hi < Q(1,5), "correlation")
    need(0 < e <= 1-p, "residual entropy factor")
    need(r.hi < kappa < 1 and p*(1+kappa**2) <= 1, "residual angle")
    l, a, b = short
    L, A, B = long
    need(l > 0 and 3 <= L <= 36, "profile lengths")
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


from math import comb

@lru_cache(maxsize=None)
def bell_stirling(m):
    # S(k,j) partitions of k labeled factors using j distinct Poisson points.
    rows=[[1]]
    for k in range(1,m+1):
        old=rows[-1]; new=[0]*(k+1)
        for j in range(1,k+1):
            new[j]=old[j-1]+(j*old[j] if j<len(old) else 0)
        rows.append(new)
    bells=[1]
    for k in range(m):
        bells.append(sum(comb(k,j)*bells[j] for j in range(k+1)))
    need(all(sum(row)==value for row,value in zip(rows,bells)), "Bell identity")
    return rows,bells

def charge(p,m,eta,D,L):
    need(type(m) is int and 2 <= m <= 32 and m-1 < 1/(1-p) <= m, "integer Holder moment")
    rate=eta*exponential(-L-Q(1,50))*(1-exponential(-3))
    weight=exponential(-p*D)
    need(rate.lo>0 and weight.lo>0,"Poisson rate")
    rows,bells=bell_stirling(m)
    # Exact nonnegative expansion after subtracting 1, with outward enclosures.
    # No subtraction of nearly equal raw moments. lambda^(j-k) is nonincreasing in lambda.
    extra=sum(comb(m,k)*weight.hi**k*sum(rows[k][j]*rate.lo**(j-k) for j in range(1,k+1)) for k in range(1,m+1))
    cost=2*(1-p)*extra/L
    need(cost<Q(1,10**7),"size-bias leakage")
    return bells[-1],extra,cost

def check(t):
    keys="r H d L a b A B kappa cut c C gamma D K_upper m gauss_lo pure eta delta tau s q p e u".split()
    need(type(t) is dict and set(keys)==set(t),"schema")
    r,H,d,L,a,b,A,B,kappa,cut,c,C,gamma,D,upper,gl,pure,eta,delta,tau,s,q,p,e,u=[rational(t[k]) for k in keys if k!="m"]
    need(r in (Q(3,2),2,3) and Q(1,4)<H<Q(1,2),"radius and Hurst domain")
    need(s==H+delta and 0<delta<1,"word exponent")
    need(1<q<2 and q==1+s/(2*r),"critical moment")
    need(Q(1,2)<p<1 and p==q/(2*q-1) and q==p/(2*p-1),"point exponent")
    need(0<e<=1-p and min(d,L,D,b,B,a,A,C,c,gamma,eta)>0,"positive data")
    need(0<tau<1 and H*20-2>3,"oscillation and Holder smoothing")
    p_t=p-(p-Q(1,2))*tau
    m=t["m"]
    bell,extra,cost=charge(p,m,eta,D,L)
    budget=(2*p_t-1)*delta-2*p_t*eta-Q(1,10**6)-10*(q-(2*q-1)*p_t)
    need(budget>0 and 50>delta+10*q and 1-10*(q-1)<=s,"insertion budget")
    need(u==(r+s)/(r*(r+1+s)),"rooted exponent")
    need(0<s<gl<Q(1,2) and trig(PI.lo*gl)[1].lo-(PI.hi-PI.lo)*gl>gl/(2*r+gl),"Gaussian switch bracket")
    uf=lambda x:(r+x)/(r*(r+1+x))
    need(u<pure<uf(gl) and (r!=2 or pure<Q(355769,10**6)),"strict pure-power separation")
    G=r*u; alpha=1/(r+1+s); kap=G/(r+1); g=1-1/(2*q); pressure=s/(2*q)
    need(r*(2*g-1)==pressure and 1-alpha==G and g*(1+(r-1)*alpha)==G
         and kap<=alpha<=2*kap and alpha<Q(1,2)<G and (r-1)*alpha<=2*r*kap,"outer scales")
    short,long=(d,a,b),(L,A,B)
    rho,packing=kernel_test(H,p,kappa,e,short,long,upper)
    lines,slack=truncation_test(e,gamma,C,c,p*d/L,D,cut)
    leaves,level,spec,tail=spec_test(rho,p,gamma,C,c,short,long,upper,H)
    return str(r),s,q,p,u,pure,m,bell,cost,budget,packing,lines,slack,leaves,level,spec,tail

def controls(rows):
    t=rows[0]
    changes=[
        ("r","7","radius and Hurst domain"),("H","1/10","radius and Hurst domain"),
        ("s","1/2","word exponent"),("q","1","critical moment"),
        ("p","9/10","point exponent"),("e","1/5","positive data"),
        ("tau","1/5","insertion budget"),("m",10,"integer Holder moment"),
        ("D","35","size-bias leakage"),("eta","1/10000","insertion budget"),
        ("u","7/20","rooted exponent"),("gauss_lo",".49","Gaussian switch bracket"),
        ("pure","35577/100000","strict pure-power separation"),
        ("kappa","1/2","residual angle"),("K_upper","19/5","kernel upper bound"),
        ("b","6/5","private kernel"),("B","1","one-arm kernel minorant"),
        ("c","1/10","truncation threshold"),("gamma","1/5","large-score curvature"),
        ("c","1/1000","frequency enclosure"),
    ]
    for key,value,reason in changes:
        bad=dict(t);bad[key]=value
        try: check(bad)
        except Rejected as exc:
            need(reason in str(exc),"wrong rejection for "+key+": "+str(exc))
            print("REJECT",key,value,str(exc))
        else: raise Rejected("tamper accepted "+key)
    return len(changes)

def decimal_floor(x,den=10**12):
    return (x.numerator*den)//x.denominator

def main():
    parser=argparse.ArgumentParser(); parser.add_argument("--cert",type=Path,default=Path(__file__).with_name("RESULT.json"))
    opts=parser.parse_args()
    data=json.loads(opts.cert.read_text(),object_pairs_hook=unique,parse_float=noninteger_token,parse_constant=noninteger_token)
    need(type(data) is dict and set(data)=={"theorem","cases"} and data["theorem"]=="S33_EXACT_P2_BINARY_OUTER","document")
    rows=data["cases"]
    need(type(rows) is list and [r["r"] for r in rows]==["2","3/2","3"],"required cases")
    for t in rows:
        r,s,q,p,u,pure,m,bell,cost,budget,packing,lines,slack,leaves,depth,spec,tail=check(t)
        print("PASS r",r,"s",s,"q",q,"p",p,"u",u,"pure",pure,"m",m,"Bell",bell)
        print("MARGINS scaled 1e12: Holder_cost_ceil",-decimal_floor(-cost),"insertion_floor",decimal_floor(budget),"packing",packing[:2],decimal_floor(packing[2]),"entropy",lines,decimal_floor(slack),"frequency",leaves,depth,decimal_floor(spec),"tail",decimal_floor(tail))
    print("NEGATIVE_CONTROLS",controls(rows))
    print("PASS S33_EXACT_P2_BINARY_OUTER")

if __name__=="__main__":
    try: main()
    except (ValueError,ArithmeticError,TypeError,KeyError,OSError) as exc:
        print("FAIL",exc,file=sys.stderr);sys.exit(1)
