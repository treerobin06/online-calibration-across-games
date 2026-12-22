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


@lru_cache(maxsize=None)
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


@lru_cache(maxsize=None)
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
def truncation_test(e, gamma, C, c, d, D):
    cut = (box(2*D).sqrt()*c).hi
    large = Q(6)
    need(2*D*c*c <= cut**2, "truncation threshold")
    need(C*d*(1-cut/large)**2 > gamma*(d+C*c*c), "large-score curvature")
    need(d*box(2*D).sqrt().lo >= C*c*large, "small-score minimizer")
    need(e+gamma > C, "convex piecewise test")
    need((e+gamma)/(2*e) <= Q(3), "small tail coefficient")
    invroot = 1/(2*PI).sqrt()
    need((2*invroot * exponential(-2)).hi < Q(3,25), "normal density at two")
    knots = [normal_knots(Q(j,40),invroot) for j in range(-80,241)]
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
    need(l > 0 and 3 < L < 40, "profile lengths")
    need(a > 0 and b > 0, "private kernel parameters")
    need(B > 0 and A > 0, "one-arm parameters")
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
    def lower(lo,hi,aa,bb,private):
        value = 0
        for weight, rate in terms:
            if rate >= aa:
                value += weight*(aa*aa+lo**2)/(rate**2+lo**2)
            elif hi is None:
                value += weight
            else:
                value += weight*(aa*aa+hi**2)/(rate**2+hi**2)
        return value*(1-r.hi/kappa/hyperbolic(PI.lo*lo).lo if private else 1)-bb
    def packed(lo,hi):
        return min(lower(lo,hi,a,b,True),lower(lo,hi,A,B,False))
    margin = packed(Q(4),None)
    need(margin > 0, "private kernel tail")
    stack = [(Q(0),Q(4),0)]
    leaves,depth = 0,0
    while stack:
        lo,hi,level = stack.pop()
        slack = packed(lo,hi)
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
    def __init__(self, triple, mix=Q(0)):
        l, a, b = triple
        self.radius, self.a = l/2, a
        ex = exponential(l*a/2)
        self.tanh = ((ex.sq()-1)/(ex.sq()+1)).round()
        size = l-2*self.tanh/a
        self.scale = (b/(a*a*size)).sqrt()
        self.height = (self.scale*(1-2/(ex+1/ex))).round()
        self.mass = (self.scale*size).round()
        need(0 <= mix <= 1, "nonnegative convex profile")
        self.k=(PI/l).round()
        self.cos_scale=(2*b/(l*(self.k.sq()+a*a))).sqrt()
        cmass=(2*self.cos_scale/self.k).round()
        cross=(self.scale*a*a/b*cmass).round()
        norm=(box((1-mix)**2+mix**2)+2*mix*(1-mix)*cross).sqrt()
        self.f1=((1-mix)/norm).round()
        self.f2=(mix/norm).round()
        self.mass=(self.f1*self.mass+self.f2*cmass).round()
        self.height=(self.f1*self.height+self.f2*self.cos_scale).round()

    def transform(self, x, radius):
        sn, cs = trig(self.radius*x)
        a = self.a
        t = 2*self.scale*(a*a*sn/x-a*self.tanh*cs)/(a*a+x*x)
        if self.f2.hi:
            den=(self.k.sq()-x*x).round()
            if den.lo>0:
                co=2*self.k*self.cos_scale*cs/den
            elif den.hi<0:
                co=-2*self.k*self.cos_scale*cs/(-den)
            else:
                # At resonance the compact cosine transform equals (l/2)*scale.
                dist=max(abs(x-self.k.lo),abs(x-self.k.hi))
                co=(self.radius*self.cos_scale).pad((2*self.cos_scale/self.k).hi*self.radius*dist)
            t=self.f1*t+self.f2*co
        # |sin(omega u)| <= min(1, (x+radius)|u|).
        error = self.mass.hi*self.radius*radius*min(1,(x+radius)*self.radius)
        return t.pad(error).round()


@lru_cache(maxsize=None)
def hyperbolic(x):
    t = exponential(x)
    return ((t+1/t)/2).round()


@lru_cache(maxsize=None)
def spec_test(rho, p, gamma, C, c, short, long, upper, H,mix=(Q(0),Q(0))):
    l = short[0]
    A, B = long[1:]
    left, right = Profile(short,mix[0]), Profile(long,mix[1])
    need(right.height.hi < 1, "forced shift height")
    terms = [(H,H)]
    wgt=Q(1); rem=Q(1)
    for j in range(1,17):
        wgt *= 2*H if j==1 else (j-1-2*H)/j
        rem -= wgt
        terms.append((wgt*(j-H),j-H))
    def spectral_16(x):
        return sum(w/(v*v+x*x) for w,v in terms)
    # Both signs, |omega| >= 1, using total variation bounds.
    r1 = rho.hi/hyperbolic(PI.lo).lo
    coef = (1-p*(1+r1))*(1-r1)
    floor = l*spectral_16(Q(1))*coef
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
        K = Box(spectral_16(high), min(upper-delta,spectral_16(low)+rem/(17-H)))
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


def charge_test(t, H, p, eta, D, q,block):
    loss, s, g = [rational(t[key]) for key in ("power_loss","s","g")]
    need(q == 1+H/2 and 1 < q < 2, "moment")
    need(0 < eta and 0 < D, "Poisson parameters")
    rate = eta*exponential(-block-Q(".02"))*(1-exponential(-3))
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
    need(factor < Q(3,10**6) and 2*(1-p)*(Q(3,10**6)/block) < Q(3,10**8),
         "size-bias leakage")
    target = q/(2*q-1)
    need(Q(1,2) < target < p < 1, "power window")
    need(eta < loss and (2*target-1)*loss > 2*target*eta+Q(1,10**6), "insertion accounting")
    need(s == H+loss and g == (1+s)/(2+s), "binary exponent")
    need(g < Q(59,100), "historical target")
    need(type(t["tiers"]) is dict and set(t["tiers"]) == {"0.5895482568","0.5893","0.5890","0.5880"}, "target names")
    for key,flag in t["tiers"].items():
        need(flag is (g < Q(key)), "incorrect tier "+key)
    return s,g


def check(t):
    keys = "theorem H q p eta D kappa e gamma C c short long K_upper power_loss s g tiers mix".split()
    need(type(t) is dict and sorted(t) == sorted(keys), "certificate schema")
    need(t["theorem"] == "binary-word-poisson-valleys", "theorem tag")
    H,q,p,eta,D,kappa,e,gamma,C,c,upper = [rational(t[k]) for k in keys[1:11]+["K_upper"]]
    need(0 < p < 1 and min(C,gamma,c)>0, "positive coefficients")
    need(all(type(t[k]) is list and len(t[k]) == 3 for k in ("short","long")), "profile data")
    short, long = (tuple(map(rational,t[key])) for key in ("short","long"))
    need(type(t["mix"]) is list and len(t["mix"])==2, "blend data")
    mix=tuple(map(rational,t["mix"]))
    s,g = charge_test(t,H,p,eta,D,q,long[0])
    rho,packing = kernel_test(H,p,kappa,e,short,long,upper)
    lines,slack = truncation_test(e,gamma,C,c,p*short[0]/long[0],D)
    leaves,level,spec,tail = spec_test(rho,p,gamma,C,c,short,long,upper,H,mix)
    return (s,g,packing,lines,slack,leaves,level,spec,tail)


def floors(x):
    return str((x.numerator*10**9)//x.denominator)


def negative_controls(original):
    # All mutations must fail by a substantive inequality or identity, not by a digest.
    def profile(t,k,i,v):
        t[k][i]=v
    def setv(k,v):
        return lambda t:t.__setitem__(k,v)
    def slot(k,i,v):
        return lambda t:profile(t,k,i,v)
    def edit_h(t):
        hh=Q("0.435")
        t["H"]=str(hh); t["q"]=str(1+hh/2)
        ss=hh+rational(t["power_loss"]);t["s"]=str(ss);t["g"]=str((1+ss)/(2+ss))
    tests=[
        ("H coherent",edit_h,"power window"),
        ("q",setv("q","6/5"),"moment"),
        ("p",setv("p",".847"),"size-bias leakage"),
        ("eta",setv("eta","1/10000000"),"size-bias leakage"),
        ("D",setv("D","45"),"size-bias leakage"),
        ("kappa",setv("kappa",".425"),"residual angle"),
        ("e",setv("e",".18"),"residual entropy factor"),
        ("gamma",setv("gamma",".31"),"large-score curvature"),
        ("C",setv("C",".29"),"large-score curvature"),
        ("c",setv("c",".005"),"frequency enclosure"),
        ("short.length",slot("short",0,".01"),"large-score curvature"),
        ("short.rate",slot("short",1,".69"),"private kernel enclosure"),
        ("short.weight",slot("short",2,"1.12"),"private kernel"),
        ("long.length",slot("long",0,"30"),"private bucket rate"),
        ("long.rate",slot("long",1,".46"),"private kernel enclosure"),
        ("long.weight",slot("long",2,".92"),"private kernel enclosure"),
        ("short.mix",slot("mix",0,"1"),"frequency enclosure"),
        ("long.mix",slot("mix",1,"1"),"frequency enclosure"),
        ("K_upper",setv("K_upper","3.82"),"kernel upper bound"),
        ("power_loss",setv("power_loss",".00003"),"insertion accounting"),
        ("s",setv("s",".436"),"binary exponent"),
        ("g",setv("g",".58901"),"binary exponent"),
    ]
    for key,change,reason in tests:
        bad=copy.deepcopy(original);change(bad)
        try:
            check(bad)
        except Rejected as exc:
            need(reason in str(exc),"wrong rejection for "+key+": "+str(exc))
            print("REJECT",key,":",str(exc))
        else:
            raise Rejected("negative control accepted: "+key)
    return len(tests)


def rho_box(H):
    return trig(PI.lo*H)[1].pad((PI.hi-PI.lo)*H).round()


def floor_band(short,long,mix,gamma,C,c,lo,hi):
    """Floors for uncharged Eq11 alone with shapes frozen; H and p vary.
    Lower: uniform rectangle, omega=0; upper: one p=pstar and all omega.
    """
    z=Profile(short,mix[0]).mass;w=Profile(long,mix[1]).mass
    d=short[0];pmin=(1+lo/2)/(1+lo)
    # 0 < H <= .4.  k(0)>=1/H; cos decreases.
    x=Q(2,5);v=1+rho_box(x).lo
    coarse=d/x*v*(1-pmin*v)+gamma*z.hi**2
    need(pmin*v>1 and coarse<0,"coarse H near zero")
    stack=[(x,lo,0)];leaves=0;largest=coarse
    while stack:
        a,b,n=stack.pop()
        v=1+Box(rho_box(b).lo,rho_box(a).hi)
        k=1/b; coeff=Q(1)
        for j in range(1,65):
            coeff *= 2*a if j==1 else (j-1-2*b)/j
            k += coeff/(j-a)
        need(pmin*v.lo>1,"DC sign at unfavorable target")
        ub=d*k*v.lo*(1-pmin*v.lo)+gamma*z.hi**2-C*(z-c*w*v).sq().lo
        if ub<0:
            leaves+=1; largest=max(largest,ub)
        else:
            need(n<24,"uniform DC rectangle at "+str(b))
            m=(a+b)/2; stack.extend([(a,m,n+1),(m,b,n+1)])
    p=(1+hi/2)/(1+hi)
    # 4 is an upper bound on k(0), recomputed here, not assumed.
    coef=Q(1);kt=1/hi;rem=Q(1)
    for j in range(1,17):
        coef*=2*hi if j==1 else (j-1-2*hi)/j
        rem-=coef;kt+=coef/(j-hi)
    need(kt+rem/(17-hi)<4,"floor upper kernel")
    N,dep,slack,tail=spec_test(rho_box(hi),p,gamma,C,c,short,long,Q(4),hi,mix)
    return leaves,largest,N,slack,tail


def floor_maps(t):
    old=(tuple(map(Q,["3.5",".73","1.096"])),tuple(map(Q,["36",".508",".928"])),
         (Q(0),Q(0)),Q(".223"),Q(".275"),Q(".045"),Q(".436246"),Q(".436252"))
    new=(tuple(map(Q,t['short'])),tuple(map(Q,t['long'])),tuple(map(Q,t['mix'])),
         rational(t['gamma']),rational(t['C']),rational(t['c']),Q(".435950"),Q(".435957"))
    for name,params in [("old",old),("mixed",new)]:
        N,largest,M,slack,tail=floor_band(*params)
        a,b=params[-2:];g1=(1+a)/(2+a);g2=(1+b)/(2+b)
        print("PASS relaxed Eq11 floor",name,"H (",a,",",b,"] g (",g1,",",g2,"]")
        print("DC rectangles",N,"uniform DC excess upper x1e9 ceil",-int(floors(-largest)),
              "feasible spectrum leaves",M,"slack/tail x1e9 floors",floors(slack),floors(tail))


def dc_only_counterexample():
    # A rounded point of the DC-only numerical search.  No word claim from it.
    H,p,gamma,C,c=map(Q,[".4351",".848409",".16848",".32008",".045437"])
    short=tuple(map(Q,["3.682",".737","1.1002"]));long=tuple(map(Q,["104.995",".4793",".8933"]))
    z,w=Profile(short),Profile(long);rh=rho_box(H)
    for f in (Q(0),Q(".075")):
        if f:
            Z=z.transform(f,Q(0)); W=w.transform(f,Q(0))
        else:
            Z=z.mass; W=w.mass
        r=(rh/Box(hyperbolic(PI.lo*f).lo,hyperbolic(PI.hi*f).hi)).round()
        coef=Q(1);rem=Q(1);k=H/(H**2+f**2)
        for j in range(1,17):
            coef*=2*H if j==1 else (j-1-2*H)/j
            rem-=coef; v=j-H;k+=coef*v/(v*v+f*f)
        K=Box(k,k+rem/(17-H));v=1+r
        F=short[0]*K*v*(1-p*v)+gamma*Z.sq()-C*(Z-c*W*v).sq()
        need((F.lo>0 if not f else F.hi<0),"DC-only witness")
        print("PASS DC-only candidate plus branch, frequency",f,
              "enclosure x1e9 [",floors(F.lo),",",-int(floors(-F.hi)),"]")


def universal_dc():
    # Pure rational sufficient inequalities for an entire profile class.
    g0=Q("0.589"); hmax=(2*g0-1)/(1-g0); p0=1/(2*g0)
    m=Q(19,40); KMIN=Q(19,5)
    # k_star(x)/x <= 19/40. On the central range, h is convex. The chord
    # error for the subtracted quadratic x^2/2 is at most (delta x)^2/8.
    invroot=1/(2*PI).sqrt()
    knots=[normal_knots(Q(j,40),invroot) for j in range(-100,241)]
    mn=Q(1)
    for ((z,h),(v,u)) in zip(knots,knots[1:]):
        lb=min(z.lo*z.lo/2+m*z.lo-h.hi,v.lo*v.lo/2+m*v.lo-u.hi)-(v.hi-z.lo)**2/8
        mn=min(mn,lb)
    need(mn>0 and Q(2,5)<m,"universal normal chords")
    # t>=6: h-x^2/2 <= log(sqrt(2*pi)*(t+1/t)); log derivative <=1/t.
    need(log_bounds(((2*PI).sqrt()*(6+Q(1,6))).hi).hi<m*6 and Q(1,6)<m,"large-t universal entropy")
    hcut=Q(21,50); kap=box((1-p0)/p0).sqrt().hi;rho=rho_box(hmax).lo
    const=(m*(1-p0)*box(2*7*p0/(6*KMIN)).sqrt()).hi
    low_lhs=p0*(1+rho_box(hcut).lo)-1
    high_lhs=p0*(1+rho)-1
    need(low_lhs>const and high_lhs>const/2,"universal DC contradiction")
    # d<=1/4: each point within d/2 of an endpoint; Jensen over the
    # pointwise RKHS bound sqrt(1-K(nearest)^2) uses the mean K.
    near=(1+2*hcut)/2*(1-(1-hcut)*Q(1,4)/4)
    need(1-near**2<Q(1,4),"tiny-support bound")
    def coeffs(lo,hi,N=8):
        # lower/upper weights of e^{-rate*t} in K(t), distinct from spectral weights
        cs=[(Q(1,2),Q(1,2),lo,hi)]
        l=u=Q(1)
        for j in range(1,N+1):
            l*=2*lo if j==1 else (j-1-2*hi)/j
            u*=2*hi if j==1 else (j-1-2*lo)/j
            cs.append((l/2,u/2,j-hi,j-lo))
        return cs,1-sum(t[0] for t in cs),N+1-hi
    def ks0_upper(cs,tail,rt):
        return sum(2*u/rl for l,u,rl,rh in cs)+2*tail/rt
    # d>=9: periodized packing gives (z/d)^2 <= k(0)(1-rho/kappa)/d.
    cs,tail,rt=coeffs(hcut,hmax)
    large=ks0_upper(cs,tail,rt)*(1-rho/kap)/9
    need(large<Q(1,4),"long support bound")
    @lru_cache(maxsize=None)
    def moments(x):
        ex=exponential(-x)
        return (ex,((1-ex)/x).round(),(2*(x-1+ex)/x**2).round())
    bands=[Q(j,40) for j in range(1,13)]
    def spectrum_bins(cs):
        out=[]
        for v in bands:
            k=sum(2*l*rl/(rh*rh+v*v) for l,u,rl,rh in cs)
            out.append((k*rho/(kap*hyperbolic(PI.hi*v).hi)/(40*PI.hi)))
        return out
    # Every box uses the same admissible test measure for all H,d in it:
    # normalized support average minus beta times the average of its endpoints.
    stack=[(Q(1,4),Q(9),hcut,hmax,0)]; leaves=0;worst=Q(0)
    while stack:
        dl,dh,hl,hh,lev=stack.pop()
        cs,tail,rt=coeffs(hl,hh);bins=spectrum_bins(cs)
        Kd=Q(0);I1=Q(0);I2=Q(0)
        for l,u,rl,rh in cs:
            x=rl*dl; y=rh*dh
            e,_,m2=moments(x)
            Kd+=u*e.hi;I2+=u*m2.hi; I1+=l*moments(y)[1].lo
        e,_,m2=moments(rt*dl);Kd+=tail*e.hi;I2+=tail*m2.hi
        beta=2*I1/(1+Kd)
        residual=sum(b*max(Q(0),1-(v*dh/2)**2/6-beta)**2 for b,v in zip(bins,bands))
        bound=I2-2*beta*I1+beta**2*(1+Kd)/2-residual
        if bound<Q(1,4):
            leaves+=1;worst=max(worst,bound)
        else:
            need(lev<20,"universal bridge box")
            if dh-dl>12*(hh-hl):
                m0=(dl+dh)/2; children=[(dl,m0,hl,hh),(m0,dh,hl,hh)]
            else:
                h0=(hl+hh)/2;children=[(dl,dh,hl,h0),(dl,dh,h0,hh)]
            stack.extend([(*a,lev+1) for a in children])
    print("PASS universal DC no-go g<=589/1000 within Eqs10/11/private-tiling/seventh-moment architecture")
    print("bridge boxes",leaves,"max upper x1e9 ceil",-int(floors(-worst)),
          "normal chord margin x1e9 floor",floors(mn),
          "DC contradictions (lowH,highH) x1e9 floors",floors(low_lhs-const),floors(high_lhs-const/2))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cert",type=Path,default=Path(__file__).with_name("CERT.json"))
    args = parser.parse_args()
    t = json.loads(args.cert.read_text(encoding="utf-8"),object_pairs_hook=unique,
                   parse_constant=noninteger_token,parse_float=noninteger_token)
    s,g,packing,lines,slack,leaves,level,spec,tail = check(t)
    count = negative_controls(t)
    floor_maps(t)
    dc_only_counterexample()
    universal_dc()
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
