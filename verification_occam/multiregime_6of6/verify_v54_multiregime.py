#!/usr/bin/env python3
# Finite exact certificate. Numerical core adapted from sealed U33/U34 (see PROOFS.md).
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
    need(type(x) is str, 'a rational must be a string')
    return Q(x)

def noninteger_token(x):
    raise Rejected('decimal JSON number prohibited')

def unique(items):
    result = dict(items)
    need(len(items) == len(result), 'duplicate key')
    return result
SCALE = 10 ** 32

def down(q):
    return Q(q.numerator * SCALE // q.denominator, SCALE)

def up(q):
    return -down(-q)

def rd(a, b):
    if isinstance(b, Box):
        need(b.lo > 0, 'positive interval divisor')
        return a * Box(Q(1, b.hi), Q(1, b.lo))
    need(isinstance(b, (int, Q)) and b != 0, 'rational nonzero divisor')
    return a * Q(1, b)

class Box:
    """Closed rational interval. Only explicit round() enlarges to a fixed grid."""
    __slots__ = ('lo', 'hi')

    def __init__(self, left, right=None):
        self.lo = Q(left)
        self.hi = self.lo if right is None else Q(right)
        need(self.lo <= self.hi, 'empty enclosure')

    def round(self):
        return Box(down(self.lo), up(self.hi))

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        other = box(other)
        return Box(self.lo + other.lo, self.hi + other.hi)
    __radd__ = __add__

    def __sub__(self, other):
        return self + -box(other)

    def __rsub__(self, other):
        return box(other) + -self

    def __mul__(self, other):
        other = box(other)
        p = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return Box(min(p), max(p))
    __rmul__ = __mul__

    def sq(self):
        (a, b) = (self.lo ** 2, self.hi ** 2)
        return Box(0 if self.lo <= 0 <= self.hi else min(a, b), max(a, b))

    def sqrt(self):
        need(self.lo >= 0, 'negative radicand')
        a = isqrt(self.lo.numerator * SCALE ** 2 // self.lo.denominator)
        b = isqrt(self.hi.numerator * SCALE ** 2 // self.hi.denominator) + 1
        return Box(Q(a, SCALE), Q(b, SCALE))

    def pad(self, e):
        need(e >= 0, 'negative radius')
        return Box(self.lo - e, self.hi + e)

def box(a):
    return a if isinstance(a, Box) else Box(a)

def pi_bounds():

    def atan(x):
        s = sum((rd((-1) ** j * x ** (2 * j + 1), 2 * j + 1) for j in range(20)))
        return Box(s, s + rd(x ** 41, 41))
    return (16 * atan(Q(1, 5)) - 4 * atan(Q(1, 239))).round()
PI = pi_bounds()

@lru_cache(maxsize=None)
def exponential(x):
    x = Q(x)
    if x < 0:
        return rd(1, exponential(-x)).round()
    if x > 1:
        return exponential(rd(x, 2)).sq().round()
    term = Q(1)
    s = term
    for j in range(1, 26):
        term = rd(term * x, j)
        s += term
    return Box(s, s + rd(2 * term * x, 26)).round()

def log_bounds(x):

    def basic(y):
        z = rd(y - 1, y + 1)
        need(0 <= z <= Q(1, 3), 'log reduction')
        v = z * z
        term = z
        s = Q(0)
        for j in range(24):
            s += rd(term, 2 * j + 1)
            term *= v
        return Box(2 * s, 2 * s + rd(rd(2 * term, 49), 1 - v)).round()
    k = 0
    y = Q(x)
    need(y > 0, 'nonpositive log argument')
    while y < 1:
        y *= 2
        k -= 1
    while y > 2:
        y = rd(y, 2)
        k += 1
    return basic(y) + k * basic(Q(2))

@lru_cache(maxsize=None)
def trig(x):
    """Taylor through degree 25 and angle doubling. Returns sine, cosine."""
    x = Q(x)
    if abs(x) > 1:
        (s, c) = trig(rd(x, 2))
        return ((2 * s * c).round(), (c.sq() - s.sq()).round())
    term = Q(1)
    (s, c) = (Q(0), Q(1))
    for j in range(1, 26):
        term = rd(term * x, j)
        if j % 2:
            s += (-1) ** (j // 2) * term
        else:
            c += (-1) ** (j // 2) * term
    err = rd(abs(term * x), 26)
    return (Box(s).pad(err).round(), Box(c).pad(err).round())

@lru_cache(maxsize=None)
def normal_knots(t, invroot):
    term = Q(t)
    val = term
    for j in range(1, 96):
        term *= rd(-t * t, 2 * j)
        val += rd(term, 2 * j + 1)
    err = abs(rd(term * t * t, 192 * 193))
    sf = (Q(1, 2) - invroot * Box(val).pad(err)).round()
    z = rd(invroot * exponential(rd(-t * t, 2)), sf).round()
    h = Box(-log_bounds(sf.hi).hi, -log_bounds(sf.lo).lo)
    return (z, h)

@lru_cache(maxsize=None)
def truncation_test(e, gamma, C, c, d, D, cut):
    need(0 < cut < 5, 'cut range')
    large = Q(5)
    need(2 * D * c * c <= cut ** 2, 'truncation threshold')
    need(C * d * (1 - rd(cut, large)) ** 2 > gamma * (d + C * c * c), 'large-score curvature')
    need(d * box(2 * D).sqrt().lo >= C * c * large, 'small-score minimizer')
    need(e + gamma > C, 'convex piecewise test')
    need(rd(e + gamma, 2 * e) <= Q(3), 'small tail coefficient')
    invroot = normalizer()
    need((2 * invroot * exponential(-2)).hi < Q(3, 25), 'normal density at two')
    knots = [normal_knots(Q(j, 40), invroot) for j in range(-80, 201)]
    need(rd(invroot * exponential(-2), knots[0][0]).lo > Q(9, 10), 'one-sided probability')
    need(knots[-1][0].lo > large, 'knots cover middle')

    def target(z):
        return rd((e + gamma) * z * z - C * max(z - cut, 0) ** 2, 2 * e)
    margin = Q(100)
    for (j, ((z, h), (v, _))) in enumerate(zip(knots, knots[1:])):
        t = Q(j - 80, 40)
        need(v.lo > z.hi > t, 'positive Mills increments')
        a = h.lo - target(z.hi)
        b = h.lo + rd(v.lo - z.hi, z.hi - t) - target(v.hi)
        margin = min(margin, a, b)
    need(margin > 0, 'normal entropy support lines')
    return (len(knots) - 1, margin)

@lru_cache(maxsize=None)
def kernel_test(H, p, kappa, e, short, long, upper):
    need(0 < H < Q(1, 2), 'H interval')
    r = trig(PI.lo * H)[1].pad((PI.hi - PI.lo) * H).round()
    need(0 < r.lo and r.hi < 1, 'correlation')
    need(0 < e <= 1 - p, 'residual entropy factor')
    need(r.hi < kappa < 1 and p * (1 + kappa ** 2) <= 1, 'residual angle')
    (l, a, b) = short
    (L, A, B) = long
    need(l > 0 and 3 < L < 40, 'profile lengths')
    need(a > 0 and b > 0, 'private kernel parameters')
    need(B > 0 and A > 0, 'one-arm parameters')
    coef = Q(1)
    tail = Q(1)
    bound = rd(1, H)
    terms = [(H, H)]
    for j in range(1, 17):
        coef *= 2 * H if j == 1 else rd(j - 1 - 2 * H, j)
        tail -= coef
        bound += rd(coef, j - H)
        terms.append((coef * (j - H), j - H))
    need(tail >= 0 and bound + rd(tail, 17 - H) <= upper, 'kernel upper bound')

    def lower(lo, hi, aa, bb, private):
        value = 0
        for (weight, rate) in terms:
            if rate >= aa:
                value += rd(weight * (aa * aa + lo ** 2), rate ** 2 + lo ** 2)
            elif hi is None:
                value += weight
            else:
                value += rd(weight * (aa * aa + hi ** 2), rate ** 2 + hi ** 2)
        return value * (1 - rd(rd(r.hi, kappa), hyperbolic(PI.lo * lo).lo) if private else 1) - bb

    def packed(lo, hi):
        return min(lower(lo, hi, a, b, True), lower(lo, hi, A, B, False))
    margin = packed(Q(4), None)
    need(margin > 0, 'private kernel tail')
    stack = [(Q(0), Q(4), 0)]
    (leaves, depth) = (0, 0)
    while stack:
        (lo, hi, level) = stack.pop()
        slack = packed(lo, hi)
        if slack > 0:
            leaves += 1
            depth = max(depth, level)
            margin = min(margin, slack)
        else:
            need(level < 16, 'private kernel enclosure at ' + str(lo))
            mid = rd(lo + hi, 2)
            stack.extend([(lo, mid, level + 1), (mid, hi, level + 1)])
    return (r, (leaves, depth, margin))

class Profile:

    def __init__(self, triple, mix=Q(0)):
        (l, a, b) = triple
        (self.radius, self.a) = (rd(l, 2), a)
        ex = exponential(rd(l * a, 2))
        self.tanh = rd(ex.sq() - 1, ex.sq() + 1).round()
        size = l - rd(2 * self.tanh, a)
        self.scale = rd(b, a * a * size).sqrt()
        self.height = (self.scale * (1 - rd(2, ex + rd(1, ex)))).round()
        self.mass = (self.scale * size).round()
        need(0 <= mix <= 1, 'nonnegative convex profile')
        self.k = rd(PI, l).round()
        self.cos_scale = rd(2 * b, l * (self.k.sq() + a * a)).sqrt()
        cmass = rd(2 * self.cos_scale, self.k).round()
        cross = (rd(self.scale * a * a, b) * cmass).round()
        norm = (box((1 - mix) ** 2 + mix ** 2) + 2 * mix * (1 - mix) * cross).sqrt()
        self.f1 = rd(1 - mix, norm).round()
        self.f2 = rd(mix, norm).round()
        self.mass = (self.f1 * self.mass + self.f2 * cmass).round()
        self.height = (self.f1 * self.height + self.f2 * self.cos_scale).round()

    def transform(self, x, radius):
        (sn, cs) = trig(self.radius * x)
        a = self.a
        t = rd(2 * self.scale * (rd(a * a * sn, x) - a * self.tanh * cs), a * a + x * x)
        if self.f2.hi:
            den = (self.k.sq() - x * x).round()
            if den.lo > 0:
                co = rd(2 * self.k * self.cos_scale * cs, den)
            elif den.hi < 0:
                co = rd(-2 * self.k * self.cos_scale * cs, -den)
            else:
                dist = max(abs(x - self.k.lo), abs(x - self.k.hi))
                co = (self.radius * self.cos_scale).pad(rd(2 * self.cos_scale, self.k).hi * self.radius * dist)
            t = self.f1 * t + self.f2 * co
        error = self.mass.hi * self.radius * radius * min(1, (x + radius) * self.radius)
        return t.pad(error).round()

@lru_cache(maxsize=None)
def hyperbolic(x):
    t = exponential(x)
    return rd(t + rd(1, t), 2).round()

@lru_cache(maxsize=None)
def spec_test(rho, p, gamma, C, c, short, long, upper, H, mix=(Q(0), Q(0))):
    l = short[0]
    (A, B) = long[1:]
    (left, right) = (Profile(short, mix[0]), Profile(long, mix[1]))
    need(right.height.hi < 1, 'forced shift height')
    terms = [(H, H)]
    wgt = Q(1)
    rem = Q(1)
    for j in range(1, 17):
        wgt *= 2 * H if j == 1 else rd(j - 1 - 2 * H, j)
        rem -= wgt
        terms.append((wgt * (j - H), j - H))

    def spectral_16(x):
        return sum((rd(w, v * v + x * x) for (w, v) in terms))
    r1 = rd(rho.hi, hyperbolic(PI.lo).lo)
    coef = (1 - p * (1 + r1)) * (1 - r1)
    floor = l * spectral_16(Q(1)) * coef
    need(C >= gamma, 'frequency tail signs')
    (high_z, high_w) = (2 * left.height.hi, 2 * c * (1 + r1) * right.height.hi)
    cost = (C - gamma) * high_z ** 2 + C * (2 * high_z * high_w + high_w ** 2)
    need(floor > cost, 'frequency tail')
    stack = [(Q(0), Q(1), 0)]
    (leaves, depth) = (0, 0)
    margin = Q(1)
    while stack:
        (low, high, level) = stack.pop()
        (mid, half) = (rd(high + low, 2), rd(high - low, 2))
        z = left.transform(mid, half)
        w = right.transform(mid, half)
        r = rd(rho, Box(hyperbolic(PI.lo * low).lo, hyperbolic(PI.hi * high).hi)).round()
        delta = low * low * (rd(rd(1, H), H * H + low * low) + rd(rd(2 * H, 1 - H), (1 - H) ** 2 + low * low))
        K = Box(spectral_16(high), min(upper - delta, spectral_16(low) + rd(rem, 17 - H)))
        vals = []
        for sign in (-1, 1):
            s = 1 + sign * r
            bound = l * K * s * (1 - p * s) + gamma * z.sq() - C * (z - c * w * s).sq()
            vals.append(bound.lo)
        if min(vals) > 0:
            leaves += 1
            depth = max(level, depth)
            margin = min(margin, min(vals))
        else:
            need(level < 18, 'frequency enclosure at ' + str(mid))
            stack.extend([(low, mid, level + 1), (mid, high, level + 1)])
    return (leaves, depth, margin, floor - cost)
from math import comb

@lru_cache(maxsize=None)
def bell_stirling(m):
    rows = [[1]]
    for k in range(1, m + 1):
        old = rows[-1]
        new = [0] * (k + 1)
        for j in range(1, k + 1):
            new[j] = old[j - 1] + (j * old[j] if j < len(old) else 0)
        rows.append(new)
    bells = [1]
    for k in range(m):
        bells.append(sum((comb(k, j) * bells[j] for j in range(k + 1))))
    need(all((sum(row) == value for (row, value) in zip(rows, bells))), 'Bell identity')
    return (rows, bells)

def charge(p, m, eta, D, L):
    need(type(m) is int and 2 <= m <= 32 and (m - 1 < rd(1, 1 - p) <= m), 'integer Holder moment')
    rate = eta * exponential(-L - Q(1, 50)) * (1 - exponential(-3))
    weight = exponential(-p * D)
    need(rate.lo > 0 and weight.lo > 0, 'Poisson rate')
    (rows, bells) = bell_stirling(m)
    extra = sum((comb(m, k) * weight.hi ** k * sum((rows[k][j] * rate.lo ** (j - k) for j in range(1, k + 1))) for k in range(1, m + 1)))
    cost = rd(2 * (1 - p) * extra, L)
    need(cost > 0, 'positive Poisson cost')
    return (bells[-1], extra, cost)

from math import comb
from hashlib import sha256
import ast
OLD={
"K4":(Q(3381434297,4381434297),Q(".771764236957")),
"K5":(Q(4333332617,5333332617),Q(".812499974817")),
"K10":(Q(1844334347,2044334347),Q(".902168644629")),
"R3/2":(Q(97702,221553),Q(".44099")),
"R2":(Q(246349,692698),Q(".355637")),
"R3":(Q(347449,1342347),Q(".25884"))}
def ceil(x): return -((-x.numerator)//x.denominator)
def fmt(x):
    return (x.numerator*10**12)//x.denominator
def cosine(H):
    return trig(PI.lo*H)[1].pad((PI.hi-PI.lo)*H).round()
@lru_cache(None)
def normal_anchors():
    iv=rd(1,(2*PI).sqrt())
    ans=[]
    for t in (Q(-1),Q(0),Q(2)):
        x,h=normal_knots(t,iv)
        ans.append((x,h.lo-rd(x.hi**2,2)))
    return ans
def anchor_scalar(e,g,C,c,h,D):
    a,b,k=normal_anchors()
    # Left tail t<-1 uses the sealed (and explicitly reproved) elementary tail bound.
    need(g<e and a[0].hi<1 and b[0].hi<1 and k[0].hi<3,"tail knots")
    need(2*e*a[1]>g*b[0].hi**2 and 2*e*b[1]>g*k[0].hi**2,"middle knots")
    L=rd(C*h,h+C*c*c)
    need(L>g and (L-g)*2*e*k[1]>g*L*2*D*c*c,"anchor scalar large")
    return min(e-g,2*e*a[1]-g*b[0].hi**2,2*e*b[1]-g*k[0].hi**2,2*e*k[1]-rd(g*L*2*D*c*c,L-g))
@lru_cache(None)
def matched_spec(H,rlo,rhi,p,kap,g,C,c,short,mix,upper):
    d,a,b=short; pr=Profile(short,mix)
    need(pr.height.hi<1,"matched shift height")
    # All real frequencies, not samples: near, far, minus. No assumption of extremality.
    rc=Box(rlo,rhi)
    need(0<c*(1+rhi)<2,"matched packing ratio")
    k0bound=rd(pr.mass.lo**2,d*upper)
    need(0<k0bound<=1,"Fourier mass ratio")
    def rad(x): return hyperbolic(x)
    # Break the near-zero band, explicitly enclose the same exact rho/cosh.
    margins=[]
    for j in range(8):
        lo=rd(Q(j),4*d);hi=rd(Q(j+1),4*d)
        Rn=rd(rlo,rad(PI.hi*hi).hi);Rf=rd(rhi,rad(PI.lo*lo).lo)
        G=g-C*max((1-c*(1+Rn))**2,(1-c*(1+Rf))**2)
        f0=k0bound*max(0,1-rd((d*hi)**2,8))**2
        gauss=min((1+Rf)*(1-p*(1+Rf)),(1+Rn)*(1-p*(1+Rn)))
        margins.append(gauss+(G*f0 if G>0 else G))
    Rf=rd(rhi,rad(PI.lo*rd(2,d)).lo)
    far=min(1-p,(1+Rf)*(1-p*(1+Rf)))+min(0,g-C*max((1-c)**2,(1-c*(1+Rf))**2))
    minus=(1-rhi)*(1-p)+min(0,g-C*max((1-c)**2,(1-c*(1-rhi))**2))
    need(min(margins)>0 and far>0 and minus>0,"matched all-frequency")
    return (10,0,min(margins+[far,minus]),min(far,minus))
def rhs(K,s,q):
    return K-2+2*s+min(s,rd(1+s,2*q-s))
def getfields(row):
    need(type(row) is dict and set(row)==set(("key H delta eta q p pbar kappa gamma C c D d L a b A B mixZ mixW upper Lambda eps ep2 u0 m pure").split()),"schema")
    vals=list(map(rational,[row[k] for k in "H delta eta q p pbar kappa gamma C c D d L a b A B mixZ mixW upper Lambda eps ep2 u0 m pure".split()]))
    return [row["key"]]+vals
def cert(row):
    key,H,dl,eta,q,p,pb,kap,g,C,c,D,d,L,a,b,A,B,mz,mw,upper,cutoff,eps,ep2,u0,m,pure=getfields(row)
    need(key in OLD and 0<H<Q(1,2) and min(dl,eta,g,C,c,D,d,a,b,A,B)>0 and L>=3,"positive data")
    need(0<=mz<=1 and 0<=mw<=1,"nonnegative convex profile")
    need(cutoff>=L+Q("3.01") and upper>0 and 0<eps<ep2,"cutoffs and eps")
    s=H+dl; e=1-p; short=(d,a,b); long=(L,A,B)
    need(q>1 and Q(1,2)<pb<p<1 and pb<=rd(q,2*q-1),"power window")
    ins=(2*pb-1)*dl-2*pb*eta-ep2-u0*(q-(2*q-1)*pb)
    need(ins>0 and u0>0 and 1-u0*(q-1)<=s and dl+q*u0<50,"insertion")
    if key.startswith("R"):
        r=Q(key[1:]); need(q==1+rd(s,2*r),"outer critical moment")
        u=rd(r+s,r*(r+1+s)); alpha=rd(1,r+1+s); k0=rd(r*u,r+1)
        need(k0<=alpha<=2*k0 and alpha<Q(1,2) and (r-1)*alpha<=2*r*k0,"outer transfer")
    else:
        K=int(key[1:]); t=2*q-1-s; aa=K-2+3*s-2*q
        need(0<s<1 and t>0 and max(0,rd(s*t-1,t+1))<aa<=1+s and 2*q<rhs(K,s,q),"rectangle")
        u=1-rd(1,K+s)
    old,oldpure=OLD[key]
    need(u<pure<old<oldpure,"strict nominal and pure record")
    need(m.denominator==1 and 1<m<=32 and m==ceil(rd(1,e)),"Holder order")
    _,extra,cost=charge(p,int(m),eta,D,L)
    need(cost<eps,"payment")
    rho,packing=kernel_test(H,p,kap,e,short,long,upper)
    if key.startswith("R"):
        cut=(box(2*D).sqrt()*c).hi
        lines,scalar=truncation_test(e,g,C,c,rd(p*d,L),D,cut)
        sp=spec_test(rho,p,g,C,c,short,long,upper,H,(mz,mw))
    else:
        need(short==long and mz==mw,"matched profile requirement")
        lines=3;scalar=anchor_scalar(e,g,C,c,p,D)
        sp=matched_spec(H,rho.lo,rho.hi,p,kap,g,C,c,short,mz,upper)
    return dict(key=key,s=str(s),q=str(q),nominal=str(u),pure=str(pure),old_nominal=str(old),old_pure=str(oldpure),nominal_drop=str(old-u),pure_drop=str(oldpure-pure),
                rho_floor=fmt(rho.lo),rho_ceil=-fmt(-rho.hi),
                packing_cells=packing[0],packing_depth=packing[1],packing_margin_floor=fmt(packing[2]),scalar_pieces=lines,scalar_margin_floor=fmt(scalar),
                frequency_cells=sp[0],frequency_depth=sp[1],frequency_min_floor=fmt(sp[2]),outer_band_floor=fmt(sp[3]),payment_ceil=-fmt(-cost),insertion_floor=fmt(ins),holder=int(m))

@lru_cache(None)
def normalizer(): return rd(1,(2*PI).sqrt())

ORDER=('K4','K5','K10','R3/2','R2','R3')
JOB='public-release'
TITLE='GF1_V57_SIX_REGIME_VALLEY_DATUM'
def loadcert():
    doc=json.loads(Path(__file__).with_name('CERT.json').read_text(),parse_float=noninteger_token,parse_constant=noninteger_token,object_pairs_hook=unique)
    need(type(doc) is dict and set(doc)=={'theorem','rows'} and doc['theorem']==TITLE,'cert document')
    rows=doc['rows']
    need(type(rows) is list and tuple(r['key'] for r in rows)==ORDER,'complete six distinct regimes')
    return rows
def boundary(q,row):
    ps=rd(q,2*q-1)
    return dict(q=str(q),pbar=str(ps),p=str(ps+Q(1,10**10)),u0=str(rd(2,q-1)))
def controls(rows):
    k,k5,k10,r15,r2,r3=rows
    cases=[
      ('nonpositive-H',k,{'H':'0'},'positive data'),('Brownian-endpoint',k,{'H':'1/2'},'positive data'),
      ('vanishing-intensity',k,{'eta':'0'},'positive data'),('empty-short-profile',k,{'d':'0'},'positive data'),
      ('long-too-short',k,{'L':'2'},'positive data'),('negative-cosine-short',r2,{'mixZ':'-1/100'},'nonnegative convex profile'),
      ('nonconvex-long',r2,{'mixW':'101/100'},'nonnegative convex profile'),('omitted-extra-block',k,{'Lambda':k['L']},'cutoffs'),
      ('equal-loss-budgets',k,{'ep2':k['eps']},'cutoffs'),('integrated-power-at-half',k,{'pbar':'1/2'},'power window'),
      ('integrated-equals-point',k,{'pbar':k['p']},'power window'),('integrated-above-conjugate',k,{'pbar':str(Q(k['pbar'])+Q(1,10**11))},'power window'),
      ('pay-more-for-deletion',k,{'eta':'1/100'},'insertion'),('small-entry-loss',k,{'u0':'1/10000'},'insertion'),
      ('additive-tail-overdrawn',k,{'u0':'100'},'insertion'),('K5-outside-strict-side',k5,boundary(Q(2),k5),'rectangle'),
      ('K10-violates-top-side',k10,boundary(Q(2),k10),'rectangle'),
      ('outer-unbalanced-q',r2,{'q':str(Q(r2['q'])-Q(1,10**12))},'outer critical moment'),
      ('pure-equals-nominal',r2,{'pure':str(rd(Q(2)+Q(r2['H'])+Q(r2['delta']),2*(3+Q(r2['H'])+Q(r2['delta']))))},'strict nominal'),
      ('pure-equals-old-nominal',k,{'pure':str(OLD[k['key']][0])},'strict nominal'),
      ('seventh-moment-recycled',r3,{'m':'7'},'Holder order'),('fractional-moment',r2,{'m':'21/2'},'Holder order'),
      ('tiny-Poisson-shift',k,{'D':'1'},'payment'),('undersized-epsilon',r3,{'eps':'1/10000000000000000000000000'},'payment'),
      ('kappa-above-entropy-cap',k,{'kappa':'99/100'},'residual angle'),('kappa-below-real-rho',k,{'kappa':'1/100'},'residual angle'),
      ('kernel-upper-too-small',k,{'upper':'1'},'kernel upper bound'),('invalid-private-packing',k,{'b':'100'},'private kernel tail'),
      ('invalid-long-packing',k,{'B':'100'},'private kernel tail'),('mismatched-support',k,{'d':str(Q(k['d'])-1)},'matched profile requirement'),
      ('unmatched-mixture',k,{'mixZ':'1'},'matched profile requirement'),('scalar-quadratic-too-large',k,{'gamma':'2'},'tail knots'),
      ('insufficient-scalar-penalty',k,{'C':k['gamma']},'anchor scalar large'),('missing-DC-cancellation',k,{'c':'1/1000'},'matched all-frequency'),
      ('outer-scalar-cut',r2,{'c':'1'},'cut range'),('outer-positive-tail',r3,{'gamma':'9'},'large-score curvature'),
      ('outer-no-cancellation',r15,{'c':'1/1000000'},'frequency enclosure')]
    passed=[]
    for label,base,change,reason in cases:
        bad=dict(base,**change);need(bad!=base,'inactive perturbation '+label)
        try:cert(bad)
        except Rejected as exc:
            need(reason in str(exc),'unexpected rejection '+label+' '+str(exc))
            passed.append(label+':'+reason)
        else:raise Rejected('accepted perturbation '+label)
    return passed
def point(row,om):
    H,p,g,C,c,d,L,a,b,A,B,upper=map(Q,[row[k] for k in 'H p gamma C c d L a b A B upper'.split()])
    P=Profile((d,a,b),Q(row['mixZ']));P2=Profile((L,A,B),Q(row['mixW']))
    z=P.mass if not om else P.transform(om,0)
    w=P2.mass if not om else P2.transform(om,0)
    cc=Q(1);rem=Q(1);v=rd(H,H*H+om*om)
    for j in range(1,17):
        cc*=2*H if j==1 else rd(j-1-2*H,j);rem-=cc
        v+=rd(cc*(j-H),(j-H)**2+om**2)
    K=Box(v,min(upper,v+rd(rem,17-H)))
    r=rd(cosine(H),Box(hyperbolic(PI.lo*om).lo,hyperbolic(PI.hi*om).hi))
    Bp=1+r
    return d*K*Bp*(1-p*Bp)+g*z.sq()-C*(z-c*w*Bp).sq()
def ablate(row):
    unmix=dict(row,mixZ='0',mixW='0')
    try: ans=cert(unmix)
    except Rejected as exc:
        for i in range(201):
            om=Q(i,1000);v=point(unmix,om)
            if v.hi<0:return {'unmixed':'V4_PROVABLY_NEGATIVE','omega':str(om),'upper_ceil_1e12':-fmt(-v.hi)}
        return {'unmixed':'NOT_CERTIFIED','gate':str(exc)}
    return {'unmixed':'PASS_SAME_RECORD','frequency_min_floor':ans['frequency_min_floor']}
def main():
    source=Path(__file__).read_text()
    tree=ast.parse(source)
    need(not any(isinstance(n,(ast.Div,ast.Assert)) or (isinstance(n,ast.Constant) and type(n.value).__name__ in ('float','complex')) or
         (isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in ('float','complex','eval','exec','pow')) for n in ast.walk(tree)),'no inexact literals, constructors, asserts, or true division')
    rows=loadcert()
    results=[cert(x) for x in rows]
    diag=[ablate(x) for x in rows]
    bad=controls(rows)
    output={'job_id':JOB,'status':'PASS_6_OF_6_SOURCE_RELATIVE','rows':results,'fixed_parameter_ablation':dict(zip(ORDER,diag)),'negative_controls':bad,'verifier_arithmetic':'Fraction_int_only','report_scale':10**12}
    text=json.dumps(output,indent=2,sort_keys=True)+'\n'
    if sys.argv[1:]==['--emit-result']:
        sys.stdout.write(text);return
    need(not sys.argv[1:],'unknown option')
    need(Path(__file__).with_name('RESULT.json').read_text()==text,'RESULT.json differs from recomputation')
    for r,a in zip(results,diag):
        print(r['key'],'nominal='+r['nominal'],'pure='+r['pure'],'old_nominal='+r['old_nominal'],'m='+str(r['holder']),'no_cosine='+a['unmixed'])
    print('NEGATIVE_CONTROLS='+str(len(bad))+'/'+str(len(bad)))
    print('REAL_FREQ_BOTH_SIGNS=PASS V1-V6=PASS II.5-II.6=PASS SIX_STRICT_NOMINAL_AND_PURE=PASS')
    print('FRACTION_INT_ONLY; AST_ASSERT=0 AST_FLOAT=0 AST_DIV=0')
    print('RESULT_SHA256='+sha256(text.encode()).hexdigest())
if __name__=='__main__':
    try:main()
    except (ValueError,TypeError,ArithmeticError,KeyError,OSError) as e:
        print('REJECTED:',e,file=sys.stderr);sys.exit(1)
