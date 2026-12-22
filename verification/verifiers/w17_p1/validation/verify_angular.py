#!/usr/bin/env python3
"""One-dimensional rational certificate for a ceiling of this OU moment method."""
from fractions import Fraction as Q
from math import comb, lcm

import json
from pathlib import Path
import sys

def check(cond, msg):
    if not cond:
        raise ValueError(msg)


def plus(*terms):
    a = [0]*max(map(len,terms))
    for z in terms:
        for j,b in enumerate(z):
            a[j] += b
    return a


def scale(z,a):
    return [z*t for t in a]


def prod(a,b):
    s = [0]*(len(a)+len(b)-1)
    for i,z in enumerate(a):
        if z:
            for j,t in enumerate(b):
                if t:
                    s[i+j] += z*t
    return s


def deriv(a):
    return [i*t for i,t in enumerate(a) if i]


def power(a,n):
    p = [1]
    for _ in range(n):
        p = prod(p,a)
    return p


def bernstein(a):
    n = len(a)-1
    c = [Q(t,comb(n,j)) for j,t in enumerate(a)]
    common = lcm(*(t.denominator for t in c))
    m = [int(t*common) for t in c]
    return [sum(comb(i,j)*m[j] for j in range(i+1)) for i in range(n+1)]


def halves(c):
    # de Casteljau at the midpoint, separately scaled by 2^degree.
    left, right = [], []
    while c:
        left.append(c[0] << (len(c)-1))
        right.append(c[-1] << (len(c)-1))
        c = [a+b for a,b in zip(c,c[1:])]
    return left, right[::-1]


def cover(box, depth=0):
    a,b,c,dis = box
    if min(a) >= 0 and min(c) >= 0 and (min(b) >= 0 or min(dis) >= 0):
        return 1,depth
    check(depth < 18, "unresolved interval")
    sub = list(zip(*(halves(row) for row in box)))
    l,h = cover(sub[0],depth+1)
    r,j = cover(sub[1],depth+1)
    return l+r,max(h,j)


def signed_to_unit(p):
    return plus(*(scale(c, power([-1, 2],i)) for i,c in enumerate(p)))


def positive(coeff, depth=0):
    if min(coeff)>0:
        return 1
    check(depth<18,"sign not proved")
    return sum(positive(z,depth+1) for z in halves(coeff))


def symavg(p):
    # Symmetrize in t and average from 0 to a. The output variable is a^2.
    return [Q(p[j],j+1) for j in range(0,len(p),2)]


def in_square(p):
    return [u for a in p for u in (a,0)][:-1]


def verify(path):
    d=json.loads(path.read_text())
    bound=Q(d["g"])
    q=1/(2*(1-bound))
    v=q/2
    k=10-14*bound
    D=Q(d["D"])
    check(1<k<2 and 0<v<1 and D>0,"exponents")
    check(k*v/2==Q(7,4)-q,"rate")
    B=(1-v)*D
    C=B*D/2
    w,p1,p2,p3,p4=[[Q(z,d["scale"]) for z in row] for row in d["rows"]]
    count=positive(bernstein(w))
    # h is a function of z=t^2, not t.
    h=scale(Q(1,4),prod([1,-1],plus(*(scale(x,power([1,-1],j)) for j,x in enumerate(w)))))
    G=plus(scale(3*k*(k-1),h),prod([2,-6*(2*k-3)],deriv(h)),
           prod([0,4,12],deriv(deriv(h))))
    J=plus(scale(2*k,h),prod([0,-4],deriv(h)))
    r=[Q(1,2),Q(1,2)]
    s=[Q(1,2),Q(-1,2)]
    def diff(p,e):
        return plus(scale(e,p),prod([1,-1],deriv(p)))
    d3=diff(p3,k-1)
    d4=diff(p4,k-2)
    for z in [scale(-1,diff(p1,k-2)),scale(-1,diff(p2,k-2)),d3,d4]:
        count+=positive(bernstein(signed_to_unit(z)))
    a=symavg(scale(-1,plus(in_square(G),p2,p4,prod(r,d4))))
    b=symavg(plus(scale(B,in_square(J)),scale(-2,prod(s,p1)),prod(r,p2),
                  scale(-1,plus(p3,prod(r,d3))),prod(r,p4)))
    c=symavg(plus(scale(-C,in_square(h)),scale(2,prod(prod(r,s),p1)),prod(r,p3)))
    disc=plus(scale(4,prod(a,c)),scale(-1,prod(b,b)))
    leaves,depth=cover(tuple(map(bernstein,(a,b,c,disc))))
    print("q",q,"v",v,"k",k,"D",D,"g ceiling",bound)
    print("rate",k*v/2,"B",B,"C",C)
    print("positive kernel/monotonicity leaves",count)
    print("quadratic leaves",leaves,"maximum depth",depth,"maximum degree",len(disc)-1)
    print("PASS averaged quadratic for every angular width and every nonnegative scale")


if __name__=="__main__":
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("ceiling.json"))
