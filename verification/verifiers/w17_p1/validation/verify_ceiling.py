#!/usr/bin/env python3
"""One-dimensional rational certificate for a ceiling of this OU moment method."""
from fractions import Fraction as Q
from math import comb, lcm

k = Q(7, 5)
q = Q(625, 524)
D = Q(3, 2)
v = (3*q-Q(7, 2))/(2-k)
u = q-2*v
B = (1-v)*D-u
C = (u*(u-1)/v+(1-v)*D*D)/2
p = [100000000,3555757,34272508,-83653634,129128649,-100337143,32847114]
d = Q(33687341,10**8)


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


def verify():
    check(0 < v < 1 and u > 0 and B > 0 and C > 0 and d > 0, "signs")
    check(u+2*v == q and (u+k*v)/2 == Q(7,4)-q, "exponents")
    check(1-1/(2*q) == Q(363,625), "conversion")
    # Angular polynomials as functions of e=1-z. Derivatives h1 and h2 are in z.
    w = [Q(t,10**8) for t in p]
    check(min(bernstein(w)) > 0, "kernel positivity")
    h = [0]+scale(Q(1,4),w)
    h1 = scale(-1,deriv(h))
    h2 = deriv(deriv(h))
    z = [1,-1]
    G = plus(scale(3*k*(k-1),h),
             prod(plus([2],scale(-6*(2*k-3),z)),h1),
             scale(4,prod(prod(z,[4,-3]),h2)))
    J = plus(scale(2*k,h),scale(-4,prod(z,h1)))
    # Use r>=s and x=(s/r)^(1/5). Then e=4x^5/(1+x^5)^2.
    t = [0]*5+[1]
    U = plus([1],t)
    m = 2*len(w)+1
    def clear(poly):
        return plus(*(scale(val,prod(power(scale(4,t),i),power(U,m-2*i)))
                      for i,val in enumerate(poly)))
    # Uniform two-sided enclosure for U^(-2/5).
    lo = Q(757858283255,10**12)
    hi = lo+Q(1,10**12)
    check(4*lo**5 < 1 < 4*hi**5, "root")
    m0 = 17
    y = scale(Q(1,2),plus([1],scale(-1,t)))
    coeff = Q(1)
    series = [0]
    for i in range(m0):
        series = plus(series,scale(coeff,power(y,i)))
        coeff *= (Q(2,5)+i)/(i+1)
    below = scale(lo,series)
    above = scale(hi,plus(series,[Q(2,1 << m0)]))
    # Check A*x0^2+B0*x0+C0 for every x0>=0 after multiplying by U^m.
    a = scale(-1,clear(G))
    b = plus(scale(B,clear(J)),scale(-d,prod(prod(power(U,m),[1,0,1]),above)))
    c = plus(scale(-C,clear(h)),scale(d,prod(prod(power(U,m-1),plus([0,0,1],t)),below)))
    disc = plus(scale(4,prod(a,c)),scale(-1,prod(b,b)))
    count,depth = cover(tuple(map(bernstein,(a,b,c,disc))))
    print("q",q,"power",(u+k*v)/2,"g ceiling",1-1/(2*q))
    print("u",u,"v",v,"B",B,"C",C)
    print("intervals",count,"maximum depth",depth,"maximum degree",len(disc)-1)
    print("PASS nonnegative quadratic on the unbounded scale axis")


if __name__ == "__main__":
    verify()
