#!/usr/bin/env python3
"""Exact read-only certificate. No files, randomness or floating arithmetic."""
import sys
sys.dont_write_bytecode = True
from fractions import Fraction as Q


class VerifyError(Exception):
    pass


def need(ok, why):
    if not ok:
        raise VerifyError(why)


def rat(x):
    need(type(x) in (int, Q), "non-rational input")
    return Q(x)


G, U, T = Q(605432, 10**6), Q(70273, 100000), Q(198691, 50000)
SCALE = 10**12


def logs(x):
    x = rat(x)
    need(x > 0, "log domain")
    z = (x-1)/(x+1)
    n = 32
    v = sum(2*z**(2*j+1)/(2*j+1) for j in range(n))
    e = 2*abs(z)**(2*n+1)/((2*n+1)*(1-z*z))
    return v-e, v+e


def bounds(g, u, t):
    g, u, t = map(rat, (g, u, t))
    need(Q(3, 5) < g < Q(2, 3), "target domain")
    need(Q(1, 2) < u < 1 and t > 0, "tangent domain")
    p = 1/g-1
    need(0 < p < 1, "coefficient weights")
    a, b = logs(2*u), logs(2*(1-u))
    h, d = logs(p+1/(2*t)), logs(4*u*(1-u))
    c = 1/(2*p*t+1)
    slope = tuple(p*a[j]+(1-p)*b[j]-c/t for j in (0, 1))
    intercept = tuple(h[j]-d[1-j]/2+c for j in (0, 1))
    return slope, intercept


def verify(g=G, u=U, t=T):
    s, i = bounds(g, u, t)
    need(s[0] > 0, "slope")
    need(i[0] > 0, "intercept")
    return s, i


def transfer(k, beta):
    k, beta = map(rat, (k, beta))
    need(k > 0, "k domain")
    q = beta-1/(2*k)
    need((q >= 0) == (2*k*beta >= 1), "transfer equivalence")
    if q < 0:
        return Q(1), "trivial"
    need(1+q > 0, "reciprocal domain")
    return 1/(1+q), "transfer"


def reject(fn, why, *args):
    try:
        fn(*args)
    except VerifyError as e:
        need(str(e) == why, "wrong rejection: "+str(e))
    else:
        raise VerifyError("accepted bad input: "+why)
    print("REJECT", fn.__name__, *args, why)


def main():
    s, i = verify()
    p = 1/G-1
    need(Q(1, 2) < p < 1, "threshold inversion")
    need(1/(1+p) == G and Q(2, 3) > G > Q(3, 5), "strict thresholds")
    need(s[0]*SCALE > 16946 and i[0]*SCALE > 100158, "claimed margins")
    print("PASS p", p, "u", U, "tangent", T)
    print("PASS slope > 16946/10^12; intercept > 100158/10^12")
    # Symbolic trivial-beta implication: q=beta-delta, delta>0 for k>0;
    # at its excluded supremum q=1/2 the decreasing reciprocal equals 2/3.
    need(1/(1+Q(1, 2)) == Q(2, 3), "trivial endpoint")
    for k, beta, want in (
        (2,Q(1,2),(Q(4,5),"transfer")), (1,Q(1,2),(Q(1),"transfer")),
        (Q(2,3),Q(3,5),(Q(1),"trivial")), (Q(1,3),Q(1,2),(Q(1),"trivial")),
        (Q(1,4),Q(1,2),(Q(1),"trivial"))):
        need(transfer(k,beta) == want, "transfer cases")
    print("PASS domain, strict 2/3 > g > 3/5, five transfer cases")
    # Check tightening and drift actually violate signs, not just a weak
    # lower enclosure: upper bounds prove negativity in each case.
    tighter = Q(605433,10**6)
    for g,t,j in ((tighter,T,0),(G,Q(397381,100000),0),(G,Q(397383,100000),1)):
        v = bounds(g,U,t)[j][1]
        need(v < 0, "genuine negative gap")
        print("GAP",g,t,("slope","intercept")[j],"upper <", v*SCALE//1+1,"/10^12")
    # Stronger threshold fails this single-point test even with a new tangent.
    ss, ii = bounds(tighter,U,T)
    need(ss[1]*T+ii[1] < 0, "tighter point not excluded")
    print("GAP tighter D(T,p) upper <", (ss[1]*T+ii[1])*SCALE//1+1,"/10^12")
    cases = ((verify,"slope",tighter,U,T),
             (verify,"slope",G,U,Q(397381,100000)),
             (verify,"intercept",G,U,Q(397383,100000)),
             (verify,"target domain",Q(3,5),U,T), (verify,"tangent domain",G,Q(1,2),T),
             (verify,"tangent domain",G,U,0), (logs,"log domain",0),
             (transfer,"k domain",-1,Q(1,2)), (logs,"non-rational input","1.0"))
    for fn, why, *args in cases:
        reject(fn, why, *args)
    print("PASS",len(cases),"negative controls")


if __name__ == "__main__":
    main()
