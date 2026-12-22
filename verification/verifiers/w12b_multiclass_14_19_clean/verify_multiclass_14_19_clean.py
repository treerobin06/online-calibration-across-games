#!/usr/bin/env python3
"""Exact, finite regression/certificate checks; analytic theorems are in the proof."""
import ast
import hashlib
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
PIN = "bde4c981d2a821ac428eb3ead6a12c809ac872ca0b7da5310684a910b1ce9995"
HALF = Q(1, 2)
LO, HI = Q(442060315901415, 10**15), Q(442060315901416, 10**15)


def need(ok, label):
    if not ok:
        raise RuntimeError(label)


def source_gate(src):
    allowed = {"ast", "hashlib", "fractions", "itertools", "pathlib"}
    denied = {"float", "complex", "math", "numpy", "__import__", "eval", "exec", "compile"}
    for node in ast.walk(ast.parse(src)):
        need(not isinstance(node, ast.Assert), "AST assertion")
        if isinstance(node, ast.Constant):
            need(type(node.value).__name__ not in {"float", "complex"}, "AST inexact literal")
        if isinstance(node, ast.Name):
            need(node.id not in denied, "AST forbidden symbol")
        if isinstance(node, ast.Attribute):
            need(node.attr not in denied, "AST forbidden attribute")
        if isinstance(node, ast.Import):
            need(all(n.name in allowed for n in node.names), "AST forbidden import")
        if isinstance(node, ast.ImportFrom):
            need(node.module in allowed, "AST forbidden import")


def references(pin=PIN):
    raw = (HERE / "INPUTS.sha256").read_bytes()
    need(hashlib.sha256(raw).hexdigest() == pin, "manifest pin")
    rows = [r.split("  ") for r in raw.decode().splitlines()]
    need(len({name for _, name in rows}) == len(rows) == 6, "reference count")
    for expected, name in rows:
        need(hashlib.sha256((HERE / name).read_bytes()).hexdigest() == expected, "reference bytes: " + name)


def budget(n, subtract=Q(3, 2)):
    need(type(n) is int and n >= 2, "budget domain")
    cj = Q(1)
    for j in range(n-1):
        cj *= Q(2*j+1, 2*j+2)
    return (2*n-1)*cj-subtract


def heat(max_n=400, subtract=Q(3, 2), bound=Q(4, 3)):
    cj, choose = Q(1), 1
    for n in range(2, max_n+1):
        j = n-1
        choose = choose*(2*j)*(2*j-1)//(j*j)
        cj *= Q(2*j-1, 2*j)
        need(cj == Q(choose, 4**j) and (3*j+1)*cj*cj <= 1, "binomial induction")
        need((3*j+1)*(2*j+2)**2-(3*j+4)*(2*j+1)**2 == j, "induction slack")
        p = (2*n-1)*cj-subtract
        need((p == 0) == (n == 2) and p >= 0, "initial heat budget")
        need(p*p < bound*n and 3*(2*n-1)**2-4*n*(3*n-2) == 3-4*n, "heat square bound")


def atan_interval(x, n=22):
    need(0 < x < 1 and n % 2 == 0, "arctangent domain")
    s = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
    return s, s+x**(2*n+1)/(2*n+1)


def outward(lo, hi, den):
    return Q((lo*den).__floor__(), den), Q((hi*den).__ceil__(), den)


def pi_interval(sign=-1):
    a, b = atan_interval(Q(1, 5)), atan_interval(Q(1, 239))
    t = Q(1, 5)
    t = 2*t/(1-t*t)
    t = 2*t/(1-t*t)
    need((t-Q(1,239))/(1+t*Q(1,239)) == 1, "Machin tangent")
    pl, ph = outward(16*a[0]+sign*4*b[1], 16*a[1]+sign*4*b[0], 10**30)
    need(Q(314159,100000) < pl < ph < Q(314160,100000) and ph-pl < Q(1,10**28), "Machin enclosure")
    return pl, ph


def cosine(x, n=19):
    need(0 < x and x*x < 2 and n % 2 == 1, "cosine decreasing terms")
    term = Q(1)
    s = term
    for j in range(1, n+1):
        term *= -x*x/((2*j-1)*(2*j))
        s += term
    return s, s-term*x*x/((2*n+1)*(2*n+2))


def residual(s, pi):
    pl, ph = pi
    r = s/(2+s)
    return outward(cosine(ph*s)[0]-r, cosine(pl*s)[1]-r, 10**19)


def root(lo=LO, hi=HI):
    need(0 < lo < hi < HALF, "root order")
    pi = pi_interval()
    left, right = residual(lo, pi), residual(hi, pi)
    need(0 < left[0] <= left[1] and right[0] <= right[1] < 0, "root opposite signs")
    need(5*lo-2 > 0, "crossover")
    return left, right


# Polynomials in s represented by coefficients from lowest degree to highest.
def times(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i+j] += ai*bj
    return out


def curve(top=(3,-1), cap=Q(0)):
    # D=1-(1-s)^2=s(2-s). In phi' the arcsine derivative
    # s/sqrt(D) equals sqrt(s/(2-s)) by equality of squares and positivity.
    den = [0,2,-1]
    sq = times([1,-1], [1,-1])
    need([1-sq[0],-sq[1],-sq[2]] == den == times([0,1], [2,-1]), "radical identity")
    # Independent symbolic calculation: F=1/2+asin(1-s)/pi, B=1/(pi sqrt(D)).
    # F'=-B, B'=-(1-s)*B/D, phi=sF/2 and psi=sB-F.
    # Coefficient lists in the basis (F,B); the d/dq chain adds -s^2.
    chain_F = times([HALF], [0,0,-1])
    chain_B = times([0,-HALF], [0,0,-1])
    need(chain_F == times([-1],[0,0,HALF]) and
         chain_B == times([0,1],[0,0,HALF]), "phi chain derivative")
    # d(psi)/ds=2B-s(1-s)B/D; clear D and cancel s to get (3-s).
    numer = [x-y for x,y in zip([2*x for x in den],times([0,1],[1,-1]))]
    need(numer == times([0,1],list(top)), "psi chain derivative")
    # Derivative of sqrt(s/(2-s)): after clearing sqrt(s)(2-s)^(3/2)
    # the coefficient is ((2-s)+s)/2 = 1. The negative arcsine adds 2-s.
    p = [Q(2,2),Q(-1+1,2)]
    need([p[0]+2,p[1]-1] == list(top), "psi derivative numerator")
    need(top[0]+min(0,top[1]) > 0, "positive derivative entire unit interval")
    pl, ph = pi_interval()
    need(1/ph-HALF <= 1/pl-HALF < cap <= 0, "psi endpoint sign")
    need(1/(1+HALF*HALF) == Q(4,5), "curve endpoint")


def lift(g=HALF, rho=Q(1,4), log_coeff=7, requested=Q(14,19)):
    lam = (3-g-rho)/(5-2*g-2*rho)
    d, c = 2*lam-1, 2-2*lam
    need((lam,d,c) == (Q(9,14),Q(2,7),Q(5,7)), "row exponents")
    need(0 < d < 1-lam and c-d < lam and (1+d)/2 == lam == g+(rho-1)*d+(1-g)*c, "row balances")
    for k in range(3,501):
        a = (1-lam)*(k-2)
        step, logpow = Q(5,5*k+4), Q(log_coeff,5*k+4)
        u = Q(5*k-1,5*k+4)
        need(1-step == lam+a*step == u and logpow == HALF-a*logpow, "both mesh powers")
        need(u == 1-1/(k+Q(4,5)), "heat lift")
        ulo, uhi = [(3*k-1+s)/(3*k+2+s) for s in (LO,HI)]
        need(u < ulo < uhi and ulo-u == (5*LO-2)/((3*k+2+LO)*(5*k+4)), "strict Gaussian comparison")
        if k == 3:
            need(u == requested, "requested ternary exponent")


def mesh(m, k, delete_zero=False):
    # Count all feasible integer floor rows; each is itself attainable.
    counts = [1]*(m+1)
    for _ in range(k-2):
        counts = [sum(counts[:j+1]) for j in range(m+1)]
    b = counts[m]
    side = m if delete_zero else m+1
    need(b <= side**(k-2), "row count")
    return b


def rank(i, n, shift=1):
    a, x = (n+3)//4, i//4+shift
    need(1 <= x <= a and 0 <= i < n, "residue rank")
    return x


def board_step(marks, x, sign, strict=True):
    erased = [j for j,(s,_) in marks.items()
              if (j == x and strict) or (s == 1 and j > x) or (s == -1 and j < x)]
    for j in erased:
        del marks[j]
    return len(erased)


def board_word(n, word, signs, boundary=True, eta_zero=True, bad_equal=False):
    need(len(word) == len(signs), "word length")
    marks, hist, multi, overwrites = {}, [], 0, 0
    if n == 2:
        need(eta_zero and budget(n) == 0, "boundary-only zero eta")
    for t,(x,s) in enumerate(zip(word,signs)):
        if n == 1:
            s = 1
        elif boundary and x in (1,n):
            s = -1 if x == 1 else 1
        need(1 <= x <= n and s in (-1,1), "board alphabet")
        occupied = x in marks
        kills = board_step(marks,x,s,not bad_equal)
        need(x not in marks, "strict equality erasure")
        marks[x] = s,t
        hist.append((x,s))
        # Independent backward suffix oracle (no erasure updates).
        lo,hi = n+1,0
        live = {}
        for j in reversed(range(t+1)):
            y,sg = hist[j]
            if (sg == 1 and y < lo) or (sg == -1 and y > hi):
                live[y] = (sg,j)
            lo,hi = min(lo,y),max(hi,y)
        need(live == marks, "strict suffix oracle")
        if n <= 2:
            need(len(marks) <= 1, "singleton/boundary bound")
        if len(marks) > 1:
            need(max((j for j,(sg,_) in marks.items() if sg==1),default=0)
                 < min((j for j,(sg,_) in marks.items() if sg==-1),default=n+1), "separating cut")
        multi += kills >= 2
        overwrites += occupied
    return multi, overwrites


def integer_boards():
    words = prefixes = multi = hits = 0
    for n in (1,2,3,4):
        for w in product(range(1,n+1), repeat=4):
            for ss in product((-1,1),repeat=4):
                a,b = board_word(n,w,ss)
                words += 1; prefixes += len(w); multi += a; hits += b
    a,b = board_word(7,(2,3,4,5,6,1), (1,1,1,1,1,-1))
    multi += a; hits += b; words += 1; prefixes += 6
    need(multi > 0 and hits > 0, "erasure branches")
    for n in range(1,65):
        ranks = [rank(i,n) for i in range(n)]
        need(max(ranks) == (n+3)//4 and min(ranks)==1, "rank coverage")
    return words,prefixes,multi,hits


def fallback(n=12, v=1, A=3, B=3):
    # eta^2 = 2P0/(ABv); the trivial Av bound outside the stated
    # regime is invoked for symmetric prices, not arbitrary signs at B>A.
    p = budget(n)
    need(A == B and 8*p*max(A,B)**2 > A*B*v, "symmetric off-regime branch")
    need((A*v)**2 < 8*p*v*A*A, "off-regime squared bound")


def order_obstruction(x=(0,1), y=(1,0)):
    le = lambda a,b: all(i<=j for i,j in zip(a,b))
    need(not le(x,y) and not le(y,x), "product-order incomparability")


def select(eligible, honor=True):
    decision = min(eligible) if eligible and honor else None
    need(not eligible or decision is not None, "correction priority")
    return decision


def row_sim(n0, N, C, xs):
    # Integer units 1/(4N), inclusive endpoints. Signs purposely independent of
    # heat calculations: test the universal strict-survival charging implication.
    units = 4*N
    counts, balances, prices, boards, charged = {}, {}, {}, {}, {}
    corrections = crossed = competing = paid = leaf = multi = singleton = 0
    for xt in xs:
        need(0 <= xt <= units, "scalar input")
        eligible = [a for a in balances if a[2] and a[2]*balances[a] > units and a[2]*(xt-prices[a]) < 0]
        picked = select(eligible)
        if picked is not None:
            old = balances[picked]
            balances[picked] += xt-prices[picked]
            need(0 <= picked[2]*balances[picked] < picked[2]*old, "signed correction descent")
            if picked[2]*balances[picked] <= units:
                charged.pop(picked,None)
            corrections += 1; competing += len(eligible) > 1
        else:
            n = n0
            while True:
                i = min(n-1, xt*n//units)
                if n == N or counts.get((n,i),0) < C:
                    break
                n *= 2
            if n == N:
                s = 0
                px = (2*i+1)*units//(2*n)
                leaf += 1
            else:
                k = counts.get((n,i),0)+1
                counts[n,i] = k
                b = n,i%4,k
                marks = boards.setdefault(b,{})
                x = rank(i,n)
                alphabet = (n+3)//4
                singleton += alphabet == 1
                s = (1 if (i+k)%5 else -1) if alphabet > 1 else 1
                if alphabet > 1 and x in (1,alphabet):
                    s = -1 if x == 1 else 1
                kills = board_step(marks,x,s)
                multi += kills >= 2
                marks[x] = s,k
                px = max(0,(2*i-1)*units//(2*n)) if s == 1 else min(units,(2*i+3)*units//(2*n))
                need(0 <= s*(xt-px) <= 2*units//n, "signed placement range")
                a = (n,i,s)
                old = s*balances.get(a,0)
                if old+s*(xt-px)>units:
                    if old <= units:
                        crossed += 1
                        charged[a] = []
                    charged[a].append((b,x,s,k))
                paid += 1
            a = (n,i,s)
            prices[a] = px
            balances[a] = balances.get(a,0)+xt-px
        for a, receipts in charged.items():
            need(a[2]*balances[a] > units and all(boards[b].get(x)==(s,k) for b,x,s,k in receipts), "charged strict survivor")
    return (corrections,crossed,competing,paid,leaf,multi,singleton)


def row_suite():
    total = [0]*7
    for n0,N,C in ((2,8,24),(4,16,40),(8,32,64),(16,64,100)):
        for seed in (1,17,31):
            u = 4*N
            a = seed
            xs = []
            for t in range(64):
                a = (1103515245*a+12345) % (2**31)
                x = a%(u+1)
                xs.extend([x]*(10+a%41))
                xs.extend((u,0))
            got = row_sim(n0,N,C,xs)
            total = [a+b for a,b in zip(total,got)]
    need(all(total[j] > 0 for j in (0,1,2,3,4,6)), "row stress coverage")
    return total


def simplex(pt):
    need(all(x >= 0 for x in pt) and sum(pt) <= 1, "closed simplex")


def quadrant(j=1, first=HALF, m_offset=0):
    need(isinstance(j,int) and j>=1, "integer reciprocal family")
    h = Q(1,8*j)
    p = HALF,Q(1,4)
    q, qp = (p[0]+h,p[1]+h),(p[0]-first,p[1]-h)
    for pt in (p,q,qp):
        simplex(pt)
    m = 2/h**2+m_offset
    r = 2*(2/h-1)
    need(m.denominator == r.denominator == 1, "integer placement and correction counts")
    start = m*h
    # Monotone coordinates: check the last pre-update, hence every earlier guard.
    need(start-(r-1)*first > 1 and start-(r-1)*h > 1, "quadrant guarded updates")
    end = start-r*first,start-r*h
    need(end == (1,2/h-4+2*h), "quadrant residual")
    if j == 1:
        z = [Q(0),Q(0)]
        for _ in range(int(m)):
            z = [s+x-y for s,x,y in zip(z,q,p)]
        for _ in range(int(r)):
            need(min(z)>1, "quadrant replay guard")
            z = [s+x-y for s,x,y in zip(z,qp,p)]
        need(tuple(z)==end==(1,Q(49,4)), "quadrant exact replay")
    return end


def guard(k, h, M, transverse=Q(1)):
    dot = k*(transverse**2+h*h)-h*M
    ns = (k*transverse)**2+(M-k*h)**2
    return dot <= 0 and dot*dot >= h*h*ns


def direction(target=Q(127693,128000), projection=Q(64,65), pretend_second=False):
    h, M = Q(1,8), Q(100)
    need(guard(0,h,M) and guard(1,h,M) == pretend_second, "enforced discrete guard")
    a = 1+h*h
    for k in range(1,1001):
        d = k*a-h*M
        need(d+h*(M-k*h) == k > 0 and not guard(k,h,M), "strict gap at positive k")
    need(-h*M+a == -Q(735,64), "enforced dot")
    ns = 1+(M-h)**2
    need(ns == Q(638465,64) and ns/M**2 == target, "enforced norm ratio")
    ks = h*M/a
    need(ks==Q(160,13) and ks.denominator!=1 and (ks**2+(M-ks*h)**2)/M**2 == projection < target, "line projection")
    simplex((HALF,Q(5,16))); simplex((0,Q(3,16)))
    need(800*Q(1,16)==M/2 and guard(0,h/2,M/2,HALF) and not guard(1,h/2,M/2,HALF), "feasible scaled guard")
    return target,projection


def solve_dirichlet(N, left, right, cost):
    # Thomas elimination for 2u_i-u_{i-1}-u_{i+1}=2*cost.
    d = [Q(2)]*(N-1)
    rhs = [2*Q(cost)]*(N-1)
    rhs[0] += left
    rhs[-1] += right
    for j in range(1,N-1):
        rhs[j] += rhs[j-1]/d[j-1]
        d[j] -= 1/d[j-1]
    out = [Q(0)]*(N+1)
    out[0],out[N] = Q(left),Q(right)
    for j in reversed(range(1,N)):
        out[j] = (rhs[j-1]+(out[j+1] if j<N-1 else 0))/d[j-1]
    return out


def walk(N, factor=4):
    need(N>=2 and N%2 == 0, "walk even length")
    e = solve_dirichlet(N,0,0,1)
    need(e[N//2] == Q(N*N,factor), "exit-time start")
    for x in range(1,N):
        need(2*e[x] == 2+e[x-1]+e[x+1] and e[x]==x*(N-x), "exit-time recurrence")
        def prob(n):
            return solve_dirichlet(n,0,1,0)[1] if n>=2 else Q(1)
        a,b = HALF*prob(N-x),HALF*prob(x)
        need(a==Q(1,2*(N-x)) and b==Q(1,2*x) and a*b>=Q(1,N*N), "directional walk score")
    # Exact truncated means from the finite-horizon dynamic program.
    t = [Q(0)]*(N+1)
    for _ in range(N*N):
        t = [Q(0)]+[1+HALF*(t[x-1]+t[x+1]) for x in range(1,N)]+[Q(0)]
    need(0 < t[N//2] <= e[N//2], "finite horizon mean")


def laplace(factor=HALF):
    # x=exp(-t); integrating c*exp(-j*y) over [t,infty) gives (c/j)*x^j.
    for x in [Q(1,2**j) for j in range(17)]:
        A = B = HALF*x
        J = (HALF**2/2)*x*x
        need(J == factor*A*B, "Laplace admissible insertion")
    # For p=3/2, square to compare without fractional powers; ratio -> infinity.
    for C in (1,10,10**6):
        x = Q(1,2*C)
        ab = (HALF*x)**2
        need((ab/2)**2 > C*C*ab**3, "fixed-constant failure")


def negative_controls():
    controls = [
        ("manifest",lambda:references("0"*64)),
        ("inexact literal",lambda:source_gate("x=0.125")),
        ("import",lambda:source_gate("import numpy")),
        ("assertion",lambda:source_gate("assert True")),
        ("forbidden conversion",lambda:source_gate("x=float(1)")),
        ("P0 intercept",lambda:heat(4,Q(1))),
        ("P0 strict square",lambda:heat(200,bound=Q(1,2))),
        ("alphabet domain",lambda:budget(1)),
        ("Machin sign",lambda:pi_interval(1)),
        ("interval parity",lambda:cosine(Q(1),12)),
        ("root signs",lambda:root(HI, HI+Q(1,10**15))),
        ("derivative coefficient",lambda:curve((2,-1))),
        ("endpoint cap",lambda:curve(cap=-Q(1,4))),
        ("row parameters",lambda:lift(rho=Q(1,5))),
        ("log exponent",lambda:lift(log_coeff=6)),
        ("stale ternary value",lambda:lift(requested=Q(17,23))),
        ("zero row omission",lambda:mesh(4,3,True)),
        ("rank offset",lambda:rank(0,4,0)),
        ("equal overwrite",lambda:board_word(4,[2,2],[1,-1],bad_equal=True)),
        ("inverted endpoint signs",lambda:board_word(2,[1,2],[1,-1],boundary=False)),
        ("eta zero branch",lambda:board_word(2,[1],[1],eta_zero=False)),
        ("asymmetric trivial fallback",lambda:fallback(B=4)),
        ("ordered witness",lambda:order_obstruction((0,0),(1,0))),
        ("misprioritized placement",lambda:select([(8,4,1)],False)),
        ("infeasible quadrant",lambda:quadrant(first=Q(1))),
        ("placement count",lambda:quadrant(m_offset=1)),
        ("second guard step",lambda:direction(pretend_second=True)),
        ("guard residual",lambda:direction(target=Q(64,65))),
        ("continuous minimum",lambda:direction(projection=Q(1))),
        ("exit-time scale",lambda:walk(6,2)),
        ("insertion coefficient",lambda:laplace(factor=Q(1))),
    ]
    for name,fn in controls:
        try:
            fn()
        except RuntimeError as exc:
            print("REJECT", name, ":", exc)
        else:
            raise RuntimeError("negative control accepted: "+name)
    return len(controls)


def main():
    source_gate(Path(__file__).read_text())
    references(); heat(); left,right=root(); curve(); lift()
    for m in (1,2,4,8,16):
        for k in range(3,17):
            mesh(m,k)
    fallback(); order_obstruction()
    bstats = integer_boards()
    rstats = row_suite()
    for j in range(1,65):
        quadrant(j)
    ratios = direction()
    for N in (2,4,6,8,10,20):
        walk(N)
    laplace()
    controls = negative_controls()
    print("inputs=7; exact AST gate; P0 n=2..400; lift and strict comparison K=3..500")
    print("root residual enclosures at lower/upper endpoints:", *(tuple(map(str,p)) for p in (left,right)))
    print("integer boards (words,prefixes,multiple erasures,occupied rewrites):",bstats)
    print("row stress (corrections,crossings,competing corrections,internal placements,leaf placements,multiple board erasures,singleton placements):",rstats)
    print("quadrant=128 placements,30 guarded updates,(1,49/4); guard/projection squared ratios:", *map(str,ratios))
    print("SRW N=2,4,6,8,10,20; Laplace J=(AB)/2; negative_controls="+str(controls))
    print("PASS finite exact certificates; analytic theorem scope: see proof")


if __name__ == "__main__":
    main()
