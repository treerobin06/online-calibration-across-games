#!/usr/bin/env python3
"""Exact-arithmetic checks and certified lower-witness/upper-bound tables. No dependencies."""
import ast
import hashlib
import json
import sys
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import isqrt
from pathlib import Path

S = 10**30
K = 55

def demand(ok, msg):
    if not ok:
        raise ValueError(msg)

def ceildiv(a,b):
    return -(-a//b)

def enc(x):
    return x.numerator*S//x.denominator, ceildiv(x.numerator*S,x.denominator)

def mul(x,y):
    return (x[0]*y[0]//S, ceildiv(x[1]*y[1],S))

def add(x,y):
    return (x[0]+y[0],x[1]+y[1])

def root(x):
    a,b = isqrt(x[0]*S), isqrt(x[1]*S)
    return a,b+int(b*b < x[1]*S)

def powerdy(x,k):
    whole,tail=divmod(k,1<<K)
    a=enc(F(1))
    for _ in range(whole):
        a=mul(a,x)
    for j in reversed(range(K)):
        x=root(x)
        if tail & (1<<j):
            a=mul(a,x)
    return a

@lru_cache(None)
def powbox(x,q):
    demand(x>0 and q>=0,'power domain')
    k=(q.numerator<<K)//q.denominator
    l=ceildiv(q.numerator<<K,q.denominator)
    a,b=powerdy(enc(x),k),powerdy(enc(x),l)
    return (min(a[0],b[0]),max(a[1],b[1]))

def dec(v,up=False,k=9):
    w=ceildiv(v,10**(30-k)) if up else v//10**(30-k)
    return str(w//(10**k))+'.'+str(w%(10**k)).zfill(k)

def bounds(x):
    return [dec(x[0]),dec(x[1],True)]

def bench(q):
    unit=enc(F(1))
    c=powbox(F(1,4),q)
    d=powbox(F(3,32),q)
    costs={p:powbox(p*(1-p),q) for p in (F(1,4),F(1,2),F(3,4))}
    dp=[(0,0), unit, unit]
    rows=[]
    for n in range(3,31):
        opts=[dp[-1]]
        if n>=4:
            opts.append(add(add(unit,d),mul(enc(F(3,4)),c)))
        for i in range(1,n-1):
            j=n-1-i
            for p,cost in costs.items():
                opts.append(add(cost,add(mul(enc(p),dp[i]),mul(enc(1-p),dp[j]))))
        for i in range(2,n):
            for j in range(i,n//i+1):
                opts.append(mul(dp[i],dp[j]))
        best=tuple(max(t[k] for t in opts) for k in (0,1))
        dp.append(best)
        aff=add(unit,mul(enc(F(n-2)),c))
        direct_hi=min(aff[1],powbox(F(n),F(1,2))[1])
        imported_hi=powbox(F(n),F(436009,1000000))[1] if q>=F(243597,200000) else None
        demand(best[0]<=best[1]<=direct_hi,'ordering witness vs certified direct upper')
        demand(imported_hi is None or best[1]<=imported_hi,'reference comparison')
        rows.append({'n':n,'witness_lower':dec(best[0]),'best_restricted_witness_interval':bounds(best),
                     'optimal_affine_interval':bounds(aff),'ours_upper':dec(direct_hi,True),
                     'U34_upper':None if imported_hi is None else dec(imported_hi,True)})
    demand(dp[4][0]>dp[3][1],'four-letter overlapping tree must beat nested fair stumps')
    return rows

def local_check():
    ct=0
    for n in (3,4,5):
        states=[None]+[(i,j) for i in range(1,n+1) for j in range(i,n+1)]
        def val(s):
            return 0 if s is None else 4+sum(s[0]<=h<=s[1] for h in range(2,n))
        for ids in combinations_with_replacement(states,4):
            for x in range(1,n+1):
                a=sum(v is None or v[0]>x for v in ids)
                b=sum(v is None or v[1]<x for v in ids)
                diff=sum(val((x,x) if v is None else (min(x,v[0]),max(x,v[1])))-val(v) for v in ids)
                demand(diff>=a*b,'affine constraint q=1')
                ct+=1
    return ct

def geom(k):
    return F(1,3*2**abs(k))

@lru_cache(None)
def arm(m,ths):
    # ths lists integer internal caps; final free endpoint follows.
    ans=F(1,3*(1<<m))
    if ths:
        ans+=sum((geom(z-m)*arm(z,ths[1:]) for z in range(ths[0])),F(0))
    return ans

def excursion_checks():
    arms=[()]+[(a,) for a in (0,1,3)]+list(product((0,1,3),repeat=2))
    ct=0
    for L,R,t in product(arms,arms,range(5)):
        end=max(t,4)
        f,h=arm(end,L),arm(end,R)
        demand(arm(end+1,L)*2==f and arm(end+1,R)*2==h,'geometric tail')
        A=sum((arm(m,L) for m in range(t,end)),2*f)
        B=sum((arm(m,R) for m in range(t,end)),2*h)
        J=sum((arm(m,L)*arm(m,R) for m in range(t,end)),F(4,3)*f*h)
        demand(J<=2*A*B and arm(t,L)<=2*A and arm(t,R)<=2*B,'integrated arm bill')
        ct+=1
    return ct

def check_path_ledger():
    count=0
    for N in range(1,11):
        for steps in product((-1,1),repeat=N):
            h=[0]
            for x in steps:
                h.append(h[-1]+x)
            total=0
            # For each vertical translate, count unreturned positive runs starting at interior columns.
            for b in range(min(h),max(h)):
                for i in range(1,N):
                    if h[i-1]<=b<h[i] and all(z>b for z in h[i:]):
                        total+=1
            demand(total==h[-1]-min(h)-max(steps[-1],0),'initial ledger path identity')
            count+=1
    return count

def rademacher_ledger(n):
    hist={0:1}
    for _ in range(n-1):
        nxt={}
        for i,m in hist.items():
            for z in (max(0,i-1),i+1):
                nxt[z]=nxt.get(z,0)+m
        hist=nxt
    return F(sum(k*v for k,v in hist.items()),2**(n-1))-F(1,2)

def misc():
    for k in range(19):
        t=1<<k
        # tail from j=k+1; each of the two sums is geometric.
        ex=F(3,4)*F(1,2**k)-t*F(1,4**(k+1))
        demand(ex==F(1,2**(k+1)),'shared-scale tail')
        A,J=ex/2,ex/4
        demand(J==A/2,'nondecoupling')
        if k>=4:
            demand(J**2>A**3,'counterexample constant-one p=3/4')
    for x in (F(1,4),F(3,32),F(3,16),F(3),F(30)):
        for q in (F(5,4),F(2,5),F(6,5),F(1,2)):
            lo,hi=powbox(x,q)
            demand(F(lo,S)**q.denominator<=x**q.numerator<=F(hi,S)**q.denominator,'power independent audit')
    c=powbox(F(1,4),F(5,4))
    demand(F(c[0],S)**4<=F(1,4)**5<=F(c[1],S)**4,'M3 exact')
    # Algebraic one-step obstruction: assigning both directional slopes c-e fails at p=1/2.
    # n=4, x=2, suffix equally on [1,1] and [3,4].
    w=F(1,4)-F(1,128)
    def cheap(i,j):
        return 1+w*sum(i<=x<=j for x in (2,3))
    lhs=(cheap(1,2)+cheap(2,4)-cheap(1,1)-cheap(3,4))/2
    demand(lhs==F(31,128)<F(1,4),'invalid underpriced certificate not rejected')
    return 19

def main():
    tree=ast.parse(Path(__file__).read_text())
    demand(not any(isinstance(a,ast.Assert) for a in ast.walk(tree)),'optimization-sensitive guard present')
    demand(all(not (isinstance(a,ast.Constant) and type(a.value).__name__ in ('float','complex'))
               and not (isinstance(a,ast.Name) and a.id=='float') for a in ast.walk(tree)),'inexact arithmetic token')
    pc=check_path_ledger()
    lc=local_check()
    ec=excursion_checks()
    hc=misc()
    qdata={'three_fifths':F(5,4),'U34_target':1+F(436009,2000000),
           'P2_target':1+F(21817,100000),'v21_rounded_g_target_only':1/(2*(1-F(5905,10000)))}
    rows={name:bench(q) for name,q in qdata.items()}
    data={'status':'PARTIAL_NO_BREAKTHROUGH_ACCEPTANCE_BLOCKED','scope':'n is alphabet size; no length cap; original task check script absent at intake',
        'analytic':{'exact_dual':'concave supersolutions on distributions of empty/min/max, see PROOFS.md',
            'all_n_exact_affine_optimum_q_ge_1':'1+(n-2)*4^(-q) for n>=2; M_q(1)=1',
            'exact_unrestricted':'M_q(1)=M_q(2)=1; M_q(3)=1+4^(-q)',
            'unrestricted_exact_not_solved':list(range(4,31)),
            'elementary_discrete_bound':'M_1(n)<=sqrt(n), hence g<=3/5, not strictly less',
            'bench_semantics':'witness_lower <= true M <= ours_upper; affine optimum is restricted dual; U34 is cited only'},
        'checks':{'exhaustive_initial_ledger_paths':pc,'q1_quarter_lattice_constraints':lc,'exact_integrated_two_arm_cases':ec,
                  'shared_scale_dyadic_tail_cases':hc,'certified_target_rows':sum(map(len,rows.values()))},
        'q':{name:str(q) for name,q in qdata.items()},'benchmarks':rows, 'rademacher_initial_ledger':{str(i):str(rademacher_ledger(i)) for i in range(3,31)}}
    s=json.dumps(data,ensure_ascii=False,sort_keys=True,indent=2)+'\n'
    if sys.argv[1:]==['--emit']:
        sys.stdout.write(s)
        return
    demand(not sys.argv[1:],'unknown option')
    demand(Path('RESULT.json').read_text()==s,'RESULT.json mismatch')
    print('PASS affine constraints=%d; two-arm integrations=%d; heavy-tail cuts=%d; benchmark rows=%d'%(lc,ec,hc,sum(map(len,rows.values()))))
    print('PASS independent initial-ledger path counts=%d'%pc)
    print('PASS RESULT.json SHA256='+hashlib.sha256(s.encode()).hexdigest())

if __name__=='__main__':
    main()

