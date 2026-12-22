#!/usr/bin/env python3
"""Read-only rational verifier; --emit emits the reproducible certificate to stdout."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import json
import sys
from copy import deepcopy
from math import comb

ONE, ZERO, HALF = F(1), F(0), F(1, 2)
Q = F(1221, 1000)
PREC = 24

class Bad(Exception):
    pass

def need(cond, msg):
    if not cond:
        raise Bad(msg)

@lru_cache(None)
def bracket(x, p=Q):
    if x in (0,1):
        return x,x
    scale = 1 << PREC
    a = x.numerator**p.numerator * scale**p.denominator
    b = x.denominator**p.numerator
    l,r = 0,scale
    while r-l>1:
        m=(l+r)//2
        if m**p.denominator*b<=a:
            l=m
        else:
            r=m
    exact=(l**p.denominator*b==a)
    return F(l,scale), F(l if exact else r,scale)

def slopes(lo,hi,n):
    D=1000
    def down(x):
        l,r=0,D+1
        a,b=x.numerator**D,x.denominator**D
        while r-l>1:
            m=(l+r)//2
            if b*n**m<=a: l=m
            else: r=m
        return l
    return [down(lo),down(hi)+1]

def valley(H):
    h=tuple(min(j,2*H-j) for j in range(2*H+1))
    @lru_cache(None)
    def visit(h,i):
        if h[i]<=0: return Counter({ONE:ONE})
        def side(s):
            @lru_cache(None)
            def w(j,z):
                if z<=0: return ONE
                if j<0 or j>=len(h) or z>h[j]: return ZERO
                return HALF*(w(j+s,z+1)+w(j+s,z-1))
            return HALF*(w(i+s,h[i]+1)+w(i+s,h[i]-1))
        def child(s):
            hh=list(h)
            hh[i]-=2
            j=i
            while 0<=j+s<len(hh) and hh[j+s]==hh[j]+1: j+=s
            return visit(tuple(hh),j)
        c=Counter({side(-1)*side(1):ONE})
        for s in [-1,1]:
            for x,m in child(s).items(): c[x]+=HALF*m
        return c
    return visit(h,H)

def direct(m):
    grid=tuple(F(i,m) for i in range(m+1))
    @lru_cache(None)
    def dp(x,k):
        if k==0: return F(sum(abs(z) for z in x),m)
        rows=[]
        for i in range(m+1):
            row=[]
            for b in [0,1]:
                y=list(x); y[i]+=m*b-i
                row.append(dp(tuple(y),k-1))
            rows.append(tuple(row))
        choices=[max(a,b) for a,b in rows]
        for (a,b),(c,d) in combinations(rows,2):
            if (a-b)*(c-d)>=0: continue
            t=(d-c)/((a-b)-(c-d))
            need(0<t<1,"sign-change LP")
            choices.append(t*a+(1-t)*c)
        zs=[ZERO,ONE]
        for (a,b),(c,d) in combinations(rows,2):
            den=(a-b)-(c-d)
            if den:
                z=(d-b)/den
                if 0<z<1: zs.append(z)
        dual=max(min(z*a+(1-z)*b for a,b in rows) for z in zs)
        need(dual==min(choices),"independent dual")
        return dual
    kmax=6 if m==2 else 5
    return ([str(dp((0,)*(m+1),t)) for t in range(1,kmax+1)],
            [str(dp(x,1)) for x in [(m,0,0),(0,m,0)]] if m==2 else [])

def walk_ledger(xs):
    s=[0]
    for x in xs: s.append(s[-1]+x)
    C=0
    for k in range(-max(s),-min(s)):
        pos=[k+v>=0 for v in s]
        # Unit cell shift (k,k+1); s is integer.
        starts=[j for j,b in enumerate(pos) if b and (j==0 or not pos[j-1])]
        for j in starts:
            if j and not all(pos[j:]): C+=1
    up=sum(max(0,x) for x in xs)
    need(up-C==s[-1]-min(s),"pathwise uncompleted start")
    return C

def increments():
    out=[]
    for k in range(2,11):
        c=F(sum(walk_ledger(xs) for xs in product([-1,1],repeat=k)),2**k)
        p0=(k-1)*HALF-c
        need(12*(p0+HALF)**2 >= k*HALF**2,"independent span obstruction")
        out.append(str(p0))
    return out

def distribution_tree():
    # Atom law of nonempty suffixes, verified from the bottom upwards.
    sites=[3,4,9,8,5]; n=11
    sides=['+','+','-','-']
    laws={}
    traces=[]
    for k in reversed(range(len(sites))):
        i=sites[k]
        u,v=F(k+1,24),F(k+2,25)
        delta=min(u,v)*HALF if k+1<len(sites) else ZERO
        spine=laws.get(k+1,{})
        a=sum((mass for (l,h),mass in spine.items() if l>i),ZERO)
        b=sum((mass for (l,h),mass in spine.items() if h<i),ZERO)
        A,B=u-delta*a,v-delta*b
        C=1-delta-A-B
        need(min(A,B,C)>=0,"spine branches")
        tail=Counter({(n,n):A,(1,1):B,(i,i):C})
        for word,mass in spine.items(): tail[word]+=delta*mass
        need(sum(tail.values())==1,"tail total")
        aa=sum((mass for (l,h),mass in tail.items() if l>i),ZERO)
        bb=sum((mass for (l,h),mass in tail.items() if h<i),ZERO)
        need((aa,bb)==(u,v),"word survival law")
        full=Counter()
        for (l,h),mass in tail.items(): full[(min(l,i),max(i,h))]+=mass
        laws[k]=full
        traces.append([i,str(aa),str(bb),str(delta),str(A),str(B),str(C)])
    plus=[]; minus=[]
    for k in range(len(sites)-1):
        i=sites[k]; j=sites[k+1]
        plus=[z for z in plus if z<i]; minus=[z for z in minus if z>i]
        (plus if j>i else minus).append(i)
        need(('+' if j>i else '-')==sides[k],"spine signs")
    i=sites[-1]
    need(all(z<i for z in plus) and all(z>i for z in minus),"correct erasure")
    return [list(reversed(traces)),plus,minus]

def affine_count(n):
    # Dual packing: each tested extension edge is used at most once.
    right=set(); left=set(); constraints=0
    for i in range(2,n):
        for k in range(1,1+min(i-1,n-i)):
            r=(i-k,i-1); l=(i+1,i+k)
            need(r not in right and l not in left,"distinct charges")
            right.add(r);left.add(l);constraints+=1
    need(constraints==((n-1)**2)//4,"packed count")
    return [n,constraints,len(right),len(left)]

def word_valley(H):
    # No auxiliary spatial walk. Direct extrema law and true word scores.
    @lru_cache(None)
    def go(h,i):
        if h[i]<=0: return {(i,i):ONE},Counter({ONE:ONE})
        a=list(h); a[i]-=2
        ext=Counter(); hist=Counter()
        for step in (-1,1):
            pos=i
            while 0<=pos+step<len(a) and a[pos+step]==a[pos]+1:
                pos+=step
            laws,gh=go(tuple(a),pos)
            for iv,m in laws.items(): ext[iv]+=HALF*m
            for z,m in gh.items(): hist[z]+=HALF*m
        f=sum((m for (l,r),m in ext.items() if r<i),ZERO)
        g=sum((m for (l,r),m in ext.items() if l>i),ZERO)
        hist[f*g]+=ONE
        new=Counter()
        for (l,r),m in ext.items(): new[min(l,i),max(r,i)]+=m
        need(sum(new.values())==1,"direct word mass")
        return new,hist
    return go(tuple(min(j,2*H-j) for j in range(2*H+1)),H)[1]

def non_gauss():
    rows=[]
    for k in range(2,9):
        delta=F(1,2**k)
        A=delta*delta*F(1,4)     # symmetric uniform on [-1,1]
        J=delta**3*F(1,12)
        t=F(2**k)
        B=HALF/t                 # Pareto shape 2, common amplitude
        K=F(1,4)/t
        rows.append([k,str(J**4/A**6),str(K**2/B**2),str(K**4/B**6)])
    return rows

def contacts(m):
    # Gaussian increment covariance divided by its diagonal; all rational.
    e=F(2897,50000); H=HALF-e
    r=[ONE]
    for k in range(1,2*m*m): r.append(r[-1]*(k-1-e)/(k+e))
    aa=[ONE]
    for k in range(1,m): aa.append(aa[-1]*(1-H/F(k)))
    def var(k): return k+2*sum(((k-j)*r[j] for j in range(1,k)),ZERO)
    v=sum((aa[k]*aa[j]*r[abs(k-j)] for k in range(m) for j in range(m)),ZERO)
    b=-sum((aa[k]*aa[j]*r[k+j+1] for k in range(m) for j in range(m)),ZERO)
    dmax=ZERO
    for h in range(1,m+1):
        d=sum((aa[j]*(r[abs(k-j)]-r[k+j+1]) for k in range(h) for j in range(m)),ZERO)
        need(0<d and d*d<=4*var(m)*v,"positive, controlled contact")
        dmax=max(dmax,d)
    k=m**16*var(m)*v/var(2*m*m)
    need(k>m**8 and 0<b<v,"variance separated")
    return [m,str(v),str(b),str(dmax),k.numerator//k.denominator]

def discrete_spine():
    n=9; sites=[3,4,7,6,5]; marks={}; targets=[]
    def caps(i,s):
        span=(n-i) if s>0 else (i-1)
        vals=Counter()
        for signs in product([-1,1],repeat=span):
            d=0; lim=None; top=ZERO
            for j,sig in enumerate(signs,1):
                d+=sig
                top=max(top,F(d) if lim is None else min(lim,F(d)))
                z=i+s*j
                if z in marks:
                    val=d+marks[z]
                    lim=val if lim is None else min(lim,val)
            vals[top]+=F(1,2**span)
        return vals
    for i in sites:
        L=caps(i,-1); R=caps(i,1)
        end=min(max(L),max(R))
        # Both tails positive below end and one vanishes at end.
        delta=F(1,256); t=end-delta
        def tail(V): return sum((m*max(ZERO,a-t) for a,m in V.items()),ZERO)
        A,B=tail(L),tail(R)
        J=sum((p*q*max(ZERO,min(a,b)-t) for a,p in L.items() for b,q in R.items()),ZERO)
        u,v=F(1,4),16*A*B
        need(0<v<HALF and A*B==HALF**2*u*v and J>0,"actual threshold rule")
        targets.append((i,t,A,B,J,u,v));marks[i]=t
    spine={}; trace=[]
    for i,t,A,B,J,u,v in reversed(targets):
        eta=min(u,v,1-u-v)*HALF if spine else ZERO
        a=sum((p for (lo,hi),p in spine.items() if lo>i),ZERO)
        b=sum((p for (lo,hi),p in spine.items() if hi<i),ZERO)
        up=u-eta*a;dn=v-eta*b;eq=1-eta-up-dn
        word=Counter({(n,n):up,(1,1):dn,(i,i):eq})
        for iv,p in spine.items(): word[iv]+=eta*p
        aa=sum((p for (lo,hi),p in word.items() if lo>i),ZERO)
        bb=sum((p for (lo,hi),p in word.items() if hi<i),ZERO)
        need(min(up,dn,eq)>=0 and sum(word.values())==1 and A*B==HALF**2*aa*bb,"actual word threshold")
        spine=Counter()
        for (lo,hi),p in word.items(): spine[(min(i,lo),max(i,hi))]+=p
        trace.append([i]+[str(z) for z in (t,A,B,J,aa,bb,eta)])
    return list(reversed(trace))

def build():
    vals=[]
    for H in range(1,7):
        hist=valley(H)
        need(hist==word_valley(H),"independent full word-tree moments")
        z1=sum((p*x for x,p in hist.items()),ZERO)
        z2=sum((p*x*x for x,p in hist.items()),ZERO)
        need(z1==HALF+F((2*H+1)*comb(2*H,H),2*4**H),"Catalan")
        need(z2==[F(17,16),F(281,256),F(2299,2048),F(74841,65536),F(9713735,8388608),F(314493261,268435456)][H-1],"known second moment")
        lo=sum((p*bracket(x)[0] for x,p in hist.items()),ZERO)
        hi=sum((p*bracket(x)[1] for x,p in hist.items()),ZERO)
        vals.append([2*H+1,str(z1),str(z2),str(lo),str(hi),slopes(lo,hi,2*H+1)])
    g=F(vals[-1][3])
    need(g.numerator**1000>g.denominator**1000*13**191,"strict product lower pivot")
    atom=[]
    for k in range(2,10):
        delta=F(1,2**k); A=delta*HALF; J=delta*HALF*HALF
        # p=3/4, fourth power of the ratio is rational.
        atom.append([k,str(A),str(J),str(J**4/(A**2)**3)])
    # Root 2; stop at 1 with probability 1/3, otherwise emit 3 and finish
    # at 4 or 2 with probabilities 2/3, 1/3.
    L,U=bracket(F(4,27)); l,u=bracket(F(2,9))
    four=[str(ONE+L+F(2,3)*l),str(ONE+U+F(2,3)*u)]
    need(F(four[0])>1+bracket(F(1,4))[1],"strict feasible four-letter improvement")
    d2,pair=direct(2);d3,_=direct(3)
    return {"q":str(Q),"contacts":[contacts(m) for m in [2,3,4,8]],"actual_threshold_spine":discrete_spine(),"valley":vals,"four_witness":four,"uniform_pareto":non_gauss(),"direct_grid_2":d2,"direct_grid_3":d3,"direct_pair":pair,
            "rad_atom":atom,"rad_P0":increments(),"spine":distribution_tree(),
            "affine_packing":[affine_count(n) for n in [3,4,7,10,16,21,64]]}

def check(got,ref):
    if type(got)!=type(ref): raise Bad("type")
    if isinstance(ref,dict):
        if set(got)!=set(ref): raise Bad("keys")
        for k in ref: check(got[k],ref[k])
    elif isinstance(ref,list):
        if len(got)!=len(ref): raise Bad("length")
        for a,b in zip(got,ref): check(a,b)
    elif got!=ref: raise Bad("certificate value")
def main():
    ref=build()
    if sys.argv[1:]==['--emit']:
        print(json.dumps(ref,indent=2,sort_keys=True)); return
    need(not sys.argv[1:],"unknown arguments")
    raw=json.loads(Path(__file__).with_name('certificate.json').read_text())
    check(raw,ref)
    # Each mutation changes a different prediction, then runs the same verifier.
    keys=([('valley',h,j) for h in range(6) for j in [3,4]]+
          [('direct_grid_2',j) for j in range(6)]+[('direct_grid_3',j) for j in range(5)]+
          [('direct_pair',j) for j in range(2)]+[('rad_atom',j,3) for j in range(8)]+
          [('rad_P0',j) for j in range(9)]+[('spine',0,j,5) for j in range(5)]+
          [('affine_packing',j,1) for j in range(7)]+[('uniform_pareto',j,3) for j in range(7)]+[('four_witness',j) for j in range(2)]+[('actual_threshold_spine',j,1) for j in range(5)]+[('contacts',j,4) for j in range(4)])
    for path in keys:
        alt=deepcopy(raw); obj=alt
        for k in path[:-1]: obj=obj[k]
        k=path[-1]; v=obj[k]; obj[k]=v+1 if type(v) is int else str(F(v)+F(1,37))
        try: check(alt,ref)
        except Bad: continue
        raise Bad("tamper accepted")
    print("PASS exact certificates: valley=6; direct horizons=6+5; Rademacher shift cells=2044 paths; spine=5; affine packings=7")
    print("PASS rejected %d independent field mutations; q=1221/1000; direct pair=%s"% (len(keys),','.join(ref['direct_pair'])))
if __name__=='__main__': main()
