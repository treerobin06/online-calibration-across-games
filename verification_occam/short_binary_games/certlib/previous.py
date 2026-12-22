#!/usr/bin/env python3
"""Independent checks; no imports from discovery, solver, logs, or historical code."""
import json, sys
from itertools import product
from pathlib import Path
from fractions import Fraction as Q
from functools import cache, total_ordering
from math import gcd, lcm, isqrt
from copy import deepcopy

def need(test, msg='invalid certificate'):
    if not test: raise ValueError(msg)

def load(kind,T,suffix=''):
    def forbid(x): raise ValueError('non-integer JSON number')
    def obj(pairs):
        d=dict(pairs); need(len(d)==len(pairs),'duplicate key'); return d
    c=json.loads((Path(__file__).resolve().parent.joinpath('certificates', f'{kind}{T}{suffix}.json')).read_bytes(),
                 parse_float=forbid,parse_constant=forbid,object_pairs_hook=obj)
    need(c['game']==kind and type(c['T'])==int and c['T']==T)
    return c

def rat(x):
    need(type(x)==str and x==str(Q(x)),'noncanonical rational')
    return Q(x)

def fractional(c):
    t=c['T']; n=1<<t; B=rat(c['lower']); H=rat(c['upper'])
    laws=[None]
    for row in c['policy']:
        d={rat(x):rat(z) for x,z in row}
        need(len(d)==len(row) and all(0<=x<=1 and z>0 for x,z in d.items()) and sum(d.values())==1)
        laws.append(d)
    need(len(laws)==n)
    def pay(h):
        bal={}
        while h>1:
            y=h%2;h//=2
            for x,z in laws[h].items():bal[x]=bal.get(x,0)+z*(y-x)
        return sum(map(abs,bal.values()))
    need(max(map(pay,range(n,2*n)))==H,'fractional primal')
    pi=list(map(rat,c['prior']));u=list(map(rat,c['prices']))
    need(len(pi)==n and min(pi)>=0 and sum(pi)==1 and len(u)==n-1 and sum(u)==B<=H)
    D=lcm(*(a.denominator for a in pi+u))
    price=[0]+[int(D*x) for x in u];mass=[0]*n+[int(D*x) for x in pi]
    for i in range(n-1,0,-1):
        mass[i]=mass[i*2]+mass[i*2+1]
        need(price[i]<=min(mass[2*i:2*i+2]),'price endpoint')
    # P,R are homogeneous price and complement, Z=P+R.  Coefficients in
    # X,Y>=0 are a simultaneous lower enclosure, not evaluations on a grid.
    def prod(a,b):
        out=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):out[i+j]+=x*y
        return out
    def mix(a,b,x=1): return [v+x*w for v,w in zip(a,b,strict=True)]
    def certify(l,r):
        Z=[l.denominator,r.denominator];P=[l.numerator,r.numerator];R=mix(Z,P,-1)
        tab=[[[1]],[[1]]]
        for j,z in enumerate((R,P)):
            for _ in range(t):tab[j].append(prod(z,tab[j][-1]))
        val=[None]*n+[[[s],[s]] for s in mass[n:]]
        for i in range(n-1,0,-1):
            d=t-i.bit_length();a,b=val[i*2],val[i*2+1];v=price[i]
            z=mix(prod(tab[1][d+1],a[0]),prod(tab[0][d+1],b[1]))
            if min(mix(z,prod(Z,prod(tab[0][d],tab[1][d])),-v))<0:return False
            val[i]=[]
            for j in (0,1):
                stay=prod(tab[j][1],mix(a[j],b[j]))
                cancel=prod(Z,mix((a,b)[j][j],tab[j][d],-v))
                val[i].append(list(map(min,stay,cancel)))
        return True
    cuts=list(map(rat,c['knots']))
    need(cuts==sorted(set(cuts)) and cuts[0]==0 and cuts[-1]==Q(1,2))
    pts=cuts+[1-x for x in cuts[-2::-1]]
    todo=[(x,y,0) for x,y in zip(pts,pts[1:])];cover=0
    while todo:
        a,b,d=todo.pop()
        if certify(a,b):cover+=1;continue
        need(d<80,'fractional dual')
        m=(a+b)*Q(1,2);todo.extend([(a,m,d+1),(m,b,d+1)])
    return B,H,cover

# Adaptive boxes: the returned scalar is always a LOWER bound.  At each stage
# choose a Bernoulli q, then take the minimum over a cover of possible actions.
# H affects tightness only. No grid optimality is assumed.
def choose(rows):
    n,d=0,1
    while True:
        need(0<=n<=d and d>0)
        z,s,i=min((a*(d-n)+b*n,b-a,i) for i,(a,b) in enumerate(rows))
        if s<=0 or n==d:
            u=[i]
            if s<0 and n:
                j=next((j for j,(a,b) in enumerate(rows) if b>a and a*(d-n)+b*n==z),None)
                if j!=None:u.append(j)
            return z//d,n,d,u
        # Walk along the lower envelope to its next kink.
        n=d=1; x=rows[i][0]
        for a,b in rows:
            t=s+a-b
            if t>0 and (a-x)*d<n*t:n,d=a-x,t

# Exact optional quadratic extension, represented only by two Fractions.
# Type K has nonzero radical coefficient, so zero tests are exact.
R=6312385
@total_ordering
class K:
    def __new__(cls,a,b):
        if not b:return Q(a)
        z=object.__new__(cls);z.a=Q(a);z.b=Q(b);return z
    def __str__(z):return f'{z.a};{z.b}'
    __repr__=__str__
    def __neg__(z):return K(-z.a,-z.b)
    def __add__(z,w):
        return K(z.a+w.a,z.b+w.b) if type(w)==K else K(z.a+w,z.b)
    __radd__=__add__
    def __sub__(z,w):return z+(-w)
    def __rsub__(z,w):return (-z)+w
    def __mul__(z,w):
        return K(z.a*w.a+R*z.b*w.b,z.a*w.b+z.b*w.a) if type(w)==K else K(z.a*w,z.b*w)
    __rmul__=__mul__
    def __eq__(z,w):return type(w)==K and (z.a,z.b)==(w.a,w.b)
    def __lt__(z,w):
        d=z-w
        if type(d)!=K:return d<0
        a,b=d.a,d.b
        return (b<0 or a*a>R*b*b) if a<0 else b<0 and a*a<R*b*b
    def __abs__(z):return -z if z<0 else z
    def __hash__(z):return hash((z.a,z.b))

def outward(z,high):
    if type(z)!=K:return z
    j=isqrt(R<<256)+int(high==(z.b>0))
    return z.a+z.b*Q(j,1<<128)

def exact(s):
    if ';' not in s:return rat(s)
    a,b=map(rat,s.split(';'));need(b!=0);return K(a,b)

def box_solver(D):
    @cache
    def debt(t):
        l,r,k,w=t
        return max(k*l-D*w,D*w-k*r,0)
    def update(t,b):
        l,r,k,w=t
        return (l,r,k+1,w+b)
    @cache
    def row(t):
        z=debt(t);return debt(update(t,0))-z,debt(update(t,1))-z
    def last(s):return [(0,D),(D,0)]+list(map(row,s))
    def two(s,H):
        # Repeat one old label, or introduce p.  On each half of [0,1]
        # interpolate *the last opponent probability* between p endpoints.
        old=last(s);reps=[]
        for i,t in enumerate(s):
            rest=old[:i+2]+old[i+3:]
            reps.append(tuple(debt(u)-debt(t)+choose(rest+[row(u)])[0]
                              for u in (update(t,0),update(t,1))))
        pts=[0,D//4,D//2,3*D//4,D];tab={}
        while True:
            for a in pts:
                if a not in tab:
                    f=[]
                    for y in (0,1):
                        z=abs(D*y-a);u=abs(D*y-2*a);v=abs(D*(y+1)-2*a)
                        b,n,d,_=choose(old+[(u-z,v-z)])
                        f.append((z+b,n,d,u,v))
                    tab[a]=f
            rows=reps+[tuple(b[0] for b in tab[x]) for x in pts];off=len(rows)
            for a,b in zip(pts,pts[1:]):
                middle=[]
                for (c,i,j,u,v),(e,l,m,w,z) in zip(tab[a],tab[b]):
                    # Degree-2 Bernstein: old labels give an affine bill.
                    cross=(u*(m-l)+v*l)//m+(w*(j-i)+z*i)//j
                    middle.append(min(c+e,cross)//2)
                rows.append(tuple(middle))
            val,_,_,ids=choose(rows)
            new=[(pts[j]+pts[j+1])//2 for i in ids if (j:=i-off)>=0 and pts[j+1]-pts[j]>D>>H]
            if not new:return val
            pts=sorted(pts+new)
    def value(k,s,H):
        clean=[];add=0
        for a,b,n,w in s:
            if a==D or not b or a==b and a*n==D*w:add+=debt((a,b,n,w))
            else:clean.append((a,b,n,w))
        x=tuple(sorted(clean));y=tuple(sorted((D-b,D-a,n,n-w) for a,b,n,w in x))
        return add+rec(k,min(x,y),H)
    @cache
    def rec(k,s,H):
        if k<3:
            return sum(map(debt,s))+(choose(last(s))[0] if k==1 else two(s,H))
        rows=[];cuts=[]
        def push(prefix,t,depth):
            h=H if depth<0 else min(H,max(2,depth))
            rows.append(tuple(value(k-1,prefix+(update(t,b),),h) for b in (0,1)))
            cuts.append((t[0],t[1],depth))
        for i,t in enumerate(s):push(s[:i]+s[i+1:],t,-1)
        push(s,(0,D,0,0),0)
        while True:
            z,_,_,ids=choose(rows)
            j=next((i for i in ids if 0<=cuts[i][2]<H),None)
            if j is None:return z
            l,r,d=cuts.pop(j);rows.pop(j);m=(l+r)//2
            push(s,(l,m,0,0),d+1);push(s,(m,r,0,0),d+1)
    def bound(k,S,H):
        need(type(H)==int and 0<H<=52 and k>0)
        s=tuple((int(outward(min(a,a+z),False)*D),-((-outward(max(a,a+z),True)*D)//1),n,w) for a,n,w,z in S)
        return Q(value(k,s,H),D)
    return bound,rec

# Process only disjoint root boxes in parallel. No cached files or solver calls.
def root_pair(job):
    a,d,H=job
    box,memo=box_solver(405<<52)
    scores=tuple(box(4,((a,1,w,d),),H) for w in range(2))
    count=memo.cache_info().currsize;memo.cache_clear()
    return scores,count

def parallel_roots(c):
    from concurrent.futures import ProcessPoolExecutor
    tasks=[]
    for rule,j,H in c['dual'][-1][-1]:
        if rule=='b':
            a,d=map(rat,j);need(0<=a<a+d<=Q(1,2) and 0<H<=24)
            tasks.append((a,d,H))
    tasks.sort(key=lambda j:-j[-1])
    with ProcessPoolExecutor(max_workers=4) as pool:
        return dict(zip(tasks,pool.map(root_pair,tasks)))

def adaptive(c,roots=None):
    T=c['T'];P=c['policy'];H=exact(c['upper']);B=exact(c['lower']);seen=set()
    def fore(i,k,bal):
        need(type(i)==int and 0<=i<len(P) and i not in seen);seen.add(i)
        if k==0:
            need(P[i]==[]);return sum(map(abs,bal.values()))
        need(len({x for x,*_ in P[i]})==len(P[i]))
        cols=[0,0];mass=0
        for x,w,l,r in P[i]:
            x,w=exact(x),exact(w);need(0<=x<=1 and w>0);mass+=w
            for y,j in enumerate((l,r)):
                b=bal.copy();b[x]=b.get(x,0)+y-x
                cols[y]+=w*fore(j,k-1,b)
        need(mass==1);return max(cols)
    need(fore(0,T,{})==H and len(seen)==len(P),'adaptive upper')
    box,memo=box_solver(405<<(52 if T==5 else 40))
    nodes=[];used=set()
    def after(s,a,y):
        if type(a)==int:
            x,n,w,d=s[a];return s[:a]+((x,n+1,w+y,d),)+s[a+1:]
        return s+((a[0],1,y,a[1]),)
    def payoff(k,s,i):
        if not k:
            need(i is None)
            return (sum(abs(n*x-w) for x,n,w,d in s),
                    tuple(n*d if n*x>w else -n*d if n*x<w else n*abs(d) for x,n,w,d in s))
        need(type(i)==int and 0<=i<len(nodes) and nodes[i][:2]==(k,s),'adaptive child')
        used.add(i);return nodes[i][2:]
    for k,state,v,q,Z,L,actions in c['dual']:
        s=tuple((exact(x),n,w,exact(d)) for x,n,w,d in state)
        m=len(s);v=exact(v);L=tuple(map(exact,L));Z=tuple(map(exact,Z))
        need(type(k)==int and 0<k<=T and sum(t[1] for t in s)==T-k and len(L)==m)
        for x,n,w,d in s:
            need(type(n)==type(w)==int and 0<=w<=n and n>0 and 0<=x<=1 and 0<=x+d<=1)
        if q=='one2':
            need(k==m==2 and s[0][:3]==(Q(1,2),2,1) and not actions and not Z)
            x,n,w,d=s[1];need(n==1)
            if w==0:x,d=1-x,-d
            need(max(x,x+d)<=Q(7,26) and v==Q(7,4)-Q(6,5)*x)
            need(L==(-2*abs(s[0][-1]),-Q(6,5)*d))
            nodes.append((k,s,v,L));continue
        q=exact(q);need(len(Z)==m and q+sum(min(0,z) for z in Z)>=0 and q+sum(max(0,z) for z in Z)<=1)
        if not s:need(q==Q(1,2))
        prior=[];cover=[]
        for rule,j,data in actions:
            if type(j)==int:
                need(0<=j<m);prior.append(j)
            else:
                x,d=map(exact,j);j=(x,d)
                l,r=sorted((x,x+d));need(0<=l<=r<=1);cover.append((l,r))
            children=[after(s,j,y) for y in (0,1)]
            if rule=='c':
                need(len(data)==2)
                (a,f),(b,g)=[payoff(k-1,u,i) for u,i in zip(children,data)]
            else:
                need(rule=='b' and k>1)
                if roots is not None and k==T==5:
                    (a,b),_=roots[(*j,data)]
                else:a,b=[box(k-1,u,data) for u in children]
                f=g=(Q(0),)*(m+1)
            # Fresh label is affine: check both endpoints. The old coordinates
            # u in [0,1]^m enter q=q0+Z.u. Bound each cross term from below.
            for e in ((0,) if type(j)==int else (0,1)):
                A=a+e*f[-1];C=b+e*g[-1]
                E=(1-q)*A+q*C-v
                for i,z in enumerate(Z):
                    t=(1-q)*f[i]+q*g[i]-L[i]+z*(C-A)
                    t+=sum(min(0,z*(g[j]-f[j])) for j in range(m))
                    E+=min(0,t)
                need(E>=0,'affine row')
                # Independent tensor-Bernstein check of that same quadratic.
                for u in product(range(3),repeat=m):
                    def lin(a,f):return 2*a+sum(x*y for x,y in zip(u,f))
                    p=lin(q,Z)
                    net=(2-p)*lin(A,f)+p*lin(C,g)-2*lin(v,L)
                    net-=sum(Z[j]*(g[j]-f[j]) for j in range(m) if u[j]==1)
                    need(net>=0,'Bernstein row')
        need(sorted(prior)==list(range(m)),'repeats')
        if k==1:need(sorted(cover)==[(0,0),(1,1)])
        else:
            start=0
            for l,r in sorted(cover):
                need(l<=start and r>l,'fresh partition');start=max(start,r)
            need(start==(1 if s else Q(1,2)),'fresh coverage')
        nodes.append((k,s,v,L))
    need(nodes[-1]==(T,(),B,()) and used==set(range(len(nodes)-1)) and B<=H,'adaptive lower')
    count=memo.cache_info().currsize;memo.cache_clear()
    return B,H,count

def single_label():
    # Prior positive label x, then two steps. First q=3/5.
    # Endpoint checks: all bounds affine on each half in z.
    for x in (Q(0),Q(7,26)):
        target=Q(7,4)-Q(6,5)*x
        need(1-2*x+Q(3,5)+(1-x)*Q(1,2)>=target)
        for z in (Q(0),Q(1,2),Q(1)):
            r=(z+x)*Q(1,2);gain=(z-x)*Q(1,2)
            need(min(r,1-r,r-x,z-r)>=gain)
            need(min(Q(3,4)-x,abs(1-2*z)*Q(1,4)+(1-z)*Q(1,2))>=Q(1,4))
            need(1-x+Q(2,5)*(z+gain)+Q(3,5)*(1-z+Q(1,4))==target)
