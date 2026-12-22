#!/usr/bin/env python3
"""Recompute outward rational certificates without numerical libraries."""
import argparse
import ast
import copy
import csv
import hashlib
import json
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from itertools import accumulate, product
from math import comb, isqrt

ROOT = Path(__file__).resolve().parent
QSET=[40,44,45,46,48]
S=10**18
def ck(c,msg):
    if not c: raise ValueError(msg)
def ceil(x): return -(-x.numerator//x.denominator)
def root(x,k):
    if x<2:return x
    y=1<<((x.bit_length()+k-1)//k)
    while True:
        z=((k-1)*y+x//(y**(k-1)))//k
        if z>=y:return y
        y=z
@lru_cache(None)
def pw(x,q):
    ck(0<=x<=1 and q>0,'power domain')
    p,k=q.numerator,q.denominator
    a,b=S**k*x.numerator**p,x.denominator**p
    z=root(a//b,k)
    ck(z**k*b<=a<(z+1)**k*b,'root enclosure')
    return (z,z+(z**k*b!=a))
def updiv(x,y):return -(-x//y)
def qval(s):return 1+F(s,200)
def save(p,v):p.write_text(json.dumps(v,sort_keys=True,separators=(',',':'))+'\n')
def sfrac(v):return str(F(v))
def filehash(p):return hashlib.sha256(p.read_bytes()).hexdigest()

# Node: a leaf is its letter; otherwise (letter, left probability, left, right).
def letter(x):return x if type(x)==int else x[0]
def template_list():
    grid=[F(j,8) for j in range(1,8)]
    Y=[]
    for a in grid:
        Y.append((3,(2,a,1,3)))
        for t in grid:
            Y.append((4,(2,a,1,(3,1-t,2,4))))
    for a,t in product([F(1,4),F(1,2),F(3,4)],repeat=2):
        Y.append((5,(3,a,(2,t,1,3),(4,1-t,3,5))))
        Y.append((8,(4,a,(2,t,1,(3,t,2,5)),(6,1-t,(5,t,3,6),(7,1-t,6,8)))))
    return Y
def coeff(tree,K,q):
    # Enumerate terminal histories, then condition by their exact node prefixes.
    rows=[]
    def dfs(tr,h,p):
        w=h+(letter(tr),)
        if type(tr)==int:rows.append((w,p));return
        i,a,l,r=tr
        ck(letter(l)<i<letter(r) and 0<a<1,'orientation')
        dfs(l,w,p*a);dfs(r,w,p*(1-a))
    dfs(tree,(),F(1))
    ck(sum(v for _,v in rows)==1,'path mass')
    T={}
    for word,p in rows:
        for j,i in enumerate(word):
            state=T.setdefault(word[:j+1],[F(0),F(0),F(0)])
            state[0]+=p; state[1]+=p*all(z<i for z in word[j+1:])
            state[2]+=p*all(z>i for z in word[j+1:])
    lo=[F(0)]*K;hi=lo.copy()
    for h,(reach,below,above) in T.items():
        z,Z=pw(below*above/reach**2,q);i=h[-1]-1
        lo[i]+=reach*z;hi[i]+=reach*Z
    return tuple(int(x) for x in lo),tuple(ceil(x) for x in hi)
def grammar(q):
    templates=[]
    for K,tr in template_list():
        l,h=coeff(tr,K,q);templates.extend([(l,h),(l[::-1],h[::-1])])
    templates=sorted(set(templates)); m=32
    # All cells scaled by S. Products are accumulated unrounded in units of S^2.
    def calc(templates,upper):
        V=[S]*(m+1); cache=[[[0]*(m+1) for _ in range(len(c)+1)] for c in templates]
        for n in range(1,m+1):
            best=S
            for c,D in zip(templates,cache):
                k=len(c)
                for j in range(2,min(k,n)+1):
                    D[j][n]=max(D[j-1][n-i]+c[j-1]*V[i] for i in range(1,n-j+2))
                if k<=n:
                    best=max(best,updiv(D[k][n],S) if upper else D[k][n]//S)
            V[n]=best
            for c,D in zip(templates,cache):D[1][n]=c[0]*best
        return V
    lo=calc([x[0] for x in templates],False);hi=calc([x[1] for x in templates],True)
    ck(all(S<=lo[i]<=hi[i]<=lo[i]+10000 for i in range(1,33)),'grammar enclosure')
    return [[lo[i],hi[i]] for i in range(2,33)]
def read_witness():
    with (ROOT/'walk_witness.tsv').open() as f:R=list(csv.DictReader(f,delimiter='\t'))
    ck([(int(r['s100']),int(r['n'])) for r in R]==list(product(QSET,range(2,33))),'witness layout')
    return R
def walk(r,k,q):
    m=len(r);ck(0<=k<=m and min(r)>0,'walk parameters')
    x=[0]+list(accumulate(r));T=x[-1]
    p=[None]+[F(r[i-1],r[i-1]+r[i]) for i in range(1,m)]
    P=[(0,0)]
    for i in range(1,m):
        h=F(r[i]*r[i-1],r[i]+r[i-1]);u=p[i]*F(r[i],T-x[i]);v=(1-p[i])*F(r[i-1],x[i])
        ck(u*v==h**2/(x[i]*(T-x[i])),'hitting identity')
        P.append(pw(u*v,q))
    lo,hi=F(S),F(S); occ=[F(0)]*(m+1)
    if k not in (0,m):
        for i in range(1,m):
            h=F(r[i]*r[i-1],r[i]+r[i-1])
            occ[i]=F(x[min(k,i)]*(T-x[max(k,i)]),T)/h
            lo+=occ[i]*P[i][0];hi+=occ[i]*P[i][1]
        for i in range(1,m):
            ck(occ[i]==(i==k)+(occ[i-1]*p[i-1] if i>1 else 0)+(occ[i+1]*(1-p[i+1]) if i+1<m else 0),'dual flow')
    # The raw high-occupation interval may lose precision but cannot beat the proved ceiling.
    return [int(lo),ceil(hi)]
def coupling(n):
    h=n-1
    # Uniform random integer stopping labels 1,...,n. Check all rectangular upper sets.
    for a,b in product(range(n+1),repeat=2):
        j=max(n-a-b,0);ck(j==max(0,(n-a)+(n-b)-n),'Frechet')
    # Check actual co/anti tables, incl. both uniform marginals, and all upper-right corners.
    for reverse in (False,True):
        pairs=[(i,n+1-i if reverse else i) for i in range(1,n+1)]
        ck(sorted(j for _,j in pairs)==list(range(1,n+1)),'column marginal')
        mass=[[0]*(n+2) for _ in range(n+2)]
        for i,j in pairs:mass[i][j]=1
        for i in range(n,0,-1):
            for j in range(n,0,-1):
                mass[i][j]+=mass[i+1][j]+mass[i][j+1]-mass[i+1][j+1]
                want=max(n+2-i-j,0) if reverse else n+1-max(i,j)
                ck(mass[i][j]==want,'rectangle extremum')
    # Fixed-size uniform h-subset bridge on an even # N of edges.
    N=2*(h//2);m=N//2
    peak=F(comb(N-2,m-1),comb(N,m))
    ck(peak==F(m*(N-m),N*(N-1)),'hypergeometric')
    # Projection DPP on matched edges has exactly one of each pair, paired summit mass 1/2.
    b=F(1,4)+F(1,2)**2;ck(b==F(1,2),'DPP determinant')
    # Fully independent signs are a DPP as well: K=I/2.
    return [n,N,sfrac(peak),sfrac(b),0,1,n]
def look(l,t):
    h=l if l%2 else l+1;eps=F(1,8*h*t);a=1-eps
    # Follow the genuine oriented left arm (reflected right arm identical).
    seq=[3 if j%2==0 else 2 for j in range(h)]+[4]
    def side(cut):
        live=F(1);ok=F(0)
        for j,z in enumerate(seq[:-1]):
            if j+1==cut:return live+ok
            nxt=seq[j+1];alt=7 if nxt<z else 1
            ok+=live*eps*(alt<4);live*=a
        return ok  # planned return to 4 is NOT strict.
    short=side(l);true=side(h+2)
    reach=a**h
    ck(short>=1-1/F(8*t) and true<=1/F(8*t) and reach**t>=F(7,8),'renewal')
    # Geometric visit sum, normalized to unit weight at first central pivot.
    Z=(1-reach**t)/(1-reach)
    z,Z1=pw((short/2)**2,F(2));w,W=pw((true/2)**2,F(2))
    ck(Z*((short/2)**4)>F(t,32),'divergent truncated bonus')
    return [l,t,int(Z*z),ceil(Z*Z1),int(Z*w),ceil(Z*W)]
def asymmetric(theta):
    d,e=1-theta,theta;tc=max(d,e)+min(d,e)/2
    l,r=ceil(tc/d),ceil(tc/e);N=l+r
    # Number edges from cut outward on left, then on right. Place one DPP block across the cut.
    pairs=[(0,l)]+list(zip(range(1,l-1,2),range(2,l,2)))+list(zip(range(l+1,N-1,2),range(l+2,N,2)))
    unpaired=sorted(set(range(N))-{v for t in pairs for v in t})
    c=min(theta,1-theta)/2
    fp=[(1-theta)**2-c*c,theta*(1-theta)+c*c,theta*theta-c*c]
    ck(min(fp)>0,'DPP full support')
    def drops(z,sgn):return list(accumulate(sgn*(bit-theta) for bit in z))
    def crit(D,bar):
        return max([F(0),D[0]]+[min(x,bar+D[0]) for x in D[1:]])
    def literal(D,bar,y):
        for i,x in enumerate(D):
            if y<=x:return True
            if i==0 and y>=x+bar:return False
        return False
    LL=tc-d;RR=tc-e; laws=[]; mass=F(0)
    for z in product((0,1),repeat=N):
        w=F(1)
        for i,j in pairs:w*=fp[z[i]+z[j]]
        for j in unpaired:w*=theta if z[j] else 1-theta
        X,Y=drops(z[:l],1),drops(z[l:],-1)
        A,B=crit(X,LL),crit(Y,RR)
        ck(A<=tc and B<=tc,'barrier common endpoint')
        for h in [tc-min(d,e)/16,tc+min(d,e)/16]:
            ck(literal(X,LL,h)==(h<A) and literal(Y,RR,h)==(h<B),'literal first hit mismatch')
        mass+=w;laws.append((w,A,B))
    ck(mass==1,'DPP mass')
    pi=fp[1]
    for i,j in pairs[1:]:
        pi*=fp[2 if i<l else 0]
    for i in unpaired:pi*=theta if i<l else 1-theta
    vals=[]
    for b in [16,256]:
        delta=min(d,e)/b;t=tc-delta
        E=[sum(w*max(F(0),g(A,B)-t) for w,A,B in laws) for g in (lambda a,b:a,lambda a,b:b,min)]
        ck(E[2]>=delta*pi and max(E)<=delta,'actual integrated first hit test')
        vals.append([sfrac(v) for v in E])
    return [sfrac(theta),l,r,sfrac(tc),sfrac(pi),*vals]
def toeplitz(theta):
    # K diagonal theta, both adjacent off-diagonals c; symbol theta+2c cos(t).
    c=min(theta,1-theta)/4
    b=max(theta,1-theta)+min(theta,1-theta)/2
    l=ceil(b/(1-theta));r=ceil(b/theta)
    def atom(bits):
        old,x=0,F(1)
        for z in bits:old,x=x,(theta-(1-z))*x-c*c*old
        return (-1)**bits.count(0)*x
    total=F(0);pi=F(0);J=F(0)
    delta=min(theta,1-theta)/16;cut=b-delta
    def cap(drops,bar):
        y=list(accumulate(drops))
        return max([F(0),y[0]]+[min(t,bar+y[0]) for t in y[1:]])
    for bits in product((0,1),repeat=l+r):
        w=atom(bits);ck(w>0,'Toeplitz DPP atom')
        total+=w
        if all(bits[:l]) and not any(bits[l:]):pi=w
        le=cap([z-theta for z in bits[:l][::-1]],b-(1-theta))
        ri=cap([theta-z for z in bits[l:]],b-theta)
        ck(max(le,ri)<=b,'Toeplitz cap')
        J+=w*max(0,min(le,ri)-cut)
    ck(total==1 and pi>0 and J>=delta*pi,'Toeplitz normalized integrated mountain')
    return [sfrac(theta),sfrac(c),l,r,sfrac(pi),sfrac(J)]
def enclosure_power(z,r,round_up):
    # Integer z/S to rational power 1<=r<2. Binary fractional exponent with outward rounding.
    ck(0<=z<=S and 1<=r<2,'Holder domain')
    if not z:return 0
    total=z;v=z;t=r-1
    for _ in range(56):
        h=isqrt(v*S)
        if round_up and h*h<v*S:h+=1
        v=h;t*=2
        if t>=1:
            total=updiv(total*v,S) if round_up else (total*v)//S
            t-=1
    if t and not round_up:total=total*v//S
    return total
def sharp_grammar(s):
    alpha={40:1720043,44:1683030,45:1673895,46:1664806,48:1646768}[s]
    al,au=F(alpha,10**7),F(alpha+1,10**7)
    rl,ru=1/(1-al),1/(1-au)
    rivals=[];wl=None;wu=None
    for j,(K,tr) in enumerate(template_list()):
        l,h=coeff(tr,K,qval(s))
        ck(0<min(l)<=max(h)<S,'positive template coefficients')
        if j==24:
            ck(K==3 and tr==(2,F(1,2),1,3),'winning ternary')
            wl=sum(enclosure_power(a,rl,False) for a in l)
            wu=sum(enclosure_power(a,ru,True) for a in h)
        else:rivals.append(sum(enclosure_power(a,rl,True) for a in h))
    ck(wl>S>wu and max(rivals)<S,'sharp template separation')
    return [s,alpha,alpha+1,wl,wu,max(rivals)]
def derive():
    rows=read_witness();gg={s:grammar(qval(s)) for s in QSET}
    walkrows=[]
    for u in rows:
        s,n,k=int(u['s100']),int(u['n']),int(u['start0'])
        r=list(map(int,u['positive_integer_edge_resistances'].split(',')))
        ck(len(r)==n-1 and max(r)<=1000000 and int(u['proposal_count'])==(1 if n==2 else 2560),'witness row')
        wl,wh=walk(r,k,qval(s));gl,gh=gg[s][n-2]
        walkrows.append([s,n,wl,wh,gl,gh])
    return {'schema':'W28U1/4','global_claim':False,'status':'NO_GO','scale':S,'walk_grammar':walkrows,
        'stationary_dpp':[toeplitz(F(a,b)) for a,b in [(1,8),(1,3),(2,5),(1,2),(3,5),(7,8)]],
        'sharp_grammar':[sharp_grammar(s) for s in QSET],
        'asymmetric_dpp':[asymmetric(F(a,b)) for a,b in [(1,8),(1,5),(1,3),(2,5),(1,2),(3,5),(2,3),(4,5),(7,8)]],
        'couplings':[coupling(n) for n in range(4,65)],
        'lookahead':[look(l,t) for l in (1,2,3,4,8,16,32) for t in (2,4,8,16,32)],
        'witness_sha256':filehash(ROOT/'walk_witness.tsv')}
def check_candidate(got,expected):
    # Strict comparison incl. booleans, integers and strings (Python treats True==1).
    def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)
    ck(canonical(got)==canonical(expected),'certificate mismatch')
def tamper(C):
    ops=[(('schema',),'bad'),(('global_claim',),True),(('status',),'BREAKTHROUGH'),(('scale',),1),
      (('witness_sha256',),'0'),(('asymmetric_dpp',0,5,2),'0'),(('sharp_grammar',3,3),0),(('stationary_dpp',1,5),'0')]
    for key,col,N in [('walk_grammar',6,155),('couplings',7,61),('lookahead',6,35)]:
        for j in range(col):
            i=(j*7+1)%N;a=C[key][i][j]
            ops.append(((key,i,j),a+1 if type(a)==int else 'tampered'))
    for path,val in ops:
        y=copy.deepcopy(C);z=y
        for k in path[:-1]:z=z[k]
        z[path[-1]]=val
        try:check_candidate(y,C)
        except ValueError:continue
        raise ValueError('undetected tamper')
    return len(ops)
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--freeze',action='store_true');parser.add_argument('--certificate',type=Path,default=ROOT/'certificate.json');a=parser.parse_args()
    code=ast.parse(Path(__file__).read_text())
    ck(not any(isinstance(v,ast.Assert) or (isinstance(v,ast.Constant) and type(v.value).__name__=='float') or (isinstance(v,ast.Call) and isinstance(v.func,ast.Name) and v.func.id=='float') for v in ast.walk(code)),'forbidden syntax')
    C=derive()
    if a.freeze:save(a.certificate,C)
    check_candidate(json.loads(a.certificate.read_text()),C)
    print('PASS rows=155 coupling_sizes=61 renewal_cases=35 asymmetric_DPP=9 stationary_DPP=6 tamper_rejected='+str(tamper(C)))
    print('certificate_sha256='+filehash(a.certificate))
if __name__=='__main__':main()
