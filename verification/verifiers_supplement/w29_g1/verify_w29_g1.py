#!/usr/bin/env python3
"""Exact finite certificate. Python >=3.9, standard library only."""
from fractions import Fraction as Q
from math import factorial
from functools import lru_cache
from itertools import product
from pathlib import Path
from copy import deepcopy
import ast
import io
import json
import re
import sys
import tokenize

ROOT = Path(__file__).resolve().parent
KS = (2, 3, 4, 5, 10)
RS = tuple(map(Q, ('1', '3/2', '2', '3', '4')))
D = 10**15
SCALE = 10**34

class No(Exception):
    pass

def ck(value, message):
    if not value:
        raise No(message)

def negnum(s):
    raise No('noninteger JSON number: ' + s)

def pairs(kv):
    d = {}
    for k, v in kv:
        ck(k not in d, 'duplicate JSON key')
        d[k] = v
    return d

def decode(s):
    return json.loads(s, parse_float=negnum, parse_constant=negnum, object_pairs_hook=pairs)

def rat(x):
    ck(type(x) is str and re.fullmatch(r'-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?', x), 'rational syntax')
    f = Q(x)
    ck(str(f) == x, 'noncanonical rational')
    return f

def fl(x, den=SCALE):
    return Q((x*den).__floor__(), den)

def ce(x, den=SCALE):
    return -fl(-x, den)

def atan_bounds(x):
    partial = sum(((-1)**i*x**(2*i+1)/(2*i+1) for i in range(26)), Q(0))
    return partial, partial+x**53/53

a, b = atan_bounds(Q(1,5))
c, d = atan_bounds(Q(1,239))
PILO, PIHI = fl(16*a-4*d), ce(16*b-4*c)

def sine(x):
    ck(0 <= x < 2, 'sine domain')
    terms = [(-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(17)]
    return sum(terms[:-1]), sum(terms)

@lru_cache(None)
def cosine(h):
    ck(0 <= h <= Q(1,2), 'cos domain')
    dx = Q(1,2)-h
    return (fl(sine(PILO*dx)[0]), ce(sine(PIHI*dx)[1]))

def binary(h, r):
    u, v = cosine(h)
    t = h/(2*r+h)
    return u-t, v-t

def sq(h, k):
    u, v = cosine(h)
    t = 1-1/(Q(k-2,2)+h)
    return u-t, v-t

def rect(h,k,r=Q(1)):
    def f(c):
        s = 2/(1-c)
        return s-(k-2+2*h+min(h,(1+h)/(1+r*(s-1)-h)))
    u,v = cosine(h)
    return f(u), f(v)

def outer(h,r):
    return (r+h)/(r*(r+1+h))

def upper1(h,k):
    return 1-1/(k+h)

def cap(h,k,r):
    return (1-(2-r)/(k+h))/r

# ln(2) by 2 atanh(1/3); geometric bound on omitted positive terms.
x=Q(1,3)
LNLO=fl(2*sum((x**(2*i+1)/(2*i+1) for i in range(45)), Q(0)))
LNHI=ce(LNLO+Q(1,SCALE)+2*x**91/(91*(1-x*x)))

def expneg(y):
    ck(y >= 0, 'exp domain')
    n=0
    while y>Q(1,2):
        y/=2
        n+=1
    terms=[(-y)**i/factorial(i) for i in range(29)]
    lo,hi=fl(sum(terms[:-1])), ce(sum(terms))
    for _ in range(n):
        lo,hi=fl(lo*lo),ce(hi*hi)
    return lo,hi

def powneg(a):
    return expneg(a*LNHI)[0], expneg(a*LNLO)[1]

def pres(g,r):
    e=1+1/r-(r+2)*g
    a=(r+1)*g-1
    ck(e>0 and a>=0, 'lower root domain')
    xl,xu=powneg(1/(r*e))
    yl,yu=powneg(a/e)
    return xl+yl-1,xu+yu-1

def tight(lo,hi,fun):
    ck(lo<hi and fun(lo)[0]>0 and fun(hi)[1]<0,'uncertified sign bracket')
    return lo,hi

def bracket(fun, lower,upper):
    i=(lower*D).__floor__()
    j=(upper*D).__ceil__()
    while j-i>1:
        m=(i+j)//2
        lo,hi=fun(Q(m,D))
        if lo>0:
            i=m
        elif hi<0:
            j=m
        else:
            raise No('indeterminate search sign')
    return tight(Q(i,D),Q(j,D),fun)

@lru_cache(None)
def bband(r):
    return bracket(lambda y:pres(y,r),1/(r+1),(1+1/r)/(r+2))

@lru_cache(None)
def bhs(r):
    return bracket(lambda y:binary(y,r),Q(0),Q(1,2))

@lru_cache(None)
def khs(k):
    ss=(Q(1,2),)*2 if k==3 else bracket(lambda y:sq(y,k),Q(0),Q(1,2))
    rr=(Q(1,3),)*2 if k==5 else bracket(lambda y:rect(y,k),Q(0),Q(1,2))
    return ss,rr

@lru_cache(None)
def powered(k,r):
    if r==1: return khs(k)[1]
    return bracket(lambda y:rect(y,k,r),Q(0),Q(1,2))

def pts(z): return list(map(str,z))

def make():
    lower_roots={str(r):pts(bband(r)) for r in RS}
    binary_roots={str(r):pts(bhs(r)) for r in RS}
    geo={str(k):{'square':pts(khs(k)[0]),'rectangle':pts(khs(k)[1]),'powered':{str(r):pts(powered(k,r)) for r in RS if r<=2}} for k in KS if k>2}
    rows=[]
    for k,r in product(KS,RS):
        lb=bband(r)[0]
        if k==2:
            method='binary-balanced'
            ub=ce(outer(bhs(r)[1],r),D)
        elif r>=2:
            lb=ub=1/r
            method='fresh-vs-transverse'
        else:
            lb=max(lb,Q(1,2))
            ss,rr=khs(k)
            ur=upper1(rr[1],k)
            uc=cap(powered(k,r)[1],k,r)
            ub=ce(min(ur,uc),D)
            method='rectangle' if r==1 or ur<=uc else 'powered-Sperner'
        base=1/r if r>=2 else cap(Q(1),k,r)
        rows.append({'K':k,'r':str(r),'lower':str(lb),'upper':str(ub),
                     'FV_sharded':str(base),'upper_method':method,
                     'relation':'theta' if k>=3 and r>=2 else 'gap',
                     'fractional':'positive' if r==1 else 'zero_infimum'})
    return {'schema':1,'quantity':'expected rooted exact-bucket norm; raw cumulative units',
            'binary_s':binary_roots,'hidden_b':lower_roots,'multiclass_H':geo,
            'rows':rows,'sharp_pairs':12,'partial':'matching exponents below two and strict dimension growth of the lower exponent there remain unresolved'}

def verify(data):
    ck(type(data) is dict and type(data.get('schema')) is int and data['schema']==1,'schema')
    rows=data['rows']
    ck(type(rows) is list and len(rows)==25,'row count')
    seen=set()
    for row in rows:
        k=row['K'];r=rat(row['r'])
        ck(type(k) is int and k in KS and r in RS and (k,r) not in seen,'grid keys')
        seen.add((k,r))
        lb,ub,base=map(rat,(row['lower'],row['upper'],row['FV_sharded']))
        ck(0<lb<=ub<=base,'band order')
        if k>=3 and r>=2:
            ck(lb==ub==1/r and row['relation']=='theta','exact transverse regime')
        else:
            ck(ub<base,'strict baseline gain')
    ck(data==make(),'metadata or exact recomputation')
    ck(outer(bhs(Q(1))[1],Q(1))<Q(5905097047,10**10),'binary one upper')
    ck(outer(bhs(Q(2))[1],Q(2))<Q(1233341,3466682)<Q(355770,10**6),'binary two upper')
    ck(Q(339534857657412,10**15)<=bband(Q(2))[0]<bband(Q(2))[1]<Q(17,50),'binary lower')
    ck(upper1(khs(3)[1][1],3)<Q(710296,10**6) and upper1(khs(5)[1][1],5)==Q(13,16),'Sperner anchors')
    for k in KS[1:]:
        ss,rr=khs(k)
        ck(rr[1]<ss[0] and ss[1]<=Q(1,2),'pressure ordering')
        for r in RS:
            if r<=2:
                hh=powered(k,r)
                ck(rr[0]<=hh[1] and hh[1]<ss[0], 'powered geometry ordering')
    ck(rect(Q(1,3),5)[0] <= 0 <= rect(Q(1,3),5)[1],'exact cosine third')
    for r in RS:
        ck(bband(r)[0]>1/(r+1),'strict above baseline')

def geom():
    # Cross-product contrast for a nonuniform first triple, deterministic tie at equality.
    for h in product(range(5),repeat=3):
        if sum(h)>4: continue
        q=tuple(Q(v,4) for v in h)
        a,b,c=q
        v=(b-c,c-a,a-b) if not a==b==c else (Q(1),Q(-1),Q(0))
        ss=sum(y*y for y in v)
        ck(ss>0 and sum(v)==0 and sum(x*y for x,y in zip(v,q))==0,'contrast')
        inc=[v[i]-sum(x*y for x,y in zip(v,q)) for i in range(3)]
        ck(sum(inc)==0 and sum(x*x for x in inc)/3==ss/3,'ternary variance')
    # Enumerate adaptive two-step strategy paths: coordinate varies with public history.
    a=(Q(1),Q(-1),Q(0)); b=(Q(0),Q(1),Q(-1))
    for reuse in product((False,True),repeat=3):
        e=sum((a[i]+a[j])**2 if reuse[i] else a[i]**2+b[j]**2
              for i,j in product(range(3),repeat=2))/9
        ck(e==Q(4,3),'adaptive covariance sum')
    # A concrete unsafe coalescence and restoration with epsilon labels.
    h=Q(1,4); eps=Q(1,1000)
    ck((1-h)**2+(1-h)**2 < (2*(1-h))**2,'merge increases square')
    ck(abs((1-h)-(1-h-eps))<=eps,'injective encoding bias')
    # Finite-instance leaf accounting, and pivot factor two at both extremes.
    for m in range(1,12):
        for n in range(1,4*m*m+1):
            copies=(n+m*m-1)//(m*m)
            ck(m*copies<=m+Q(n,m),'leaf base fees')
    for a,b in product(range(-5,6),repeat=2):
        ck(abs(a)+abs(b)+abs(a+b)<=2*(abs(a)+abs(b)),'pivot')

def shapes():
    # Rational realizations on log2 sizes; no noninteger powers needed.
    for d,r,H,q in [(2,Q(3,2),Q(9,20),Q(47,40)),(4,Q(1),Q(1,3),Q(2)),
                       (3,Q(3,2),Q(2,5),Q(3,2)),(2,Q(2),Q(1,2),Q(1))]:
        t0=2*q-1-H
        t=r*(2*q-1)-H
        A=d-1+3*H-2*q
        if A < max(0,(H*t-1)/(t+1)): continue
        for ns in product(range(1,6),repeat=d):
            m=max(ns);X=Q(6-m); ws=[Q(m-n) for n in ns]
            V=max(ws);W=sum(ws);Z=max(X+V,2*X-t*V)
            lbase=-A*X-W+H*(2*X-Z)
            ck(lbase<=0,'powered base bound')
            for n,w in zip(ns,ws):
                first=-A*X-W+(Z-2*X)*(1-H)+w*t
                fine=-A*X-W+(Z-2*X)*(1-H)+X-w
                # Original unnormalized coupon expressions in log2 units.
                g1=(2*q-1)*6+sum(ns)-n+(2-2*q+H)*n+Z*(1-H)+(r-1)*(2*q-1)*w
                g2=2*q*6+sum(ns)-m+(H-2*q)*m+Z*(1-H)+n
                ck(g1-6*(d+H)==first and g2-6*(d+H)==fine,'row-count exponents')
                ck(min(first,fine)<=0,'powered shape')
            ck(t-t0==(r-1)*(2*q-1),'weighted pressure shift')

def controls(data):
    # Every perturbation must be rejected; no optimization-sensitive check statements.
    n=0
    def bad(test):
        nonlocal n
        try: test()
        except (No,KeyError,TypeError,ValueError): n+=1;return
        raise No('negative control accepted')
    def change(path,v):
        t=deepcopy(data);cur=t
        for k in path[:-1]: cur=cur[k]
        cur[path[-1]]=v
        bad(lambda:verify(t))
    for seq in ('1e2','0.5','NaN','Infinity','-Infinity','{"a":0,"a":1}'):
        bad(lambda seq=seq:decode(seq))
    for x in ('2/4','01','-0','1.5','1/0','+1',1,True):
        bad(lambda x=x:rat(x))
    for path,v in [
        (['schema'],True),(['rows'],data['rows'][:-1]),(['rows',0,'K'],True),
        (['rows',0,'K'],10),(['rows',1,'r'],'17/6'),(['rows',2,'lower'],'3/8'),
        (['rows',7,'lower'],'2/5'),(['rows',7,'upper'],'3/5'),(['rows',8,'relation'],'gap'),
        (['rows',8,'fractional'],'positive'),(['rows',10,'FV_sharded'],'1'),
        (['rows',6,'upper_method'],'binary-balanced'),(['sharp_pairs'],13),
        (['binary_s','2'],['0','1/2']),(['hidden_b','2'],['1/3','17/50']),
        (['multiclass_H','3','powered','3/2'],['1/2','1/2']),
        (['multiclass_H','5','rectangle'],['1/4','1/3'])]:
        change(path,v)
    bad(lambda:tight(Q(1,4),Q(1,3),lambda h:binary(h,Q(2))))
    bad(lambda:pres(Q(3,8),Q(2)))
    bad(lambda:cosine(Q(2,3)))
    # Independent mathematical falsifications, rather than merely a schema mutation.
    for r in RS:
        bad(lambda r=r:tight(1/(r+1)+Q(1,10**8),1/(r+1)+Q(2,10**8),lambda g:pres(g,r)))
        lo,hi=bhs(r)
        bad(lambda r=r,lo=lo,hi=hi:tight(lo-Q(1,1000),hi-Q(1,1000),lambda h:binary(h,r)))
    for k in KS[1:]:
        ss,rr=khs(k)
        # Substituting the square moment into the strict rectangular theorem must fail.
        bad(lambda k=k,ss=ss:tight(ss[0]-Q(1,10**9),ss[0],lambda h:rect(h,k)))
        bad(lambda k=k:ck(cap(Q(1),k,Q(3,2))<=cap(powered(k,Q(3,2))[0],k,Q(3,2)),'reversed FV saving'))
    bad(lambda:ck(Q(3,5)<=Q(1,2),'dimension-guess K4 r2'))
    bad(lambda:ck(bband(Q(2))[0]<=outer(bhs(Q(1))[1],Q(1))/2,'dividing a scalar exponent'))
    bad(lambda:ck(Q(1,2)+Q(1,10**6)<=Q(1,2),'strictly above half'))
    bad(lambda:ck(2*(Q(1)-Q(1,4))**2 >= (2*(Q(1)-Q(1,4)))**2,'noninjective projected buckets'))
    bad(lambda:ck(sum(x*y for x,y in zip((1,-1,0),(Q(1,2),Q(1,3),Q(1,6))))==0,'unadapted contrast'))
    return n

def main():
    src=Path(__file__).read_text()
    tree=ast.parse(src)
    ck(not any(isinstance(x,ast.Assert) or
               (isinstance(x,ast.Call) and isinstance(x.func,ast.Name) and x.func.id=='float') for x in ast.walk(tree)),'source safety')
    ck(all(re.fullmatch(r'[0-9]+',t.string) for t in tokenize.generate_tokens(io.StringIO(src).readline) if t.type==tokenize.NUMBER),'integer literal discipline')
    p=ROOT/'RESULT.json'
    if sys.argv[1:]==['--generate']:
        p.write_text(json.dumps(make(),ensure_ascii=False,sort_keys=True,indent=2)+'\n')
    else:
        ck(not sys.argv[1:],'unknown option')
    data=decode(p.read_text())
    verify(data);geom();shapes()
    n=controls(data);ck(n>=20,'too few adversarial controls')
    print('PASS: 25 rational bands, 12 sharp, signed rectangle and transverse checks; '+str(n)+' rejected negative controls.')

if __name__=='__main__': main()
