"""No floats, third-party packages, compiler asserts or external services."""
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
from copy import deepcopy
from itertools import product
from math import factorial
import json,sys
HERE=Path(__file__).resolve().parent
class Reject(ValueError):pass
def ck(v,msg):
    if not v:raise Reject(msg)
def integer_root(x,n):
    lo=0;hi=1<<((x.bit_length()+n-1)//n)
    while hi-lo>1:
        m=(lo+hi)//2
        if m**n<=x:lo=m
        else:hi=m
    ck(lo**n<=x<(lo+1)**n,'integer root')
    return lo
Q=10**23
@lru_cache(None)
def rootpow(j,h):
    u=(2*h).numerator;d=(2*h).denominator
    return integer_root(j**u*Q**d,d)
@lru_cache(None)
def cov(j,h):
    if j==0:return (2*Q,2*Q)
    z=rootpow(j+1,h)+rootpow(j-1,h)-2*rootpow(j,h)
    return z-2,z+2
@lru_cache(None)
def grid_eval(n,h,ws):
    m=(n-1)//2;a=ws
    ck(len(a)==m and all(type(x)==int and x>0 for x in a),'positive shape')
    ck(all(x>=y for x,y in zip(a,a[1:])),'summation by parts')
    lo=[];hi=[];ds=[]
    for i in range(m):
        ll=uu=0;dy=2*Q*a[i]**2
        for j in range(m):
            tl,tu=cov(abs(i-j),h);cl,cu=cov(i+j+1,h)
            ll+=(tl-cu)*a[j];uu+=(tu-cl)*a[j]
            if j<i:dy+=2*a[i]*a[j]*tu
        lo.append(ll);hi.append(uu);ds.append(dy+(ds[-1] if ds else 0))
    ck(min(lo)>0 and min(ds)>0,'strict positive profile and variance')
    tot_hi=sum(x*y for x,y in zip(a,hi));suffix=sum(lo);cum=0;bound=F()
    for i in range(m):
        suffix-=lo[i];cum+=a[i]*lo[i];ni=cum+a[i]*suffix
        ck(ni>0,'crossing threshold')
        bound=max(bound,F(tot_hi*ds[i],ni*ni))
    return bound
def atan(v):
    terms=[(-1)**j*v**(2*j+1)/(2*j+1) for j in range(48)]
    return sum(terms),sum(terms[:-1])
a,b=atan(F(1,5));c,d=atan(F(1,239));pi=(16*a-4*d,16*b-4*c)
def cos_at(fr):
    def terms(x):return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(19))
    xl=fr*pi[0];xu=fr*pi[1]
    return terms(xu)-xu**38/factorial(38),terms(xl)
@lru_cache(None)
def level_grid(m):
    # m log-spaced checkpoints 1,2,...,2**(m-1); phase-free positive weights t**(-H).
    h=F(11,25); Hden=h.denominator
    lowV=highV=m*Q;lowC=highC=0
    for lag in range(m):
        x=2**lag;dlo=integer_root(x**h.numerator*Q**Hden,Hden)
        for joint in (True,False):
            if not joint and lag==0:continue
            y=x+1 if joint else x-1
            nom=Q+rootpow(x,h)-rootpow(y,h)
            ck(nom-1>0,'positive level covariances')
            # Clipping the lower interval at zero is not necessary.
            lo=(nom-1)*Q//(2*(dlo+1));hi=-((-(nom+1)*Q)//(2*dlo))
            mul=m if lag==0 else 2*(m-lag)
            if joint:lowC+=mul*lo;highC+=mul*hi
            else:lowV+=mul*lo;highV+=mul*hi
    return F(lowV,lowV+highC),F(highV,highV+lowC)
def analytic(c):
    q0,q1=level_grid(c['log_grid_count']);g0,g1=map(F,c['log_grid_interval'])
    ck(g0<q0<=q1<g1 and g1-g0<=F(1,10**10),'128-scale obstruction')
    z=F(c['d']);m=c['m'];l=c['l'];M=c['M']
    ck(0<z<F(1,2) and m>0 and l>0 and M>0,'model constants')
    ck(c['sides']==['past-positive','future-negative'],'outward convention')
    a=[F(1)]
    for j in range(1,2*m+1):a.append(a[-1]*(1-z/j))
    B=2*sum(a[:m]);bl=a[m]-1;br=a[m]-a[2*m]
    ck(F(c['Bm'])==B,'marginal endpoint')
    ck(F(c['shared_left'])==bl<0,'left prehistory sign')
    ck(F(c['shared_right'])==br>0,'right prehistory sign')
    ck(0<F(c['joint_gap'])==min(-bl,br),'endpoint conflict')
    ck(F(c['tail_square_majorant'])==z*z*l*l/M,'past tail majorant')
    pl,pu=cos_at(F(11,25));vl,vu=1/(1+pu),1/(1+pl)
    low,high=map(F,c['angle44']);ck(low<vl<=vu<high and high-low<=F(1,10**10),'half angle')
    s,t=map(F,c['sroot']);ck(0<s<t<F(1,2) and cos_at(s)[0]>s/(2+s) and cos_at(t)[1]<t/(2+t),'unique root')
    p,q=map(F,c['benchmark']);ck(p<(1+s)/(2+s)<(1+t)/(2+t)<q and q-p<=F(1,10**10),'benchmark enclosure')
def check(c):
    analytic(c); rows=c['grid'];keys=[(z['n'],z['H']) for z in rows]
    ck(sorted(keys)==sorted(product((32,64,128,256),('0.43','0.435','0.44','0.445'))),'finite grid')
    for z in rows:
        bound=grid_eval(z['n'],F(z['H']),tuple(z['w']))
        cap=F(z['ceiling']);ck(bound<=cap<bound+F(1,10**8),'rounded ceiling')
def true_capacity(d,b):
    D=0;prior=None;u=0
    for x,q in zip(d,b):
        D+=x;u=max(u,D if prior is None else min(D,prior))
        if q is not None:prior=D+q if prior is None else min(prior,D+q)
    return u
def walk(d,b,y):
    for x,q in zip(d,b):
        y-=x
        if y<=0:return True
        if q is not None and y>=q:return False
    return False
def captest():
    count=0
    for d in product((-2,-1,1,2),repeat=3):
      for b in product((None,0,1,3),repeat=3):
        u=0
        for x,q in reversed(list(zip(d,b))):u=max(0,x+(u if q is None else min(q,u)))
        ck(u==true_capacity(d,b),'prefix representation')
        for i in range(6):
            y=F(2*i+1,2);ck(walk(d,b,y)==(y<u),'literal crossing');count+=1
    return count
def cases_for(c):
    cases=[]
    for k,v in [('log_grid_count',127),('log_grid_interval',['0.845','0.8451']),('sides',['past-positive','future-positive']),('d','1/2'),('d','1/20'),('m',7),('M',4095),('l',128),('Bm','2'),('shared_left','0'),('shared_right','0'),('joint_gap','0'),('tail_square_majorant','0'),('sroot',['0.4420','0.44201']),('benchmark',['0.59048','0.59049']),('angle44',['0.84239','0.84240'])]:
        a=deepcopy(c);a[k]=v;cases.append((k,a))
    for k in range(5):
        a=deepcopy(c);r=a['grid'][0]
        if k==0:r['w'][0]=0
        if k==1:r['w'][1]=2*r['w'][0]
        if k==2:r['w'].pop()
        if k==3:r['ceiling']=str(F(r['ceiling'])-F(1,10**8))
        if k==4:a['grid'].pop()
        cases.append(('ray'+str(k),a))
    return cases
def mutate(c):
    cases=cases_for(c)
    for label,a in cases:
        try:check(a)
        except Reject:continue
        raise RuntimeError('unrejected mutation: '+label)
    return len(cases)
if __name__=='__main__':
    cert=json.loads((HERE/'certificate.json').read_text())
    if len(sys.argv)==2:cert=json.loads((sys.stdin.read() if sys.argv[1]=='-' else Path(sys.argv[1]).read_text()))
    check(cert); print('PASS rational Gaussian rays=16; prefix walks='+str(captest())+'; negative controls='+str(mutate(cert))+'; finite endpoint, past-tail and benchmark enclosures checked.')
