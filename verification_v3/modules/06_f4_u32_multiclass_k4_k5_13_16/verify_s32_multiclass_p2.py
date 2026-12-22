#!/usr/bin/env python3
"""Independent exact single-band and rectangle certificates. No floating point operations."""
import ast
import copy
import json
import sys
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
NAME = 'U32_P2_MULTICLASS'
GS = {3:451790309585169,4:381434952285221,5:333333333333333,10:221672522513862}
QD = {3:'1.177685465',4:'1.572152429',5:'2',10:'4.294672073'}
PINC = Q(1,10**11)
ETA = Q(1,10**12)
DEL = Q(1,10**10)
SCALE = 10**21

class Rejected(ValueError): pass

def need(condition,why):
    if not condition: raise Rejected(why)

def quo(a,b): return Q(a,b)
def floor(x): return x.numerator//x.denominator
def ceil(x): return -floor(-x)
def down(x): return Q(floor(x*SCALE),SCALE)
def up(x): return -down(-x)
def series_atan(x):
    v=sum(quo((-1)**i*x**(2*i+1),2*i+1) for i in range(20))
    return v,v+quo(x**41,41)
a0,a1=series_atan(Q(1,5)); b0,b1=series_atan(Q(1,239))
PILO,PIHI=down(16*a0-4*b1),up(16*a1-4*b0)

@lru_cache(None)
def rho(H):
    need(0<H<=Q(1,2),'H domain')
    x=up(H*PIHI); y=down(H*PILO)
    def pol(z,last): return sum(quo((-1)**j*z**(2*j),factorial(2*j)) for j in range(last+1))
    return down(pol(x,11)),up(pol(y,12))

def pure_bound(K,s): return 1-quo(1,K+s)
def rhs(K,s,q): return K-2+2*s+min(s,quo(1+s,2*q-s))
def gaussian(K,h):
    rl,rh=rho(h)
    def f(r):
        q=quo(1,1-r)
        return 2*q-rhs(K,h,q)
    return f(rl),f(rh)

@lru_cache(None)
def gauss_bound(K):
    lo,hi=Q(GS[K],10**15),Q(GS[K]+1,10**15)
    need(gaussian(K,lo)[0]>0 and gaussian(K,hi)[1]<0,'Gaussian bracket')
    return lo,hi

def q_inside(K,s):
    lo=Q(1); hi=Q(K)
    for _ in range(46):
        m=quo(lo+hi,2)
        if 2*m<rhs(K,s,m): lo=m
        else: hi=m
    return Q(floor(lo*10**11)-1,10**11)

def design(K,m,l,D):
    g=Q(GS[K],10**15)
    s=Q(floor(g*10**9)-m,10**9); H=s-DEL
    q=q_inside(K,s); ps=quo(q,2*q-1); p=ps+PINC
    rl,rh=rho(H)
    ki=isqrt(floor((quo(1,p)-1)*10**12))
    kap=Q(ki,10**6)
    b=Q(floor(10**10*H*(1-quo(rh,kap))),10**10)
    c=Q(floor(10**6*quo(1,1+rh)),10**6)
    gamma=quo(1-p,451*D*c*c)
    a=pure_bound(K,s)
    ag=pure_bound(K,gauss_bound(K)[0])
    power=Q(ceil(a*10**12),10**12)
    if power==a: power+=Q(1,10**12)
    vals=dict(K=K,H=H,s=s,delta=DEL,q_declared=Q(QD[K]),q_inner=q,
              p=p,pstar=ps,eta=ETA,charge=D,short=l,long=l,a=H,b=b,
              kappa=kap,gamma=gamma,C=4*gamma,c=c,bin_power=ceil(quo(3,H)),
              holder=ceil(quo(1,1-p)),osc_excess=Q(1,10**13),bill_excess=Q(1,10**12),
              exponent=a,log_power=quo(2,K+s),pure_power=power,
              gaussian_lo=gauss_bound(K)[0],gaussian_hi=gauss_bound(K)[1])
    return {key:str(x) for key,x in vals.items()}

def certify(row):
    keys='K H s delta q_declared q_inner p pstar eta charge short long a b kappa gamma C c bin_power holder osc_excess bill_excess exponent log_power pure_power gaussian_lo gaussian_hi'.split()
    need(set(row)==set(keys) and all(type(v) is str for v in row.values()),'schema')
    K,H,s,delta,qd,q,p,ps,eta,D,l,L,a,b,k,g,C,c,B,h,eps,err,alpha,beta,power,gl,gh=map(lambda key:Q(row[key]),keys)
    need(K in GS and K.denominator==1,'class count')
    K=int(K)
    need(0<H<s<Q(1,2) and s==H+delta,'H and Delta')
    need((gl,gh)==gauss_bound(K) and s<gl,'Gaussian comparator')
    rl,rh=rho(H)
    need(0<rl<=rh<k<1 and p*(1+k*k)<=1,'actual cosine and residual angle')
    need(1<q<qd and Q(1,2)<ps<p<1 and ps==quo(q,2*q-1),'integrated power')
    need(p*(1+rl)>1,'strictly beyond Gaussian point exponent')
    need(2*qd>=rhs(K,s,qd) and 2*q<rhs(K,s,q),'rectangle sides')
    t=2*q-1-s; A=K-2+3*s-2*q
    need(t>0 and A>max(0,quo(s*t-1,t+1)) and A<=1+s,'shape sum')
    need(rl>0 and 1-quo(1,qd)<rho(s)[0],'s strictly below Gaussian H at declared q')
    need(0<eta<1 and D>0 and l==L and 3<=l<=36 and l.denominator==1 and a==H,'band geometry')
    need(0<b<=H*(1-quo(rh,k)),'private Lorentzian')
    need(l*a>2 and 0<c<1 and 0<g<C and C>0,'profile parameters')
    e=1-p
    need(B.denominator==1 and 2*B*H>=6,'bin oscillation')
    need(g<=e and 9*D*c*c*g<=quo(e,50),'bounded entropy')
    need(quo(4*C*p,9*(p+C*c*c))>=g,'large displacement')
    # Both profiles identical. z^2 <= l k; low-band z^2/(l k) >= Z.
    z=quo(Q(49,64)*b*(1-quo(2,l*a)),a*a*(quo(1,H)+quo(1,1-H)))
    rnear=rl*(1-quo(PIHI**2,2*l*l))
    gap=g-C*max((1-c*(1+rnear))**2,(1-c*(1+rh))**2)
    need(gap>0 and z*gap>(1+rh)*max(0,p*(1+rh)-1),'low symmetric frequency')
    rfar=quo(rh,1+quo(PILO**2,2*l*l))
    need(1-p*(1+rfar)>C,'high symmetric frequency')
    need((1-rh)*(1-p)>C,'antisymmetric frequency')
    need(h==ceil(quo(1,e)) and 2<=h<=20,'Holder order')
    hi=int(h)
    lam_lo=quo(eta,2**(ceil(quo(3*(l+1),2))+1))
    lam_hi=eta
    bell=[1]
    for j in range(1,hi+1): bell.append(sum(comb(j-1,k)*bell[k] for k in range(j)))
    need(1+(bell[-1]-1)*lam_hi<=2,'Poisson raw moments')
    weight=Q(1,2**floor(quo(7*p*D,5)))
    cost=sum(2*comb(hi,j)*quo(weight**j,lam_lo**(j-1)) for j in range(1,hi+1))
    need(0<quo(2*e*cost,L)<eps<=Q(1,10**7),'Poisson tilt')
    need(eps<err and (2*ps-1)*delta>2*ps*eta+err,'integrated charge')
    cutoff=quo(2,q-1)
    need(1-cutoff*(q-1)<=s and delta+cutoff*q<50,'word cutoff and additive tail')
    need(alpha==pure_bound(K,s) and beta==quo(2,K+s),'rate identity')
    need(alpha<power<pure_bound(K,gl),'pure power comparison')
    if K==5: need(power<Q(13,16) and qd==2,'K5 rational crossing')
    return K

def grid():
    # A finite design search, not an unrestricted optimum. Re-test every winning row below.
    out=[]
    for K,ls,ds in [(3,[8,12,16,24],[56,72,90]),(4,[8,12,16,24],[60,75,92]),(5,[8,12,16,24],[70,84,100]),(10,[12,16,24,32],[85,105,125])]:
        best=None
        for l in ls:
            for D in ds:
                lo,hi=0,16000
                while hi-lo>1:
                    m=(lo+hi)//2
                    try: row=design(K,m,l,D); certify(row)
                    except Rejected: hi=m
                    else: lo=m
                if lo and (best is None or lo>best[0]): best=(lo,design(K,lo,l,D))
        need(best is not None,'no feasible certificate')
        out.append(best[1])
    return {'theorem':NAME,'witnesses':out}

def run(data):
    need(type(data) is dict and set(data)=={'theorem','witnesses'} and data['theorem']==NAME,'theorem')
    need([certify(row) for row in data['witnesses']]==[3,4,5,10],'class list')

def negatives(data):
    tests=[('H','1'),('s','1/2'),('delta','1/10'),('p','1/2'),('pstar','2/3'),
           ('kappa','1'),('b','1'),('bin_power','1'),('gamma','1/2'),('C','99'),
           ('c','1'),('short','2'),('long','3'),('holder','1'),('charge','1'),
           ('eta','1/4'),('osc_excess','1/100'),('bill_excess','1/100'),
           ('q_inner','2'),('q_declared','3/2'),('gaussian_lo','1/3'),
           ('pure_power','13/16'),('exponent','13/16'),('log_power','1/2')]
    for key,x in tests:
        bad=copy.deepcopy(data['witnesses'][2]); need(bad[key]!=x,'inactive tamper')
        bad[key]=x
        try: certify(bad)
        except Rejected as exc:
            print("TAMPER_REJECT",key,str(exc)); continue
        raise Rejected('accepted tamper '+key)
    return len(tests)

def unique(pairs):
    d=dict(pairs); need(len(d)==len(pairs),'duplicate key'); return d
def badnumber(x): raise Rejected('JSON real or special value')
def main():
    tree=ast.parse(Path(__file__).read_text())
    need(not any(isinstance(n,(ast.Div,ast.Assert)) or
                 (isinstance(n,ast.Constant) and type(n.value) in (float,complex))
                 or (isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in ('float','complex','eval','exec')) for n in ast.walk(tree)),'static audit')
    need(2**7<sum(Q(5**j,factorial(j)) for j in range(13)),'exp(5) lower bound')
    need(sum(Q(2**j,factorial(j)) for j in range(11))+2*Q(2**11,factorial(11))<8,'exp(2) upper bound')
    if sys.argv[1:]==['--design']:
        data=grid(); run(data); print(json.dumps(data,indent=2)); return
    target=Path(sys.argv[1]) if len(sys.argv)==2 else HERE.joinpath('RESULT.json')
    data=json.loads(target.read_text(),parse_float=badnumber,parse_constant=badnumber,object_pairs_hook=unique)
    run(data)
    for row in data['witnesses']:
        print('K='+row['K'],'s='+row['s'],'alpha='+row['exponent'],'beta='+row['log_power'],'pure='+row['pure_power'])
    print('NEGATIVE_CONTROLS=%d/%d'%(negatives(data),24))
    print('EXACT_PARAMETERS_AND_INEQUALITIES=PASS NO_FLOAT_LITERAL=1 NO_TRUE_DIVISION=1 NO_ASSERT=1')
if __name__=='__main__':
    try: main()
    except (ValueError,TypeError,ArithmeticError,KeyError,OSError) as exc:
        print('REJECTED:',exc,file=sys.stderr); sys.exit(1)
