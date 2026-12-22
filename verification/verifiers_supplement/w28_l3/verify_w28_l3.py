"""Run with python3 -B verify_w28_l3.py; only integer and rational arithmetic."""
from copy import deepcopy
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb, isqrt
from pathlib import Path
import json, os
from planar_probe import run as planar

ROOT=Path(__file__).resolve().parent
_REF_CANDIDATES=(
    Path(os.environ['W27_REF_PATH']) if 'W27_REF_PATH' in os.environ else None,
    ROOT.parent/'w27_p5_k3_lower_past_065'/'PROOFS.md',
    ROOT/'w27_p5_PROOFS.md',
    ROOT.parent.parent/'proofs'/'MULTICLASS_K3_SKIP_TREE_AND_064818_PROOFS.md',
)
REF=next((p for p in _REF_CANDIDATES if p is not None and p.exists()), _REF_CANDIDATES[-1])
HALF=F(1,2)
class Invalid(ValueError):pass
def need(p,msg):
    if not p:raise Invalid(msg)
def sqrtup(x):
    v=x*10**14;j=isqrt(v.numerator//v.denominator)
    j+=int(j*j<v)
    need((j==0 or (j-1)**2<v) and v<=j*j,'directed root')
    return F(j,10**7)
@lru_cache(None)
def cells(n):
    out=[]
    for i in range(n):
        lo=F(n+i,2*n);hi=F(n+i+1,2*n);q=1/lo-1
        low=(1+q)/(1+3*q+2*q*sqrtup(q))
        high=min(hi,1/(3*(1-sqrtup(1-1/(2*hi)))))
        need(0<low<=high<=1,'envelopes')
        out.append((lo,hi,low,high))
    return out
def vert(d,k,w):
    need(0<k<d and 0<w and w==comb(d,k).bit_length()-1,'floor of log binomial')
    return F(w,d+w),F(k,d+w)
def coefs(z,s,Z,S,goal,l):
    c=(S-s)/(Z-z);h=s-c*z;A=1-2*c;q=(2*goal-1)/(1-goal)+2*h
    B=3*HALF-c-3*q/2;L=F(l,100000);J=B-L/2
    need(A>0 and B==L/2+J,'balance')
    return A,q,L,J
def direct(u,v,t,A,q,L,J):
    return (q*(t-HALF)-A*t*t+L*((2+2*t)*u-2*u*u-t+HALF)
            +J*((6*u+3*t)*v-9*v*v/2-t+HALF))
@lru_cache(None)
def mincell(n,theta,A,q,L,J):
    al,be,de=theta
    U2=-A*be**2+L*(2*be-2)
    H2=-A*de**2+J*(3*de-9*HALF)
    best=None
    for i,(lo,hi,vl,vu) in enumerate(cells(n)):
        for u in (lo,hi):
            t=al+be*u
            C=q*(t-HALF)-A*t*t+L*((2+2*t)*u-2*u*u-t+HALF)+J*(-t+HALF)
            H1=de*(q-2*A*t+L*(2*u-1))+J*(6*u+3*t-de)
            if H2>0:
                v=min(vu,max(vl,-H1/(2*H2)))
            else:
                v=vl if H1+H2*(vl+vu)>=0 else vu
            value=C+v*(H1+v*H2)
            if i%251==0:need(value==direct(u,v,t+de*v,A,q,L,J),'quadratic expansion')
            candidate=value-max(U2,0)*(hi-lo)**2/4,i
            if best is None or candidate<best:best=candidate
    m,i=best
    need(m>0,'dual lower bound negative')
    return i,m.numerator*10**8//m.denominator
def word_guards():
    # Independent enumeration of the history-conditional two strict-side probabilities.
    atoms=[]
    for sg in product((-1,1),repeat=3):
        prob=HALF
        for a,b,p in zip(sg,sg[1:],(F(3,4),HALF)):
            prob*=p if a==b else 1-p
        atoms.append(((0,sg[0],2*sg[1],3*sg[2]),prob))
    vals=[]
    for i in range(4):
        lo=F(1)
        for pref in {w[:i+1] for w,_ in atoms}:
            aa=[(w,p) for w,p in atoms if w[:i+1]==pref]
            den=sum(p for _,p in aa)
            for sign in (-1,1):
                lo=min(lo,sum(p for w,p in aa if all(sign*(r-w[i])>0 for r in w[i+1:]))/den)
        vals.append(lo)
    return vals
def cheap(c):
    goal=F(c['goal']);old=F(c['old']);ceil=F(c['ceiling'])
    need(old==F(128112573425731,197649106348099) and old<goal,'record ordering')
    need(ceil==F(811,1250) and goal<ceil<F(13,20),'ceiling ordering')
    need(c['ref_sha256']==sha256(REF.read_bytes()).hexdigest(),'reference identity')
    theta=tuple(map(F,c['theta']));al,be,de=theta
    ts=[al+be*u+de*v for u in (HALF,F(1)) for v in (F(0),u)]
    need(min(ts)>=F(7,10) and max(ts)<=F(7,8),'tilt bounds')
    k,w=c['k'],c['w'];ls=c['lambda_1e5'];rows=c['min_row'];mins=c['min_floor_1e8']
    need(len(k)==len(w)==len(ls)+1==len(rows)+1==len(mins)+1 and len(k)>1,'lengths')
    tab=[vert(c['d'],a,b) for a,b in zip(k,w)]
    need(all(i[0]<j[0] for i,j in zip(tab,tab[1:])),'vertical order')
    zlo=(HALF-F(7,8)**2/2)/(3*HALF)
    zhi=(HALF-F(7,10)**2/3)/(3*HALF-(F(7,8)-HALF)/2)
    need(tab[0][0]<zlo<=zhi<tab[-1][0],'menu coverage')
    need(c['n']>=1,'partition')
    need(list(map(F,c['radial_guards']))==word_guards(),'enumerated radial guard')
    need(F(c['planar_T10'])==planar_at_ten(),'planar finite test')
    return [(c['n'],theta,*coefs(*i,*j,goal,l)) for i,j,l in zip(tab,tab[1:],ls)]
@lru_cache(None)
def planar_at_ten():return F(planar(10)[10])
def audit(c):
    args=cheap(c)
    for a,i,m in zip(args,c['min_row'],c['min_floor_1e8']):
        x,y=mincell(*a)
        need(i==x and m==y,'wrong extrema table')
    return args
def cutoff():
    b=F(59,1000);h=F(917,200)
    need(25**1000<24**1000*2**59 and 24**200<2**917,'log bounds')
    A=2*(1+b)/h;B=2*b/h
    v=(2*F(811,1250)-1)/(1-F(811,1250))-B
    a=(3*v-1-A)/2;c=7*v/2-3+A
    need(a>0 and 4*a*c-v*v==F(9373794156,4051424224225),'quadratic margin')
def controls(c):
    names=[]
    def reject(name,fn):
        try:fn()
        except Invalid:names.append(name);return
        raise Invalid('accepted tamper: '+name)
    def scalar(k,x):
        c1=deepcopy(c);c1[k]=x;return c1
    def member(k,i,x):
        c1=deepcopy(c);c1[k][i]=x;return c1
    for name,bad in [
        ('older-goal',scalar('goal','16/25')),('borrowed-old',scalar('old','16/25')),
        ('false-ceiling',scalar('ceiling','13/20')),('wrong-reference',scalar('ref_sha256','0'*64)),
        ('below-tilt',member('theta',0,'1/3')),('above-tilt',member('theta',1,'1')),
        ('width-low',member('w',0,c['w'][0]-1)),('width-high',member('w',2,c['w'][2]+1)),
        ('wrong-composition',member('k',1,c['k'][1]+1)),('bad-digit-size',scalar('d',3000)),
        ('dropped-lambda',scalar('lambda_1e5',c['lambda_1e5'][:-1])),
        ('empty-grid',scalar('n',0)),('incorrect-radial-first',member('radial_guards',0,'1/2')),
        ('incorrect-radial-middle',member('radial_guards',1,'1/4')),
        ('incorrect-radial-terminal',member('radial_guards',3,'1/2')),
        ('planar-score',scalar('planar_T10','4')),('wrong-min-cell',member('min_row',5,0)),
        ('overstated-cell-margin',member('min_floor_1e8',5,c['min_floor_1e8'][5]+1))]:
        reject(name,lambda bad=bad:audit(bad))
    for idx,name in [(0,'missing-low-coverage'),(-1,'missing-high-coverage')]:
        t=deepcopy(c)
        while True:
            for key in ['k','w','lambda_1e5','min_row','min_floor_1e8']:t[key].pop(idx)
            if (idx==0 and t['k'][0]>=600) or (idx==-1 and t['k'][-1]<=1750):break
        reject(name,lambda:cheap(t))
    # A false dual: genuine point inside the moment envelopes, not a table-fingerprint check.
    a=cheap(c)[5];n,theta,A,q,L,J=a;B=L/2+J
    def crude():
        L2=F(2);J2=B-L2/2
        v=F(1,3);u=HALF;t=theta[0]+theta[1]*u+theta[2]*v
        w=F(1);tt=theta[0]+theta[1]+theta[2]*w
        need(min(direct(u,v,t,A,q,L2,J2),direct(w,w,tt,A,q,L2,J2))>=0,'invalid multipliers')
    reject('false-dual-multiplier',crude)
    return names
def main():
    c=json.loads((ROOT/'CERTIFICATE.json').read_text());audit(c);cutoff()
    print('lower_power='+c['goal']+' previous='+c['old']+' restricted_ceiling='+c['ceiling'])
    print('cells_per_chord='+str(c['n'])+' chords='+str(len(c['lambda_1e5'])))
    print('minima_floor_1e8='+','.join(map(str,c['min_floor_1e8'])))
    print('radial_guards='+','.join(c['radial_guards'])+' planar_T10='+c['planar_T10'])
    neg=controls(c);print('negative_controls='+str(len(neg))+':'+','.join(neg))
    print('PASS')
if __name__=='__main__':main()
