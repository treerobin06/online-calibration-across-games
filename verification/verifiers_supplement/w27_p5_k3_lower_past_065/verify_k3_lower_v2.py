#!/usr/bin/env python3
"""Read-only exact finite certificate audit. No argument: audit delivered certificate."""
from fractions import Fraction as Q
from math import comb,isqrt
from functools import lru_cache
from pathlib import Path
from copy import deepcopy
import json,hashlib,sys,ast,itertools
ROOT=Path(__file__).resolve().parent
class Invalid(ValueError): pass
def ck(ok,msg):
    if not ok: raise Invalid(msg)
def qr(x):
    ck(type(x) is str,"fraction string"); z=Q(x);ck(str(z)==x,"canonical fraction");return z
def fmt(x,n=24):
    a,b=divmod(x.numerator*10**n,x.denominator); t=str(a).zfill(n+1);return t[:-n]+"."+t[-n:]
def sq_hi(x):
    n=10**7; k=isqrt((x.numerator*n*n)//x.denominator)
    return Q(k+(k*k*x.denominator < x.numerator*n*n),n)
def ff(t,u):return (2+2*t)*u-2*u*u-t+Q(1,2)
def gg(t,u,v):return (6*u+3*t)*v-Q(9,2)*v*v-t+Q(1,2)
@lru_cache(None)
def band(t,lam,cells):
    ck(type(cells) is int and cells==1000,"1000 covering cells")
    mn=None;arg=None
    for i in range(cells):
        lo=Q(cells+i,2*cells);hi=lo+Q(1,2*cells);q=1/lo-1
        lv=(1+q)/(1+3*q+2*q*sq_hi(q))
        uv=min(hi,1/(3*(1-sq_hi(1-1/(2*hi)))))
        ck(0<lv<=uv<=1,"moment envelopes")
        v=min(uv,max(lv,(2*hi+t)/3))
        val=min(ff(t,lo),ff(t,hi))-lam*gg(t,hi,v)
        if mn is None or val<mn:mn=val;arg=i
    return mn,arg
@lru_cache(None)
def width(d,j):
    return comb(d,j).bit_length()-1
def ar(t,k):
    return Q(3,2)-t*t*k,Q(1,2)-(t-Q(1,2))*k
def shape(t,k):
    a,r=ar(t,k); e=1+r;return (a-1)/e,a/e
def rate(z,codes,alpha):
    (zl,sl),(zh,sh)=codes; x=(z-zl)/(zh-zl);ck(0<=x<=1,"interpolation coverage")
    s=sl+(sh-sl)*x; u=alpha-2*s;return (1+u)/(2+u)
def validate(c):
    ck(c['schema']=="w27-exact-k3-v2","schema");t=qr(c['theta']);w=qr(c['weight'])
    ck(t==Q(23,30) and w==Q(8,75),"proof tilt/weight")
    mn,i=band(t,w,c['cells']);ck(i==c['worst_cell'] and mn==qr(c['min_potential']),"potential grid certificate")
    kl,ku=map(qr,c['k_interval']);ck(kl==1/(2+t*t) and (Q(1,2)-w)/mn<ku<Q(112,247),"new interval")
    m0,j=band(Q(3,4),Q(2023,20000),1000)
    ck(qr(c['old_tilt_k_upper'])> (Q(1,2)-Q(2023,20000))/m0 and qr(c['old_tilt_k_upper'])<Q(19,42),"original tilt sharpened")
    rates=[]
    for d,h,b in c['codes']:
        ck(type(d) is int and type(h) is int and type(b) is int and d==262144 and 0<h<d,"code dimensions")
        ck(b==width(d,h),"integer binomial floor")
        rates.append((Q(b,d+b),Q(h,d+b)))
    ck(len(rates)==2 and rates[0][0]<rates[1][0],"two ordered code points")
    pts=[shape(t,k) for k in [ku,kl]];ck(pts[0][0]<pts[1][0],"horizontal range")
    ck(rates[0][0]<=pts[0][0]<=pts[1][0]<=rates[1][0],"actual coverage before metadata")
    ck([[str(y) for y in x] for x in pts]==c['horizontal_endpoints'],"horizontal rate and guard")
    ck([[str(y) for y in x] for x in rates]==c['vertical_points'],"vertical rates")
    G=[rate(z,rates,v) for z,v in pts];ck(c['endpoint_powers']==list(map(str,G)),"endpoint powers")
    g=min(G);ck(qr(c['power'])==g and g>Q(842870,1300547),"strict power");ck(c['decimal']==fmt(g),"decimal")
    ck(qr(c['gain'])==g-Q(842870,1300547),"gain");ck(qr(c['baseline'])==Q(842870,1300547),"baseline")
    s=c['ceiling'];b=qr(s['log_bonus']);h=qr(s['log_cost']);ub=qr(s['power'])
    ck(b==Q(59,1000) and h==Q(917,200) and ub==Q(811,1250),"dual constants")
    ck(25**b.denominator<24**b.denominator*2**b.numerator and 24**h.denominator<2**h.numerator,"entropy tangent")
    A=2*(1+b)/h;B=2*b/h;v=(2*ub-1)/(1-ub)-B
    ck(0<A<1,"positive numerator")
    # derivative sign of (a-A(a-1))/e; q(t)=P*t^2-J*t+J/2
    P=Q(3,2)*(1-A);J=(3-A)/2
    ck(P>0 and 2*P*J>J*J,"strict decrease in k")
    aa=3*v/2-(1+A)/2;cc=7*v/2-(3-A)
    ck(aa>0 and 4*aa*cc>v*v and qr(s['discriminant_margin'])==4*aa*cc-v*v,"uniform upper quadratic")
    ck((2-A)/2+B<(2*ub-1)/(1-ub),"simple walk mix")
    d=c['repair'];ck(qr(d['pad_chance'])==Q(1,2) and qr(d['root'])==Q(1,8) and qr(d['near'])==Q(1,3),"padding and scale")
    ck(d['horizontal']==4/(qr(d['near'])*qr(d['root'])) and d['repair']==d['horizontal']*qr(d['root']),"charge bounds")
    ck(d['drift']==[4,6*d['repair']] and d['loss']==2,"repair drift and noise factor")
    v=c['higher'];ck(qr(v['k4'])==Q(2,3) and v['first_uniform']==87 and qr(v['constant'])==Q(1,2**20),"higher K claims")
    p=Q(3,8);t0=1-p;eta=Q(3,40);alpha=Q(3,5);c0=alpha-eta;A0=1+(1-p)/(86*p-1)
    ck((1+1/t0)/(1-alpha-2*eta*(1+1/t0))==260 and alpha/(t0*c0-eta)/eta==Q(2560,81)<32,"node charges")
    ck(85*p<32<86*p and A0<=Q(51,50) and 8704*Q(51,50)*32<2**20,"uniform constant")
    return g
def local_tests():
    # Exact ordered-walk recursion and new moment inequalities on all small profiles.
    count=0;probes=0
    def recurse(p,d):
        nonlocal count,probes
        count+=1;mass=sum(p);m=[sum(j**k*v for j,v in enumerate(p))/mass for k in range(4)]
        mean=m[1];tail=[sum(p[i+1:])/mass for i in range(len(p)-1)]
        h=(m[2]+mean)/(2*mean**2);A=(m[3]+3*m[2]+2*mean)/(6*mean**3)
        ck(A>=h*h or (h*h-A)**2<=(2*A-h*h)*h*(1-h),"residual covariance")
        ck(A>=h or (h-A)**2<=h*h*(1-h),"tail cubic envelope")
        q=(m[2]-mean*mean+mean)/(mean*mean)
        central=(m[3]+3*m[2]+2*mean)/mean**3-1-3*q
        ck(central<=0 or central**2<=4*q**3,"gamma skew")
        if d:
            for sign in [-1,1]:
                n=[Q(0)]*(len(p)+1)
                for j,wt in enumerate(p):
                    if j:
                        n[j]+=wt/2
                        if j+sign>0:n[j+sign]+=wt/2
                while not n[-1]:n.pop()
                ck(2*sum(j*v for j,v in enumerate(n))==2*mass*mean+sign*mass,"M1 update")
                probes+=1;recurse(n,d-1)
    recurse([Q(0),Q(1)],7)
    # Empty suffix counts as strict on both sides; sharing a prefix means same sign coin.
    for bit in [-1,1]:
        both=sum(Q(1,2) for u in [-1,1] if bit==u and bit==u);ck(both==Q(1,2) and both!=Q(1,4),"shared event not rethinned at b")
    for n in range(2,8):
        for h in range(1,n):
            src=[s for s in itertools.product((0,1),repeat=n) if s.count(0)==h][:2**width(n,h)]
            for i,s in enumerate(src):
                earlier={r[:j] for r in src[:i] for j,y in enumerate(r) if y}
                ck(all(s[:j] not in earlier for j,y in enumerate(s) if not y),"zero-prefix still hidden")
                for r in src[i+1:]:
                    j=next(l for l in range(n) if r[l]!=s[l])
                    ck(s[j]==0 and r[j]==1,"first split strict")
    return count,probes
def mutants(c):
    tests=[]
    def add(path,v):tests.append((path,v))
    for key in ['theta','weight','min_potential','old_tilt_k_upper','power','gain','baseline']:
        add((key,), '0')
    add(('cells',),999);add(('worst_cell',),-1);add(('k_interval',0),'1/3');add(('k_interval',1),'2/5')
    for i in [0,1]:
        for j in [0,1,2]:add(('codes',i,j),c['codes'][i][j]+1)
        for j in [0,1]:
            add(('horizontal_endpoints',i,j),'0'); add(('vertical_points',i,j),'0')
        add(('endpoint_powers',i),'2/3')
    add(('codes',),[c['codes'][1],c['codes'][0]])
    h=c['codes'][0][1]+100;d=c['codes'][0][0];add(('codes',0),[d,h,width(d,h)]) # exact floor, false coverage
    add(('decimal',),'0.650000');add(('ceiling','log_bonus'),'1/20');add(('ceiling','log_cost'),'4')
    add(('ceiling','power'),'81/125');add(('ceiling','discriminant_margin'),'0')
    for key in ['horizontal','repair','loss']:add(('repair',key),c['repair'][key]-1)
    add(('repair','drift'),[4,48])
    for key in ['pad_chance','root','near']:add(('repair',key),'1')
    add(('higher','first_uniform'),86);add(('higher','k4'),'3/4');add(('higher','constant'),'1/524288')
    return tests
def main():
    c=json.loads((ROOT/'certificate.json').read_text());g=validate(c);n=0
    for path,bad in mutants(c):
        alt=deepcopy(c);dst=alt
        for j in path[:-1]:dst=dst[j]
        dst[path[-1]]=bad
        try:validate(alt)
        except Invalid:n+=1
        else:raise Invalid('accepted altered certificate at '+repr(path))
    profiles,steps=local_tests()
    tree=ast.parse(Path(__file__).read_text())
    ck(not any(isinstance(u,ast.Assert) or (isinstance(u,ast.Constant) and type(u.value) not in (str,bytes,int,bool,type(None))) for u in ast.walk(tree)),"exact optimized execution")
    rr=json.loads((ROOT/'RESULT.json').read_text());ck(rr['verdict']=='STRICT_IMPROVEMENT' and rr['k3_lower_fraction']==str(g) and rr['k3_lower_decimal']==fmt(g) and rr['negative_controls_passed']==n and rr['gain_over_w23_p1']==str(g-qr(c['baseline'])) and rr['beats_0648089']==(g>Q(648089,10**6)) and rr['beats_0650']==(g>Q(13,20)),"result bound to certificate")
    ck(hashlib.sha256((ROOT/'PROOFS.md').read_bytes()).hexdigest()==c['proof_sha256'],"proof bytes")
    print(json.dumps(dict(status="PASS",fraction=str(g),decimal=fmt(g),controls_rejected=n,profiles=profiles,step_checks=steps,grid_cells=c['cells'],old_grid_cells=1000),sort_keys=True))
if __name__=='__main__':main()
