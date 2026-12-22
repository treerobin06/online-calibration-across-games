"""Separate small-horizon path/tree check and pointwise formula cross-check."""
from fractions import Fraction as F
from itertools import product
from math import comb
import json
from pathlib import Path
import verify_v58_slice_sub_001 as v
def ck(b): 
    if not b: raise ValueError('independent identity failed')
def M(word):
    sums=[0]*4
    for low in product([1,-1],repeat=len(word)):
        gap=2
        for a,b in zip(word,low):
            gap+=a-b
            if not gap:break
        if gap:
            for j in range(4):sums[j]+=gap**j
    return [F(x,2**len(word)) for x in sums]
def alg(steps):
    masses={2:F(1)}
    for e in steps:
        a={}
        for g,p in masses.items():
            for f in [-1,1]:
                h=g+e-f
                if h:a[h]=a.get(h,0)+p/2
        masses=a
    return [sum(p*g**j for g,p in masses.items()) for j in range(4)]
def run():
    c=json.loads(Path(__file__).with_name('CERT.json').read_text())
    checked=0; ckilled=0
    L,H=map(F,c['theta_interval']); points=[L,H,(L+H)/2]
    raw={t:F(0) for t in points}; polys=[F(0)]*8
    level={():[F(1)]}
    for n in range(8):
        nxt={};mass={t:F(0) for t in points}
        for w,pc in level.items():
            m=M(w);ck(m==alg(w));b=m[0]/m[1]
            for t in points:
                prob=F(1)
                for j,e in enumerate(w):
                    sm=alg(w[:j]);prob*= (1+e*t*sm[0]/sm[1])/2
                ck(prob==sum(v0*t**i for i,v0 in enumerate(pc)))
                raw[t]+=prob*b*b;mass[t]+=prob
            for i,y in enumerate(pc):polys[i]+=y*b*b
            for e in [-1,1]:
                n1=alg(w+(e,));ck(n1[1:]==[m[1]+e*m[0],m[2]+2*e*m[1]+2*m[0],m[3]+3*e*m[2]+6*m[1]+4*e*m[0]])
                ck(n1[0]<=m[0] and 1-n1[0]/m[0]<=b);ckilled+=n1[0]<m[0]
                nxt[w+(e,)]=[(x+e*b*y)/2 for x,y in zip(pc+[F(0)],[F(0)]+pc)]
            checked+=1
        ck(all(p==1 for p in mass.values()));level=nxt
    for t in points:ck(raw[t]==sum(x*t**i for i,x in enumerate(polys)))
    np=0
    for key,t in [('phi_L',L),('psi_L',L),('psi_H',H)]:
        r=c[key];d=r['d'];cs=iter(r['coeff']);idx=[(i,j,F(next(cs),r['scale'])) for j in range(d+1) for i in range(d-j+1) if i+j]
        p=v.hpoly(d,r['coeff'],r['scale']);du0,P=v.drift(t,p)
        for s,t0 in product([F(j,7) for j in range(8)],[F(k,3) for k in range(4)]):
            u=1/(1+s*s);x=(1-t0)/(1-F(29,100)*s*s)+t0*(1+3*s*s+2*s**3)*u*u;vv=u/x
            y=4*x-5;z=4*u-3
            def part(k,l):
                return sum(cc*comb(i,k)*comb(j,l)*([1,1,2][k])*([1,1,2][l])*4**(k+l)*y**(i-k)*z**(j-l) for i,j,cc in idx if i>=k and j>=l)
            dx=x*part(1,0);du=u*part(0,1)
            f=(2+2*t)*u-2*u*u-t+F(1,2);g=(6*u+3*t)*vv-F(9,2)*vv*vv-t+F(1,2)
            A=3*vv+1-4*u;B=2*(1-u)
            tdrift=f+(g-2*f)*dx+(t-F(1,2)-f)*du+(A*A*(dx+x*x*part(2,0))+B*B*(du+u*u*part(0,2)))/2+A*B*x*u*part(1,1)
            ck(tdrift==v.vals(P,x,u) and du==v.vals(du0,x,u));np+=1
    return dict(status='PASS',upper_prefixes=checked,children=checked*2,killing_children=ckilled,operator_point_checks=np,
                finite_K8_as_polynomial_in_theta=[str(z) for z in polys],finite_K8={str(t):str(z) for t,z in raw.items()})
print(json.dumps(run(),sort_keys=True))
