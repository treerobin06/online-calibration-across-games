#!/usr/bin/env python3
"""Exact checks supplementary to PROOFS.md; standard library, no filesystem writes."""
from fractions import Fraction as F
from itertools import product,permutations
import json,sys
def ck(b,msg):
    if not b: raise ValueError(msg)
z=F(0); one=F(1)
r=F(3,2); c=r-1; q=F(13,8); h=F(3,8); k=c*c
t=r*(2*q-1)-h
Ap=1+3*h-2*q+2*q*k
def reserve(a,b):return max(a+b,F(3,2)*a-F(5,3)*b)
def costs(a,b):
    D=reserve(a,b)
    shared=(-Ap-c)*a-b+(1-h)*(D-2*a)
    both=[shared+min(k*a+(t-c)*w,a-(1+c)*w) for w in (z,b)]
    base=(-Ap+2*h)*a-b-(h+c)*D
    return both+[base]
def raw(a,b,X):
    # Base-2 logs of unnormalized fee/overhead; evaluate independently
    # of Ap, t and of the v/W substitution. Constants suppressed.
    mf=X-a; ns=[mf,mf-b]; D=reserve(a,b); unit=(2+h)*X
    logdelta=[-(1-k)*a-r*(mf-n) for n in ns]
    nf=ns[0]; other=ns[1]
    allrun=other+h*nf+(1-h)*D-2*q*logdelta[0]
    out=[]
    for j in range(2):
        n=ns[j]; m=ns[1-j]
        direct=m+(h+r)*n+(1-h)*D+(1-2*q)*logdelta[j]-c*X
        cross=allrun+r*n-c*X
        out.append(min(direct,cross)-unit)
    return out+[allrun+X-r*D-unit]
def game():
    first=(F(1,3),)*3
    future=(F(1,6),F(1,2),F(1,3))
    p0=(F(1,4),F(1,4),F(1,2));p1=(F(3,10),F(3,10),F(2,5));fresh=(F(1,6),F(1,2),F(1,3))
    P=[p0,p1,fresh]; v=(1,-1,0)
    stats=dict.fromkeys(('mass','end_abs','terminal_signed','signed_drift','harm','root_score','miss','tagged'),z)
    for Y in product(range(3),repeat=4):
        Z=[[z]*3 for p in P]; pr=one; drift=z;harm=z;miss=z;tag=z
        for i,y in enumerate(Y):
            mu=first if i<2 else future
            if i==0: j=0
            elif i==1: j=0 if Y[0]==0 else 1
            else:
                # Reuse the positively miscalibrated old label when possible;
                # on the fourth date also depend on the prior outcome.
                opts=[j for j,s in enumerate(ss) if s>0]
                j=opts[0] if opts and (i==2 or Y[2]!=0) else 2
                if j<2:
                    dj=ss[j]*sum(v[a]*(mu[a]-P[j][a]) for a in range(3))
                    harm+=max(z,-dj);drift+=dj;tag+=1
                else:miss+=1
            pr*=mu[y]
            for a in range(3): Z[j][a]+=int(y==a)-P[j][a]
            if i==1:
                ends=[B[0]-B[1] for B in Z[:2]]
                ss=[(x>0)-(x<0) for x in ends]
        for B in Z: ck(sum(B)==0,'invalid categorical ledger')
        signed=sum(s*(B[0]-B[1]) for s,B in zip(ss,Z))
        score=sum(abs(x) for B in Z for x in B)
        ck(score>=signed,'dual norm')
        for name,x in zip(stats, [one,sum(map(abs,ends)),signed,drift,harm,score,miss,tag]):
            stats[name]+=pr*x
    ck(stats['mass']==1 and stats['end_abs']+stats['signed_drift']==stats['terminal_signed'],'predictability')
    ck(stats['harm']==-stats['signed_drift']>0 and stats['miss']+stats['tagged']==2,'adverse drift billing')
    ck(stats['root_score']>=stats['end_abs']-stats['harm'],'signed transfer')
    return {key:str(val) for key,val in stats.items()}
def planar():
    # First visit a center of a planar star; choose one or two corners with
    # equal probability and uniform ordered sample without replacement.
    corn=((2,0),(-1,1),(-1,-1))
    laws=[(p,F(1,6)) for p in permutations(corn,1)]+[(p,F(1,12)) for p in permutations(corn,2)]
    dirs=[(i,j) for i in range(-12,13) for j in range(-12,13) if i or j]
    def prob(a,d):return all(d[0]*x+d[1]*y>0 for x,y in a)
    root=min(sum(w for a,w in laws if prob(a,d)) for d in dirs)
    ck(root==F(1,6),'planar guard')
    return dict(paths=len(laws),directions=len(dirs),min_root_one_sided=str(root),mean_children=str(sum(w*(1+len(a)) for a,w in laws)))
def main():
    ck(t==3 and Ap==-F(5,16),'parameters')
    # cos^2(3pi/8)=(2-sqrt(2))/4; 1-1/q=5/13>0.
    b=2-4*(1-1/q)**2
    ck(b>0 and b*b<2,'pressure inequality')
    rays=[(1,0),(16,3),(2,1),(0,1)]
    rc=[costs(F(a),F(b)) for a,b in rays]
    ck(all(max(x)<=0 for x in rc),'cone rays')
    # All switch points from max reserve, min of the coarse ceilings,
    # and dominant fine vs coarse invoice.
    for x in [F(3,16),F(1,2)]:
        if x==F(3,16):
            ck(1+x==F(3,2)-F(5,3)*x and k+(t-c)*x==1-(1+c)*x,'first knot')
        else: ck(1-(1+c)*x==k,'second knot')
    cases=0; capcases=0; echecks=0
    for X0 in range(5,29):
        X=F(X0)
        for m0 in range(5,X0+1):
            m=F(m0); a=X-m
            H=(2-r)*X+r*m  # log exact nominal capacity
            ck(2*m<=H<=X+m,'capacity range')
            ck(r*m-c*X-H==-X,'repeated powered opening budget');capcases+=1
            for n0 in range(5,m0+1):
                b=m-n0
                ck(costs(a,b)==raw(a,b,X) and max(costs(a,b))<=0,'raw bill');cases+=1
                for n in (m,m-b):
                    w=m-n
                    ck(c*(H-X-n)==-k*a+c*w,'placement multiplier')
                    ck(-(1-k)*a-r*w<=0,'predictable floor exceeds one')
                    # largest possible normalized coupon at level ell
                    for ell in range(0,int(n)+1):
                        ck(r*ell-c*X<=ell+c*(n-X),'raw coupon discount');echecks+=1
    g=(1-(2-r)/(3+h))/r
    ck(g==F(46,81) and g<F(570099,10**6) and g>F(11,20),'rate')
    xlo=F(1269,1394); xhi=F(21,23); s=F(1,200)
    target=F(131,200); ucrit=(2*target-1)/(1-target)
    zstar=(xlo-ucrit)/2
    ck(zstar==F(1133,192372) and s<zstar,'guard threshold')
    bounds=[(1+x)/(2+x) for x in [xlo,xhi]]
    conditional=(1+xlo-2*s)/(2+xlo-2*s)
    ck(conditional>target and max(bounds)<F(2,3),'conditional power thresholds')
    # One realizable exact-price path attaining equality in the endpoint norm bound.
    N=16; n=64; p1=1-F(1,2*8)
    p=[(p1,(1-p1)*F(i,N), (1-p1)*(1-F(i,N))) for i in range(N)]
    ck(len(set(p))==N and all(sum(x)==1 for x in p),'exact prices')
    ys=[n*sum(abs(int(k==0)-a) for k,a in enumerate(x)) for x in p]
    ck(ys==[8]*16 and sum(x*x for x in ys)==N*n,'interpolation equality')
    witness=game();star=planar()
    print(json.dumps(dict(pure_polynomial_endpoint_claimed=False,upper_limsup=str(g),angle_squared_slack=str(2-(2-4*(1-1/q)**2)**2),
       cone_rays=rays,cone_costs=[[str(v) for v in row] for row in rc],dyadic_shapes=cases,capacities=capcases,coupon_checks=echecks,
       charge_floor='5/9',guard_threshold=str(zstar),hypothetical_power=str(conditional),no_loss_range=list(map(str,bounds)),
       signed_paths=81,signed_witness=witness,star=star,exact_interp=dict(T=N*n,N=N,b=8)),sort_keys=True,indent=2))
if __name__=='__main__':main()
