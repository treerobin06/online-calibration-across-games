"""Diagnostic discrete transfer operator for full dyadic siblings, no early exits."""
import numpy as np,math,json

def run(H=.438,B=2,kappa='exp',count=8000,L=30,spacing=(0,1),ts=None):
    r=B**(-H); dx=L/count; v=np.arange(count)*dx
    z=v/r
    def T(cdf):
        # Z'=rZ+Exp CDF integrated, finite difference with linear interpolation
        x=np.interp(z,v,cdf,left=0.,right=cdf[-1])
        return np.exp(-v)*np.cumsum(np.exp(v)*x)*(-math.expm1(-dx))
    cdf=np.ones(count)
    for _ in range(120):cdf=T(1-(1-cdf)**B)
    def rho(g,weights):
        x=np.ones(count)
        for i in range(60):
            scale=0.
            for k in weights:
                c=T(x)
                y=np.cumsum(np.diff(c,prepend=0.)*g**k)
                scale+=math.log(y[-1])
                x=y/y[-1]
        return -scale/len(weights)/math.log(B)
    out=[]
    if ts is None:ts=[-1,-.5,-.2,0,.1,.2,.3,.4,.5,.7,1,1.5,2,3,4]
    for t in ts:
        g=1-np.interp(v+t,v,cdf,left=0,right=1)
        a=rho(sum(g**k for k in range(B))/B,[1])
        b=a
        j=rho(g,[B-1])
        out.append(dict(t=t,a=a,b=b,j=j,p=j/(a+b)))
    return dict(H=H,B=B,spacing=list(spacing),dx=dx,L=L,out=out)
if __name__=='__main__':
    results=[]
    for h in [.438,.42]:
        for B,pat in [(2,(0,1)),(3,(1,)),(4,(1,2)),(5,(2,)),(7,(3,))]:
            z=run(h,B,spacing=pat,count=3000,ts=[-3,-2,-1,0,.5,1,1.5,2,3,4,5,6,7,9])
            results.append(z)
            print(h,B,'plateau',z['out'][3],'worst',min(z['out'],key=lambda row:row['p']),flush=True)
    with open('random_transfer.json','w') as f:json.dump(results,f,indent=1)
