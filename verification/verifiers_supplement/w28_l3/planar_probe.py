"""Exact small-horizon screen: a specific ternary nearest-neighbor repeller, one constant forecaster."""
from collections import defaultdict
from fractions import Fraction as R
import json
def run(Tmax):
    sites=[(a,b,3-a-b) for a in range(4) for b in range(4-a)]
    neigh=[[j for j,y in enumerate(sites) if sum(abs(a-b) for a,b in zip(x,y))==2] for x in sites]
    s=sites.index((1,1,1)); h=tuple(int(i==s) for i in range(len(sites)))
    dist={(s,h,0):R(1)}; out={}
    for t in range(1,Tmax+1):
        counts=defaultdict(R); nex=defaultdict(R)
        for (s,h,n),mass in dist.items():
            p=R(1+sites[s][0],6)
            ns=neigh[s]; low=min(h[j] for j in ns); opts=[j for j in ns if h[j]==low]
            for nn,prob in [(n,1-p),(n+1,p)]:
                val=mass*prob;counts[nn]+=val
                if t==Tmax:continue
                for j in opts:
                    hh=h[:j]+(h[j]+1,)+h[j+1:];nex[j,hh,nn]+=val/len(opts)
        if sum(counts.values())!=1:raise ValueError('mass')
        score=sum(m*abs(3*n-t) for n,m in counts.items())
        out[t]=str(score);dist=nex
    return out
if __name__=='__main__':print(json.dumps(run(10),sort_keys=True))
