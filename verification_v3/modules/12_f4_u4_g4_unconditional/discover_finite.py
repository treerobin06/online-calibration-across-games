"""Optional discovery only. SciPy is NOT required by the exact verifier."""
import json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def policy(T):
    # Reversal-by-complement symmetry: generate full policy; no symmetry assumption needed.
    K=2**T; J=9; off=(K-1)*J; top=off+K*J; nd=top+1
    rr=[]; cc=[]; vv=[]; be=[]; re=[]; ce=[]
    def row(items):
        i=len(be); be.append(0)
        for j,v in items: rr.append(i); cc.append(j); vv.append(v)
    for i in range(K-1):
        re.extend([i]*J); ce.extend(range(i*J,(i+1)*J))
    eq=coo_matrix((np.ones(len(re)),(re,ce)),shape=(K-1,nd))
    for y in range(K):
        bits=[(y>>b)&1 for b in reversed(range(T))]; i=0; hist=[]
        for b in bits: hist.append((i,b)); i=2*i+1+b
        for j in range(J):
            a=off+y*J+j
            for d in [-1,1]:
                row([(J*i+j,d*(8*b-j)) for i,b in hist]+[(a,-1)])
        row([(off+y*J+j,1) for j in range(J)]+[(top,-1)])
    ub=coo_matrix((vv,(rr,cc)),shape=(len(be),nd)); c=np.zeros(nd); c[-1]=1
    sol=linprog(c,A_eq=eq,b_eq=np.ones(K-1),A_ub=ub,b_ub=be,method='highs-ipm')
    if not sol.success: raise ValueError(sol.message)
    w=[]; S=10**9
    for v in sol.x[:off].reshape(-1,J):
        v=np.maximum(v,0); v=v/v.sum()*S; z=np.floor(v).astype('int64'); r=S-int(z.sum())
        if not 0<=r<=J: raise ValueError('rounding')
        for j in np.argsort(z-v)[:r]: z[j]+=1
        w.append(z.tolist())
    return dict(total=S,weights=w)
if __name__=='__main__':
    Path('finite_policies.json').write_text(json.dumps({str(t):policy(t) for t in (7,8)},separators=(',',':'))+'\n')
