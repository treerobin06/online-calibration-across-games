"""Symmetric Gaussian barrier rate probe for arbitrary new thresholds."""
import json,math
import numpy as np
from arms import matrix,q

def orthant(K,r):
    # Lawson-Hanson dual active set, includes the possibility of slack contacts.
    n=len(r)
    if not max(r)>0: return 0.
    s=np.sqrt(np.diag(K))
    r=r/s; K=K/s[:,None]/s[None,:]
    a=np.zeros(n); active=np.zeros(n,bool)
    for _ in range(10*n+10):
        z=r-K@a
        z[active]=-np.inf
        k=z.argmax()
        if z[k]<=2e-11:
            if max(r-K@a)>1e-7 or min(a)<-1e-7 or abs((r-K@a)@a)>1e-6: raise ValueError('KKT')
            return (r@a)/2
        active[k]=True
        for _ in range(n+1):
            b=np.zeros(n)
            b[active]=np.linalg.solve(K[np.ix_(active,active)],r[active])
            if min(b[active])>0:
                a=b;break
            mask=(b<=0)&active
            u=np.min(a[mask]/(a[mask]-b[mask]))
            a+=u*(b-a)
            active &= a>1e-13
            a[~active]=0
        else: raise ValueError('inner loop')
    raise ValueError('outer loop')

def best(K,bar,y):
    # Reduction after all contacts valid for concave increasing variances,
    # if not exact, we check all k in the small runs.
    v=np.diag(K)
    best=math.inf;kstar=-1
    m=len(bar)
    for k in reversed(range(len(v))):
        if y*y/(2*v[k])>best: continue
        ids=[*range(min(m,k)),k]
        rate=orthant(K[np.ix_(ids,ids)],np.r_[y-bar[:k],y])
        if rate<best:best,kstar=rate,k+1
    return best,kstar

def test(n,h,kind):
    N=n//2-1; m=max(0,int(N**.56)-1)
    C,D=matrix(N,h,kind)
    if m:
        a=np.r_[1,np.cumprod(1-h/np.arange(1,m))]
        w=np.r_[a[:-1]-a[1:],a[-1]]
        d=(C+D)[:m,:m]@w
        v=w@C[:m,:m]@w
        Y=2*np.sqrt(v*C[m-1,m-1])
        bar=Y-d
    else:
        Y=1;bar=np.array([])
    grid=np.linspace(0,Y,45)
    diag=[]
    for y in grid:
        I,u=best(C,bar,y)
        J,v=best(C+D,bar,y)
        diag.append(dict(y=float(y),I=I,K=2*J,u=u,v=v,delta=2*J-I))
    imax=diag[-1]['I']
    pc=diag[-1]['K']/(2*imax)
    opt=max(row['delta'] for row in diag)
    pstar=.5+.5*opt/imax
    return dict(n=n,H=h,kind=kind,m=m,barrier=bar.tolist(),Y=Y,pc=pc,grid_power=pstar,rates=diag)
if __name__=='__main__':
    results=[]
    for h in [.438,.42,.4]:
        for kind in ['fGn','spectral']:
            for n in [4,8,16,32,64,128,256]:
                row=test(n,h,kind)
                print(h,kind,n,row['m'],row['pc'],row['grid_power'],flush=True)
                results.append(row)
    with open('rateprobe.json','w') as f: json.dump(results,f,indent=1)
