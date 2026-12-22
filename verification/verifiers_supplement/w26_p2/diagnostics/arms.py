"""Exploratory finite Gaussian cut correlations. All tails are proxies here."""
import numpy as np, math, json
q=1.22103
def matrix(m,H,kind):
    if kind=='fGn':
        v=np.arange(2*m+1)**(2*H)
    else:
        e=0.5-H
        k=np.arange(1,2*m)
        c=np.cumprod((k-1-e)/(k+e))
        v=np.r_[0,1,1+np.cumsum(1+2*np.cumsum(c))]
    k=np.arange(1,m+1)
    return (v[k,None]+v[None,k]-v[np.abs(k[:,None]-k)])/2,(v[k,None]+v[None,k]-v[k[:,None]+k])/2
def test(n,H,kind):
    m=n//2-1
    C,D=matrix(m,H,kind)
    k=np.arange(1,m)
    a=np.r_[1,np.cumprod(1-H/k)]
    w=np.r_[a[:-1]-a[1:],a[-1]]
    L=np.linalg.inv(np.linalg.cholesky(C))
    ev,vec=np.linalg.eigh(L@D@L.T)
    ww=L.T@vec[:,-1]
    ww/=np.sum(ww)
    rr=w@D@w/(w@C@w)
    r=ev[-1]
    return dict(n=n,m=m,H=H,kind=kind,contact=rr,point_exponent_proxy=1/(1+rr),max_rho=r,min_weight=ww.min(),point_power=1/(1+r))
if __name__=='__main__':
  out=[test(n,h,kind) for h in [0.4420603,0.441,0.438,0.43,0.42,0.4] for kind in ['fGn','spectral'] for n in [4,8,16,32,64,128,256,512,1024,2048]]
  print('q, threshold p, rho=',q,q/(2*q-1),1-1/q)
  for row in out:
    if row['kind']=='fGn' and row['H'] in (0.438,0.4420603): print(*(k+'='+str(round(v,7)) for k,v in row.items() if k!='kind'))
  with open('arms.json','w') as stream: json.dump(out,stream,indent=1)
