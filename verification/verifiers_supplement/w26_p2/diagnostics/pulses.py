"""Empirical dyadic-block downward pulses and exact sample allowed heights."""
import math,numpy as np,json
def probe(n,h,kind,seed=91991,T=1<<17):
    rng=np.random.default_rng(seed+n)
    i=n//3
    m=min(i,n-1-i)
    grid=np.arange(1,m+1)
    profiles=[
        np.full(m,math.inf),
        np.r_[0.,np.full(m-1,math.inf)],
        np.r_[np.full(max(0,m-1),2.),math.inf],
        np.r_[np.full(max(0,m-1),5.),math.inf],
        np.r_[6.-(grid[:-1]**h),math.inf],
        np.r_[.5+(m**h-grid[:-1]**h)*1.5,math.inf],
    ]
    vals=[[] for _ in profiles];span=0;c=0
    def allowed(d,bar):
        b=np.minimum.accumulate(d+bar,1)
        z=np.minimum(d[:,1:],b[:,:-1])
        return np.maximum(0,np.max(np.c_[d[:,0],z],axis=1))
    for _ in range(T//2048):
        S=np.zeros((2048,n))
        L=1
        while L<n:
            if kind=='expo': r=rng.exponential(size=(2048,n//L))
            elif kind=='laplace':r=rng.laplace(size=(2048,n//L))
            elif kind=='sparse':r=rng.exponential(size=(2048,n//L))*(rng.random((2048,n//L))<.15)
            else:r=rng.gamma(.3,size=(2048,n//L))
            S.reshape(2048,n//L,L)[:]-=(r*L**h)[:,:,None]
            L*=2
        span+=np.ptp(S,1).sum()
        c+=np.maximum(0,S[:,1]-S[:,0]).sum()
        left=S[:,i,None]-S[:,i-grid]
        right=S[:,i,None]-S[:,i+grid]
        for r,bar in enumerate(profiles):
            vals[r].append(np.stack([allowed(left,bar),allowed(right,bar)]))
    c/=T;out=[]
    for which,parts in enumerate(vals):
        x,y=np.concatenate(parts,axis=1)/c
        low,hi=0,max(x.max(),y.max())
        def means(t):
            return np.maximum(0,x-t).mean(),np.maximum(0,y-t).mean(),np.maximum(0,np.minimum(x,y)-t).mean()
        for _ in range(35):
            t=(low+hi)/2
            a,b,_=means(t)
            if a*b>.05**2: low=t
            else: hi=t
        a,b,j=means(t)
        out.append(dict(profile=which,t=t,A=a,B=b,J=j,events=int((np.minimum(x,y)>t).sum()),log_ratio=math.log(j)/math.log(a*b) if j else None))
    return dict(n=n,i=i,m=m,h=h,kind=kind,c=c,span_over_c=span/T/c,probe=out,T=T)
if __name__=='__main__':
  results=[]
  for kind in ['expo','gamma','laplace','sparse']:
    for n in [4,8,16,32,64,128]:
        r=probe(n,.43,kind)
        print(kind,n,round(r['span_over_c'],3),[(round(row['log_ratio'] or 0,4),row['events']) for row in r['probe']],flush=True)
        results.append(r)
  with open('pulses.json','w') as f:json.dump(results,f,indent=1)
