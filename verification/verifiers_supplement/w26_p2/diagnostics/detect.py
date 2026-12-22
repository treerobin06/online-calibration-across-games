import numpy as np, math
def profile(z,h,r,s):
    # left drop and right drop at center z in [-1,1] for left amplitude r, right amplitude s
    k=np.where(z>0,s,r)*abs(z)**h
    return np.column_stack((r*(1-z)**h-k,s*(1+z)**h-k))
def penalty(P,tau):
    return (np.maximum(0,np.minimum(P[:,0],P[:,1])-tau)**2+np.maximum(0,np.minimum(-P[:,0],-P[:,1])-tau)**2)
if __name__=='__main__':
 z=np.linspace(-1,1,20000)
 for H in [.395,.42,.44206,.45,.49]:
    r=np.cos(math.pi*H);p=1/(1+r)
    P=profile(z,H,1,1);Q=profile(z,H,1,r)
    print('H',H,'rho',r)
    for tau in [0,.01,.05,.1,.15,.2,.25,.4,.6,.8]:
      c=penalty(P,tau).mean();f=penalty(Q,tau).mean()
      print(tau,c,f,2*f*p/c)
