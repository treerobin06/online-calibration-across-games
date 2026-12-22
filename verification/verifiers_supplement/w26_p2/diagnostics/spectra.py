"""Physical operators as frequency responses in normalized log-distance."""
import numpy as np, math
from specdata import grid, Kh, H,R,p
s=1-2**(2*H-2)
f=(s/(1-s))**.5
k0=Kh(0)
a0=(k0*(1+R)/2)**.5
b0=(k0*(1-R)/2)**.5
def F(z,o):
    # outputs by z, test j=0,1,2 joint,left-only,right-only,
    # rows Y,D,B, columns common +, anti − 
    h=H+1j*o
    t=np.maximum(-z,1e-100)
    q=np.maximum(z,1e-100)
    a=(1-z)**h
    b=(1+z)**h
    A=(1-z)**(1-h)
    B=(1+z)**(1-h)
    l=a*.5-t**h;r=b*.5-q**h
    u=np.conj((A-2*t**(1-h))/(h*(1-h)))
    v=np.conj((B-2*q**(1-h))/(h*(1-h)))
    k=Kh(o);rho=R/np.cosh(math.pi*o)
    g=(k*(1+rho)*.5)**.5;d=(k*(1-rho)*.5)**.5
    L=np.stack([l,f*.5*a,u/k],axis=-1)
    M=np.stack([r,-f*.5*b,v/k],axis=-1)
    LL=L+rho*M;LL[:,2]=L[:,2]
    RR=M+rho*L;RR[:,2]=M[:,2]
    t1=(L+M);t1[:,2]/=(1+rho)
    t2=L-M;t2[:,2]/=(1-rho)
    return np.stack([g*np.stack([t1,LL,RR],axis=1),d*np.stack([t2,LL,-RR],axis=1)],axis=-1)
def setup(deg=64):
    global z,w,F0
    z,w=grid(deg)
    F0=F(z,0).real/np.array([a0,b0])
def removed(om,deg=10):
    r,t=np.polynomial.legendre.leggauss(deg)
    cv=0
    for o,v in zip(.5*(r+1)*om,t*.5*om/math.pi):
        f=F(z,o)
        cv+=v*(f@np.swapaxes(f.conj(),-1,-2)).real
    return cv
def lookup(om):
    o=F(z,om)
    k=(abs(o)**2)
    v=np.einsum('i,ijkl->jkl',w,k)
    p0=np.array([a0,b0])
    d=o/p0-F0
    u=np.einsum('i,ijkl->jkl',w,abs(d/om)**2)
    return v,u
if __name__=='__main__':
 setup()
 for om in [1e-5,.03,.05,.08,.1,.15,.2,.3,.4]:
    v,u=lookup(om)
    print(om,'norm (j,L)',v[:2].round(4).tolist(),'err',u[:2].round(4).tolist())
    c=removed(om)
    print('trace lost',np.einsum('i,ijkk->j',w,c[:,:,:2,:2]).round(4),'max',np.linalg.eigvalsh(c[:,:,:2,:2]).max(-1).max(0).round(5),'cvnorm',np.linalg.norm(c[:,:,:2,2],axis=-1).max(0).round(4))
