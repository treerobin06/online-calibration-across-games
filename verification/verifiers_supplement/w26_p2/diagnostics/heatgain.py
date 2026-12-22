import math
import numpy as np
import spectra as sp
p=sp.p
def setup(om=.04,deg=48,smooth=.05):
    global C,A,h,det,sc,V,vs,w,c1,v
    sp.setup(deg)
    w=sp.w
    C=sp.removed(om)
    v=sp.s+smooth
    A=np.eye(2)*v-C[:,:,:2,:2]
    h=C[:,:,:2,2]
    V=sp.F0
def values(m,d=0,level=48):
    # E [B u(X)-h ∂u(X)] where cov=BXY=(1,0)-h
    z,wq=np.polynomial.legendre.leggauss(level)
    x=V@np.array([m,d])
    b=x[:,:,2]
    y=x[:,:,:2]
    out=0
    # integration variable t from 0 to infinity
    for tau,wt in zip((z+1)*.5,wq*.5):
        t=tau/(2*v*(1-tau))
        M=np.eye(2)+2*t*A
        inv=np.linalg.inv(M)
        u=(inv@y[...,None])[...,0]
        dmu=(inv@h[...,None])[...,0]
        scale=wt*np.exp(-t*(u*y).sum(-1))/(np.sqrt(np.linalg.det(M))*2*v*(1-tau)**2)
        G=A@inv
        cG=G[:,:,0,0]-G[:,:,1,1]+2j*G[:,:,0,1]
        mu=u[:,:,0]+1j*u[:,:,1]
        g=dmu[:,:,0]+1j*dmu[:,:,1]
        R=(mu**3+3*mu*cG).real
        J=(3*g*(mu**2+cG)).real
        out=out+scale*((b+2*t*(h*u).sum(-1))*R-J)*.25
    return out
def value(m,d=0,**kwargs):
    return w@(values(m,d,**kwargs)@np.array([1,-p,-p]))
if __name__=='__main__':
 for om in [.0,.025,.04,.06,.08,.1]:
    setup(om,deg=24)
    print('om',om)
    for m in [0,.4,.7,.9,1.,1.1,1.2,1.4,1.8,2.5,4,8]:
        x=value(m,level=16)
        dw=[(value(m,r,level=16)-x)/r**2 for r in [.05,.3,.6,1]]
        print(m,round(x,6),round(x-.021*(m*m-1.218),6),np.round(dw,4))
