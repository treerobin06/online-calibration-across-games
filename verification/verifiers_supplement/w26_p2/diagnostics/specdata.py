import math
import numpy as np
from schauder import H,R,p,K
def Kh(o):
    s=1.
    res=H/(H**2+o**2)
    for i in range(1,600):
        s=s*(2*H if i==1 else (i-1-2*H))/i
        res=res+s*(i-H)/((i-H)**2+o**2)
    return res
def fourier(z,o):
    # left/right shift response to drop m. right is negative z
    h=H+1j*o
    l=(1-z)**h -2*np.maximum(-z,1e-100)**h
    r=(1+z)**h -2*np.maximum(z,1e-100)**h
    # A,B through adjoint
    u=((1-z)**(1-h)-2*np.maximum(-z,1e-100)**(1-h))/(h*(1-h))
    v=((1+z)**(1-h)-2*np.maximum(z,1e-100)**(1-h))/(h*(1-h))
    k=Kh(o)
    rh=R/np.cosh(math.pi*o)
    # responses from Z+, W-
    a=np.sqrt(k*(1+rh)/2)
    b=np.sqrt(k*(1-rh)/2)
    d=np.stack([a*(l+r)*.5,b*(l-r)*.5],axis=-1)
    # response from Vstar/whitened Y dual
    w=np.stack([(u+v)/(2*a),(u-v)/(2*b)],axis=-1)
    # predictions from left and right
    dl=(l+rh*r)*.5
    dr=(r+rh*l)*.5
    wl=u/k
    wr=v/k
    # individual contributions
    return d,w,dl,dr,wl,wr
def grid(num=80):
    z,w=np.polynomial.legendre.leggauss(num)
    z=(z+1)/2;w=w*z;z=z*z
    z=np.r_[-z,z];w=np.r_[w,w]/2
    return z,w
if __name__=='__main__':
 z,w=grid()
 for k in [0,.01,.02,.05,.08,.1,.15,.2,.25,.3,.4,.5,.7,1,1.5,2,3,5,7,10,20,50]:
    with np.errstate(invalid='ignore'):
        d,b,dl,dr,bl,br=fourier(z,k)
    print(k,round(Kh(k),4),'Y B L',np.round(w@abs(d)**2,4),np.round(w@abs(b)**2,4),round((w@abs(dl)**2)*Kh(k),4),round((w@abs(bl)**2)*Kh(k),4),'gap',round(p*(R-R/math.cosh(math.pi*k)),5))
