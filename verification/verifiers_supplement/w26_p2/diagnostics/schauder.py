import math, numpy as np
from detect import profile
H=.442060315901415
R=math.cos(math.pi*H)
p=1/(1+R)
a=math.sqrt(1-2**(2*H-2))
K=3.90
def setup(z):
    global P,Q,F,A,B,T
    # raw detector (Scenter−average S_{ends})/l^H
    P,Q,F=[profile(z,H,r,s).sum(1)*.5 for r,s in [(1,1),(1,R),(R,1)]]
    A=((1-z)**(1-H)-2*np.maximum(0,-z)**(1-H))/(H*(1-H))
    B=((1+z)**(1-H)-2*np.maximum(0,z)**(1-H))/(H*(1-H))
    T=z
def weights(m,fun,verbose=False):
    v=-(p/K/math.log(2))*m*((A+B)*fun(m*P)-A*fun(m*Q)-B*fun(m*F))
    if verbose:print('minmax',v.min(),v.max(),'mean',v.mean(),'L2',np.mean(v*v)**.5)
    return v
def sinf(t):return lambda x: np.exp(-.5*(a*t)**2)*np.sin(x*t)/t
def erf(t):
    b=math.sqrt(t*t+a*a)
    return lambda x: np.array([math.erf(v/b/math.sqrt(2)) for v in x])
def bump(t):
    b=math.sqrt(t*t+a*a)
    return lambda x: x*(t/b)**3*np.exp(-.5*(x/b)**2)
def clip(t):
    def hinge(x):
        return x*np.array([.5*math.erfc(-v/a/math.sqrt(2)) for v in x])+a*np.exp(-.5*(x/a)**2)/math.sqrt(2*math.pi)
    return lambda x:x-hinge(x-t)+hinge(-x-t)
if __name__=='__main__':
 setup((np.arange(20001)+.5)/20001)
 for name,fn in [('x',lambda x:x),('x^3',lambda x:x**3)]+[(str(i)+'sin',sinf(i)) for i in [1.,1.5,2.,2.5,3.]]+[(str(i)+'clip',clip(i)) for i in [.5,.75,1.,1.5,2.,3.]]+[(str(i)+'bump',bump(i)) for i in [.5,.75,1.]]:
    print(name,end=' ');v=weights(1.104,fn,True)
    print(' '.join('%.5f'%weights(m,fn).mean() for m in [.3,.6,.9,1,1.1,1.5,2,3,4,6,10,20,100]))
 setup(np.linspace(0,1,31))
 for row in zip(T,A,B,P,Q,F,weights(1,lambda x:x),weights(1.104,sinf(1.5))):
    print(*(round(k,4) for k in row))
