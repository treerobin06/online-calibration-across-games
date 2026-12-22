import numpy as np,json,sys,scipy
from scipy.optimize import linprog
from itertools import product
from pathlib import Path
I=lambda d:[(i,j) for j in range(d+1) for i in range(d-j+1) if i+j]
def grid(n,k):
 s,t=np.meshgrid(np.linspace(0,1,n),np.linspace(0,1,k),indexing='ij')
 return s.ravel(),t.ravel()
def data(th,d,s,t):
 u=1/(1+s*s);x=(1-t)/(1-.29*s*s)+t*(1+3*s*s+2*s**3)*u*u
 v=u/x; A=3*v+1-4*u; B=2*(1-u); F=(2+2*th)*u-2*u*u-th+.5; G=(6*u+3*th)*v-4.5*v*v-th+.5
 Y=4*x-5;Z=4*u-3; nx=4*x;nu=4*u
 cols=[];dus=[]
 for i,j in I(d):
  dx=i*nx*Y**max(i-1,0)*Z**j
  du=j*nu*Z**max(j-1,0)*Y**i
  dxx=dx+i*(i-1)*nx*nx*Y**max(i-2,0)*Z**j
  duu=du+j*(j-1)*nu*nu*Z**max(j-2,0)*Y**i
  dxu=i*j*nx*nu*Y**max(i-1,0)*Z**max(j-1,0)
  cols.append((G-2*F)*dx+(th-.5-F)*du+.5*(A*A*dxx+2*A*B*dxu+B*B*duu))
  dus.append(du)
 return F,np.array(cols).T,np.array(dus).T
def fit(th,d,refine):
 # h is phi or -psi: same positive derivative inequality.
 rows=[]
 for sign in [1,-1]:
  s,t=grid(25,7);F,L,Du=data(th,d,s,t)
  if refine: F2,L2,Du2=data(th,d,*grid(241,41))
  eps=2e-5 if refine else 1e-5
  obj=np.r_[np.zeros(len(I(d))),-1]
  for k in range(28 if refine else 1):
   m=len(F); AA=np.block([[-L,np.ones((m,1))],[-Du,np.zeros((m,1))]])
   res=linprog(obj,A_ub=AA,b_ub=np.r_[sign*F,np.full(m,-eps)],bounds=[(-.25,.25)]*(len(obj)-1)+[(None,None)],method='highs')
   if not res.success:
    res=linprog(obj,A_ub=AA,b_ub=np.r_[sign*F,np.full(m,-eps)],bounds=[(-.25,.25)]*(len(obj)-1)+[(None,None)],method='highs-ipm',options={'presolve':False})
   if not res.success or np.max(AA@res.x-np.r_[sign*F,np.full(m,-eps)])>2e-6: raise ValueError('solver or grid residual: '+str(res.message))
   c=res.x[:-1]; bound=res.x[-1]
   if not refine: break
   slack0=sign*F2+L2@c-bound; slack1=Du2@c-eps
   ix=np.unique(np.r_[np.argsort(slack0)[:12],np.argsort(slack1)[:12]])
   if min(slack0.min(),slack1.min())>=-1.e-7:break
   F=np.r_[F,F2[ix]];L=np.r_[L,L2[ix]];Du=np.r_[Du,Du2[ix]]
  rows.append(dict(val=bound*sign,coeff=(c*sign).tolist(),iterations=k+1))
 f,g=rows
 K=.5/g['val'];a=1.5-th*th*K;r=.5-(th-.5)*K;gs=(2*a+r)/(3*a+2*r)
 return dict(theta=th,d=d,refine=refine,phi=f,psi=g,g_lb=gs,spread_slack=f['val']-th*th)
if __name__=='__main__':
 from concurrent.futures import ProcessPoolExecutor
 if sys.argv[1]=='scan':
  pts=list(product([1.25,1.255,1.26,1.265,1.27,1.275,1.28,1.29,1.3,1.35,1.45,1.55,1.65,1.75,1.85,1.95],range(4,9),[False]))
 else: pts=[(float(t),int(d),True) for t,d in zip(sys.argv[2::2],sys.argv[3::2])]
 with ProcessPoolExecutor(max_workers=4) as ex:
  for row in ex.map(fit,*zip(*pts)):
   print(json.dumps(row),flush=True)
