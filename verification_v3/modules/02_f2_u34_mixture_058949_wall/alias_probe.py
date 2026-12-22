from math import *
import json
from fractions import Fraction as Q
T=json.load(open("CERT.json"));H,p,kap=map(lambda k:float(Q(T[k])),("H","p","kappa"))
def spec(H,w):
 c=1.; k=H/(H*H+w*w)
 for j in range(1,17):
  c*=2*H if j==1 else (j-1-2*H)/j
  v=j-H;k+=c*v/(v*v+w*w)
 return k
def prof(d,a,b,w):
 t=tanh(d*a/2);B=d-2*t/a;s=sqrt(b/(a*a*B))
 return (s*B if w==0 else 2*s*(a*a*sin(d*w/2)/w-a*t*cos(d*w/2))/(a*a+w*w))
def calc(H,n):
 for name in ['short','long']:
  d,a,b=map(lambda v:float(Q(v)),T[name]);rho=cos(pi*H)
  vals=[]
  for j in range(161):
   D=0.;theta=pi*j/(160*d)
   for m in range(-n,n+1):
    w=abs(theta+2*pi*m/d);k=spec(H,w)
    if name=='short':k*=1-rho/(cosh(pi*w)*kap)
    z=prof(d,a,b,w)
    D+=z*z/d*((a*a+w*w)/b-1/k)
   vals.append(D)
  print(name,n, min(vals),max(vals), 'theta-index',vals.index(min(vals)))
if __name__=='__main__':
 for n in [1,2,4,8,16]:calc(H,n)
