from math import *
from fractions import Fraction as Q
import json
P=json.load(open('CERT.json'));O=json.load(open('FROZEN_OLD.json'))
def mk(T):
 from alias_probe import prof
 d,a,b=map(lambda x:float(Q(x)),T['short']);L,A,B=map(lambda x:float(Q(x)),T['long'])
 gamma,C,c=map(lambda k:float(Q(T[k])),('gamma','C','c'))
 def mixture(l,a,b,w,u):
  K=pi/l;S=sqrt(2*b/(l*(K*K+a*a)));sz=l-2*tanh(a*l/2)/a
  cr=sqrt(b/(a*a*sz))*a*a/b*2*S/K
  co=(S*l/2 if abs(K-w)<1e-12 else 2*K*S*cos(l*w/2)/(K*K-w*w))
  return ((1-u)*prof(l,a,b,w)+u*co)/sqrt((1-u)**2+2*u*(1-u)*cr+u*u)
 u1,u2=map(lambda x:float(Q(x)),T.get('mix',['0','0']))
 def cap(H,w):
  k=H/(H*H+w*w);cj=1
  for j in range(1,257):
   cj*=2*H if j==1 else (j-1-2*H)/j;jh=j-H;k+=cj*jh/(jh*jh+w*w)
  R=cos(pi*H)/cosh(pi*w);z,W=mixture(d,a,b,w,u1),mixture(L,A,B,w,u2)
  return min(1/v+(gamma*z*z-C*(z-c*W*v)**2)/(d*k*v*v) for v in [1+R,1-R])
 def critical(allw):
  l,h=.433,.438
  for _ in range(25):
   m=(l+h)/2; ps=(1+m/2)/(1+m)
   if allw:
    # Rough locate and ternary local in each sampled basin. Here probe frequencies through 2; certified results separate.
    fs=[j/500 for j in range(181)]; cs=[cap(m,w) for w in fs]; idx=cs.index(min(cs)); lw=fs[max(0,idx-1)];hi=fs[min(len(fs)-1,idx+1)]
    for j in range(15):
     x=(2*lw+hi)/3;y=(lw+2*hi)/3
     if cap(m,x)<cap(m,y):hi=y
     else:lw=x
    freq=(hi+lw)/2; pc=min(cs[0],cap(m,freq));freq=0 if pc==cs[0] else freq
   else: pc=cap(m,0);freq=0
   if pc>ps:h=m
   else:l=m
  return m,(1+m)/(2+m),freq,pc
 print('domain frozen T, no charge: dc',critical(False),'low band',critical(True))
 for w in [0,.04,.08,.09,.1,.2,1]:
  H=float(Q(T['H']));print('fixed H',H,'w',w,'cap',cap(H,w),'g floor',1/(2*cap(H,w)))
for name,T in [('old',O),('new',P)]:print(name);mk(T)
