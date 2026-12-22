from fractions import Fraction as F
from math import comb
from itertools import product

def tern(m,ell,t=1):
 n=comb(m,ell); h=(n**t-1).bit_length(); j=(n**t).bit_length()-1-ell*t
 w=h+(m-ell)*t
 return ((w+F(2*j,3))/(h+2*w),(m,ell,t,h,j,w)) if 0<2*j<=w else (F(0),())
def prof(steps,u,v):
 paths=[]
 for a,b,c in product([-1,1],repeat=3):
  x,y,z=steps; P=[0,a*x,a*x+b*y,a*x+b*y+c*z]; prob=(u if b==a else 8-u)*(v if c==b else 8-v)
  paths.append((P,prob))
 out=[]
 for k in range(4):
  prefixes=sorted(set(tuple(p[:k+1]) for p,w in paths)); co=F(1)
  for pre in prefixes:
   ss=[(p,w) for p,w in paths if tuple(p[:k+1])==pre]
   den=sum(w for p,w in ss); z=pre[-1]
   co=min(co,F(min(sum(w for p,w in ss if all(d*(q-z)>0 for q in p[k+1:])) for d in (1,-1)),den))
  out.append((len(set(p[k] for p,_ in paths)),co))
 return tuple(out)
def profiles():
 return sorted(set(prof(s,u,v) for s in product(range(1,6),repeat=3) for u,v in product((2,4,6),repeat=2)))
if __name__=='__main__':
 for m in (64,128,256,512,1024,2048):
  b=max(tern(m,i,4) for i in range(1,1+m//5)); print('ternary',b)
 for m in (8192,32768,65536):
  best=max(tern(m,m*z//1024,1) for z in range(41,60)); print('large-type local search',best)
 from functools import lru_cache
 @lru_cache(None)
 def upper(n,c):
  if c==0:return F(0)
  # n^(-13/100) c^(7/2), strict overest. Obtain single upper on the 100th root
  rhs=F(1,n**13)*c**350; scale=10**10; lo=0;hi=scale
  while lo+1<hi:
   mid=(lo+hi)//2
   if mid**100*rhs.denominator < scale**100*rhs.numerator:lo=mid
   else:hi=mid
  return F(hi,scale)
 pp=profiles(); print('profile count',len(pp))
 for val,p in sorted(((sum(upper(n,c) for n,c in p),p) for p in pp),reverse=True)[:8]: print('binary',val,p)
