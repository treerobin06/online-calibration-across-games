from fractions import Fraction as Q
from math import gcd,lcm
def norm(a):
 a=list(a)
 while a and a[-1]==0:a.pop()
 return tuple(a)
def add(a,b):
 if len(a)<len(b):return add(b,a)
 return norm((a[i]+x for i,x in enumerate(b))) if len(a)==len(b) else tuple(a[i]+x for i,x in enumerate(b))+a[len(b):]
def mul(a,b):
 c=[0]*(len(a)+len(b))
 for i,x in enumerate(a):
  if x:
   for j,y in enumerate(b):c[i+j]+=x*y
 return norm(c)
def divrem(a,b):
 assert b
 q=[0]*max(0,len(a)-len(b)+1)
 while len(a)>=len(b):
  i=len(a)-len(b)
  q[i]=w=Q(a[-1],b[-1])
  a=add(a,(0,)*i+tuple(-w*x for x in b))
 return tuple(q),a
def prim(a):
 d=lcm(*(x.denominator for x in a));b=[int(d*x) for x in a]
 g=gcd(*b)*(1 if b[-1]>0 else -1)
 return tuple(x//g for x in b)
class P(tuple):
 def __new__(cls,x):return super().__new__(cls,norm(x if type(x) in (tuple,P,list) else (x,)))
 def __add__(x,y):return P(add(x,P(y)))
 __radd__=__add__
 def __neg__(x):return P(tuple(-i for i in x))
 def __sub__(x,y):return x+-P(y)
 def __rsub__(x,y):return P(y)+-x
 def __mul__(x,y):return P(mul(x,P(y)))
 __rmul__=__mul__
 def __pow__(x,n):
  z=P(1)
  for i in range(n):z=z*x
  return z
 def __floordiv__(x,y):
  q,r=divrem(x,P(y));assert not r,(x,y,r)
  return P(q)
 def ev(x,y):
  z=0
  for k in reversed(x):z=z*y+k
  return z
 def diff(x):return P(tuple(i*z for i,z in enumerate(x))[1:])
def disc(a,b,c,d):return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
k=P((0,1))
D=2*(1+k)**2*(4+8*k-k*k)
X=5+2*k+2*k*k
U=(1+k)*(1+3*k+4*k*k)
W=D//2-2*U
C=disc(X,X-U,-2*W,W)//W
def disc4(a,b,c,d,e):
 I=12*a*e-3*b*d+c*c
 J=72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
 return 4*I**3-J**2
def det_int(m):
 n=len(m);A=list(map(list,m));sign=1;D=1
 for i in range(n-1):
  if A[i][i]==0:
   k=next((k for k in range(i+1,n) if A[k][i]),None)
   if k is None:return 0
   A[i],A[k]=A[k],A[i];sign=-sign
  for z in range(i+1,n):
   for j in range(i+1,n):
    v=A[i][i]*A[z][j]-A[z][i]*A[i][j];assert v%D==0
    A[z][j]=v//D
  D=A[i][i]
 return sign*A[-1][-1]
def res(M,R):
 a=len(M)-1;b=len(R)-1
 mat=[(0,)*i+tuple(M)+(0,)*(b-i-1) for i in range(b)]+[(0,)*i+tuple(R)+(0,)*(a-i-1) for i in range(a)]
 return det_int(mat)
def value_poly():
 vals=[]
 for f in range(33):
  # F=3/2-2U-X-U^2/(4X)-Z
  Z4=(6-4*f)*X*D-8*U*X-4*X*X-U*U
  H=4*X
  R=disc4(X*H,(2*X-U)*H,(X+3*U-D)*H,(3*U-D//2)*H+Z4,Z4)
  R=P(tuple(map(int,R)))
  vals.append(res(prim(C),R))
 out=P(0);b=P(1)
 for i,v in enumerate(vals):
  out+=b*vals[0];vals=[v-u for u,v in zip(vals,vals[1:])];b=b*(k-i)//(i+1)
 return prim(out)
def moddiv(a,b,p):
 u=pow(b[-1],-1,p)
 while len(a)>=len(b):
  i=len(a)-len(b)
  v=u*a[-1]%p
  a=norm(a[:i]+tuple((x-v*y)%p for x,y in zip(a[i:],b)))
 return a
def modpow(a,n,r,p):
 t=(1,)
 while n:
  if n&1:t=moddiv(tuple(x%p for x in mul(t,a)),r,p)
  a=moddiv(tuple(x%p for x in mul(a,a)),r,p)
  n>>=1
 return t
def irr(a,p):
 n=len(a)-1;r=norm(x%p for x in a)
 if len(r)!=len(a):return False
 b=(0,1)
 for i in range(n):
  b=modpow(b,p,r,p)
  if i+1==n//2:
   u=norm(x%p for x in add(b,(0,-1)));v=r
   while u:v,u=u,moddiv(v,u,p)
   if len(v)>1:return False
 return b==(0,1)
# Real embedding; arithmetic uses the tower, order uses a certified box.
from functools import total_ordering,cache
def need(ok,why='certificate rejected'):
 if not ok:raise ValueError(why)
def isolate(P,a,b):
 # Derivative on a + (b-a)*t, 0 <= t <= 1.
 d=P.diff().ev(a+(b-a)*k)
 need(P.ev(a)*P.ev(b)<0 and abs(d[0])>sum(map(abs,d[1:])), 'not an isolator')
def cut(fn,a,b,bits):
 s=fn(a)>0;need(s!=(fn(b)>0))
 for _ in range(bits):
  m=(a+b)*Q(1,2)
  y=fn(m);need(y!=0)
  if (y>0)==s:a=m
  else:b=m
 return a,b
def Box(z,lo,hi):
 return (sum(w*(a if w>=0 else b) for w,a,b in zip(z,lo,hi)),
         sum(w*(b if w>=0 else a) for w,a,b in zip(z,lo,hi)))
def intsolve(A,b):
 # Fraction-free forward elimination.
 n=len(b)
 m=[list(row)+[z] for row,z in zip(A,b)]
 old=1
 for j in range(n):
  p=next(i for i in range(j,n) if m[i][j])
  m[p],m[j]=m[j],m[p]
  a=m[j][j]
  for i in range(j+1,n):
   for q in range(j+1,n+1):
    u=a*m[i][q]-m[i][j]*m[j][q];need(u%old==0)
    m[i][q]=u//old
  old=a
 x=[None]*n
 for i in range(n-1,-1,-1):
  x[i]=Q(m[i][-1]-sum(m[i][j]*x[j] for j in range(i+1,n)),m[i][i])
 return x
@total_ordering
class K:
 __slots__=('z','d')
 def __init__(self,v,d=1):
  if type(v) is K:self.z,self.d=v.z,v.d;return
  if type(v) in (int,Q):v=(v,)
  need(len(v)<=32)
  l=lcm(*(x.denominator for x in v));z=tuple(x.numerator*(l//x.denominator) for x in v)
  d=d*l;g=gcd(d,*z)*(1 if d>0 else -1)
  self.z=norm(x//g for x in z);self.d=d//g
 def __bool__(x):return bool(x.z)
 def __neg__(x):return K(tuple(-z for z in x.z),x.d)
 def __add__(x,y):
  if type(y)==P:return NotImplemented
  if type(y)!=K:y=K(y)
  d=lcm(x.d,y.d)
  return K(add(tuple(z*(d//x.d) for z in x.z),tuple(z*(d//y.d) for z in y.z)),d)
 __radd__=__add__
 def __sub__(x,y):return x+-y
 def __rsub__(x,y):return -x+y
 def __mul__(x,y):
  if type(y)==P:return NotImplemented
  if type(y)!=K:y=K(y)
  if not x or not y:return K(0)
  if len(x.z)<len(y.z):return y*x
  if len(y.z)==1:return K(tuple(z*y.z[0] for z in x.z),x.d*y.d)
  tmp=[0]*105
  for i,u in enumerate(x.z):
   if u:
    a=i+7*(i//8)
    for j,v in enumerate(y.z):
     if v:tmp[a+j+7*(j//8)]+=u*v
  return reduce_k(tmp,x.d*y.d)
 __rmul__=__mul__
 def __pow__(x,n):
  v=K(1);need(n>=0)
  for _ in range(n):v=v*x
  return v
 def __eq__(x,y):
  if type(y)!=K:y=K(y)
  return x.d==y.d and x.z==y.z
 def __hash__(x):return hash(Q(x.z[0] if x.z else 0,x.d)) if len(x.z)<=1 else hash((x.z,x.d))
 def __lt__(x,y):
  z=x-y
  if not z:return False
  a,b=Box(z.z,LEFT,RIGHT);need(a*b>0,'refine real embedding')
  return b<0
 def __abs__(x):return -x if x<0 else x
 @cache
 def inv(x):
  need(x)
  if len(x.z)==1:return K(Q(x.d,x.z[0]))
  n=8 if len(x.z)<=8 else 32
  cols=[x*K((0,)*i+(1,)) for i in range(n)]
  d=lcm(*(c.d for c in cols))
  M=[tuple(z*(d//c.d) for z in c.z)+(0,)*(n-len(c.z)) for c in cols]
  v=K(intsolve(zip(*M),[d]+[0]*(n-1)))
  need(v*x==1)
  return v
 def __repr__(x):
  if len(x.z)<=1:return str(Q(x.z[0] if x.z else 0,x.d))
  a,b=Box(x.z,LEFT,RIGHT);return str(a*10**12//(x.d*SCALE))+'e-12'
def reduce_k(w,d):
 v=[0]*32;g=d
 for i,z in enumerate(w):
  if not z:continue
  c=RED[i];h=lcm(g,d*c.d)
  if h>g:v=[x*(h//g) for x in v];g=h
  f=z*(g//(d*c.d))
  for j,u in enumerate(c.z):v[j]+=f*u
 return K(v,g)
def setup():
 global LEFT,RIGHT,RED,SCALE
 M=P(prim(C));need(irr(M,11) and len(M)==9)
 a0=Q(4961,10**4);a1=Q(4962,10**4)
 isolate(M,a0,a1)
 a0,a1=cut(M.ev,a0,a1,1200)
 # E(b)=(3Xb^2+2(X-U)b-2W)(1+b)^2 + D/2-U, D-scaled.
 E=[D//2-U-2*W,2*(X-U)-4*W,3*X+4*(X-U)-2*W,6*X+2*(X-U),3*X]
 b0=Q(6250,10**4);b1=Q(6251,10**4)
 left=[a0**i for i in range(8)];right=[a1**i for i in range(8)]
 def sign(b):
  z=sum(u*b**i for i,u in enumerate(E))
  a,c=Box(z,left,right)
  need(a*c>0)
  return 1 if a>0 else -1
 need(all(Box(E[i],left,right)[0]>0 for i in (2,3,4)))
 need(sum(i*b0**(i-1)*Box(E[i],left,right)[0] for i in range(1,5))>0)
 b0,b1=cut(sign,b0,b1,880)
 LEFT=[b0**j*a0**i for j in range(4) for i in range(8)]
 RIGHT=[b1**j*a1**i for j in range(4) for i in range(8)]
 SCALE=lcm(*(z.denominator for z in LEFT+RIGHT));LEFT=[int(SCALE*z) for z in LEFT];RIGHT=[int(SCALE*z) for z in RIGHT]
 RED=[]
 for j in range(4):
  for i in range(15):
   RED.append(K((0,)*(8*j)+divrem((0,)*i+(1,),M)[1]))
 inv=K(E[4]).inv()
 # β^4 expressed through β^0,...,β^3; reduce higher β powers sequentially.
 e4=-sum((K(E[j])*inv)*K((0,)*(8*j)+(1,)) for j in range(4))
 for j in range(4,7):
  for i in range(15):
   RED.append(e4*RED[(j-4)*15+i])
 alpha=K((0,1));beta=K((0,)*8+(1,))
 need(M.ev(alpha)==0 and sum(u.ev(alpha)*beta**i for i,u in enumerate(E))==0)
 return alpha,beta
def params(A,B):
 I=D.ev(A).inv()
 x=X.ev(A)*I;u=U.ev(A)*I;w=Q(1,2)-2*u;r=2*w
 y=u*u*(4*x).inv()
 z=B*(r-B*(x-u+x*B)-(Q(1,2)-u)*(1+B).inv())
 v=Q(3,2)-2*u-x-y-z
 # Double root of a cubic via its linear subresultant.
 c=(9*x*w+2*w*(x-u))*(2*(x-u)**2+12*x*w).inv()
 t=u*(2*x).inv()
 a=(Q(1,2)-u+x)*Q(1,2);b=a-x
 m=(u-y-z)*Q(1,2)
 pi=[a,b,z+m,y+m];pi+=pi[::-1]
 h=[0,r,u,u,b,m,m,b]
 need(sum(h)==v and sum(pi)==1 and min(pi)>0)
 need(0<t<A<B<c<1)
 return v,t,c,h,pi
def prob(s):return s*(1+s).inv()
def refl(i):
 return 3*(1<<(i.bit_length()-1))-1-i
def atoms(A,B,C,T):
 z=K(0);o=K(1);m=K(Q(1,2))
 X=[(prob(A),{1:o,2:A,4:A*(1+A)}),
    (prob(B),{1:o,2:B,4:B*(1+B),6:B.inv()}),
    (prob(C),{1:o,2:C,4:C*(1+C),3:C.inv()}),
    (m,{1:o,2:o,3:o}),
    (prob(T),{2:o,4:T,5:T.inv()}),
    (z,{2:o}),(z,{4:o})]
 return X+[(1-p,{refl(i):z for i,z in d.items()}) for p,d in X if p!=m]
def score(p,d,j):
 z=0
 while j>1:
  j,b=divmod(j,2)
  z+=d.get(j,0)*(b-p)
 return abs(z)
def solve(M,rhs):
 m=[[*row,s] for row,s in zip(M,rhs,strict=True)]
 n=len(m[0])-1;h=0
 for j in range(n):
  p=next((i for i in range(h,len(m)) if m[i][j]),None)
  need(p is not None,'missing pivot')
  m[p],m[h]=m[h],m[p]
  a=K(m[h][j]).inv();m[h]=[x*a for x in m[h]]
  for i in range(len(m)):
   if i!=h and m[i][j]:
    a=m[i][j];m[i]=[x-a*y for x,y in zip(m[i],m[h])]
  h+=1
 need(not any(any(row) for row in m[h:]))
 return [r[-1] for r in m[:h]]
def matrix(cols):
 return [[K(d.get(j,0)) for p,d in cols] for j in range(1,8)]+[[score(p,d,j) for p,d in cols] for j in range(8,16)]
def primal(cols,v,weights):
 laws=[{} for _ in range(8)]
 need(min(weights)>0,'nonpositive atom')
 for (p,d),u in zip(cols,weights,strict=True):
  need(0<=p<=1)
  for j,t in d.items():
   need(t>0)
   laws[j][p]=laws[j].get(p,0)+t*u
 for row in laws[1:]:need(sum(row.values())==1,'bad mass')
 for y in range(8,16):
  bal={}
  while y>1:
   y,b=divmod(y,2)
   for p,s in laws[y].items():bal[p]=bal.get(p,0)+s*(b-p)
  need(sum(map(abs,bal.values()))==v,'bad payoff')
 return laws
def parts(h,pi):
 # Exact reduced costs k^d(1+k)*slack, k=p/(1-p), d remaining timing.
 def branches(i,b):
  if i>=8:return [('',P(pi[i-8]))]
  d=3-i.bit_length()
  c=[branches(2*i+j,b) for j in (0,1)]
  L=[('s'+t+l,x+y) for t,x in c[0] for l,y in c[1]]
  R=[('c'+t,(z-(k**(b*d))*h[i])*(1+k)) for t,z in c[b]]
  return [(t,(k**b)*x) for t,x in L]+R
 for i in range(1,8):
  d=3-i.bit_length()
  for t,x in branches(2*i,0):
   for u,y in branches(2*i+1,1):
    yield i,t+'|'+u,(k**(d+1))*x+y-(1+k)*(k**d)*h[i]
def trim(P):
 i=0
 while not P[i]:i+=1
 return P[i:]
def positive(f,depth=0):
 f=P(f);need(f and f[0]>0,'strict positive constant')
 if min(f)>0:return 1
 # Power polynomial on [0,1] -> positive Bernstein via substitute k=x/(1+x)
 g=sum(f[i]*k**i*(1+k)**(len(f)-i-1) for i in range(len(f)))
 if min(g)>0 and len(g)==len(f):return 1
 need(depth<15,('non-positive',depth,f))
 return positive(f.ev(k*Q(1,2)),depth+1)+positive(f.ev((1+k)*Q(1,2)),depth+1)
def prove(f):
 a=P(trim(f))
 return positive(a)+positive(a[::-1])
def strip(p,x):
 g=[p[-1]]
 for c in reversed(p[1:-1]):g.append(c+x*g[-1])
 need(p[0]+x*g[-1]==0,'not a factor')
 return P(tuple(reversed(g)))
def endpoints(h,pi):
 tight=[]
 for i in range(1,8):
  for y in (0,1):
   w=sum(pi[j-8] for j in range(8,16) if j>>(3-i.bit_length())==2*i+1-y)
   need(w>=h[i],'endpoint')
   if w==h[i]:tight.append((i,y))
 need(tight==[(2,0),(3,1),(4,0),(7,1)],'endpoint contacts')
 return tight
def encode(q):
 v=K(q)
 return [v.d,*v.z]
def digits(x,b=12):
 a,c=Box(x.z,LEFT,RIGHT);u=a*10**b//(x.d*SCALE);v=c*10**b//(x.d*SCALE)
 need(u==v);return u
def fcheck(data,m,F3prior):
 A,B=setup()
 v,T,c,h,pi=params(A,B)
 need(len(m)==33 and m[-1]>0 and gcd(*m)==1 and irr(m,11),'irreducible degree 32')
 need(P(m).ev(v)==0,'minimal polynomial annihilation')
 lo=Q(927334759960289736618699,10**24);hi=lo+Q(1,10**24)
 isolate(P(m),lo,hi)
 need(lo<F3prior[0]<v<F3prior[1]<hi and F3prior[1]-F3prior[0]==Q(7,10**27) and F3prior[2]==328)
 cols=atoms(A,B,c,T)
 M=matrix(cols)
 weights=solve(M,[1]*7+[v]*8)
 laws=primal(cols,v,weights)
 need(len({p for p,d in cols})==11)
 tight=endpoints(h,pi)
 lookup={(1,'cc|sss'):0,(1,'cc|scs'):1,(1,'cc|cs'):2,(1,'cs|cs'):3,(2,'c|c'):4,
         (1,'sss|cc'):7,(1,'ssc|cc'):8,(1,'cs|cc'):9,(3,'c|c'):10}
 hits={};regions=n=0;seen=set()
 for i,word,P0 in parts(h,pi):
  need((i,word) not in seen);seen.add((i,word))
  need(P0 and len(P0)<=2*(3-i.bit_length())+2)
  n+=1;f=P0
  if (i,word) in lookup:
   j=lookup[i,word]
   p,d=cols[j]
   s=p*(1-p).inv()
   # Check that the named word builds exactly this launch pattern.
   got={i:K(1)}
   def build(u,r,b,txt):
    if u>=8:return txt
    if txt[0]=='s':return build(2*u+1,r,b,build(2*u,r,b,txt[1:]))
    need(txt[0]=='c')
    got[u]=r*(p if b else 1-p).inv()
    return build(2*u+b,got[u],b,txt[1:])
   left,right=word.split('|')
   need(not build(i*2,p,0,left) and not build(i*2+1,1-p,1,right) and got==d)
   f=strip(strip(P0,s),s)
   curv=f.ev(s)*(1+s)**3*(s**(3-i.bit_length())).inv()
   need(curv>0,'quadratic contact')
   coeff=curv*weights[j]
   hits[j]={'h':i,'word':word,'p_floor_1e12':digits(p),'coefficient_floor_1e12':digits(coeff),'coefficient':encode(coeff)}
  regions+=prove(f)
 need(len(hits)==9 and n==48 and regions==102)
 need(len({cols[j][0] for j in hits})==9)
 # direct dual pairing of all 13 tight columns
 for j in range(13):
  need(sum(M[7+i][j]*pi[i] for i in range(8))==sum(M[i-1][j]*h[i] for i in range(1,8)))
 exact_data={'basis':'[positive denominator, numerators in index i+8*j for alpha^i beta^j; trailing zeros omitted]',
 'minimal_polynomial_low_first':list(m),'alpha_polynomial_low_first':list(prim(C)),
 'value':encode(v),'isolator':[str(lo),str(hi)],'alpha_box':['4961/10000','4962/10000'],'beta_box':['6250/10000','6251/10000'],
 'node_duals':list(map(encode,h[1:])),'leaf_prior':list(map(encode,pi)),
 'active_columns':[{'p':encode(p),'source_weight':encode(mu),'node_loads':{str(i):encode(x) for i,x in d.items()}}
                   for mu,(p,d) in zip(weights,cols)],
 'policy':[[[encode(p),encode(u)] for p,u in sorted(row.items())] for row in laws[1:]],
 'quadratic_terms':{str(j):hits[j] for j in sorted(hits)}}
 if data is not None:need(data==exact_data,'F3 sealed certificate mismatch')
 res={'degree':32,'irreducibility_prime':11,'old_cover':328,'old_width':'7/10^27','new_width':0,'power_basis':32,
      'words':n,'positive_half_tests':regions,'active_interior':len(hits),'endpoint_tests':14,
      'active_endpoint':len(tight),'matrix_shape':[15,13],'rank':len(weights),'prices':11,
      'unit_rows':len(laws)-1,'equal_cost_leaves':8,'symmetric_pairs':6}
 ell=odd_dual(M);need(weights[3]>Q(7,50))
 res.update(odd_slack(ell,h,pi,cols))
 neg=[]
 def reject(name,fn):
  try:fn()
  except ValueError:neg.append(name);return
  raise ValueError('negative accepted: '+name)
 reject('constant-coefficient',lambda:need(P((m[0]+1,)+m[1:]).ev(v)==0))
 reject('nonisolating',lambda:isolate(P(m),Q(0),Q(1,10**5)))
 reject('reducible-mod-11',lambda:need(irr((-1,)+(0,)*31+(1,),11)))
 bad=list(weights);bad[0]+=Q(1,10**50);bad[1]-=Q(1,10**50)
 reject('weight-transfer',lambda:primal(cols,v,bad))
 wrong=list(cols);wrong[0]=(cols[0][0]+Q(1,10**60),cols[0][1])
 reject('active-price',lambda:primal(wrong,v,weights))
 reject('negative-cost',lambda:prove(P((-1,-2))))
 reject('shift-contact',lambda:strip(next(p for i,w,p in parts(h,pi) if (i,w)==(1,'cc|sss')),A+Q(1,10**50)))
 reject('rank-deficient',lambda:solve([row[:1]+row[:1] for row in M],[1]*7+[v]*8))
 bad=list(h);bad[2]+=Q(1,10**80)
 reject('endpoint-dual',lambda:endpoints(bad,pi))
 return exact_data,res,neg
def odd_dual(M):
 # Odd pairs in order: 2,4,5,8,9,10,11. Normalize at derivative of cs|cs (odds=1).
 pairs=[2,4,5,8,9,10,11]
 A=[[M[i-1][j]-M[refl(i)-1][j] for i in pairs] for j in (0,1,2,4,5,6)]
 A.append([2,0,0,2,2,0,0])
 y=solve(A,[0]*6+[1])
 ell=[0]*15
 for i,z in zip(pairs,y):ell[i-1]=z;ell[refl(i)-1]=-z
 need(all(sum(x*z for x,z in zip(row,ell))==0 for row in zip(*M)))
 need(2*(ell[1]+ell[7]+ell[8])==1)
 return ell
def odd_slack(ell,h,pi,cols):
 scale=Q(1,1000)
 hh=[0]+[v-scale*y for v,y in zip(h[1:],ell[:7])]
 ww=[v+scale*y for v,y in zip(pi,ell[7:])]
 need(min(ww)>0 and sum(ww)==1 and sum(hh)==sum(h))
 endpoints(hh,ww)
 zeros=0;tests=0
 # All 48 words, but only the nine exact interior labels in the optimal dictionary.
 for i,code,p in parts(hh,ww):
  for t in sorted({q for q,d in cols if 0<q<1}):
   v=p.ev(t*(1-t).inv())
   need(v>=0,'perturbed dual')
   tests+=1;zeros+=int(v==0)
 need(zeros==9 and tests==432)
 return {'odd_normalization':'1','dual_step':str(scale),'perturbed_tests':tests,'perturbed_zeros':zeros}
