from fractions import Fraction as F
from itertools import permutations,product
from math import gcd
def ck(ok,msg):
 if not ok:raise ValueError(msg)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def gap(a,b):return tuple(x-y for x,y in zip(a,b))
def main():
 e=tuple(tuple(F(i==j) for i in range(3)) for j in range(3));q=(F(1,2),F(1,2),F(0));v=(1,-1,0)
 a=gap(e[0],q);b=gap(e[1],q);ck(all(x+y==0 for x,y in zip(a,b)) and dot(v,a)-dot(v,b)==2,'two-visit cancellation')
 # Nonconcurrent fixed contrast lines in tangent simplex coordinates.
 u=(F(1,3),)*3
 vi=[gap(e[0],u),gap(e[1],u),tuple(x+y-2*z for x,y,z in zip(e[0],e[1],u))]
 p=[(F(1,4),F(1,4),F(1,2)),(F(1,6),F(1,3),F(1,2)),(F(1,5),F(1,5),F(3,5))]
 x=(p[0][0],p[1][1],1-p[0][0]-p[1][1]);ck([dot(v,gap(x,q)) for v,q in zip(vi,p)]==[0,0,F(11,60)],'incorrect fixed-lines obstruction')
 # Orthogonal basis before normalization: u0=(1,-1,0), u1=(1,1,-2).
 rot=lambda q:(q[1]-q[2],q[2]-q[0],q[0]-q[1])
 a=(1,-1,0);b=(1,1,-2)
 ck(rot(a)==tuple(-x for x in b) and rot(b)==tuple(3*x for x in a) and dot(a,b)==0,'quarter-turn closure')
 # explicit O2 sym-midpoint forecaster, checked independently on all nine strings:
 for y,z in product(range(3),repeat=2):
  c=0
  for omit in range(3):
   q=tuple(F(k!=omit,2) for k in range(3));q2=q if y!=omit else e[y]
   led={}; 
   for t,o in [(q,y),(q2,z)]:
    if t not in led:led[t]=[F(0)]*3
    for k in range(3):led[t][k]+=e[o][k]-t[k]
   c+=sum(abs(h) for s in led.values() for h in s)
  ck(c/3==2,'not an equalizer')
 # continuum T2 upper from the supplied theorem: first center, then 3/5 repeat or 2/5 past vertex.
 for y,z in product(range(3),repeat=2):
  rep=sum(abs(e[y][j]+e[z][j]-2*u[j]) for j in range(3));new=sum(abs(e[y][j]-u[j]) for j in range(3))+sum(abs(e[z][j]-e[y][j]) for j in range(3))
  ck((3*rep+2*new)/5==F(32,15),'broken 32/15 strategy')
 print('PASS: V2 equalizer 9/9; two-visit cancellation; 3-line inconsistency 11/60; exact quarter-turn closure; O2 equalizer 9/9')
if __name__=='__main__':main()
