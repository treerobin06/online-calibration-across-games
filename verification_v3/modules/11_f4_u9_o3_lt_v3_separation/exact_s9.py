#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
from functools import reduce
from math import lcm
from pathlib import Path
from subprocess import check_output
import json,sys,time
def req(v,m):
 if not v: raise RuntimeError(m)
# max sum(x) subject to positive A' x <= 1, slack identity, Bland pivots;
# each input row a pure forecaster, each constraint an adversary orbit.
def game(A):
 d=len(A);n=len(A[0]); tab=[[F(b[j]) for b in A]+[F(k==j) for k in range(n)]+[F(1)] for j in range(n)]
 obj=[F(-1)]*d+[F(0)]*(n+1); base=list(range(d,d+n))
 while True:
  e=next((i for i,v in enumerate(obj[:-1]) if v<0),None)
  if e is None: break
  leave=min((row[-1]/row[e],base[i],i) for i,row in enumerate(tab) if row[e]>0)[2]
  b=tab[leave];fac=b[e];b=[x/fac for x in b];tab[leave]=b
  for i,row in enumerate(tab):
   if i!=leave and row[e]:
    fac=row[e];tab[i]=[x-fac*y for x,y in zip(row,b)]
  fac=obj[e];obj=[x-fac*y for x,y in zip(obj,b)];base[leave]=e
 z=obj[-1];x=[F(0)]*d
 for b,row in zip(base,tab):
  if b<d:x[b]=row[-1]/z
 p=[v/z for v in obj[d:d+n]];v=1/z
 req(min(p+x)>=0 and sum(p)==sum(x)==1,"bad weights")
 req(min(sum(w*c for w,c in zip(p,row)) for row in A)>=v,"bad column certificate")
 req(max(sum(x[i]*A[i][j] for i in range(d)) for j in range(n))<=v,"bad row certificate")
 return v,x,p
def orbit(t):
 d={};ids=[]
 for e in t:
  if e not in d:d[e]=len(d)
  ids.append(d[e])
 return ''.join(map(str,ids))
def full(T):
 strings=list(product(range(3),repeat=T)); classes=sorted(set(map(orbit,strings))); ids=[classes.index(orbit(s)) for s in strings];ns=[ids.count(i) for i in range(len(classes))]
 def br(pr):
  weights=[pr[j]/ns[j] for j in ids];scale=lcm(*(p.denominator for p in weights))
  lines=check_output(['./bayes'],input=(' '.join(map(str,[T]+[int(p*scale) for p in weights]))+'\n').encode()).splitlines();a=list(map(int,lines[0].split()));pol=list(map(int,lines[1].split()))
  req(len(a)==len(ids) and min(a)>=0 and max(a)<=24*T,"invalid best response")
  return tuple(F(sum(c for i,c in zip(ids,a) if i==j),12*ns[j]) for j in range(len(ns))),pol
 # constant vertices averaged over S3 ensure positive constant initial feasible policy.
 A=[tuple(F(4*T,3) for j in ns)]
 pols=[None]
 for iteration in range(500):
  v,x,p=game(A);r,newpol=br(p);z=sum(w*a for w,a in zip(p,r))
  print(T,iteration,float(v),float(z),flush=True)
  req(z<=v,"oracle exceeds master")
  if z==v:
   support=[{'row':list(map(str,r)),'mass':str(mi),'policy':pol} for r,mi,pol in zip(A,x,pols) if mi]
   return {'T':T,'O':str(v),'orbits':classes,'prior':list(map(str,p)),'primal_support':support,'iterations':iteration+1,'prior_BR':str(z)}
  req(r not in A,"stuck");A.append(r);pols.append(newpol)
 raise RuntimeError("iteration limit")
if __name__=='__main__':
 for arg in sys.argv[1:]:
  t=int(arg);data=full(t);Path(f'O{t}.json').write_text(json.dumps(data,indent=2)+'\n')
