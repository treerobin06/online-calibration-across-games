#!/usr/bin/env python3
import os as _os; _os.chdir(_os.path.dirname(_os.path.abspath(__file__)))
"""Independent stdlib payoff-tree oracle: integer ledgers and exact Fraction certificates, no compiler."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from functools import lru_cache
from math import lcm
import json,sys
def req(ok,msg):
 if not ok:raise ValueError(msg)
def orbit(t):
 u=[]
 for j in t:
  if j not in u:u.append(j)
 return ''.join(str(u.index(j)) for j in t)
G=[(i,j,12-i-j) for i in range(13) for j in range(13-i)]
def verify_ob(d):
 T=d['T'];oracle=F(d['O']);seq=list(product(range(3),repeat=T));orbs=d['orbits'];ids=[orbs.index(orbit(w)) for w in seq];nobs=[ids.count(i) for i in range(len(orbs))];p=list(map(F,d['prior']));req(sum(p)==1 and min(p)>=0,'prior')
 weights=[p[j]/nobs[j] for j in ids];sc=lcm(*(x.denominator for x in weights));w=[int(x*sc) for x in weights]
 ds=[[k for k,v in enumerate(G) if sum(any(n*c%12==0 for n in range(1,h+1)) for c in v)>=2] for h in range(T+1)]
 @lru_cache(None)
 def score(ledger):
  return sum(sum(abs(12*c[k]-sum(c)*G[j][k]) for k in range(3)) for j,*c in ledger)
 @lru_cache(None)
 def transitions(s,q):
  old={i:tuple(c) for i,*c in s};c=old.get(q,(0,0,0));out=[]
  for y in range(3):
   z=list(c);z[y]+=1;a=dict(old);a[q]=z;out.append(tuple(sorted((i,*c1) for i,c1 in a.items())))
  return out
 @lru_cache(None)
 def dp(s,r,z):
  if not r:return w[z]*score(s)
  cand=set(ds[r])|{k for k,*c in s}
  if r==1:
   # Independent last-round formula: unused price a convex combination of pure vertex rows.
   base=score(s);fresh=min(sum(w[3*z+y]*(base+24*(h!=y)) for y in range(3)) for h in range(3))
   return min([fresh]+[sum(w[3*z+y]*score(st) for y,st in enumerate(transitions(s,q))) for q,*c in s])
  return min(sum(dp(st,r-1,3*z+y) for y,st in enumerate(transitions(s,q))) for q in cand)
 low=F(dp((),T,0),12*sc);req(low==oracle==F(d['prior_BR']),'exact Bayes lower mismatch')
 upper=[F(0)]*len(orbs);su=0
 for elem in d['primal_support']:
  p0=elem['policy'];mass=F(elem['mass']);req(mass>=0,'negative mixture');su+=mass
  if p0 is None:r=[F(4*T,3)]*len(orbs)
  else:
   req(len(p0)==(3**T-1)//2,'broken deterministic policy');cnt=[0]*len(orbs)
   for seqid,ss in enumerate(seq):
    off=z=0;ledger=()
    for y in ss:
     q=p0[off+z];req(isinstance(q,int) and 0<=q<len(G),'bad forecast id');ledger=transitions(ledger,q)[y];off=3*off+1;z=3*z+y
    cnt[ids[seqid]]+=score(ledger)
   r=[F(x,12*n) for x,n in zip(cnt,nobs)]
  req(r==list(map(F,elem['row'])),'policy payoff vector mismatch')
  for i,x in enumerate(r):upper[i]+=mass*x
 req(su==1 and max(upper)==oracle,'upper max mismatch')
 return f'O({T})={low}; policy support={len(d["primal_support"])}; cached Bayes-tree calls={dp.cache_info().currsize}'
def tests():
 for t in (2,3,4):print(verify_ob(json.loads(Path(f'O{t}.json').read_text())),flush=True)
 # small-tamper negatives on the two-round certificate
 d=json.loads(Path('O2.json').read_text());checks=0
 import copy
 for f in [lambda e:e.update(O='3'),lambda e:e['prior'].__setitem__(0,'3/4'),lambda e:e['primal_support'][0]['row'].__setitem__(0,'99'),lambda e:e['primal_support'][0].update(mass='0'),lambda e:e['primal_support'][0]['policy'].__setitem__(0,-1)]:
  z=copy.deepcopy(d);f(z)
  try:verify_ob(z)
  except ValueError:checks+=1
  else:raise RuntimeError('tamper accepted')
 print('tamper_rejected',checks,'/5')
def main():tests()
if __name__=='__main__':main()
