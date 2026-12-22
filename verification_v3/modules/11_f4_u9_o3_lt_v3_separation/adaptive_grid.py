#!/usr/bin/env python3
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import json,sys
from exact_s9 import game,req
def grid(M,T):
 G=[(i,j,M-i-j) for i in range(M+1) for j in range(M-i+1)];n=len(G)
 perms=list(permutations(range(3)));trans=[[G.index(tuple(p[k] for k in v)) for p in G] for v in perms]
 def canonical(s):
  return min(tuple(sorted((trans[a][i],*tuple(c[k] for k in v)) for i,*c in s)) for a,v in enumerate(perms))
 @lru_cache(None)
 def V(h,s):
  if h==0:return F(sum(sum(abs(M*c[k]-sum(c)*G[i][k]) for k in range(3)) for i,*c in s),M)
  old={i:tuple(c) for i,*c in s}
  candidates=range(n) if h!=1 else sorted(set(old)|{i for i in range(n) if M in G[i]})
  rows=[]
  for i in candidates:
   r=[]
   for y in range(3):
    c=list(old.get(i,(0,0,0)));c[y]+=1;nstate=old|{i:c}
    st=tuple((j,*v) for j,v in nstate.items())
    r.append(V(h-1,canonical(st)))
   rows.append(tuple(1+x for x in r))
  v,_,_=game(rows);return v-1
 ans=V(T,());return {'M':M,'T':T,'V_grid':str(ans),'states':V.cache_info().currsize}
if __name__=='__main__':
 M,T=map(int,sys.argv[1:]);d=grid(M,T);Path(f'Vgrid{M}_{T}.json').write_text(json.dumps(d)+'\n');print(d)
