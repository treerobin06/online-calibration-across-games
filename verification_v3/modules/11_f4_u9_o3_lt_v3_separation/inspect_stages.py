from fractions import Fraction as F
from functools import lru_cache
from exact_s9 import game
import sys
M=6;G=[(i,j,M-i-j) for i in range(M+1) for j in range(M-i+1)]
@lru_cache(None)
def v(h,s):
 def inc(i,y):
  a=list(s);a.append((i,y));return tuple(sorted(a))
 if h==0:
  g={i:[0]*3 for i,y in s}
  for i,y in s:
   for k in range(3):g[i][k]+=(M if k==y else 0)-G[i][k]
  return F(sum(abs(x) for a in g.values() for x in a),M)
 cand=list(range(len(G))) if h>1 else sorted(set(i for i,y in s)|{i for i,g in enumerate(G) if M in g})
 r=[[v(h-1,inc(i,y))+1 for y in range(3)] for i in cand];z,a,b=game(r)
 if len(s)<=1 and s and h in [2,3] and G[s[0][0]]==(2,2,2):
  print('state',h,s,'z',z-1,'b',b,'a',[(G[cand[i]],x) for i,x in enumerate(a) if x],'tight',[(G[cand[i]],tuple(c-1 for c in row)) for i,row in enumerate(r) if sum(w*k for w,k in zip(row,b))==z],flush=True)
 return z-1
for h in [2,3]:print(v(h,((G.index((2,2,2)),0),)))
