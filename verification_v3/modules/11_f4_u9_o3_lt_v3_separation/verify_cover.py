import os as _os; _os.chdir(_os.path.dirname(_os.path.abspath(__file__)))
from pathlib import Path
from fractions import Fraction as F
from itertools import permutations
from plane_cover import H,lower,children,childw
import json
def req(q,msg):
 if not q:raise RuntimeError(msg)
def verify():
 aa=[list(map(int,l.split())) for l in Path('root_cover.txt').read_text().splitlines()]
 ranges=set()
 for v,u,dep,pc,*z in aa:
  V=[z[3*i:3*i+3] for i in range(3)]
  req(all(sum(p)==48 and min(p)>=0 for p in V),'bad vertex')
  for prm in permutations(range(3)):
   pp=[[p[i] for i in prm] for p in V]
   ranges.add(tuple((min(p[k] for p in pp),max(p[k] for p in pp)) for k in range(3)))
 checked=0
 for i in range(48):
  for j in range(48-i):
   k=48-i-j
   for v in [(3*i+1,3*j+1,3*k-2)]+([(3*i+2,3*j+2,3*k-4)] if k>=2 else []):
    req(any(all(3*a<=x<=3*b for (a,b),x in zip(rs,v)) for rs in ranges),'cover hole');checked+=1
 touched=0;vals=[];subcert=0
 # First-price Lipschitz via transposing two physical price labels in all remaining histories.
 # The first label is visible on both copies. Terminal loss changes by <=4*||q-q0||_1;
 # all equality patterns, current-draw hiding, and the uniform first law are preserved.
 fixed=json.loads(Path('center24.json').read_text());source={(H//3,)*3:F(fixed['num'],fixed['den'])}
 for file in Path('plane_receipts').glob('*.json'):
  d=json.loads(file.read_text())
  for v,n in zip(d['v'],d['numerators']):
   a=F(n,d['den'])
   for w in set(permutations(v)):source[w]=max(source.get(w,F(-10)),a)
 def cones(v,prior):
  # Use only anchors at this cell's vertices and center. Concavity of -norm makes vertex interpolation safe.
  c=(H//3,)*3;allc=set(tuple(w) for w in v)|{c};out=[]
  for a in allc:
   if a in source:
    h=source[a];row=tuple(h-F(4*sum(abs(x-y) for x,y in zip(a,w)),H) for w in v)
    if max(row)>prior:out.append(row)
  return out

 def tree(d,v,ps,prior):
  nonlocal touched
  tag='-'.join(str(k) for w in v for k in w);p=Path('plane_receipts')/(tag+'.json');ps=list(ps)+cones(v,prior);lo=max(prior,lower(ps))
  if not p.exists():return lo
  r=json.loads(p.read_text());req(r['v']==[list(w) for w in v] and r['depth']==d and r['den']==3*H*10**8,'plane identity')
  touched+=1;w=tuple(F(x,r['den']) for x in r['numerators']);ps=ps+[w];lo=max(lo,lower(ps))
  zz=list(zip(*(childw(w) for w in ps)))
  return max(lo,min(tree(d+1,c,list(cp),lo) for c,cp in zip(children(v),zz))) if d<20 else lo
 for j,(num,den,d,pc,*z) in enumerate(aa):
  v=tuple(tuple(k*(H//48) for k in z[3*i:3*i+3]) for i in range(3));lo=F(num,den);p=Path('partition11_3622600')/f'{j}.json'
  if p.exists():r=json.loads(p.read_text());lo=max(lo,F(r['num'],r['den']));subcert+=1
  vals.append(tree(d,v,[(lo,lo,lo)],lo))
 lo=min(vals);a={'T':4,'num':lo.numerator,'den':lo.denominator,'lower':float(lo),'root_cover_cells':len(aa),'elementary_triangles_covered':checked,'scalar_subcerts':subcert,'tensor_planes_used':touched,'active_missing_receipts_use_valid_ancestor_only':True}
 req(checked==2304 and lo<=F(250,69),'invalid cover result')
 return a
if __name__=='__main__':
 r=verify();Path('plane_verified.tmp').write_text(json.dumps(r)+'\n');Path('plane_verified.tmp').replace('plane_verified.json');print(r)
