from pathlib import Path
from fractions import Fraction as F
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import subprocess,json,heapq,itertools,sys,time
from exact_s9 import game
from itertools import permutations
H=3*2**22;dd=Path('plane_receipts');dd.mkdir(exist_ok=True);goal=F(362317,100000);counter=itertools.count()
def key(v):return tuple(sorted(v))
def md(a,b):return tuple((x+y)//2 for x,y in zip(a,b))
def children(v):
 a,b,c=v;ab,ac,bc=md(a,b),md(a,c),md(b,c)
 return [(a,ab,ac),(b,ab,bc),(c,ac,bc),(ab,ac,bc)]
def childw(w):
 a,b,c=w;ab,ac,bc=(a+b)/2,(a+c)/2,(b+c)/2
 return [(a,ab,ac),(b,ab,bc),(c,ac,bc),(ab,ac,bc)]
def lower(planes):
 # min_p max_policy affine bound, certified with the same positive finite game
 if all(min(x)==max(x) for x in planes):return max(v[0] for v in planes)
 # Minimizer chooses triangle vertex (3 policies), maximizer chooses plane; positive score shift.
 if len(planes)>1:return game([[20+v[i] for v in planes] for i in range(3)])[0]-20
 return min(planes[0])
def work(task):
 val,i,dep,v,ps=task;level=min(19,max(3,dep+1));tag='-'.join(str(x) for z in v for x in z);loc=dd/(tag+'.json')
 if loc.exists():r=json.loads(loc.read_text())
 else:
  q=list(map(int,subprocess.check_output(list(map(str,['./root_plane',4,level,level,level,dep,*[x for z in v for x in z]]))).split()))
  r={'depth':dep,'inner':level,'v':v,'numerators':q[:3],'den':q[3],'lp':q[4]};loc.write_text(json.dumps(r)+'\n')
 nw=tuple(F(x,r['den']) for x in r['numerators']);ps=ps+[nw];lv=lower(ps)
 if lv>=goal or dep>=20:return [],lv
 cs=children(v);cps=list(zip(*(childw(x) for x in ps)))
 return [(max(lv,lower(cp)),next(counter),dep+1,cv,list(cp)) for cv,cp in zip(cs,cps)],None
def main():
 t=time.monotonic();aa=[list(map(int,l.split())) for l in Path('root_cover.txt').read_text().splitlines()];Q=[];done=[];pending={};num=0
 for j,(z,u,d,pc,*vv) in enumerate(aa):
  v=tuple(tuple(k*(H//48) for k in vv[3*i:3*i+3]) for i in range(3));lo=F(z,u);p=Path('partition11_3622600')/f'{j}.json'
  if p.is_file():
   x=json.loads(p.read_text());lo=max(lo,F(x['num'],x['den']))
  if lo>=goal:done.append(lo)
  else:heapq.heappush(Q,(lo,next(counter),d,v,[(lo,lo,lo)]))
 with ThreadPoolExecutor(max_workers=int(sys.argv[1])) as ex:
  while Q or pending:
   while Q and len(pending)<int(sys.argv[1]):
    task=heapq.heappop(Q);pending[ex.submit(work,task)]=task
   finished,_=wait(pending,return_when=FIRST_COMPLETED)
   for f in finished:
    task=pending.pop(f);ch,closed=f.result();num+=1
    if closed is None:
     for c in ch:
      if c[0]>=goal:done.append(c[0])
      else:heapq.heappush(Q,c)
    else:done.append(closed)
   vals=[u[0] for u in Q]+[u[0] for u in pending.values()]+done;lo=min(vals)
   # Every incomplete node is retained with its already-proved ancestor bound. Nothing is dropped.
   z={'T':4,'num':lo.numerator,'den':lo.denominator,'lower':float(lo),'target':str(goal),'finished_plane_calls':num,'active_cells':len(Q)+len(pending),'finished_cells':len(done),'seconds':round(time.monotonic()-t,2)}
   p=Path('plane_global.tmp');p.write_text(json.dumps(z)+'\n');p.replace('plane_global.json')
 print(z)
if __name__=='__main__':main()
