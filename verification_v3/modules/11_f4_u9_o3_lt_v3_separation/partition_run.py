from fractions import Fraction as F
from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
import json,subprocess,sys,os
def main():
 depth=int(sys.argv[1]);threshold=int(sys.argv[2]);workers=int(sys.argv[3]);tag=f'partition{depth}_{threshold}';P=Path(tag);P.mkdir(exist_ok=True)
 a=[list(map(int,l.split())) for l in Path('root_cover.txt').read_text().splitlines()]
 def run(j):
  z,u,d,pc,*vs=a[j];p=P/f'{j}.json'
  if F(z,u)>=F(threshold,10**6):return j,{'num':z,'den':u,'base':True}
  args=['./partition_bounds',4,depth,depth,depth,d,*[v*(1<<(depth-4)) for v in vs],threshold,pc]
  if p.exists() and not os.environ.get('S9_COLD_REPLAY'):data=json.loads(p.read_text())
  else:data=json.loads(subprocess.check_output(list(map(str,args))));p.write_text(json.dumps(data)+'\n')
  return j,data
 order=sorted(range(len(a)),key=lambda j:F(a[j][0],a[j][1]))
 res={}
 with ThreadPoolExecutor(max_workers=workers) as ex:
  fs=[ex.submit(run,j) for j in order]
  for fu in as_completed(fs):
   j,rec=fu.result();res[j]=rec;print(len(res),'/',len(a),j,flush=True)
 val=min(max(F(a[j][0],a[j][1]),F(rec['num'],rec['den'])) for j,rec in res.items());br={'T':4,'depth':depth,'threshold_e6':threshold,'root_cover_size':len(a),'subroots_rerun':sum('base' not in r for r in res.values()),'num':val.numerator,'den':val.denominator,'lower':float(val)}
 Path(tag+'.json').write_text(json.dumps(br)+'\n');print(br)
if __name__=='__main__':main()
