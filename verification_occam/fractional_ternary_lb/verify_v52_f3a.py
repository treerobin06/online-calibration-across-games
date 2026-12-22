#!/usr/bin/env python3
"""Exact finite companions; the general quantifiers are proved in PROOFS.md."""
import ast, copy, hashlib, itertools, json, sys
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
HERE=Path(__file__).resolve().parent
F=HERE.parent/'upstream_proofs'/'v4_f5_PROOFS.md'
U=HERE.parent/'upstream_proofs'/'u23_k3_lb_PROOFS.md'
def need(b,msg):
    if not b: raise ValueError(msg)
def rat(x): return str(Q(x))
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def endpoint():
    rows=[(218162683573,1078979219346,33636807474),(222998487403,1080131644240,34582260713)]
    xy=[(Q(w,R+S),Q(S,R+S)) for w,R,S in rows]
    results=[]
    for K in (Q(16,41),Q(50000,124747)):
        a=Q(3,2)-Q(9,16)*K;r=Q(1,2)-K/4;e=1+r
        v=(a-1)/e
        x,y=xy[0]; X,Y=xy[1]
        need(x<=v<=X,"chord extrapolation")
        s=y+(Y-y)*(v-x)/(X-x)
        t=a/e-2*s
        g=(1+t)/(2+t); lift=(2*a+r)/(3*a+2*r)
        results.append([rat(i) for i in (K,a,r,v,s,g,lift)]+[g.numerator*10**10//g.denominator])
    need(Q(results[0][6])==Q(81,127)<Q(results[1][6]),"single line")
    need(min(Q(row[5]) for row in results)>=Q(1622818057,2500000000)>Q(649127,1000000),"power")
    return results
def lattice():
    steps=tuple(itertools.permutations((1,0,-1))); start=(-1,0,1)
    da={start:1};db={start:1};out={}
    def advance(tab,ok):
        v=defaultdict(int)
        for s,w in tab.items():
            for d in steps:
                z=tuple(a+b for a,b in zip(s,d))
                if ok(z): v[z]+=w
        return v
    for n in range(1,33):
        da=advance(da,lambda s:not(s[0]>=s[1]>=s[2]))
        db=advance(db,lambda s:s[2]>s[0])
        if n in (4,8,16,32): out[str(n)]=[sum(da.values()),sum(db.values()),6**n]
    path=[[1,-1,0],[0,-1,1],[-1,0,1],[-1,1,0],[0,1,-1]]
    need(all(not(x>=y>=z) for x,y,z in path),"wedge")
    need(all(tuple(b-a for a,b in zip(u,v)) in steps for u,v in zip(path,path[1:])),"path")
    v=path[::2]
    need(all(sum(a)==0 for a in zip(*v)) and v[0][0]*v[1][1]!=v[0][1]*v[1][0],"strict convex hull")
    return {"survivors_wedge_halfplane_total":out,"wrapping_path":path}
def rank_test():
    words=[[1,1,2],[2,1,2],[1,2,1],[],[3,3,3]]
    pairs=0;tested=0; lift=[]
    for w in words:
        ct={};u=[]
        for x in w:
            c=ct.get(x,0);u.append(3*(x-1)+c+1);ct[x]=c+1
        need(len(set(u))==len(w) and all(1<=x<=9 for x in u),"visit symbols")
        for i in range(len(w)):
            for d in (-1,1):
                tested+=1
                if all(d*(x-w[i])>0 for x in w[i+1:]):
                    need(all(d*(x-u[i])>0 for x in u[i+1:]),"strict guard");pairs+=1
        lift.append(u)
    return {"lifts":lift,"entry_sign_pairs":tested,"true_coarse_guards":pairs}
def ledgers(mode):
    # Distinct rational 2D means; prices/192, stakes/96; 3 blocks, length 2.
    means=[(48,64,80),(80,48,64),(64,80,48)]
    Ps=[]
    for x,y,z in means: Ps.extend([(x+1,y-1,z),(x-1,y+1,z)])
    Ps.append((64,64,64))
    for i,s in enumerate(means):
        near=[j for j,p in enumerate(Ps) if max(abs(u-v) for u,v in zip(p,s))<4]
        need(near==[2*i,2*i+1],"near sets")
    metrics=[0]*9;weight=0;den=96*192; K=12**6
    for ys in itertools.product(range(3),repeat=6):
        w=1;ledger=[[0]*3 for _ in Ps];S=[0]*3;Z=[0]*3;full=[0]*3
        misses=dy=0
        for t,label in enumerate(ys):
            i=t//2;p=means[i];w*=p[label]//16
            prev=ys[t-1] if t else 0
            off=2+prev if mode=="low" else 54+3*prev
            first=19+prev*4
            stakes=[0]*len(Ps);stakes[2*i]=first;stakes[2*i+1]=96-off-first
            stakes[2*((i+1)%3)]=1+prev%2;stakes[-1]=off-1-prev%2
            need(min(stakes)>=0 and sum(stakes)==96,"mass")
            a=stakes[2*i]+stakes[2*i+1]; inc=192*int(label==1)-p[1]
            misses+=96-a;full[i]+=96*inc;Z[i]+=a*inc
            for j,h in enumerate(stakes):
                if not h: continue
                if j<6: S[j//2]+=h*inc
                dy+=h*abs(p[1]-Ps[j][1])
                for c in range(3): ledger[j][c]+=h*(192*int(c==label)-Ps[j][c])
        ct=sum(abs(b) for g in ledger for b in g)
        need(all(sum(g)==0 for g in ledger),"conservation")
        end=sum(map(abs,S));zz=sum(map(abs,Z));fu=sum(map(abs,full))
        diff2=sum((m-z)**2 for m,z in zip(full,Z))
        vals=[ct,dy,end,zz,fu,misses,diff2,sum(abs(m-z) for m,z in zip(full,Z)),1]
        for i,val in enumerate(vals):metrics[i]+=w*val
        weight+=w
    need(weight==K,"law mass")
    C,D,E,Z,U0=[Q(v,K*den) for v in metrics[:5]]
    miss=Q(metrics[5],K*96);diff2=Q(metrics[6],K*den*den);l1diff=Q(metrics[7],K*den)
    need(diff2<=miss/4 and l1diff*l1diff<=3*diff2,"miss isometry/CS")
    need(Z<=2*E and E<=C+D,"endpoint masks or ledger")
    need(U0**2>=Q(9*2,16),"categorical gain")
    if mode=="low": need(miss<=Q(6,16) and Z**2>=Q(9*2,64),"low miss branch")
    else: need(miss>Q(6,16),"high miss branch")
    return {"paths":3**6,"weight_sum":weight,"C":rat(C),"D_y":rat(D),"sum_abs_mask_terminal":rat(E),
            "sum_abs_mask_block":rat(Z),"sum_abs_full_block":rat(U0),"miss_mass":rat(miss),
            "sum_error_second_moments":rat(diff2),"sum_error_first_moments":rat(l1diff)}
def excursion(T):
    # One shared tangent innovation d, actual full-path avoidance field, no future disclosures.
    steps=tuple(itertools.permutations((1,0,-1))); scale=3*(T+2)
    disps=((0,0,0),)+steps+tuple(set(itertools.permutations((1,1,-2))))
    table={}; base=(0,0,0)
    for seq in itertools.product(steps,repeat=T):
        pts=[base]
        for d in seq: pts.append(tuple(a+b for a,b in zip(pts[-1],d)))
        for t in range(T):
            acc=table.setdefault(seq[:t],[0]*len(disps))
            for j,h in enumerate(disps):
                price=tuple(a+b for a,b in zip(pts[t],h))
                need(min(price)>=-scale//3,"infeasible price")
                touched=set()
                for u in pts[1:]:
                    q=tuple(a-b for a,b in zip(u,price))
                    if len(set(q))==3: touched.add((q.index(max(q)),q.index(min(q))))
                # 6Z=sum of high-minus-low vectors over hit open chambers.
                num=[0,0,0]
                for hi,lo in touched: num[hi]+=1;num[lo]-=1
                acc[j]+=sum((scale*a-b)*c for a,b,c in zip(seq[t],h,num))
    den=6*scale*6**T
    scores=[sum(v[0] for v in table.values()),sum(min(v) for v in table.values()),
            sum(max(0,min(v)) for v in table.values())]
    need(scores[1]<=scores[0] and scores[1]<=scores[2],"catalogue")
    return {"nodes":len(table),"paths":6**T,"catalogue_size":len(disps),
            "chosen_p_equals_request_signed":rat(Q(scores[0],den)),
            "catalogue_inf_signed_upper":rat(Q(scores[1],den)),
            "catalogue_inf_positive_upper":rat(Q(scores[2],den))}
def build():
    sources=[sha(F),sha(U)]
    need(sources==["60a6305c089e8f7be24f830beb6b746119ff82d062f57d37e74b9d195e77b5bf","0503c6c880440a28c80a5d4d54523ce71935c2da0515259bf640083be42c6c0d"],"source binding")
    return {"schema":"v52-fractional-v1","source_sha256":sources,"endpoints":endpoint(),"lift":rank_test(),
      "lattice":lattice(),"excursion":{str(t):excursion(t) for t in (2,3,4)},"ledger_low":ledgers("low"),"ledger_high":ledgers("high"),
      "claims":{"all_T_F3":"649127/1000000","liminf_F3":"1622818057/2500000000",
       "slice_liminf":"81/127","slice_upper":"9/14","O3_above_6500":False,"wedge_game_transfer":False}}
def check(d,ref):
    # Canonical JSON distinguishes int/bool and rejects all extras, not only missing fields.
    need(json.dumps(d,sort_keys=True,allow_nan=False)==json.dumps(ref,sort_keys=True,allow_nan=False),"certificate disagrees with independently recalculated entries")
def mutations(ref):
    paths=[("source_sha256",0),("source_sha256",1),("endpoints",0,7),("endpoints",1,7),
      ("endpoints",0,6),("endpoints",1,4),("endpoints",0,1),("lift","lifts",0,1),("lift","true_coarse_guards"),
      ("lattice","wrapping_path",2,1),("lattice","survivors_wedge_halfplane_total","32",0),
      ("lattice","survivors_wedge_halfplane_total","16",1),("lattice","survivors_wedge_halfplane_total","4",2),
      ("excursion","4","catalogue_inf_signed_upper"),("excursion","3","chosen_p_equals_request_signed"),("ledger_low","miss_mass"),("ledger_high","miss_mass"),("ledger_low","C"),("ledger_low","D_y"),
      ("ledger_low","sum_error_second_moments"),("ledger_high","sum_abs_mask_terminal"),
      ("ledger_low","weight_sum"),("ledger_high","paths"),("claims","all_T_F3"),("claims","slice_upper"),
      ("claims","liminf_F3"),("claims","O3_above_6500"),("claims","wedge_game_transfer")]
    for path in paths:
        d=copy.deepcopy(ref);a=d
        for k in path[:-1]: a=a[k]
        k=path[-1];x=a[k]
        if type(x) is bool:a[k]=not x
        elif type(x) is int:a[k]=x+1
        else:a[k]=x+"0"
        try: check(d,ref)
        except ValueError:continue
        raise ValueError("unexpected mutant acceptance "+str(path))
    return len(paths)
def main():
    tree=ast.parse(Path(__file__).read_text())
    need(not any(isinstance(n,ast.Assert) or isinstance(n,ast.Constant) and type(n.value).__name__=="float" for n in ast.walk(tree)),"non-exact source")
    ref=build()
    d=json.loads((HERE/'CERT.json').read_text());check(d,ref);n=mutations(ref)
    print("PASS: 2 upstream proof digests; 2 exact rate endpoints; 2 x 729 categorical paths (low/high predictable fractional masks); 4 exact wedge/half-plane horizons; 3 path-field D3 trees; 5 visit-index words; %d/%d corruptions rejected."%(n,n))
if __name__=="__main__":
    try:main()
    except (OSError,ValueError,KeyError,IndexError,TypeError) as exc:
        print("FAIL: "+str(exc),file=sys.stderr);sys.exit(2)
