#!/usr/bin/env python3
"""Finite exact witnesses for W29c G3; the infinite-horizon arguments are in PROOFS.md."""
import argparse
import ast
import collections
import copy
from fractions import Fraction as F
import hashlib
import itertools
import json
from pathlib import Path
import sys

HALF = F(1, 2)
KS = (3, 4, 5, 10, 50, 100)
R = F(3, 2)
BASE = Path(__file__).resolve().parent

class Bad(ValueError):
    pass

def ok(condition, message):
    if not condition:
        raise Bad(message)

def reject_number(token):
    raise Bad("forbidden numeric token: " + token)

def pairs(items):
    d = {}
    for k, v in items:
        ok(k not in d, "duplicate key: " + k)
        d[k] = v
    return d

def read_json(s):
    return json.loads(s, parse_float=reject_number, parse_constant=reject_number,
                      object_pairs_hook=pairs)

def canonical(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=True,
                      separators=(",", ":"), allow_nan=False)

def rat(x):
    x = F(x)
    return str(x.numerator) + "/" + str(x.denominator)

def decimal_floor(x, places=9):
    v = (x.numerator * 10**places) // x.denominator
    return "%d.%0*d" % (v // 10**places, places, v % 10**places)

def exponent(k, h, r):
    d = 1 / r - HALF
    return (1 / r - (2**k + k/r)/h, HALF + (k*d-1)/h)

def grid(a, r):
    d = 1/r-HALF
    return HALF + d*d/(F(1, a)+1/r+d)

def expected():
    hi, lo = exponent(8, 1570, R)
    rows = []
    for k in KS:
        value = lo if k==3 else max(lo, grid(k-3, R))
        rows.append({"K": k, "method": "ternary_median" if k==3 else "codimension_two_grid",
                     "lower": rat(value), "floor_9dp": decimal_floor(value),
                     "strict_gap": rat(value-HALF)})
    return {
        "schema":"w29c-g3-1","job":"gf1-v2.1",
        "status":"PROVED_BOTH_GOALS","loss":"expected_rooted_exact_price",
        "adversary":"single_presampled_prior_per_K_r_T_and_construction",
        "rate_scope":"liminf_and_limsup_squeeze_K_after_T",
        "finite_K_exact_game_rate_claimed":False, "r_sample":rat(R),
        "ternary":{"log_visits":8,"visits":256,"spatial_log_alphabet":256,
                   "log_horizon":1570,"log_leaf_duration":1562,"per_level_guard":"1/2",
                   "high_miss_lower":rat(hi),"low_miss_lower":rat(lo),
                   "dimension_threshold":3,"all_real_open_strip":True},
        "grid":{"dimension_offset":3,"formula":"1/2+Delta^2/(1/a+1/r+Delta)"},
        "skip":{"p":"3/8","skip_probability":"5/8","perturbation":"3/40",
                "tag":"3/5","deficit":"21/40","discard":260,"raw_child":"64/27",
                "normalized_child":"2560/81","B":32,"support_bound":"T",
                "exponent":"1/r-5/(10+log2(3*(K-1)/8))",
                "first_strict_K_for_skip_alone_r_3_2":2796204},
        "required_K":rows,
        "large_K_limit":"1/r","sample_limit":"2/3",
        "minimax":"B=O<=V","upper":"2*T^(1/r)"}

def validate(obj):
    ok(canonical(obj)==canonical(expected()), "certificate schema/values mismatch")

def generate():
    return json.dumps(expected(), ensure_ascii=True, sort_keys=True, indent=2)+"\n"

def dot(u, v):
    return sum((a*b for a,b in zip(u,v)), F(0))

def sub(u,v):
    return tuple(a-b for a,b in zip(u,v))

def kernel(rows, n):
    rows = [list(map(F,row)) for row in rows]
    pivot = []
    t = 0
    for j in range(n):
        ind = next((i for i in range(t,len(rows)) if rows[i][j]), None)
        if ind is None:
            continue
        rows[t], rows[ind] = rows[ind], rows[t]
        d = rows[t][j]
        rows[t] = [x/d for x in rows[t]]
        for i in range(len(rows)):
            if i!=t:
                d = rows[i][j]
                rows[i] = [x-d*y for x,y in zip(rows[i],rows[t])]
        pivot.append(j)
        t+=1
    z = next((j for j in range(n) if j not in pivot), None)
    ok(z is not None,"empty kernel")
    v = [F(0)]*n
    v[z] = F(1)
    for i,j in enumerate(pivot):
        v[j] = -rows[i][z]
    return tuple(v)

def compositions(n, total):
    if n==1:
        yield (total,)
    else:
        for x in range(total+1):
            for rest in compositions(n-1,total-x):
                yield (x,)+rest

def normals():
    count=0
    for k in (3,4,5,6):
        candidates=[tuple(F(x,3) for x in z) for z in compositions(k,3)]
        base=(F(1,k),)*k
        dirs=[tuple((i==j)-(i==k-1) for i in range(k)) for j in range(k-3)]
        if k==3:
            means=[(F(t,16),F(1,4),F(3,4)-F(t,16)) for t in range(4,9)]
        else:
            means=[tuple(base[i]+sum(F(2*j+1,4)*d[i]/(2*k*(k-3))
                    for j,d in zip(pt,dirs)) for i in range(k))
                   for pt in itertools.product(range(2),repeat=k-3)]
        for p in means:
            for q in candidates:
                rows=[(1,)*k,sub(p,q)]+dirs
                v=kernel(rows,k)
                ok(all(dot(row,v)==0 for row in rows),"projection not centered")
                ok(dot(v,v)>0,"zero projection")
                mu=dot(v,p)
                var=sum(pi*(vi-mu)**2 for pi,vi in zip(p,v))
                ok(var>=min(p)*dot(v,v),"transverse variance")
                for f in means:
                    drift=dot(v,sub(f,q))
                    if k==3:
                        ok(drift==(f[0]-p[0])*(v[0]-v[2]),"ternary future sign")
                    else:
                        ok(drift==0,"grid all-time drift")
                count+=1
    return count

def board(m,depth):
    # Nodes indexed by preassigned time addresses, never by outcome bits.
    nodes=[z for d in range(depth) for z in itertools.product(range(m),repeat=d)]
    keys=[(node,j) for node in nodes for j in range(m)]
    histories=collections.defaultdict(lambda:[0,0,0])
    samples=0
    for word in itertools.product((-1,1),repeat=len(keys)):
        coins=dict(zip(keys,word))
        rank_seq=[]
        records=[]
        past=[]
        def visit(node,prefix,guards):
            if len(node)==depth:
                records.append((tuple(past),guards))
                rank_seq.append(prefix)
                return
            rank=2**(m-1)
            for j in range(m):
                key=(node,j)
                visit(node+(j,),prefix*(2**m)+rank-1,guards+(key,))
                past.append((key,coins[key]))
                if j+1<m:
                    rank+=coins[key]*2**(m-j-2)
        visit((),0,())
        ok(len(set(rank_seq))==m**depth and all(0<=v<2**(m*depth) for v in rank_seq),
           "leaf separation")
        for j,(past_at_end,guards) in enumerate(records):
            ok(not set(dict(past_at_end)).intersection(guards),"guard seen early")
            h=histories[(j,past_at_end)]
            h[0]+=1
            for si,s in enumerate((-1,1)):
                protected=all(coins[g]==s for g in guards)
                if protected:
                    ok(all(s*(v-rank_seq[j])>0 for v in rank_seq[j+1:]),
                       "wrong guarded suffix")
                    h[1+si]+=1
            samples+=1
    for n,neg,pos in histories.values():
        ok(F(neg,n)==F(1,2**depth)==F(pos,n),"conditional guard probability")
    return (samples,len(histories))

def martingale():
    # Genuine three-step policy tree; adaptive price selection can split or reuse.
    p=(F(3,8),F(1,4),F(3,8))
    qs=(p,(F(1,2),F(1,4),F(1,4)),(F(0),F(1),F(0)))
    vs=[kernel([(1,1,1),sub(p,q)],3) for q in qs]
    # Scale each vector downward to satisfy unit-norm bound, no irrational values.
    vs=[tuple(x/sum(abs(y) for y in v) for x in v) for v in vs]
    expectation=F(0); variation=F(0); fourth=F(0); normsum=F(0)
    for ys in itertools.product(range(3),repeat=4):
        prob=F(1)
        s=[F(0)]*3
        predictable=F(0)
        for t,y in enumerate(ys):
            j=0 if t==0 else (ys[t-1]+t)%3
            q,v=qs[j],vs[j]
            centered=[v[z]-dot(v,q) for z in range(3)]
            ok(dot(p,centered)==0,"biased adaptive innovation")
            predictable+=sum(p[z]*centered[z]**2 for z in range(3))
            s[j]+=centered[y]
            prob*=p[y]
        e=dot(s,s)
        expectation+=prob*e
        variation+=prob*predictable
        fourth+=prob*e**2
        normsum+=prob
    ok(normsum==1 and expectation==variation and 0<fourth<=80*4**2,
       "adaptive Hilbert epoch moments")
    return (rat(expectation),rat(fourth))

def root_bin(x, n, scale=2**18):
    # Return a certified absolute 1/scale enclosure for x^(1/n).
    lo,hi=0,1
    target=x.numerator*scale**n
    den=x.denominator
    while hi**n*den<=target:
        hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**n*den<=target:
            lo=mid
        else:
            hi=mid
    ok(lo**n*den<=target<hi**n*den,"invalid root bracket")
    return F(lo,scale), F(hi,scale)

def actual_root_experiment():
    # Every outcome string, both blind policies, every random cut, both signs and padding.
    # No schedule/branch/label is passed to the policy except past observed outcomes.
    means=[(F(9,32),F(1,4),F(15,32)),(F(11,32),F(1,4),F(13,32)),
           (F(13,32),F(1,4),F(11,32))]
    probs=collections.defaultdict(F)
    for sign in (-1,1):
        for stop,iw in ((2,HALF),(0,F(1,6)),(1,F(1,6)),(2,F(1,6))):
            for prefix in itertools.product(range(3),repeat=2*stop):
                pr=HALF*iw
                for t,y in enumerate(prefix):
                    pr*=means[1 if t<2 else 1+sign][y]
                for pad in range(3):
                    probs[prefix+(pad,)*(5-len(prefix))]+=pr/3
    ok(sum(probs.values())==1,"whole-prior normalization")
    res=[]
    for mode in (0,1):
        low=F(0)
        high=F(0)
        for ys,prob in probs.items():
            ledger={}
            for t,y in enumerate(ys):
                k=1 if mode==0 or not t else (sum(ys[:t])+t)%3
                q=means[k]
                b=ledger.setdefault(q,[F(0)]*3)
                for i in range(3):
                    b[i]+=(i==y)-q[i]
            ns=[sum(map(abs,b)) for b in ledger.values()]
            ls=F(0);us=F(0)
            for nrm in ns:
                l,u=root_bin(nrm,2)
                ls+=nrm*l
                us+=nrm*u
            l=root_bin(ls**2,3)[0]
            u=root_bin(us**2,3)[1]
            ok(l<=u and l<=sum(ns) and u>=max(ns),"rooted norm enclosure")
            low+=prob*l
            high+=prob*u
        ok(high-low<F(1,1024) and low>1,"rooted expected loss bracket")
        res.append(decimal_floor(low,5)+":"+decimal_floor(high+F(1,10**5),5))
    return len(probs),res

def padding():
    # Check survival in each sign, allowing prices to respond to the revealed vertex.
    k=3
    prices=[tuple(F(x,2) for x in z) for z in compositions(3,2)]
    cases=0
    for q in prices:
        for b in itertools.product((-2,-1,0,1,2),repeat=3):
            final=[F(0)]*3
            for y in range(k):
                num=(q[0].numerator+2*y)%5
                for i in range(k):
                    f=b[i]+num*((i==y)-q[i])
                    if (b[i]>=0 and i==y) or (b[i]<0 and i!=y):
                        ok(abs(f)>=abs(b[i]),"padding damages protected component")
                    final[i]+=abs(f)
            ok(sum(final)>=sum(map(abs,b)),"padding lower")
            cases+=1
    return cases

def rates():
    ok(exponent(8,1570,R)==(F(1178,2355),F(1178,2355)),"ternary balance")
    ok(F(1178,2355)-HALF==F(1,4710),"strict ternary gain")
    for r in (F(101,100),F(5,4),R,F(19,10),F(199,100)):
        d=1/r-HALF
        k=(1/d).__floor__()+1
        h=((2**k+k/r+k*d-1)/d).__ceil__()
        u,v=exponent(k,h,r)
        ok(u>=v>HALF and h>k,"near-endpoint general rate")
        for a in (1,2,7,47,97):
            beta=(1+a/r)/d
            ok(beta/r-1==a/r+beta/2,"grid time balance")
            ok((a/r+beta/2)/(a+beta)==grid(a,r)>HALF,"grid strict rate")
    p,t,e,alpha=F(3,8),F(5,8),F(3,40),F(3,5)
    c=alpha-e
    ok((1+1/t)/(1-alpha-2*e*(1+1/t))==260,"untagged constant")
    ok(p/t==alpha and alpha/(t*c-e)==F(64,27),"tag balance")
    ok(F(64,27)/e==F(2560,81)<32,"renormalization")
    ok(1/(2*t*c)+(1+F(64,27))/(2*c)<5,"discard tag")
    ok(4*F(260,31)<34,"tree sum")
    z=2796204
    ok((z-2)*p<=2**20<(z-1)*p,"skip strict integer threshold")
    raw=(F(1),F(2),F(-3)); S=(F(1),F(4),F(-9))
    a=sum(w*x for w,x in zip(raw,S))
    for slopes in itertools.product((-1,0,1),repeat=3):
        parts=[sum(w*x for w,x,v in zip(raw,S,slopes) if (w*v>=0)==side)
               for side in (False,True)]
        ok(sum(parts)==a and 2*max(parts)>=a,"norming dual partition")
        side=parts[1]>=parts[0]
        sign=1 if side else -1
        ok(all(sign*w*v>=0 for w,v in zip(raw,slopes) if (w*v>=0)==side),
           "dual was not protected")

def fails(fn, label):
    try:
        fn()
    except (ValueError,KeyError,TypeError):
        return
    raise Bad("tamper silently accepted: "+label)

def attacks():
    mutations=[
        (("ternary","log_visits"),7),(("ternary","visits"),255),
        (("ternary","spatial_log_alphabet"),255),(("ternary","log_horizon"),1569),
        (("ternary","log_leaf_duration"),1563),(("ternary","per_level_guard"),"1/1"),
        (("ternary","high_miss_lower"),"1/2"),(("ternary","low_miss_lower"),"1179/2355"),
        (("ternary","dimension_threshold"),4),(("ternary","all_real_open_strip"),False),
        (("skip","p"),"5/8"),(("skip","perturbation"),"3/41"),(("skip","skip_probability"),"3/8"),
        (("skip","tag"),"1/2"),(("skip","deficit"),"21/41"),(("skip","B"),31),
        (("skip","discard"),259),(("skip","raw_child"),"63/27"),
        (("skip","normalized_child"),"2559/81"),(("skip","support_bound"),"M"),
        (("skip","first_strict_K_for_skip_alone_r_3_2"),2796203),
        (("grid","dimension_offset"),2),(("required_K",0,"strict_gap"),"0/1"),
        (("required_K",5,"lower"),"1/1"),(("required_K",1,"K"),3),
        (("required_K",2,"floor_9dp"),"0.520833334"),
        (("upper",),"T^(1/r)"),(("finite_K_exact_game_rate_claimed",),True),
        (("loss",),"root_of_expected_power"),(("large_K_limit",),"1/2"),
        (("minimax",),"B=O=V"),(("ternary","dimension_threshold"),True),
        (("r_sample",),"2/3"),(("schema",),"2"),(("status",),"PENDING")]
    for path,v in mutations:
        obj=copy.deepcopy(expected()); z=obj
        for key in path[:-1]:
            z=z[key]
        z[path[-1]]=v
        fails(lambda:validate(obj),str(path))
    extra=expected()
    extra["unsupported"]=1
    fails(lambda:validate(extra),"unknown field")
    absent=expected()
    del absent["large_K_limit"]
    fails(lambda:validate(absent),"missing limit")
    for s in ('{"k":1,"k":2}','{"k":1.25}','{"k":1e2}','{"k":NaN}','{"k":Infinity}'):
        fails(lambda:read_json(s),s)
    return len(mutations)+7

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--certificate",type=Path,default=BASE/"RESULT.json")
    ap.add_argument("--emit",action="store_true")
    args=ap.parse_args()
    if args.emit:
        sys.stdout.write(generate())
        return
    src=Path(__file__).read_text(encoding="utf8")
    tree=ast.parse(src,feature_version=(3,9))
    forbidden={"Assert"}
    ok(not any(type(n).__name__ in forbidden for n in ast.walk(tree)),"forbidden statement")
    ok(not any(isinstance(n,ast.Constant) and type(n.value).__name__=="float"
               for n in ast.walk(tree)),"forbidden literal")
    ok(not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=="float"
               for n in ast.walk(tree)),"forbidden constructor")
    raw=args.certificate.read_text(encoding="utf8")
    validate(read_json(raw))
    rates()
    print("TERNARY_BALANCE=1178/2355 STRICT_GAP=1/4710")
    for row in expected()["required_K"]:
        print("K=%d LOWER=%s FLOOR_9=%s"%(row["K"],row["lower"],row["floor_9dp"]))
    for m,d in ((2,2),(3,2)):
        n,h=board(m,d)
        print("GUARD_BOARD m=%d D=%d leaf_cases=%d prefix_groups=%d"%(m,d,n,h))
    print("EXACT_PROJECTIONS=%d"%normals())
    e,f=martingale()
    print("ADAPTIVE_E2=%s ADAPTIVE_E4=%s"%(e,f))
    n,bins=actual_root_experiment()
    print("ACTUAL_OBLIVIOUS_STRINGS=%d EXPECTED_ROOT_OUTWARD_INTERVALS_5DP=%s"%(n,",".join(bins)))
    print("PADDING_SIGN_CASES=%d"%padding())
    print("NEGATIVE_CONTROLS_REJECTED=%d"%attacks())
    print("CERT_SHA256="+hashlib.sha256(raw.encode("utf8")).hexdigest())
    print("FINITE_VERIFIER=PASS")
if __name__=="__main__":
    try:
        main()
    except (OSError,ValueError,TypeError,KeyError) as e:
        sys.exit("FAIL: "+str(e))
