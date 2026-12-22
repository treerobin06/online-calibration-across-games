#!/usr/bin/env python3
"""Exact finite tests only. No sampling; no representation of an asymptotic proof as machine verified."""
import json
import sys
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from itertools import product
from collections import Counter

BASE = Path(__file__).resolve().parent
Q = F(1250, 1049)
S = 2*(Q-1)
A = F(7,4)-Q
UNIT = 1 << 18

def check(ok, msg):
    if not ok:
        raise ValueError(msg)

def b(mask, j):
    return (mask >> j) & 1

def peak(mask, i):
    return b(mask, i-1) and not b(mask, i)

def trough(mask, i):
    return not b(mask, i-1) and b(mask, i)

@lru_cache(None)
def children(n, m, i):
    check(peak(m, i), "entry not peak")
    w = m ^ (3 << (i-1))
    out = []
    for sign in (-1, 1):
        j = i + sign
        while 1 <= j <= n and not peak(w, j):
            j += sign
        out.append((w,j) if 1 <= j <= n else None)
    return tuple(out)

def parents(n,m,i):
    out=[]
    for sign in (-1,1):
        j=i+sign
        while 1<=j<=n and not trough(m,j):
            j+=sign
        if 1<=j<=n:
            out.append((m^(3<<(j-1)),j))
    return tuple(out)

@lru_cache(None)
def suffix(n,m,i,center,side):
    return sum((F(1) if kid is None else
                suffix(n,*kid,center,side) if side*(kid[1]-center)>0 else F(0)
                for kid in children(n,m,i)),F(0))/2

def outbits(n,m,i,side):
    return (tuple(b(m,j) for j in range(i+1,n+1)) if side==1 else
            tuple(1-b(m,j) for j in range(i-2,-1,-1)))

def surv(bits):
    counts={1:1}
    for x in bits:
        nxt=Counter()
        for k,w in counts.items():
            for y in (0,1):
                if k+x-y>0:
                    nxt[k+x-y]+=w
        counts=nxt
    return F(sum(counts.values()),1<<len(bits))

@lru_cache(None)
def moment_bracket(f):
    # floor(UNIT * f ** Q) via exact integer powers.
    if f in (0,1):
        t=int(f)*UNIT
        return (t,t)
    num=(UNIT**Q.denominator)*(f.numerator**Q.numerator)
    den=f.denominator**Q.numerator
    lo,hi=0,UNIT
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**Q.denominator * den<=num:
            lo=mid
        else:
            hi=mid
    return (lo, lo if lo**Q.denominator*den==num else lo+1)

@lru_cache(None)
def sums(n,m,i):
    f=suffix(n,m,i,i,1)*suffix(n,m,i,i,-1)
    vals=list(map(lambda v:F(v,UNIT),moment_bracket(f)))
    vals.append(F(1))
    for kid in children(n,m,i):
        if kid:
            for j,v in enumerate(sums(n,*kid)):
                vals[j]+=v/2
    return tuple(vals)

def bridge_ok(n,m,excursion):
    h=0
    for j in range(n+1):
        h+=2*b(m,j)-1
        if excursion and h<0:
            return False
    return h==0

@lru_cache(None)
def levy(bits):
    # iid jumps sigma*J, P(J>=k)=1/k. Expand each jump into J unit slopes.
    if not bits:
        return F(1)
    run=1
    while run < len(bits) and bits[run]==bits[0]:
        run+=1
    val=F(1,2*len(bits)) if run==len(bits) else F(0)
    return val+sum((F(1,2*j*(j+1))*levy(bits[j:]) for j in range(1,min(run,len(bits)-1)+1)),F(0))

def decimal_bracket(z):
    lo,hi=z
    scale=10**6
    return [lo.numerator*scale//lo.denominator, -((-hi.numerator*scale)//hi.denominator)]

def joint_example():
    n,c=5,3
    weight=Counter()
    green={}
    for m in range(1<<(n+1)):
        for i in range(1,n+1):
            if peak(m,i):
                w=F(int(i==c),1<<(n-1))+weight[m,i]
                weight[m,i]=w
                green[m,i]=F(int(i==c))+sum((green[p]/2 for p in parents(n,m,i)),F(0))
                check(w*(1<<(n-1))==green[m,i],"Green mass mismatch")
                for ch in children(n,m,i):
                    if ch:
                        weight[ch]+=w/2
    m0,a,b0,ab=map(F,(0,0,0,0))
    for (m,i),w in weight.items():
        if i!=c:
            continue
        p,mn=suffix(n,m,i,i,1),suffix(n,m,i,i,-1)
        m0+=w
        a+=w*p
        b0+=w*mn
        ab+=w*p*mn
    cov=ab/m0-a*b0/(m0*m0)
    check(cov!=0,"unexpected independent arrival law")
    return {"n":n,"start":c,"condition_position":c,"expected_visits":str(m0),"E_p_plus":str(a/m0),"E_p_minus":str(b0/m0),"E_product":str(ab/m0),"covariance":str(cov)}

def output():
    check(1-F(1,2)/Q==F(1451,2500) and S==F(402,1049), "threshold")
    check(2*A==F(3,2)-S and F(1,2)<A<F(3,5), "exponent algebra")
    results={}
    for n in (3,5,7,9,11,13):
        c=(n+1)//2
        mix={}
        maxhi=F(0)
        maxlo=F(0)
        nstates=0
        for m in range(1<<(n+1)):
            for i in range(1,n+1):
                if not peak(m,i):
                    continue
                nstates+=1
                kids=children(n,m,i)
                for side in (-1,1):
                    pred=F(1) if kids[(1-side)//2] is None else surv(outbits(n,m,i,side))/2
                    check(pred==suffix(n,m,i,i,side),f"wrong directional law n={n}, mask={m}, i={i}")
                for kid in kids:
                    if kid:
                        check((m,i) in parents(n,*kid),"missing time-reversed edge")
                for prev in parents(n,m,i):
                    check((m,i) in children(n,*prev),"spurious time-reversed edge")
                lo,hi,l=sums(n,m,i)
                maxhi=max(maxhi,hi)
                maxlo=max(maxlo,lo)
                if i!=c:
                    continue
                left=outbits(n,m,i,-1)
                right=outbits(n,m,i,1)
                weights={"fair":F(1,1<<(n-1)),
                         "simple_bridge":F(int(bridge_ok(n,m,False))),
                         "nonnegative_bridge":F(int(bridge_ok(n,m,True))),
                         "levy_jump_embedding":levy(left)*levy(right)}
                if n==5:
                    weights["fgn_two_signs"]=F(1,3 if left[0]==left[1] else 6)*F(1,3 if right[0]==right[1] else 6)
                for name,w in weights.items():
                    row=mix.setdefault(name,[F(0),F(0),F(0)])
                    row[0]+=w*lo
                    row[1]+=w*hi
                    row[2]+=w
        check(nstates==n*(1<<(n-1)),"incorrect state count")
        check(maxhi**S.denominator<n**S.numerator,"some finite profile not excluded")
        rows={}
        for name,(lo,hi,total) in mix.items():
            check(total>0,"empty mixture")
            if name not in ("simple_bridge","nonnegative_bridge"):
                check(total==1,"not normalized")
            rows[name]=decimal_bracket((lo/total,hi/total))
        results[str(n)]={"states":nstates,"global_max_Z_micro":decimal_bracket((maxlo,maxhi)),"center_Z_micro":rows}
    return {"schema":1,"status":"PARTIAL_THEOREM","analytic":{"dependency":"W17 section 8 kernel certificate as supplied","public_iid":"limsup log sup_(start,deterministic cap) Z_s0(n)/log n <= 402/1049","ordinary_bridge":"same rate bound, equal endpoint heights, natural exit only","discrete_single_ray":"S_N(q0) <= N^(-2343/4196+o(1))","all_n_threshold":"unresolved","arbitrary_selected_start_or_hidden_profile":"not covered","above_target_counterexample":False},"q":str(Q),"s":str(S),"alpha":str(A),"g":str(F(1451,2500)),"unit":"integer endpoints divided by 1000000, outward rounding","finite_checks":results,"normalized_arrival_example":joint_example(),"scope":"numerical tests are finite; the analytic result is an asymptotic upper bound for the public-iid fixed-interval construction, not an all-n nonviolation certificate"}

def audit(data, expect):
    check(data==expect,"RESULT.json not identical to recomputed exact enclosures")

def main():
    result=output()
    if sys.argv[1:]==["--emit"]:
        print(json.dumps(result,indent=2))
        return
    args=sys.argv[1:]
    check(not args or (len(args)==2 and args[0]=="--check"),"unknown arguments")
    doc=json.loads((Path(args[1]) if args else BASE/"RESULT.json").read_text())
    audit(doc,result)
    for key in ("g","finite"):
        bad=json.loads(json.dumps(doc))
        if key=="g":
            bad["g"]="1452/2500"
        else:
            bad["finite_checks"]["5"]["center_Z_micro"]["simple_bridge"][1]-=1
        try:
            audit(bad,result)
        except ValueError:
            continue
        raise ValueError("accepted tamper "+key)
    print("PASS: 67356 public peak states; directional law, reverse edges, fractional-power intervals, mixture normalization, two rejected tampers")
if __name__=="__main__":
    main()
