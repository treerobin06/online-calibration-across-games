#!/usr/bin/env python3
"""Read-only finite certificates, Python standard library. No numerical approximations."""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import ast
import sys

def require(name, fact):
    if not fact:
        raise SystemExit("FAIL "+name)
    print("PASS "+name)

def guard(fact):
    if not fact:
        raise ValueError("finite identity failure")

def positive(x):
    return max(0,x)

def credit_exact():
    # Nonzero initial balances; the price depends on previous bits. Allow a
    # visited-then-returned initial price and both inside/outside supports.
    theta=F(1,2); delta=F(1,8); r=F(5,4); G=F(7,4)
    ps=tuple(map(F,("1/2","3/8","5/8","1/8","7/8","9/16","1/4")))
    init={ps[0]:F(1,8),ps[1]:F(-1,32),ps[3]:F(-1,2)}
    n=7; sums=[F(0) for _ in range(9)]
    def loop(bits):
        ledger=dict(init); U=[[],[]]; counts=[0,0]; distinct=[set(),set()]
        gains=[F(0),F(0),F(0)]; newgood=0
        def energy(local):
            return sum((x*x for p,x in ledger.items()
                        if not local or abs(theta-p)<delta),F(0))
        for t,y in enumerate(bits):
            if energy(False)>=G*G or energy(True)>=r*r: break
            p=ps[(t+3*sum(bits[:t])+int(t>0 and bits[t-1]))%len(ps)]
            inner=abs(theta-p)<delta; i=int(not inner); sig=1 if p<=theta else -1
            b=ledger.get(p,F(0)); x=y-p
            first=p not in distinct[i]; distinct[i].add(p)
            if first and len(U[i])<2: U[i].append(p)
            if p in U[i]:
                counts[i]+=1
                ff=lambda a:positive(sig*a)
                gains[0]+=ff(b+x)-ff(b)
                newgood+=int(first and abs(b)<=F(1,32))
                if inner:
                    pp=lambda a:a*a+2*(r+1)*sig*a
                    gains[1]+=pp(b+x)-pp(b)
                else: gains[2]+=sig*x
            ledger[p]=b+x
        telescoped=F(0)
        for pp in U[0]+U[1]:
            sg=1 if pp<=theta else -1
            telescoped+=positive(sg*ledger[pp])-positive(sg*init.get(pp,0))
        guard(gains[0]==telescoped)
        return (*gains,*counts,newgood,len(U[0])+len(U[1]),len(ledger),1)
    for bits in product(range(2),repeat=n):
        data=loop(bits)
        for i,x in enumerate(data): sums[i]+=F(x,2**n)
    require("predictable_credits_nonzero_start_128_paths",
            sums[0]>=sums[5]/16 and sums[1]>=F(2,9)*sums[3]
            and sums[2]>=delta*sums[4] and sums[3]>0 and sums[4]>0
            and sums[5]>0 and sums[8]==1)

def board_paths(t,depth):
    K=2**t-1
    counts=[]
    for signs in product((-1,1),repeat=t**depth):
        it=iter(signs); word=[]
        def build(level,start):
            if not level:
                s=next(it); word.append((start,s));return [s]
            size=K**(level-1);lo=0;hi=K; keep=[]
            for j in range(t):
                m=(lo+hi)//2
                pool=build(level-1,start+m*size)
                sg=1 if sum(pool)>=0 else -1
                if j+1==t: keep.extend(pool)
                else: keep.extend(u for u in pool if u==sg)
                if sg==1:lo=m+1
                else:hi=m
            return keep
        ks=build(depth,0)
        actual=[s for i,(a,s) in enumerate(word) if all((b-a)*s>0 for b,_ in word[i+1:])]
        guard(len(set(x for x,_ in word))==t**depth)
        guard(len(ks)<=len(actual))
        counts.append(len(actual))
    require("tensor_board_all_512_transcripts",min(counts)>=F(t+1,2)**depth)
    return min(counts)

def frozen_qv():
    # Diverse signs, zero-sum examples, and deterministic external filling.
    B=F(9,8); T=9
    for bits in product(range(2),repeat=T):
        bs={}; freeze=None
        for i,y in enumerate(bits):
            if freeze is not None: break
            p=F(1,8)+F(i+1,8*(T+1))
            guard(p not in bs and p<F(1,3))
            bs[p]=y-p
            if sum(map(abs,bs.values()))>=B:
                freeze=1 if sum(positive(x) for x in bs.values())>=B/2 else 0
        guard(freeze is not None and len(bs)<=8*B)
        # At most one unknown endpoint (cost at most one) then exact forever.
        guard(sum(x*x for x in bs.values())+1<=8*B+1)
    require("literal_scalar_freeze_counterstrategy_512_paths",True)

def weighted_witness():
    for a,b in product(range(0,9),repeat=2):
        w=F(a,8);p=F(b,8)
        for theta in (F(1,3),F(1,2),F(2,3)):
            d=abs(theta-p)
            if d==0:continue
            sig=1 if theta>p else -1
            rate=d/2;u=rate*w
            mean=u*sig*(theta-p)
            second=u*u*(theta*(1-p)**2+(1-theta)*p*p)
            guard(1-mean+second<=1)
    require("weighted_persistence_quadratic_mgf_majorant",True)

def upper_mixture():
    # Every string at T=5, all change positions of two arbitrary means.
    T=5
    def prob(z):
        return F(1,(len(z)+1)*comb(len(z),sum(z)))
    for bits in product(range(2),repeat=T):
        terms=[prob(bits)]+[prob(bits[:i])*prob(bits[i:]) for i in range(1,T)]
        Q=sum(terms,F(0))/T
        for cut in range(1,T):
            for a,b in product((F(0),F(1,4),F(2,3),F(1)),repeat=2):
                V=F(1)
                for j,y in enumerate(bits):
                    q=a if j<cut else b
                    V*=q if y else 1-q
                guard(Q*(T+1)**4>=V)
    require("two_segment_universal_likelihood_32_strings",True)

def checks():
    src=Path(__file__).read_text(encoding="utf-8"); tree=ast.parse(src)
    require("syntax_no_float_literal_or_assert",
            all(not isinstance(n,ast.Assert) and not (isinstance(n,ast.Constant) and
                type(n.value).__name__=="float") for n in ast.walk(tree)))
    require("first_touch_gain",F(1,3)*(F(1,3)-F(1,32))-F(1,32)==F(5,72)>F(1,16))
    require("credit_overflow",F(1024,4096**2)+F(16,4096)<F(1,64))
    require("clock_constants",F(9,2)*(1+4*8192)<=150000 and 2*8192==16384)
    require("subblock_expected_fraction",
            (F(8*150000)+4*16384*F(6,64))/2**25+F(1,32)<F(1,2))
    require("persistence_union_large_depth", F(9**4,48)>3*4+5 and 17<2**5
            and sum((F(3)**j/F(fact(j)) for j in range(7)),F(0))>17)
    K=2**17-1; A=27*K; D=17*(9*K)**3
    require("board_and_epoch_scaling",K==131071 and F(16,2)+1==9 and
            F((27*K)**2)*K*F(6,64)==F(6,64)*(9*K)**3)
    # A/D^(s) comparisons by integer powers; no transcendental rounding.
    require("rational_exponent_interval_0.336777_to_0.336778",
            A**1000000>D**336777 and A**1000000<D**336778)
    require("strict_over_one_third",F(336777,1000000)>F(1,3))
    credit_exact();board_paths(3,2);weighted_witness();frozen_qv();upper_mixture()
    require("cancellation_at_half",F(-1,2)+F(1,2)==0)
    print("ALL CHECK GROUPS PASSED")

def fact(n):
    v=1
    for i in range(1,n+1):v*=i
    return v

if __name__=="__main__":
    checks()
