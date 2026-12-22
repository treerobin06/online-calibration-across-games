#!/usr/bin/env python3
"""Offline checks for the paper's direct constructions. No 3rd-party imports."""
import argparse
from collections import defaultdict
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product, combinations
import json
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
def require(pred, reason):
    if not pred:
        raise ValueError(reason)

def cross(low, high):
    return high.numerator*low.denominator-low.numerator*high.denominator

def coord(K):
    x = 3**(K-2)
    return Q(2*x-1, 3*x-1)

def vertex(K):
    A=K-1; j=A.bit_length()-1
    t=j-1+Q(A,2**j)
    return (t+12)/(t+26)

def guards(law, lower, no_repeat=True):
    L=defaultdict(lambda: [Q(0),Q(0),Q(0)])
    require(sum(law.values())==1, "word mass")
    for word, prob in law.items():
        require(prob>=0 and (not no_repeat or len(word)==len(set(word))), "repeat or negative")
        for i,t in enumerate(word):
            e=L[word[:i+1]]
            e[0]+=prob
            if all(v<t for v in word[i+1:]): e[1]+=prob
            if all(v>t for v in word[i+1:]): e[2]+=prob
    require(bool(L),"no reached prefix")
    for m,l,r in L.values():
        require(min(l,r)>=lower*m,"conditional strict guard")
    return len(L),min(min(x[1:])/x[0] for x in L.values())

def geom(b):
    p=Q(1,b)
    return {n:(1-p)**(n-1)*(p if n<b else 1) for n in range(1,b+1)}

def board(b):
    law=defaultdict(Q); stops=geom(b)
    for rows,u in stops.items():
        for sizes in product(stops,repeat=rows):
            weight=u; word=[]
            for i,t in enumerate(sizes):
                weight*=stops[t]
                word.extend(i*b+b-1-j for j in range(t))
            law[tuple(word)]+=weight
    return law

def sparse_toy():
    d,k=3,1
    patterns=sorted(tuple(0 if i in z else 1 for i in range(d))
                    for z in combinations(range(d),k))
    used=sorted({v[:i] for v in patterns for i in range(d) if v[i]})
    law=defaultdict(Q)
    for s in product((-1,1),repeat=len(used)):
        S=dict(zip(used,s))
        raw=tuple(tuple(S[v[:i]] if bit else 0 for i,bit in enumerate(v))
                  for v in patterns)
        law[raw]+=Q(1,2**len(used))
    return law

def control():
    stats=[]
    for b in [1,2,3]:
        W=board(b); info=guards(W,Q(1,b))
        m=sum(len(w)*q for w,q in W.items())
        require(m==(b*(1-Q(b-1,b)**b))**2 and m>=Q(b*b,4),"square control")
        stats.append((b,len(W),info[0],str(m),str(info[1])))
    W=sparse_toy(); sp=guards(W,Q(1,2))
    # Exact independent calibration baseline: a fixed fair binary forecast
    # gives C=|2B-L|. A path sum and an unrelated binomial count must agree.
    for n in range(1,11):
        exact=Q(sum(abs(sum(bits)) for bits in product((-1,1),repeat=n)),2**n)
        moment=Q(sum(abs(2*h-n)*comb(n,h) for h in range(n+1)),2**n)
        require(exact==moment and exact>0,"fair ledger")
    require(exact==Q(315,128),"fair n=10 anchor")
    return stats,sp

def deep_equal(a,b):
    if type(a) is not type(b): return False
    if type(a) is dict: return a.keys()==b.keys() and all(deep_equal(a[k],b[k]) for k in a)
    if type(a) is list: return len(a)==len(b) and all(map(lambda xy:deep_equal(*xy),zip(a,b)))
    return a==b

def expected():
    d,k=65536,1024
    c=comb(d,k); w=c.bit_length()-1
    require(2**w<=c<2**(w+1),"binomial floor")
    E=3*(d+w); bpow=d; r=3
    lost=k*r; spatial=2*bpow+r*w
    require(E==3*bpow+r*w==r*(d+w-k)+lost,"equal guard-radius powers")
    Lpow=2*(E-lost)
    H=spatial+Lpow; V=spatial+E-2*lost; g=Q(V,H)
    require(V==5*d+6*(w-k) and H==8*d+9*w-6*k,"horizon balance")
    require(Q(5,8)<Q(429,686)<g<Q(63,100)<coord(4),"small K thresholds")
    require((Q(65,64)**32)<2,"entropy envelope")
    # Avoid forming 3**65534 and never iterate all K: monotone sandwich.
    pairs=[(vertex(3),g),(g,coord(4)),(vertex(15),coord(4)),
           (vertex(65536),coord(16)),(Q(429,686),g)]
    margins=[cross(x,y) for x,y in pairs]; require(min(margins)>0,"exact crossover sandwich")
    require(vertex(65537)==Q(2,3),"first full vertex crossing")
    for D in range(1,13):
        s=[3**(D-i) for i in range(1,D+1)]
        require(all(3*v+2*sum(s[:i])==3**D for i,v in enumerate(s)),"axis guard")
        require(2*sum(s)==3**D-1,"axis count")
        require(coord(D+2)<coord(D+3)<Q(2,3),"local monotonic control")
    b=32; P=b*b; rho=Q(1,b); a=Q(4,5)
    mu=(b*(1-(1-rho)**b))**2
    require(mu**a.denominator>=P**a.numerator and P/rho==(1<<15),"finite seed exact")
    return {"schema":1,"seed":{"b":b,"P":P,"guard":str(rho),"a":str(a),"theta":"1/3"},
            "ternary":{"d":d,"k":k,"w":w,"outer_repeat_scale":r,"board_side_scale":bpow,
                       "count_power":spatial,"min_guard_radius_power":E,
                       "noise_penalty":lost,"block_power":Lpow,"score_power":V,
                       "time_power":H,"g":str(g)},
            "coordinate":{"ratio":3,"K4":str(coord(4)),"K16":str(coord(16)),
                          "ceiling":"2/3","power_formula":"(2*3**(K-2)-1)/(3*3**(K-2)-1)"},
            "vertex":{"base":8192,"K0":65537,"K0_minus_1":str(vertex(65536)),
                      "at_K0":str(vertex(65537)),"cross_margins":margins},
            "thresholds":{"prior":"429/686","beats_063":False,"beats_0635":False}}

def verify(o):
    require(deep_equal(o,expected()),"certificate not equal to independently derived exact fields")

def tamper(o):
    tests=[]
    def muts(x,path=()):
        if isinstance(x,dict):
            for a,b in x.items(): yield from muts(b,path+(a,))
        elif isinstance(x,list):
            for i,b in enumerate(x): yield from muts(b,path+(i,))
        else: yield path,x
    for p,x in muts(o):
        for label,v in (("alter",not x if type(x) is bool else x+1 if type(x) is int else x+"!"),
                        ("wrong_type",None)):
            altered=deepcopy(o); t=altered
            for a in p[:-1]: t=t[a]
            t[p[-1]]=v
            tests.append((label+":"+str(p),lambda z=altered:verify(z)))
    for fld in o:
        z=deepcopy(o); del z[fld]; tests.append(("missing:"+fld,lambda z=z:verify(z)))
    z=deepcopy(o); z["imported_table"]="none"; tests.append(("unexpected field",lambda:verify(z)))
    W=board(2); bad=dict(W); w=next(iter(W)); bad[w]+=Q(1,64)
    tests.extend([("unnormalized word",lambda:guards(bad,Q(1,2))),
                  ("repeat permitted erroneously",lambda:guards({(1,1):Q(1)},Q(1,2))),
                  ("unguarded deterministic sweep",lambda:guards({(1,2):Q(1)},Q(1,2))),
                  ("overstated square guard",lambda:guards(W,Q(51,100))),
                  ("overstated sparse guard",lambda:guards(sparse_toy(),Q(51,100)))])
    for name,fn in tests:
        try: fn()
        except ValueError: continue
        raise ValueError("mutation accepted: "+name)
    return len(tests)

if __name__=="__main__":
    p=argparse.ArgumentParser(); p.add_argument("certificate",nargs="?",type=Path,
                                                 default=ROOT/"m_self_certificate.json")
    cfg=p.parse_args(); cert=json.loads(cfg.certificate.read_text())
    verify(cert); boards,sp=control(); n=tamper(cert)
    print("seed: P=1024, mean >= 256, rho=1/32, a=4/5, theta=1/3")
    print("square exact control (b,words,prefixes,E[length],min_guard):",boards)
    print("sparse toy prefixes=%d; min_guard=%s; fair calibration E[C_10]=315/128"%sp)
    print("ternary:",cert["ternary"])
    print("coordinate:",cert["coordinate"])
    print("vertex:",cert["vertex"])
    print("listed negative mutations: %d/%d rejected; RC=0"%(n,n))
