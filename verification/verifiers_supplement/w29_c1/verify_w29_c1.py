#!/usr/bin/env python3
"""Exact W29 checks. Python 3.9+, no decimal numeric literals or optimization-dependent tests."""
import ast
import copy
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent

class Invalid(Exception):
    pass

def require(x, label):
    if not x:
        raise Invalid(label)

def reject_number(value):
    raise Invalid('noninteger JSON number: '+value)

def parse(data):
    def pairs(items):
        result={}
        for k,v in items:
            require(k not in result, 'duplicate key')
            result[k]=v
        return result
    return json.loads(data,parse_float=reject_number,parse_constant=reject_number,object_pairs_hook=pairs)

def logsmall(q):
    require(1<=q<=2,'bad log mantissa')
    # q can be an integer when called directly.
    w=F(q-1,q+1)
    s=F(0)
    term=w
    for k in range(28):
        s+=term/(2*k+1)
        term*=w*w
    return 2*s,2*s+2*term/((2*28+1)*(1-w*w))

class I:
    def __init__(self,l,h=None):
        self.l=F(l); self.h=F(l if h is None else h)
        require(self.l<=self.h,'interval order')
    def __add__(self,x):
        return I(self.l+x.l,self.h+x.h)
    def __sub__(self,x):
        return I(self.l-x.h,self.h-x.l)
    def scale(self,k):
        a=self.l*k;b=self.h*k
        return I(min(a,b),max(a,b))
L2=I(*logsmall(F(2)))

@lru_cache(None)
def ilog(q):
    q=F(q)
    require(q>0,'log domain')
    k=q.numerator.bit_length()-q.denominator.bit_length()
    v=q/(F(2)**k)
    if v<1: k-=1;v*=2
    return I(*logsmall(v))+L2.scale(k)

def exact_rows(data):
    fixed={'schema':'w29c1-1','job':'gf1-v2.1','status':'OBLIVIOUS_UPGRADE',
        'adaptive':'NO_GO_IN_TESTED_PRESSURE_CLASS','oblivious':'B=O >= Omega(T^lower); hidden-spine prior',
        'claim_type':'asymptotic_expectation_not_high_probability','all_real_r_gt_one':'unique type-pressure root; every smaller power; strict gain over optimized W28 oblivious median',
        'adaptive_17_50':False,'global_impossibility':False,'verifier_m_multiplier':10**16,
        'row_denominator':10**15,'pressure_witness_denominator':10**20}
    require(set(data)==set(fixed)|{'rows'},'record fields')
    for key,v in fixed.items():
        require(type(data[key]) is type(v) and data[key]==v,'field '+key)
    rows=data['rows']
    require(isinstance(rows,list) and [q['r'] for q in rows]==['3/2','2','3','4'],'r coverage/order')
    for z in rows:
        require(set(z)=={'r','type_p','lower','upper','pressure_witness'},'row fields')
        r=F(z['r']); p=F(z['type_p'])
        require(0<p<1,'type p')
        den=data['row_denominator']
        for key in ('lower','upper','pressure_witness'):
            require(type(z[key]) is int,'integer '+key)
        require(z['upper']==z['lower']+1,'unit bracket')
        low=F(z['lower'],den); hi=F(z['upper'],den)
        h=ilog(p).scale(-p)+ilog(1-p).scale(p-1); k=h+L2.scale(1-p); j=h-L2.scale(p)
        m=p.denominator*data['verifier_m_multiplier']
        loss=I(F((m+1).bit_length(),m))
        require((j-loss).l>0,'finite J>1')
        # Actual finite denominator is no larger than the limiting denominator.
        require((k+j.scale(1/r)-loss.scale(1+1/r)-(h+k.scale(r+1)).scale(low)).l>0,'finite strict lower')
        e=1+1/r-(r+2)*hi; a=(r+1)*hi-1
        require(e>0 and a>0,'positive upper coefficients')
        y=F(z['pressure_witness'],data['pressure_witness_denominator'])
        require(0<y<1,'interior upper witness')
        require((ilog(y)+L2.scale(1/(r*e))).l>0,'upper central')
        require((ilog(1-y)+L2.scale(a/e)).l>0,'upper flank')
        require(low>1/(r+1),'baseline')
        if r==2:
            require(low>F(336777,10**6) and hi<F(17,50),'r=2 gates')
            e0=1+1/r-(r+2)*low; aa=((r+1)*low-1)/e0; bb=1/(r*e0)
            require(bb>3,'three-stage convexity')
            for base,exp,cap in [(3,bb,3),(2,aa+bb,9),(3,aa,88)]:
                require((ilog(F(cap,100))+ilog(F(base)).scale(exp)).l>0,'three-stage pressure')

# Independently materialize real ordered ranks; boundary branches have one write with no hidden coin.
def shape(m,l):
    if l in (0,m):
        return 1,1,[((),1)]
    wc,nc,C=shape(m-1,l-1);wf,nf,G=shape(m-1,l)
    return wc+2*wf,nc+nf,[((0,)+a,n) for a,n in C]+[((1,)+a,2*n) for a,n in G]

def realize(m,l,coins):
    it=iter(coins)
    def rec(m,l):
        if l in (0,m):return 1,[0]
        wc,C=rec(m-1,l-1)
        side=next(it)
        wf,G=rec(m-1,l)
        return wc+2*wf,[wf+i for i in C]+[(wf+wc if side else 0)+i for i in G]
    return rec(m,l)[1]

def board_tests():
    from math import comb
    cases=0;words=0
    for m in range(1,6):
        for l in range(m+1):
            W,N,ordinals=shape(m,l)
            require(N==comb(m,l) and W<=N*2**(m-l),'binomial shape')
            require(sum(v for a,v in ordinals)==W,'spatial multiplicities')
            expected=[F(1,2**a.count(0)) for a,_ in ordinals]
            require(sum(expected)>=F(N,2**l),'mass lower')
            stats=defaultdict(int)
            for coins in product((0,1),repeat=N-1):
                w=realize(m,l,coins)
                require(len(set(w))==N and all(0<=i<W for i in w),'strict distinct')
                for i in range(N):
                    for side in (-1,1):
                        if all(side*(q-w[i])>0 for q in w[i+1:]):
                            stats[i,side]+=1
                words+=1
            for i,h in enumerate(expected):
                for side in (-1,1):
                    require(F(stats[i,side],2**(N-1))==h,'geometric eligibility')
            cases+=1
    return cases,words

# Tiny full hidden-spine prior: two time slots per node, three spatial cells, depth two.
# Each comparison checks exact full observed geometrical prefixes, not merely total counts.
ADD=tuple(product((0,1),repeat=2))
NU=(F(1,3),F(2,3))
ETA=F(1,3)
HALF=F(1,2)
def ranges(da):
    return [v for v in ADD if v[:len(da)]==da]
def prior_audit(fault=None):
    guide=defaultdict(F)
    actual=defaultdict(F)
    aligned=defaultdict(F)
    kinds=((),(0,),(1,))
    cases=0
    for bits in product((-1,1),repeat=3):
        # Physical midpoint 1 at each node; second pivot is in the side chosen after the center.
        def ranks(v): return (1 if v[0]==0 else 1+bits[0],1 if v[1]==0 else 1+bits[1+v[0]])
        def transcript(seq):
            return tuple(ranks(v) for v in seq)
        for flags in product((False,True),repeat=3):
            pflag=F(1)
            for f in flags:pflag*=ETA if f else 1-ETA
            for rootaddr in ADD:
                for paddr in product((0,1),repeat=2):
                    p=pflag*NU[rootaddr[0]]*NU[rootaddr[1]]*NU[paddr[0]]*NU[paddr[1]]/8
                    def ordinary_child(a):
                        return [(a,b) for b in range((paddr[a] if flags[1+a] else 1)+1)]
                    def guided(top):
                        a,b=top
                        return [v for k in range(a) for v in ordinary_child(k)]+[(a,k) for k in range(b+1)]
                    seq=guided(rootaddr) if flags[0] else ordinary_child(0)+ordinary_child(1)
                    if flags[0] and fault=='root_ignores_leaf_stop':seq=guided((rootaddr[0],1))
                    if flags[0] and fault=='probe_uses_empty_prefix':seq=[]
                    for v in kinds+ADD:
                        i=len(v)
                        # Probe v, normal ancestors; leaves need no probe.
                        selected=flags[0] if not i else (not flags[0] and (flags[1+v[0]] if i==1 else not flags[1+v[0]]))
                        q=HALF**v.count(0);rho=(1-ETA)**i*(ETA if i<2 else 1)
                        if fault=='omit_ancestor_gate' and i==1:selected=flags[1+v[0]]
                        if fault=='wrong_rho':rho=F(1)
                        if fault=='all_directions_free':q=F(1)
                        if selected:
                            ids=[a for a in seq if a[:i]==v]
                            require(bool(ids),'selected node not reached')
                            end=seq.index(ids[-1])+1
                            key=(v,transcript(seq[:end]))
                            actual[key]+=p/rho
                            for s in (-1,1):
                                eligible=(i<1 or v[0] or bits[0]==s) and (i<2 or v[1] or bits[1+v[0]]==s)
                                if fault=='future_dependent_sign' and i and s<0:eligible=False
                                if eligible:
                                    aligned[key,s]+=p/rho/q
                                    require(all((ranks(a)[:i]>ranks(ids[-1])[:i]) if s==1 else (ranks(a)[:i]<ranks(ids[-1])[:i]) for a in seq[end:]),'future strict geometry')
                        for a in ranges(v):
                            tail=F(1)
                            for z in a[i:]:tail*=NU[z]
                            gseq=guided(a)
                            guide[v,transcript(gseq)]+=p*tail
                    cases+=1
    require(guide==actual,'hidden-spine coupling per full prefix')
    for k,x in guide.items():
        for s in (-1,1):require(aligned[k,s]==x,'unused-coin conditional independence')
    require(sum(guide.values())==7,'node probability normalization')
    return cases,len(guide),2*len(guide)

def mixes(fault=None):
    # Exact endpoint law with bits, randomized durations, adaptive point predictions and initial balances.
    # Compare independent length-first generation to uniform-time observation of a full Bernoulli path.
    n=3; visits=0
    for theta in (F(1,3),F(1,2),F(2,3)):
        def stamp(word):
            b={F(1,4):F(-1,8)}; hist=0
            for i,y in enumerate(word):
                p=F((hist+i)%5+1,6)
                b[p]=b.get(p,0)+y-p; hist=2*hist+y
            return tuple(sorted(b.items()))
        def mass(w):
            return theta**sum(w)*(1-theta)**(len(w)-sum(w))
        a=defaultdict(F); b=defaultdict(F)
        for ell in range(n+1):
            prob=F(ell in (0,n),3)+(F(1,3*n) if ell<n else 0)
            for w in product((0,1),repeat=ell): a[stamp(w)]+=prob*mass(w)
        for w in product((0,1),repeat=n):
            p=mass(w)
            for t in ((0,0) if fault else (0,n)): b[stamp(w[:t])]+=p/3
            for t in range(n): b[stamp(w[:t])]+=p/(3*n)
        require(a==b and sum(a.values())==1,'length-observation law')
        visits+=len(a)
    return visits

def tapes(fault=False):
    # Functional presampling test with deliberately different forecast policies.
    # Integer RNG fixtures exercise a finite law; certification does not depend on RNG quality.
    from random import Random
    def produce(seed):
        rng=Random(seed)
        bits=[rng.randrange(2) for _ in range(3)]
        flags=[rng.randrange(3)==0 for _ in range(3)]
        root=(int(rng.randrange(3)!=0),int(rng.randrange(3)!=0))
        target=[int(rng.randrange(3)!=0) for _ in range(2)]
        seq=[]
        for a in range((root[0] if flags[0] else 1)+1):
            guided=flags[0] and a==root[0]
            last=root[1] if guided else target[a] if flags[1+a] else 1
            for b in range(last+1):
                ranks=(1 if a==0 else 2*bits[0],1 if b==0 else 2*bits[1+a])
                left=F(1,3); width=F(1,3)
                for j in ranks:
                    left+=width/6+width*F(2*j,9);width*=F(2,9)
                theta=left+width/2
                u=rng.randrange(3); n=(0 if u==0 else 3 if u==1 else rng.randrange(3))
                seq.extend(int(rng.randrange(theta.denominator)<theta.numerator) for _ in range(n))
        boardlen=len(seq); seq.extend([rng.randrange(2)]*(12-boardlen))
        return tuple(seq),boardlen
    seen=set()
    for seed in range(256):
        yy,k=produce(seed);seen.add(k)
        for strategy in (0,1,2):
            ledger={}; observed=[]
            for t,y in enumerate(yy):
                quote=F(strategy,2) if strategy<2 else F((t+sum(observed))%5,4)
                if fault and quote>0 and t==0:y=1-y
                observed.append(y); ledger[quote]=ledger.get(quote,0)+y-quote
            require(tuple(observed)==yy,'prior depends on policy')
            require(all(0<=q<=1 for q in ledger) and len(yy)==12,'forecast/tape space')
        require(len(set(yy[k:]))<=1,'constant hidden suffix')
    require(len(seen)>=5 and 0 in seen,'duration coverage')
    return len(seen)

def controls(data):
    mutations=[]
    def add(path,val):
        x=copy.deepcopy(data); y=x
        for k in path[:-1]:y=y[k]
        y[path[-1]]=val
        mutations.append(x)
    for n in range(4):
        z=data['rows'][n]
        for k,v in [('type_p','0'),('type_p','1/2'),('pressure_witness',1),('pressure_witness',data['pressure_witness_denominator']-1),
                    ('lower',z['lower']+2),('upper',z['upper']+2),('r','1')]:
            add(('rows',n,k),v)
        x=copy.deepcopy(data)
        for k in ('upper','lower'):x['rows'][n][k]+=1
        mutations.append(x)
        x=copy.deepcopy(data)
        for k in ('upper','lower'):x['rows'][n][k]-=1
        mutations.append(x)
    for k,v in [('adaptive_17_50',True),('global_impossibility',True),('verifier_m_multiplier',1),
                ('row_denominator',1),('claim_type','high_probability'),('rows',[])]:
        add((k,),v)
    for x in mutations:
        try:exact_rows(x)
        except (Invalid,ValueError):continue
        raise Invalid('accepted corrupt certificate')
    malformed=('{"x":1.0}','{"x":1e0}','{"x":NaN}','{"x":Infinity}','{"x":1,"x":2}')
    for s in malformed:
        try:parse(s)
        except (Invalid,ValueError):continue
        raise Invalid('accepted malformed JSON')
    funcs=[(prior_audit,v) for v in ('root_ignores_leaf_stop','probe_uses_empty_prefix','omit_ancestor_gate','wrong_rho','all_directions_free','future_dependent_sign')]+[(mixes,'lost_full_end'),(tapes,True)]
    for fn,v in funcs:
        try:fn(v)
        except Invalid:continue
        raise Invalid('accepted mechanism fault '+v)
    return len(mutations)+len(malformed)+len(funcs)

def main():
    src=ast.parse(Path(__file__).read_text())
    for node in ast.walk(src):
        require(not isinstance(node,ast.Assert),'bare assertion')
        require(not(isinstance(node,ast.Constant) and type(node.value).__name__=='float'),'decimal literal')
        require(not(isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and node.func.id=='float'),'cast')
        require(not(isinstance(node,ast.Attribute) and node.attr=='bit_count'),'version-specific popcount')
    data=parse((HERE/'RESULT.json').read_text())
    exact_rows(data)
    cases,words=board_tests();runs,prefixes,conditional=prior_audit()
    num=mixes();numdur=tapes();neg=controls(data)
    print('PASS: 4 strict finite powers and 4 type-family upper certificates')
    print('PASS: %d ordered boards, %d exhaustive sign words'%(cases,words))
    print('PASS: %d geometry/flag/address cases, %d full-prefix laws, %d conditional sign laws'%(runs,prefixes,conditional))
    print('PASS: %d bit-adaptive endpoint-law atoms; %d/%d corruptions rejected'%(num,neg,neg))
    print('PASS: 256 hidden tapes x 3 forecast rules; %d board-end dates'%numdur)
    print('OBLIVIOUS_UPGRADE; ADAPTIVE_17_50_NOT_CERTIFIED')
if __name__=='__main__':
    try:main()
    except (Invalid,ValueError,KeyError,TypeError) as exc:
        sys.exit('FAIL: '+str(exc))
