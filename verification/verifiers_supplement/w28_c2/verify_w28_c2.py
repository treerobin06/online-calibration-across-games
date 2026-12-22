#!/usr/bin/env python3
"""Exact finite checks and falsification controls. Not a proof for all horizons."""
import ast
import itertools
import math
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path


class Bad(Exception):
    pass


def need(ok, message):
    if not ok:
        raise Bad(message)


def prod(xs):
    return math.prod(xs)


def logunit(x, terms=22):
    x = F(x)
    need(1 <= x <= 2, "unit range")
    z = (x - 1) / (x + 1)
    s = 2 * sum((z ** (2*j+1) / (2*j+1) for j in range(terms)), F())
    err = 2 * z ** (2*terms+1) / ((2*terms+1)*(1-z*z))
    return s, s+err


def logint(n):
    k = n.bit_length()-1
    a,b = logunit(2)
    c,d = logunit(F(n,2**k))
    return k*a+c,k*b+d


def geometry(mode=None):
    H,d = 3,2
    nodes = [()]+[(i,) for i in range(H)]
    loc = {(v,r):k for k,(v,r) in enumerate(itertools.product(nodes,range(H-1)))}
    counts = Counter()
    cond = defaultdict(lambda: [0,0])
    for raw in itertools.product((-1,1),repeat=len(loc)):
        def coin(v,j):
            pos = loc[v,j]
            if mode == "tied_coins":
                pos = 0
            return raw[pos]
        def board(v, start, span):
            if len(v)==d:
                return [start]
            width = span//7
            lo,hi = 0,6
            out = []
            for j in range(H):
                mid=(lo+hi)//2
                out.extend(board(v+(j,),start+width*mid,width))
                if j<H-1:
                    c=coin(v,j)
                    if mode=="reversed_geometry":
                        c=-c
                    if c>0:
                        lo=mid+1
                    else:
                        hi=mid-1
            return out
        physical=board((),0,49)
        if mode=="duplicate_cell":
            physical[-1]=physical[-2]
        need(len(set(physical))==9 and min(physical)>=0 and max(physical)<49,"cell injection")
        pos=0
        for t,addr in enumerate(itertools.product(range(H),repeat=d)):
            active=[coin(addr[:k],j) for k,j in enumerate(addr) if j<H-1]
            used=active[1:] if mode=="drop_ancestor" else active
            if mode=="last_child_not_free" and addr[-1]==H-1:
                used=used+[1]
            for s in (-1,1):
                match=all(c==s for c in used)
                real=all(s*(p-physical[t])>0 for p in physical[t+1:])
                need(match==real,"signed suffix equals ancestor test")
                if s==1:
                    pos+=int(match)
            s=1 if sum(physical[:t+1])%3!=1 else -1
            if mode=="peek_future" and active:
                s=active[0]
            key=(t,tuple(physical[:t+1]))
            cond[key][0]+=int(all(c==s for c in active))
            cond[key][1]+=1
        counts[pos]+=1
    for (t,prior),(num,den) in cond.items():
        addr=divmod(t,3)
        need(F(num,den)==F(1,2**sum(j<2 for j in addr)),"conditional matching for causal sign")
    law={1:F(1)}
    for _ in range(d):
        nxt=defaultdict(F)
        for z,mass in law.items():
            for b in range(2*z+1):
                nxt[z+b]+=mass*F(math.comb(2*z,b),2**(2*z))
        law=nxt
    need({z:F(m,256) for z,m in counts.items()}==law,"branch population law")
    need(sum(z*p for z,p in law.items())==4,"mean eligible population")
    return len(cond),sorted(counts.items())


def mixture(mode=None):
    n=5
    sample=[F(9),F(2),F(0),F(5),F(3),F(11)]
    actual=[F(1,3*n)]*n+[F(1,3)]
    actual[0]+=F(1,3)
    if mode=="omit_start":
        actual[n]+=actual[0]; actual[0]=F(0)
    if mode=="omit_end":
        actual[0]+=actual[n]; actual[n]=F(0)
    if mode=="post_not_pre":
        actual[0]-=F(1,3*n); actual[n]+=F(1,3*n)
    need(sum(actual)==1,"duration mass")
    average=sum(p*z for p,z in zip(actual,sample))
    wanted=(sample[0]+sample[n]+sum(sample[:n])/n)/3
    need(average==wanted,"independent duration triple")
    addresses=list(itertools.product(range(3),repeat=2))
    half=[F(1,2**sum(j<2 for j in a)) for a in addresses]
    monitor=[x/4 for x in half]
    if mode=="uniform_monitor":
        monitor=[F(1,9)]*9
    if mode=="invert_match":
        den=sum(1/x for x in half)
        monitor=[1/(x*den) for x in half]
    vec=[1,3,8,2,5,11,7,13,19]
    need(sum(monitor)==1 and sum(x*y for x,y in zip(half,vec))==4*sum(x*y for x,y in zip(monitor,vec)),"matched endpoint weighting")


def huber_test(mode=None):
    means=[F(1,3),F(1,2),F(2,3)]
    prices=[F(i,6) for i in range(7)]
    R=2; a=R+1
    def psi(z,s):
        v=z*z if abs(z)<=a else 2*a*abs(z)-a*a
        if mode=="bare_quadratic":
            return z*z
        return v+(a if mode=="undershift" else 2*a)*s*z
    for e,p,z in itertools.product(means,prices,[F(i,4) for i in range(-20,21)]):
        s=1 if p<=e else -1
        if mode=="reverse_drift":
            s=-s
        drift=e*psi(z+1-p,s)+(1-e)*psi(z-p,s)-psi(z,s)
        need(drift>=0,"oriented potential submartingale")
        if abs(z)<=R:
            need(drift>=(F(1,3) if mode=="variance_overclaim" else F(2,9)),"variance clock")
        need(abs(psi(z,s))<=4*a*abs(z),"linear growth")
    for e,p,z in itertools.product(means,prices,[F(-1,32),F(0),F(1,32)]):
        s=1 if p<=e else -1
        f=lambda b:max(s*b,0)
        gain=e*f(z+1-p)+(1-e)*f(z-p)-f(z)
        need(gain>=(F(1,2) if mode=="opening_overclaim" else F(1,16)),"first-touch credit")


def scales(mode=None):
    for d in (1,2,3):
        k=7**d; S=2**d; R=k*S
        G2=R**2*S
        delta=F(1,6*k)
        if mode=="wide_gap":
            delta*=2
        endpoint=F(1,3)+F(1,3*k)
        midpoint=F(1,3)+F(1,6*k)
        need(endpoint-midpoint>=delta,"physical cell gap")
        if mode=="extra_survivor_power":
            G2*=S
        need(G2/delta==6*R**3,"outside scale balance")
    eps=F(1,512 if mode=="loose_epsilon" else 1024)
    need((288+72+435)*eps<1,"clock contradiction")


def freeze(mode=None):
    for signs in ((-3,-2),(-3,2),(2,3)):
        a=tuple(F(x) for x in signs)
        # If both components have one sign, the smaller direction protects zero.
        # Test the exact probability coefficient using a single nonzero ledger.
        b=(a[0],F(0))
        p=F(1,1) if mode=="one_sided_freeze" else F(1,2)
        pos=sum(max(v,0) for v in b)
        neg=sum(max(-v,0) for v in b)
        need(p*pos+(1-p)*neg>=abs(b[0])/2,"freeze protection")


def concentration(mode=None):
    for d in range(1,10):
        H=3; J=2
        cap=F((d+1)**4)
        for l in range(d):
            nextcap=cap*J*(1+F(1,d))
            if mode=="no_slack":
                nextcap=cap*J
            need(nextcap-J*cap>=J*cap/d,"conditional tail slack")
            need(2*(J*cap/d)**2/((H-1)*cap)>=F(2*J*J*d*d,H-1),"tail exponent")
            cap=nextcap
        need(cap<=3*(d+1)**4*J**d,"geometric cap")


def exponent(mode=None):
    K=2**17-1; A=27*K; D=17*(9*K)**3
    lo,hi=logint(A); dl,du=logint(D)
    target=F(336778 if mode=="exponent_overclaim" else 336777,10**6)
    need(3*target>1 and lo>target*du,"strict binary exponent")
    for q in range(2,10):
        H=2**(q+1)+1; J=(H+1)//2
        need(J**(q+1)>H**q,"strict fixed-q gap")
    return (lo/du*10**9).__floor__(),(hi/dl*10**9).__ceil__()


def standalone_prior(mode=None):
    # H=3,d=1, toy n=1. Enumerate two causal forecasters coupled to the
    # presampler. Three time slots per string, including independent padding.
    histograms=[]
    for policy in (0,1):
        mass=defaultdict(F)
        for sides in itertools.product((-1,1),repeat=2):
            hi=6;lo=0;cells=[]
            for j in range(3):
                mid=(lo+hi)//2; cells.append(mid)
                if j<2:
                    if sides[j]>0: lo=mid+1
                    else: hi=mid-1
            for lens in itertools.product((0,1),repeat=3):
                lp=prod(F(1,3) if v else F(2,3) for v in lens)
                for out in itertools.product((0,1),repeat=sum(lens)):
                    for stop,sp in enumerate((F(1,8),F(1,8),F(3,4))):
                        for pad in (0,1):
                            bits=[];yp=F(1);t=0
                            for j,(cell,length) in enumerate(zip(cells,lens)):
                                if not length:continue
                                p=F(1,2) if not policy else F(1+sum(bits)%2,3)
                                e=F(1,3)+F(2*cell+1,42)
                                if mode=="ledger_leak" and p==F(1,3):
                                    e=F(1,2)
                                y=out[t];t+=1
                                yp*= e if y else 1-e
                                if j<=stop:bits.append(y)
                            key=tuple(bits+[pad]*(3-len(bits)))
                            mass[key]+=F(1,8)*lp*yp*sp
        need(sum(mass.values())==1 and len(mass)==8,"toy string law")
        histograms.append(mass)
    need(histograms[0]==histograms[1],"prior independent of price policy")
    return tuple(str(v) for k,v in sorted(histograms[0].items()))


def integrated_projection(mode=None):
    # Exhaustive H=3,d=1,n=2; the policy uses the posterior of this very
    # mixed, hidden-stop string prior plus its own exact-price ledger.
    mid=[F(1,3)+F(2*c+1,42) for c in range(7)]
    runs=[];mu=defaultdict(F)
    for coins in itertools.product((-1,1),repeat=2):
        cells=[];lo,hi=0,6
        for j in range(3):
            c=(lo+hi)//2; cells.append(c)
            if j<2:
                if coins[j]>0:lo=c+1
                else:hi=c-1
        for lens in itertools.product(range(3),repeat=3):
            lp=prod((F(1,2),F(1,6),F(1,3))[k] for k in lens)
            block=list(itertools.chain.from_iterable([j]*n for j,n in enumerate(lens)))
            for ys in itertools.product((0,1),repeat=sum(lens)):
                prob=F(1,4)*lp*prod(mid[cells[j]] if y else 1-mid[cells[j]] for j,y in zip(block,ys))
                runs.append((cells,lens,ys,coins,prob))
                for stop,sp in enumerate((F(1,8),F(1,8),F(3,4))):
                    m=sum(lens[:stop+1])
                    for pad in (0,1):
                        mu[ys[:m]+(pad,)*(6-m)]+=prob*sp/2
    need(sum(mu.values())==1 and len(mu)==64,"integrated string prior")
    one=defaultdict(F);den=defaultdict(F)
    for ys,wt in mu.items():
        for t,y in enumerate(ys):
            den[ys[:t]]+=wt;one[ys[:t]]+=wt*y
    # The strategy is fixed once mu is given; no branch labels, stop, or
    # future outcomes are passed to it. A lookup tree speeds repeated paths.
    ledgers={():tuple([F(0)]*7)}
    for key in sorted(den,key=lambda k:(len(k),k)):
        e=one[key]/den[key]; old=ledgers[key]
        def score(j):
            return (old[j]*(e-mid[j]),abs(e-mid[j]),j)
        price=min(range(7),key=score)
        for y in (0,1):
            new=list(old); new[price]+=y-mid[price]
            ledgers[key+(y,)]=tuple(new)
    left=[F() for _ in range(3)];right=[F() for _ in range(3)]
    for cells,lens,ys,coins,wt in runs:
        t=0
        for j,k in enumerate(lens):
            t+=k;start=ledgers[ys[:t]][cells[j]]
            orient=1 if start>=0 else -1
            w=int(start!=0)
            h=F(1) if j==2 or mode=="inflate_match_mass" else F(1,2)
            left[j]+=wt*h*abs(start)
            if j==2 or coins[j]==orient:
                right[j]+=wt*w*orient*ledgers[ys][cells[j]]
    need(all(a<=b for a,b in zip(left,right)),"integrated rooted local projections")
    need(all(a>0 for a in left),"nonvacuous leaf ledgers")
    return tuple(str(b-a) for a,b in zip(left,right))


def source_guard():
    tree=ast.parse(Path(__file__).read_text())
    for node in ast.walk(tree):
        need(type(node).__name__!="As"+"sert","source guard statement")
        if isinstance(node,ast.Constant):
            need(type(node.value).__name__!="fl"+"oat","source guard literal")
        if isinstance(node,ast.Name):
            need(node.id!="fl"+"oat","source guard conversion")


def run():
    source_guard()
    ng,counts=geometry()
    mixture();huber_test();scales();freeze();concentration()
    lo,hi=exponent();prior=standalone_prior();margin=integrated_projection()
    controls=[
        (geometry,["tied_coins","reversed_geometry","duplicate_cell","drop_ancestor","last_child_not_free","peek_future"]),
        (mixture,["omit_start","omit_end","post_not_pre","uniform_monitor","invert_match"]),
        (huber_test,["bare_quadratic","undershift","reverse_drift","variance_overclaim","opening_overclaim"]),
        (scales,["wide_gap","extra_survivor_power","loose_epsilon"]),
        (freeze,["one_sided_freeze"]),(concentration,["no_slack"]),
        (exponent,["exponent_overclaim"]),(standalone_prior,["ledger_leak"]),
        (integrated_projection,["inflate_match_mass"])]
    names=[]
    for check,variants in controls:
        for name in variants:
            try: check(name)
            except Bad: names.append(name)
            else: raise Bad("undetected change: "+name)
    need(len(names)>=15 and len(names)==len(set(names)),"control coverage")
    print("PASS exact q=2 exponent enclosure:",lo,"< 10^9 gamma <",hi)
    print("PASS exhaustive boards=256; causal prefix classes="+str(ng)+"; positive survivor multiplicities="+str(counts))
    print("PASS toy prior on strings 000..111:",", ".join(prior))
    print("PASS 64-string known-prior posterior policy; end-projection margins by leaf:",", ".join(margin))
    print("PASS independent duration, weighted monitor, clocks, caps, finite fixed-q gap and freeze")
    print("PASS negative controls="+str(len(names))+": "+", ".join(names))
    print("PASS source guard; arithmetic uses integers and Fraction; finite checks are not the theorem")


if __name__=="__main__":
    run()
