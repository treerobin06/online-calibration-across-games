#!/usr/bin/env python3
"""Read-only, exact rational certificate and finite regressions. Run with -B."""
import ast
import hashlib
import itertools
import math
import re
import sys
from fractions import Fraction as F
from pathlib import Path

class Reject(Exception):
    pass

def ck(ok, msg):
    if not ok:
        raise Reject(msg)

def div(a, b):
    ck(type(a) is F and type(b) is F and b != 0, "fraction-division")
    return a / b

ZERO, ONE, TWO, THREE = map(F, range(4))
HALF, QTR = F(1, 2), F(1, 4)
SCALE = 10**7
GOLD = ((F(4420603,SCALE), F(4420604,SCALE)),
        (F(4666819,SCALE), F(4666820,SCALE)))
ROOT = Path(__file__).resolve().parents[2]
FILES = {
 "shared_refs/w7_refs/main_frozen.tex":"e783a691e73edc64e6982eab0c78388ab2b2135abac7ee308844aff810ade722",
 "shared_refs/w7_refs/GAUSSIAN_PROOF.md":"4ca7bf812d264b486deb11147acad53251548914144529bc45082f3217b5c334",
 "ref/gf1_algorithm_ro.tex":"b4eac4f3e6677b3c9f143ad085e1d873dee1821bc77b9f1bafd689b553e236fd",
}

def sources(expected):
    for name in FILES:
        ck(hashlib.sha256(ROOT.joinpath(name).read_bytes()).hexdigest() == expected[name], "source:"+name)
    s=ROOT.joinpath("shared_refs/w7_refs/main_frozen.tex").read_text()
    ck(r"C_T=\sum_{p}\left|\sum_{t:p_t=p}(y_t-p)\right|" in s and
       not re.search(r"(?<![0-9])(?:59051|165085)(?![0-9])",s), "frozen-objective")

def syntax(source):
    tree=ast.parse(source)
    for nd in ast.walk(tree):
        ck(not isinstance(nd, ast.Assert), "assertion")
        ck(not (isinstance(nd,ast.Constant) and type(nd.value).__name__=="float"), "floating-literal")
        ck(not (isinstance(nd,ast.Call) and isinstance(nd.func,ast.Name) and nd.func.id=="float"), "floating-call")
    fs=[n for n in tree.body if isinstance(n,ast.FunctionDef)]
    for f in fs:
        if f.name!="div":
            ck(all(not isinstance(n,ast.Div) for n in ast.walk(f)), "unguarded-division")
    ck(sum(isinstance(n,ast.Div) for n in ast.walk(tree))==1, "division-count")

def atan_poly(x, n):
    return sum((div(F((-1)**i)*x**(2*i+1),F(2*i+1)) for i in range(n)),ZERO)

def pi_bounds():
    a,b=F(1,5),F(1,239)
    al,au=atan_poly(a,12),atan_poly(a,13)
    bl,bu=atan_poly(b,6),atan_poly(b,7)
    twice=div(2*a,1-a*a); four=div(2*twice,1-twice*twice)
    ck(twice==F(5,12) and four==F(120,119) and
       div(four-b,1+four*b)==ONE and ZERO<b<a<twice<ONE<four, "Machin")
    lo,hi=16*al-4*bu,16*au-4*bl
    ck(F(31415926,10**7)<lo<hi<F(31415927,10**7), "pi")
    return lo,hi

def sin_poly(x,n):
    return sum((div(F((-1)**i)*x**(2*i+1),F(math.factorial(2*i+1))) for i in range(n)),ZERO)

def root_sign(r,s,sign):
    ck(r>=ONE and ZERO<s<HALF, "root-domain")
    pl,pu=pi_bounds()
    a,b=(HALF-s)*pl,(HALF-s)*pu
    ck(ZERO<a<b<ONE, "sin-range")
    target=div(s,2*r+s)
    if sign==1:
        ck(sin_poly(a,4)>target, "positive-root-sign")
    elif sign==-1:
        ck(sin_poly(b,5)<target, "negative-root-sign")
    else:
        raise Reject("invalid-sign")

def switch(r,s):
    q=1+div(s,2*r)
    g=1-div(ONE,2*q)
    rho=div(s,2*q)
    z=r*(2*g-1)-rho
    u=div(r+s,r*(r+1+s));G=r*u
    alpha=1-G;k=div(G,r+1)
    return q,g,rho,z,u,G,alpha,k

def balance(r,s,params):
    q,g,rho,z,u,G,alpha,k=params
    ck(q>=1 and ZERO<s<HALF and TWO*q*(1-g)==ONE and TWO*q*rho==s, "input-moment")
    ck(z==r*(2*g-1)-rho==ZERO, "switch-z")
    ck(G==r*u and alpha+G==ONE and (r+1)*k==G, "scale-endpoints")
    ck(g+(r-1)*g*alpha-z*k==G, "word-balance")
    ck(k<=alpha<=2*k and alpha<HALF<G and (r-1)*alpha<=2*r*k,"scale-legality")
    ck(u-div(ONE,r+1)==div(s,r*(r+1)*(r+1+s))>0, "positive-gap")

def envelope(r,q,h):
    x=2*q-1
    g=1-div(ONE,2*q);z=r*(2*g-1)-div(h,2*q)
    neg=div(r*g-z,r*(1+(r-1)*g-z))
    pos=div(g,1+(r-1)*g+div(z,r+1))
    return z,neg,pos

def envelope_check(r,q,h,z,neg,pos):
    x=2*q-1
    ck(z==div(r*(x-1)-h,x+1), "z-rewrite")
    ck(neg==div(r+h,r*(r+1+h)), "negative-envelope")
    ck(pos==div((r+1)*x,r*(r+2)*x+1-h), "positive-envelope")

def old(s): return div(3*(1+s),9+7*s)

def frozen(r,s,cert):
    ck(r==TWO, "frozen-r")
    g=div(1+s,2+s);rho=2*g-1; z=r*(2*g-1)-rho
    u,G,a,k=cert
    ck(u==div(g,1+(r-1)*g+div(z,r+1))==old(s),"old-denominator")
    ck(G==r*u and a==1-G and k*(r+1)==G and
       div(a,k)==div(3+s,2*(1+s)), "old-scale")
    ck(k<=a<=2*k and a<HALF<G and a<=4*k, "old-legality")

def compare(lo,hi,bl,bh,upper):
    x=div(TWO+lo,TWO*(THREE+lo));y=div(TWO+hi,TWO*(THREE+hi))
    ck(F(1,3)<F(7,20)<F(3557698,SCALE)<x<y<F(3557699,SCALE)<
       F(3577004,SCALE)<old(bl)<old(bh)<upper<F(357701,10**6)<F(9,25),"strict-rate-chain")

def fee_check(r,alpha,k,g,rho,z,branch):
    hcost1=g+(r-1)*g*alpha-z*k
    hcost2=g+(r-1)*g*alpha-z*alpha
    ck(k<=alpha and z==r*(2*g-1)-rho and
       (branch=='coarse' and z>=0 and hcost1>=hcost2 or
        branch=='fine' and z<=0 and hcost2>=hcost1), "fee-endpoint")

def critical_width(r,s,c,alpha,k,L):
    q,g,rho,z,u,G,alpha0,k0=switch(r,s)
    d0=1+(r-1)*alpha0; d=1+(r-1)*alpha
    ck(ZERO<c<HALF and alpha>=alpha0 and k<=k0, "saddle-domain")
    ck(d0==alpha0*(2*r+s) and (2*r+s)*(1-s)>c*(r+s), "saddle-gap")
    ck(L*(2*r+s+c)==d and k<L<alpha and g*d>=G, "saddle-width")

def list_inv(state,D,unit):
    if len(state)>=2: ck(state[-2]<=D+unit, "nonmax-cap")
    if len(state)>=4: ck(state[-2]-state[1]<=unit, "middle-diameter")
    ck(sum(v<0 for v in state)<=1, "single-negative")

def list_tests():
    unit=4; D=4; states={()}; count=0; maxu=0
    for _ in range(25):
        nxt=set()
        for s in states:
            pairs=((-3,1),)  # increments of one price at 3/4 in quarter units
            candidates=[]
            for incs in pairs:
                if not s or s[0]>D:
                    candidates.extend(tuple(sorted((*s,j))) for j in incs)
                else:
                    candidates.extend(tuple(sorted((s[0]+j,*s[1:]))) for j in incs)
                if s and s[-1]>unit:
                    candidates.extend(tuple(sorted((*s[:-1],s[-1]+j))) for j in incs)
                if s and s[0]<-unit:
                    candidates.extend(tuple(sorted((s[0]+j,*s[1:]))) for j in incs)
            for t in candidates: list_inv(t,D,unit);nxt.add(t)
        states=nxt;count+=len(nxt);maxu=max(maxu,max(map(len,nxt)))
    ck(count==6245 and maxu==5,"state-enumeration")
    return count,maxu

def fair_sign(p):
    return ONE if p<=HALF else -ONE

def favor(p,sign,fee):
    xp,xm=1-p,-p
    ck(sign==fair_sign(p) and sign*(HALF-p)>=0,"drift-orientation")
    ck(div(max(ZERO,sign*xp)+max(ZERO,sign*xm),TWO)>=fee, "fresh-charge")

def huber(b,a):
    return b*b if abs(b)<=a else 2*a*abs(b)-a*a

def psi(b,p,a): return huber(b,a)+2*a*fair_sign(p)*b

def potential(b,p,K,credit):
    a=K+1
    inc=div(psi(b+1-p,p,a)+psi(b-p,p,a),TWO)-psi(b,p,a)
    ck(inc>=0 and psi(b,p,a)<=4*a*abs(b),"global-potential")
    if abs(b)<=K:
        ex=2*(b+a*fair_sign(p))*(HALF-p)+QTR+(HALF-p)**2
        ck(inc==ex and inc>=credit, "small-increment")

def lower_budget(T,x,m,K,r,a,opening,average,local,tail,terminal):
    ck(x>=QTR and K==16*x and a==1+K and a<=20*x,"lower-truncation")
    ck(m>=1 and F(m)>=(32*x)**r and F(m)<=2*(32*x)**r,"opening-cut")
    ck(opening==8 and opening*x<=32*x*tail and average*x<=K*tail and average==4,
       "opening/occupation-tails")
    ck(tail==QTR and local==QTR and terminal==8 and
       local*(1-2*tail)==F(1,8),"per-date-earnings")
    ck(T>0 and 8*terminal*20==1280, "lower-constant")

def witness(kind,T):
    if kind=="fractional":
        # Two fixed distinct prices, always equal weights, all ones.
        d={F(1,4):F(T,2)*(1-F(1,4)),F(3,4):F(T,2)*(1-F(3,4))}
    elif kind=="same":
        d={HALF:ZERO}
        for y in (0,1): d[HALF]+=y-HALF
    elif kind=="different":
        d={HALF:-HALF,F(3,5):F(2,5)}
    else: raise Reject("witness-type")
    return sum((abs(b)**2 for b in d.values()),ZERO),sum(map(abs,d.values()),ZERO)

def ledger_check(kind,T,power,normone):
    ck(witness(kind,T)==(power,normone),"ledger-"+kind)

def tags(heads):
    ans=[]
    for i,x in enumerate(heads,1):
        small=max((j for j,y in enumerate(heads[:i-1],1) if y<x),default=0)
        large=max((j for j,y in enumerate(heads[:i-1],1) if y>x),default=0)
        ans.append(((i-small).bit_length()-1,(i-large).bit_length()-1))
    return ans

def tag_test(heads,t):
    for i,x in enumerate(heads):
        for j in range(i+1,len(heads)):
            if heads[j]!=x or t[i]!=t[j]: continue
            mid=heads[i+1:j]
            if all(y>=x for y in mid) or all(y<=x for y in mid):
                ck(all(heads[k]==x or t[k]!=t[i] for k in range(i+1,j)), "tag-survival")

def sqrt_lower(x):
    den=10**6
    return F(math.isqrt((x.numerator*den**2)//x.denominator),den)

def occ(ledger):
    return sum((v*v for v in ledger.values()),ZERO)

def fair_paths(T,table):
    out={}
    def rec(hist,b):
        if len(hist)==T:
            out[hist]=b;return
        p=table[hist]
        for yi in (0,1):
            d=b.copy();d[p]=d.get(p,ZERO)+yi-p
            rec(hist+(yi,),d)
    rec((),{})
    return out

def law(T):
    mu={ys:F(1,2**(T+1)) for ys in itertools.product((0,1), repeat=T)}
    for j in range(T):
        for h in itertools.product((0,1),repeat=j):
            for bit in (0,1):
                mu[h+(bit,)*(T-j)]+=F(1,T*2**(j+2))
    return mu

def finite_prior(T,mu):
    ck(sum(mu.values(),ZERO)==1 and all(v>0 for v in mu.values()),"prior-total")
    ck(all(mu[h]==mu[tuple(1-i for i in h)] for h in mu),"prior-reflection")
    ck(mu==law(T),"specific-stopping-law")

def finite_strategies():
    T=3; mu=law(T);finite_prior(T,mu)
    prefixes=[h for j in range(T) for h in itertools.product((0,1),repeat=j)]
    n=0;small=None
    for vector in itertools.product((QTR,HALF,1-QTR),repeat=len(prefixes)):
        d=fair_paths(T,dict(zip(prefixes,vector)))
        lower=sum((mu[h]*sqrt_lower(occ(b)) for h,b in d.items()),ZERO)
        # Rational round-down for the norm; do not take the norm of a mean.
        ck(lower**3*F(1280*2*32)>=T,"finite-rooted-lower")
        small=lower if small is None else min(small,lower);n+=1
    ck(n==2187 and small>QTR,"tree-enumeration")
    return n,small

def run():
    src=Path(__file__).read_text()
    syntax(src);sources(FILES)
    bl,bh=GOLD[0];lo,hi=GOLD[1]
    for r,(l,h) in zip((ONE,TWO),GOLD):
        root_sign(r,l,1);root_sign(r,h,-1)
    for r,s in itertools.product((ONE,F(3,2),TWO,F(5),F(17)),(bl,lo,F(1,4))):
        balance(r,s,switch(r,s))
    for r,q,h in itertools.product((ONE,F(3,2),TWO,F(5)),(ONE,F(9,8),F(3)),(QTR,HALF)):
        z,n,p=envelope(r,q,h); envelope_check(r,q,h,z,n,p)
        g=1-div(ONE,2*q);fee_check(r,QTR,F(1,5),g,div(h,2*q),z,"coarse" if z>=0 else "fine")
    for s in GOLD[0]:
        v=old(s);frozen(TWO,s,(v,2*v,1-2*v,div(2*v,THREE)))
    compare(lo,hi,bl,bh,F(59051,165085))
    for p in (ZERO,QTR,HALF,F(3,4),ONE):
        favor(p,fair_sign(p),QTR)
        for b in (F(-10),F(-5),F(-4),F(-3,2),ZERO,F(3),F(4),F(5),F(10)):
            potential(b,p,F(4),QTR)
    for r,ss,cc in itertools.product((ONE,TWO,F(5)),(bl,lo),(F(1,5),F(49,100))):
        q,g,rr,z,u,G,a,k=switch(r,ss)
        L=div(1+(r-1)*a,2*r+ss+cc)
        critical_width(r,ss,cc,a,k,L)
    ns,mu_max=list_tests()
    lb=(F(7),ONE,1024,F(16),2,F(17),8,4,QTR,QTR,8)
    lower_budget(*lb)
    ledger_check("same",2,ZERO,ZERO)
    ledger_check("different",2,F(41,100),F(9,10))
    ledger_check("fractional",2,F(5,8),ONE)
    nh=0
    for m in range(1,9):
        for word in itertools.product(range(3),repeat=m):
            if any(a==b for a,b in zip(word,word[1:])):continue
            tag_test(word,tags(word));nh+=1
    n,sm=finite_strategies()
    bad=[]
    def tamper(code,fn,*args):
        try:fn(*args)
        except Reject:bad.append(code);return
        raise Reject("tamper passed: "+code)
    for i,name in enumerate(FILES):
        dic=dict(FILES);dic[name]="00"*32
        tamper("source-%d"%i,sources,dic)
    for j,(r,(l,h)) in enumerate(zip((ONE,TWO),GOLD)):
        tamper("root-%d-lo"%j,root_sign,r,l,-1)
        tamper("root-%d-hi"%j,root_sign,r,h,1)
    pa=switch(TWO,lo)
    for i in range(len(pa)):
        q=list(pa);q[i]+=F(1,100003)
        tamper("balance-%d"%i,balance,TWO,lo,q)
    q=F(9,8);h=QTR
    z,ne,po=envelope(TWO,q,h)
    for i in range(3):
        v=[z,ne,po];v[i]+=F(1,101)
        tamper("envelope-%d"%i,envelope_check,TWO,q,h,*v)
    v=old(bl);fc=[v,2*v,1-2*v,div(2*v,THREE)]
    for i in range(4):
        c=fc.copy();c[i]+=F(1,100003)
        tamper("plugin-%d"%i,frozen,TWO,bl,c)
    tamper("rate-chain",compare,lo,hi,bl,bh,F(35769,100000))
    tamper("endpoint",fee_check,TWO,QTR,F(1,5),F(2,3),F(1,3),F(1,3),"fine")
    tamper("sign",favor,QTR,-ONE,QTR)
    tamper("opening-charge",favor,HALF,ONE,F(1,3))
    tamper("curvature",potential,ZERO,HALF,F(4),F(3,10))
    for i,wrong in ((2,1023),(3,F(15)),(5,F(18)),(6,7),(7,3),(8,F(1,3)),(9,F(1,5)),(10,7)):
        va=list(lb);va[i]=wrong
        tamper("lower-%d"%i,lower_budget,*va)
    for typ,a,b in (("same",ONE,ZERO),("different",ZERO,F(9,10)),("fractional",F(5,16),ONE)):
        tamper("ledger-"+typ,ledger_check,typ,2,a,b)
    tamper("tag-suppressed",tag_test,(0,1,0),[(0,0)]*3)
    mu=law(3);mu[(0,0,0)]-=F(1,128);mu[(0,1,0)]+=F(1,128)
    tamper("prior-weight",finite_prior,3,mu)
    tamper("division-type",div,1,TWO)
    aa,kk=pa[-2:];cc=QTR
    tamper("critical-width",critical_width,TWO,lo,cc,aa,kk,aa)
    tamper("nonmaximum",list_inv,(0,10,12),4,4)
    tamper("diameter",list_inv,(0,1,7,8),4,4)
    tamper("single-negative",list_inv,(-3,-1,2),4,4)
    ck(len(set(bad))==len(bad)>=20,"tamper-cardinality")
    print("SOURCE_SHA256_OK",*FILES.values())
    print("ROOT_ENCLOSURES",GOLD[0][0],GOLD[0][1],GOLD[1][0],GOLD[1][1])
    print("ROOTED_UPPER_STRICT",div(TWO+lo,TWO*(THREE+lo)),div(TWO+hi,TWO*(THREE+hi)))
    print("SQUARE_UPPER_STRICT",2*div(TWO+lo,TWO*(THREE+lo)),2*div(TWO+hi,TWO*(THREE+hi)))
    print("LOWER_POWER_ROOTED=1/3 LOWER_POWER_UNROOTED=2/3; F=0 for r>1")
    print("FINITE_ONLY tag_words=%d horizon=3 policies=%d min_rounded_down_expected_norm=%s"%(nh,n,sm))
    print("FINITE_ONLY sorted_list_state_horizons=%d maximum_mains=%d"%(ns,mu_max))
    print("TAMPER_REJECTED",len(bad),",".join(bad))
    print("PASS exact rational checks; analytic proofs in PROOFS.md")

if __name__=="__main__":
    try:run()
    except Reject as ex:
        print("FAIL",ex,file=sys.stderr);sys.exit(1)
