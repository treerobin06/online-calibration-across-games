"""Self-contained exact checks for finite certificates/identities, NOT a proof of the asymptotics."""
from fractions import Fraction as Q
from pathlib import Path
import json
from itertools import product
from collections import defaultdict

HERE=Path(__file__).resolve().parent

def require(ok, label):
    if not ok:
        raise ValueError(label)

def L(t):
    return t.bit_length()

def arithmetic():
    # Polynomial evaluation at three distinct nodes is exact for quadratics.
    # g=(1+s)/(2+s), a=(2+s)/2; all identities below are polynomial after
    # multiplication by 2+s (or its square), with degree at most two.
    for s in map(Q,[0,Q(1,2),1]):
        a=1+s/2; g=(1+s)/(2+s)
        require(2-1/a==2*g and 2+s/a==4*g, "paired gain exponents")
        require((3+s)/(2+s)==2-g and 2-g+3*(1-g)==5-4*g,"transfer exponents")
        require(1-g==1/(2+s) and 2*a/(2+s)==1, "critical powers")
    require(10*Q(1,3)>3,"filler cancellation for s<=1")
    require(Q(7**4*8**2,1024**2)<1,"cap budget at maximal H'")
    require(Q(17,96)**2-Q(1,32)==Q(1,9216),"near/far worst endpoint")
    require(Q(1,8)/12==Q(1,96),"far-only cutoff")
    # Centered Bernoulli fourth cumulant <=0 over nu in [1/4,3/4],
    # since nu(1-nu)>=3/16; Holder yields E|S|>=sqrt(v/3)>=m/4.
    require(1-6*Q(3,16)<0 and Q(3,16)/3==Q(1,4)**2,"block noise")
    s=Q(6701828486521,17514956816800); g=(1+s)/(2+s)
    require(g==Q(24216785303321,41731742120121),"W17 parameter")
    q=5-4*g
    require(q==Q(111791569387321,41731742120121) and q<Q("2.678814"),"strict decimal exponent")
    print("critical identities: PASS; 5-4*q0 = %s < 2.678814"%q)
    print("separated-block constants: PASS; endpoint squared slack = 1/9216")
    for t in range(1,10001):
        j=L(t); N=t*j**3; D=L(N)
        require(j<=D<=4*j and t*D**3<=64*N and N<=t*D**3,"finite horizon inflation")
    print("integer inflation and floors: PASS for T=1..10000 (finite check)")

def reroot():
    # A severe rare-long law invalidates unconditioned truncation. Add termination
    # at regular positions to test both positive directional guards explicitly.
    n=64; k=4; law={():Q(1,2)}
    for length in range(1,n): law[tuple(range(length))]=Q(1,4*(n-1))
    law[tuple(range(n))]=Q(1,4)
    def expectation(w): return sum(len(a)*p for a,p in w.items())
    def suffix(w,pre,cap=None):
        out=defaultdict(Q); total=0
        for a,p in w.items():
            if a[:len(pre)]!=pre: continue
            total+=p; v=a[len(pre):]; out[v if cap is None else v[:cap]]+=p
        return {a:p/total for a,p in out.items()}
    def floor_guard(w):
        prefs={a[:n] for a in w for n in range(1,len(a)+1)}
        def g(h):
            q=suffix(w,h)
            return min(sum(p for a,p in q.items() if all(d*(v-h[-1])>0 for v in a)) for d in (-1,1))
        return min(map(g,prefs))
    old=floor_guard(law)
    require(old>0 and sum(law.values())==1 and expectation(law)>=4*k,"rare-law premise")
    root=expectation(suffix(law,(),k)); r=suffix(law,tuple(range(k)),k)
    require(root<Q(k,2) and expectation(r)>=Q(k,2) and floor_guard(r)>=old,"prefix re-root feasibility")
    print("positive-guard reroot stress: PASS; root capped mean=%s, fixed-prefix capped mean=%s"%(root,expectation(r)))

def pair():
    # Toy type law: emit a central letter, then one left or right, or stop.
    # Lexicographic reflected matching is checked via its full resulting law;
    # type is a function of current position here. Empty calls are supported.
    law={(1,0):Q(1,4),(1,2):Q(1,4),(1,):Q(1,4),():Q(1,4)}
    def ty(x): return int(x==1)
    cnt={u:sum(q*sum(ty(x)==u for x in a) for a,q in law.items()) for u in (0,1)}
    out=defaultdict(Q)
    for a,p in law.items():
        for inner in product(law.items(),repeat=len(a)):
            new=[]; mass=p
            for x,(b,q) in zip(a,inner):
                mass*=q; new.extend(3*x+2-y for y in b if ty(y)==ty(x))
            out[tuple(new)]+=mass
    ez=sum(len(a)*p for a,p in out.items())
    require(sum(out.values())==1 and ez==sum(v*v for v in cnt.values()),"pair law")
    require(ez>=Q(1,2)*sum(cnt.values())**2,"matching Cauchy")
    # Also verify exact directional-guard balancing under reflection on an asymmetric non-empty single-type law
    asym={(1,0):Q(1,2),(1,2):Q(1,4),(1,):Q(1,4)}
    aout=defaultdict(Q)
    for a,p in asym.items():
        for inner in product(asym.items(),repeat=len(a)):
            new=[]; mass=p
            for x,(b,q) in zip(a,inner):
                mass*=q; new.extend(3*x+2-y for y in b)
            aout[tuple(new)]+=mass
    # For prefix (4,) (outer x=1, inner reflected 2-y=1): both directional guards equal p_+*p_- = (1/2)*(3/4) = 3/8
    tot4=sum(p for w,p in aout.items() if w and w[0]==4)
    gp4=sum(p for w,p in aout.items() if w and w[0]==4 and all(v>4 for v in w[1:]))/tot4
    gm4=sum(p for w,p in aout.items() if w and w[0]==4 and all(v<4 for v in w[1:]))/tot4
    require(gp4==Q(3,8) and gm4==Q(3,8),"reflected guard balancing")
    print("independent reflected matched-count enumeration: PASS; mean=%s, balanced_guards=%s"% (ez, gp4))

def finite():
    exact={7:Q(62325344088585936279956156303834328099331,37377359114203002417511304116188175479058),
           8:Q(371665466132667813430371414730077144484440591153393285396661927843599186160644074227,204949617685330841867026453256252726462949606474710325869770556982783321032839073920)}
    ends={7:("1.6674624","1.6674625","1.6803848","1.8325857"),8:("1.8134479","1.8134480","1.8270874","2.0027239")}
    priorF={7:Q(3225647,2000000),8:Q(28116687,16000000)}
    expected={7:Q(12902585923,8000000000),8:Q(1405834217,800000000)}
    facts=[x.split() for x in (HERE/'appendix_e_digits.txt').read_text().splitlines()]
    require(len(facts)==4,"pdf digit extract must have 4 rows")
    data=json.loads((HERE/'finite_policies.json').read_text())
    require(set(data)=={'7','8'},"policy scope")
    for t in [7,8]:
        oo=exact[t]; l=ends[t]
        require(facts[t-7]==[str(t),*l] and facts[t-5]==[str(t),str(oo.numerator),str(oo.denominator)],"Appendix E digits")
        p=data[str(t)]; z=p['weights']; S=p['total']
        require(type(S) is int and S==10**9 and len(z)==2**t-1,"policy shape")
        for row in z:
            require(len(row)==9 and all(type(w) is int and w>=0 for w in row) and sum(row)==S,"policy weights")
        worst=Q(0); arg=None
        for bits in product((0,1),repeat=t):
            B=[Q(0)]*9; i=0
            for y in bits:
                for j,w in enumerate(z[i]):
                    B[j]+=Q(w,S)*(y-Q(j,8))
                i=2*i+1+y
            score=sum(map(abs,B))
            if score>worst: worst=score; arg=''.join(map(str,bits))
        lo,hi,va,va_hi=map(Q,l)
        require(worst==expected[t] and worst<priorF[t]<lo<=oo<=hi<va<=va_hi,"finite strict chain")
        print("T=%d: %d strings, %d nodes, F<=%s; maximizing string %s; F_hi<O_exact<V_lo=%s"%(t,2**t,len(z),worst,arg,va))
    print("v1 Appendix E digits: PASS for both O fractions and all eight outward endpoints")
if __name__=='__main__':
    arithmetic(); reroot(); pair(); finite()
    print("PASS: all exact checks. The finite verifier does not certify the all-horizon theorem.")
