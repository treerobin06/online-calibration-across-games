"""Exact local audit. No network, external solver, generated data or file writes."""
import ast
import hashlib
import json
import math
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
REFS = {
    "w17_p2_multiclass_beyond_14_19": "16b9076016c724801ccdb438cb0fb2c9138fdd655174019213b9bfe670abe961",
    "w24_p1_multiclass_joint_2axis_upper": "78f349d52df370be2a3d8ad7dbdd34a66c282a270a69e65ba46d0612edf59e15",
}


class Rejected(ValueError):
    pass


def check(ok, why):
    if not ok:
        raise Rejected(why)


def reject(name, why, fn):
    try:
        fn()
    except Rejected as exc:
        check(str(exc) == why, "wrong rejection " + name + ": " + str(exc))
    else:
        raise Rejected("accepted negative control: " + name)
    print("NEG PASS", name)


def atan(x):
    terms = [(-1)**j*x**(2*j+1)/(2*j+1) for j in range(26)]
    return sum(terms,F()),sum(terms[:-1],F())


al, au = atan(F(1,5))
bl, bu = atan(F(1,239))
PL, PU = 16*al-4*bu,16*au-4*bl


def cos_series(x):
    terms = [(-1)**j*x**(2*j)/math.factorial(2*j) for j in range(21)]
    return sum(terms[:-1],F()),sum(terms,F())


def trig_bracket(lo, hi, coef=3):
    check(0 < lo < hi < F(1,2), "unordered root interval")
    cl = cos_series(PU*lo)[0]
    cu = cos_series(PL*hi)[1]
    check(2/(1-cl) > 1+coef*lo and 2/(1-cu) < 1+coef*hi, "root signs")


def sqrt_bounds(r):
    unit = 10**24
    v = math.isqrt(r.numerator*unit**2//r.denominator)
    return F(v,unit), F(v+1,unit)


def arithmetic(doc):
    hl,hu=map(F,doc["scalar_h_interval"])
    trig_bracket(hl,hu)
    gl,gu=map(F,doc["k3_exponent_interval"])
    check(gl < 1-1/(3+hl) < 1-1/(3+hu) < gu, "power enclosure")
    check(gu==F(doc["k3_upper_fraction"])==F(doc["k3_upper_decimal"]), "retained endpoint")
    check(F("0.710296")-gu==F(doc["gain_over_0710296"])==F(doc["gain_over_0710296_fraction"]), "rounded gain")
    check(doc["new_gain_over_w17"]=="0" and not doc["general_k_improvements"] and doc["verdict"]=="OBSTRUCTION_THEOREM","verdict scope")
    ql,qu=(1+3*hl)/2,(1+3*hu)/2
    rl,ru=sqrt_bounds(2*ql-1)[0],sqrt_bounds(2*qu-1)[1]
    el,eu=1/(PU*qu*ru),1/(PL*ql*rl)
    xl,xu=map(F,doc["saddle_x_interval"])
    check(xl < el/(2+3*el) <= eu/(2+3*eu) < xu,"saddle enclosure")
    check(hu+4*xu<1 and 3*xu<1,"physical cap slack")
    for goal,threshold in [(F(709,1000),F(127,291)),(F(141,200),F(23,59)),(F(7,10),F(1,3))]:
        check(1/(1-goal)-3==threshold<hl,"target conversion")
    return hl,xl


def saddle(h,x,z,axis_floor=True):
    q=(1+3*h)/2
    s=1-x
    check(z==2*x,"reserve crossing")
    c=h*(s-z)+2*q*x
    check(c==h+x<s-z,"uncapped rank mass")
    w=c-(s-z)
    base=2*s+w+1-z
    axis=3*s+w-(x if axis_floor else 0)
    check(axis==base==2+h,"saddle invoices")


DIRECTIONS=((1,0),(0,1),(-1,1))
N=4
# Each atom is (root signal, scalar ranks, integer mass); signals are encoded
# into ordinary grid letters, not silently provided to the grid player.
ATOMS=(
    ("A",(1,),1),("A",(1,2,3),2),("A",(1,0),3),
    ("A",(1,1,3),1),("A",(1,2,0),1),
    ("B",(1,2),1),("B",(1,3,2),3),("B",(1,1,0),2),("B",(1,0,2),2),
)


def event(ranks,k, strict=True):
    if strict:
        return all(v>k for v in ranks), all(v<k for v in ranks)
    return all(v>=k for v in ranks), all(v<=k for v in ranks)


def block(k,spacing=2):
    l=144*N+spacing*k
    return [(x,(l-x)//2) for x in range(40*N,56*N+1)
            if (l-x)%2==0 and 40*N <= (l-x)//2 <= 56*N]


def cores(k):
    return [(48*N+2*i,48*N+k-i) for i in range(N)]


def validgeom(spacing=2,vectors=DIRECTIONS):
    for k in range(N):
        B=block(k,spacing)
        for c in cores(k):
            check(c in B,"missing core")
            for u,v in vectors:
                den=u+2*v
                check(den>0,"orientation")
                for j in range(N):
                    t=F(spacing*(j-k),den)
                    check(t.denominator==1,"nonintegral next rank")
                    z=(c[0]+u*t,c[1]+v*t)
                    check(z in block(j,spacing),"missing future point")
        for a,b in B:
            check(min(a,b)>0 and 256*N-a-b>max(a,b),"chart failure")


def encode(signal,word,mode):
    seq=[]; probes=[]
    for j,k in enumerate(word):
        # Prefix self-delimiting guard code. Root signal may affect future law.
        guard=(N,N)
        if mode=="intruding guard" and j>0:
            guard=(48*N,48*N)
        marker=1 if signal=="A" or mode=="erase signal" else 2
        seq.extend([guard]*marker+[(2*N,2*N)])
        B=block(k)
        if mode=="cut fiber" and j>0 and k==2:
            B=[p for p in B if p[1]!=48*N+1]
        C=set(cores(k))
        for p in B:
            seq.append(p)
            if p in C:
                probes.append((len(seq)-1,j))
    return tuple(seq),probes


def line_events(point,suffix,dirs,strict):
    pairs=[]
    x,y=point
    for u,v in dirs:
        diffs=[]
        for a,b in suffix:
            dx,dy=a-x,b-y
            if dx*v==dy*u:
                diffs.append(dx*u+dy*v)
        pairs.append(event(diffs,0,strict))
    return pairs


def replay(mode="normal"):
    rows=[(sig,sw,F(w),*encode(sig,sw,mode)) for sig,sw,w in ATOMS]
    copies=F(); scalar=F(); norm=sum(r[2] for r in rows)
    dirs=((1,0),(0,-1),(-1,1)) if mode=="flip sign" else DIRECTIONS
    for sig,sw,w,seq,probes in rows:
        for j,k in enumerate(sw):
            group=[(ww,ss[j+1:]) for sg,ss,ww,_,_ in rows if sg==sig and ss[:j+1]==sw[:j+1]]
            total=sum(v for v,_ in group)
            ab=tuple(sum(v for v,f in group if event(f,k)[t])/total for t in (0,1))
            if sig=="A" and j==0:
                check(ab==(F(3,8),F(1,2)),"scalar root")
            scalar+=w*ab[0]*ab[1]
            selected=[p for p,jj in probes if jj==j]
            check(len(selected)==N,"probe multiplicity")
            for pos in selected:
                pref=seq[:pos+1]
                compatible=[(ww,ssgrid[pos+1:]) for _,_,ww,ssgrid,_ in rows if ssgrid[:pos+1]==pref]
                den=sum(ww for ww,_ in compatible)
                mass=[F(),F()]
                line_mass=[[F(),F()] for _ in dirs]
                for ww,tail in compatible:
                    pairs=line_events(seq[pos],tail,dirs,mode!="weak equality")
                    for t in (0,1):
                        if all(pair[t] for pair in pairs):
                            mass[t]+=ww
                        for ix,pair in enumerate(pairs):
                            if pair[t]:
                                line_mass[ix][t]+=ww
                pair=tuple(a/den for a in mass)
                if mode=="independent lines":
                    pair=tuple(v**3 for v in pair)
                check(pair==ab and all(tuple(v/den for v in mm)==ab for mm in line_mass),"suffix identity")
                copies+=w*pair[0]*pair[1]
    check(copies==N*scalar and scalar>0,"aggregate pressure")
    return scalar/norm,copies/norm


def fractional_fiber(length,density,delta,p,h_power,eligible):
    # In these rational tests R is a perfect power, so R^{H} is supplied
    # as an exact integer; test validity independently using integer powers.
    R,hn,hd,hval=h_power
    check(hval**hd==R**hn,"fractional power")
    check(0<=density<=1 and 0<=eligible<=density,"physical cap")
    check(length*density<=hval*delta**(-2*p),"entry envelope")
    check(length*eligible<=hval*delta**(1-2*p),"survival envelope")


def reserve_replay():
    # H_1=1/2 and H_2=1/3; all fiber sizes here are perfect sixth powers.
    n=2**60; M=n*8; delta=F(n,M); ledger_prices={}
    for k in (0,6,12,18,60,66):
        D=2**k
        e=max(0,60-k); R=2**e
        tests=[(F(1),1,2,2**(e//2)),(F(2),1,3,2**(e//3))]
        density=min([F(1)]+[F(root,R)*delta**(-2*p) for p,_,_,root in tests])
        for p,num,den,root in tests:
            for r in (1,max(1,R//3),R):
                fractional_fiber(r,density,delta,p,(R,num,den,root),delta*density)
        base=n*n*density*F(M,D)
        axis=n**3*density*delta
        ledger_prices[k]=max(base,axis)
        check((base>=axis)==(k<=6),"finite reserve/axis switch")
    check(ledger_prices[6]==min(ledger_prices.values()),"finite reserve optimum")


def source_policy(body):
    tree=ast.parse(body)
    check(not any(isinstance(k,ast.Assert) for k in ast.walk(tree)),"assert statement")
    check(not any(isinstance(k,ast.Constant) and type(k.value).__name__=="float" for k in ast.walk(tree)),"floating literal")


def main():
    source_policy(Path(__file__).read_text())
    for ref,digest in REFS.items():
        check(hashlib.sha256((HERE.parent/ref/"PROOFS.md").read_bytes()).hexdigest()==digest,"reference digest")
    doc=json.loads((HERE/"RESULT.json").read_text(),parse_float=lambda _: (_ for _ in ()).throw(Rejected("numeric decimal in JSON")))
    h,x=arithmetic(doc)
    saddle(h,x,2*x)
    validgeom()
    reserve_replay()
    a,b=replay()
    print("references=2/2; source and JSON number policy=PASS")
    print("root, exponent, stationary-scale enclosures and physical-cap slack=PASS")
    print("reserve replay: 6 tolerances, 2 exact moments, including saturated fibers=PASS")
    print("grid mesh=1024; scalar ranks=4; orientations=3; terminal atoms=9")
    print("expected designated pressure: scalar="+str(a)+", joint="+str(b))
    # R=256, H=1/2, delta=1/2, p=1: caps are 64 and 32.
    params=(256,F(1,4),F(1,2),F(1),(256,1,2,16),F(1,8))
    fractional_fiber(*params)
    def variant(key,val): return lambda: arithmetic(dict(doc,**{key:val}))
    tests=[
      ("reversed root interval","unordered root interval",lambda:trig_bracket(F(46,100),F(45,100))),
      ("wrong exponent equation","root signs",lambda:trig_bracket(h,h+F(1,10**15),2)),
      ("unsupported lower time power","power enclosure",variant("k3_exponent_interval",["0.7","0.709"])),
      ("rounded value called true endpoint","retained endpoint",variant("k3_upper_fraction","88787/125000")),
      ("invented new gain","verdict scope",variant("new_gain_over_w17","1/1000")),
      ("incorrect comparator delta","rounded gain",variant("gain_over_0710296","0")),
      ("wrong minimizer scale","saddle enclosure",variant("saddle_x_interval",["0.08","0.085"])),
      ("wrong reserve scaling","reserve crossing",lambda:saddle(h,x,x)),
      ("missing survival-floor factor","saddle invoices",lambda:saddle(h,x,2*x,False)),
      ("thin levels break parity","nonintegral next rank",lambda:validgeom(1)),
      ("nonintegral additional slope","nonintegral next rank",lambda:validgeom(2,((1,1),))),
      ("reversed direction","orientation",lambda:validgeom(2,((0,-1),))),
      ("grid sign reversed in suffix audit","suffix identity",lambda:replay("flip sign")),
      ("erase informative prefix signal","suffix identity",lambda:replay("erase signal")),
      ("multiply dependent line probabilities","suffix identity",lambda:replay("independent lines")),
      ("equal later rank billed as strict","suffix identity",lambda:replay("weak equality")),
      ("marker leaks onto a charged line","suffix identity",lambda:replay("intruding guard")),
      ("delete a future point from its line","suffix identity",lambda:replay("cut fiber")),
      ("incorrect pressure root","fractional power",lambda:fractional_fiber(*params[:4],(256,1,2,15),params[5])),
      ("rank contribution beyond unit cap","physical cap",lambda:fractional_fiber(1,F(3,2),*params[2:])),
      ("overload base facet","entry envelope",lambda:fractional_fiber(256,F(1,2),*params[2:])),
      ("overload survival facet","survival envelope",lambda:fractional_fiber(*params[:5],F(1,4))),
    ]
    for t in tests:
        reject(*t)
    print("negative_controls="+str(len(tests))+"; exact verifier PASS")
    return 0


if __name__=="__main__":
    raise SystemExit(main())
