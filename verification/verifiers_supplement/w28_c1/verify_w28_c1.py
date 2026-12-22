#!/usr/bin/env python3
"""Deterministic exact algebra, board and tamper certificates; no third-party deps."""
from fractions import Fraction as Q
from functools import cache
from math import comb
from copy import deepcopy
from pathlib import Path
import json
import sys
import ast

class Invalid(Exception):
    pass

def need(condition, label):
    if not condition:
        raise Invalid(label)

S = 1 << 96
M = 40
def ceildiv(x, y):
    return -((-x)//y)

def lnunit(a,b):
    need(b <= a <= 2*b and b>0,"log domain")
    z0=(a-b)*S//(a+b); z1=ceildiv((a-b)*S,a+b)
    lo=z0; hi=z1; acc0=acc1=0
    for j in range(M):
        acc0 += lo//(2*j+1); acc1 += ceildiv(hi,2*j+1)
        lo = lo*z0*z0//(S*S); hi = ceildiv(hi*z1*z1,S*S)
    # The omitted sum, before multiplying by 2, is < one unit of scale.
    need(9*S < 8*(2*M+1)*3**(2*M+1),"atanh tail")
    return Q(2*acc0,S),Q(2*(acc1+1),S)

LN2=lnunit(2,1)
@cache
def ln(x):
    x=Q(x); a,b=x.numerator,x.denominator
    need(x>0,"log positive")
    if a<b:
        l,h=ln(1/x); return -h,-l
    e=a.bit_length()-b.bit_length()
    if a < b<<e: e-=1
    l,h=lnunit(a,b<<e)
    return l+e*LN2[0],h+e*LN2[1]
def add(a,b): return a[0]+b[0],a[1]+b[1]
def sc(t,a): return (t*a[0],t*a[1]) if t>=0 else (t*a[1],t*a[0])
def rat(a,b):
    need(a[0]>=0 and b[0]>0,"positive quotient")
    return a[0]/b[1],a[1]/b[0]
def enc(a,low,high):
    return low<a[0]<=a[1]<high
def old(r,H):
    u,v,w=ln((1<<H)-1),ln(Q(H+1,2)),ln(H)
    return rat(add(u,sc(1+1/r,v)),add(w,sc(r+1,add(u,v))))
def type_g(r,p):
    need(0<p<1,"composition interior")
    h=add(sc(-p,ln(p)),sc(p-1,ln(1-p)))
    k=add(h,sc(1-p,LN2));j=add(h,sc(-p,LN2))
    need(j[0]>0,"survivor growth")
    return rat(add(k,sc(1/r,j)),add(h,sc(r+1,k)))
def finite_type_lower(r,p):
    m=p.denominator*10**16
    h=add(sc(-p,ln(p)),sc(p-1,ln(1-p)))
    k=add(h,sc(1-p,LN2));j=add(h,sc(-p,LN2))
    err=Q((m+1).bit_length(),m)*(1+1/r)
    return (k[0]+j[0]/r-err)/(h[1]+(r+1)*k[1])

def cut(K,H):
    if H>K:return -1
    s=K-H
    @cache
    def v(h,P,Mm):
        if h==0:return len(P)+len(Mm)
        if P>Mm:return v(h,Mm,P)
        best=0
        for x in range(h+s):
            y=h+s-1-x
            A=tuple(i for i in P if i<=x); B=tuple(i for i in Mm if i<=y)
            best=max(best,min(v(h-1,A+((x,) if x<=s else ()),B),
                              v(h-1,A,B+((y,) if y<=s else ()))))
        return best
    ans=v(H,(),()); v.cache_clear();return ans
def raw(K,H,early=False,mono=False):
    if H>K:return -1
    allr=(1<<K)-1
    @cache
    def v(U,P,Mm):
        score=max(P.bit_count(),Mm.bit_count()) if mono else (P|Mm).bit_count()
        if U.bit_count()==H:return score
        best=score if early else 0
        for x in range(K):
            b=1<<x
            if U&b:continue
            A=P&(b-1);B=Mm&~(2*b-1)
            best=max(best,min(v(U|b,A|b,B),v(U|b,A,B|b)))
        return best
    ans=v(0,0,0);v.cache_clear();return ans
@cache
def block(m,l):
    if l==0 or l==m:return 1,1,Q(1)
    k,n,j=block(m-1,l-1); kk,nn,jj=block(m-1,l)
    return k+2*kk,n+nn,j/2+jj

def live(ranks,splits):
    need(len(ranks)==len(splits) and len(set(ranks))==len(ranks),"fresh ordered cells")
    out=[Q(0),Q(0)]
    for i,(x,p) in enumerate(zip(ranks,splits)):
        need(0<=p<=1,"legal sign split")
        if all(t>x for t in ranks[i+1:]):out[0]+=p
        if all(t<x for t in ranks[i+1:]):out[1]+=1-p
    return tuple(out)
def transcript(m,l,pool,t=0,offset=0):
    if l==0 or m==l:return [offset],[pool[t]],1
    ka,na,ja=block(m-1,l-1);kb,nb,jb=block(m-1,l)
    r,s,n=transcript(m-1,l-1,pool,t,offset+kb)
    plus,minus=live(r,s)
    flank=offset+kb+ka if plus>=minus else offset
    rr,ss,nn=transcript(m-1,l,pool,t+n,flank)
    return r+rr,s+ss,n+nn

RDATA=[
 ("3/2","741/6433",11,409073623,415100200),
 ("2","795/9149",17,336777366,339534857),
 ("3","442/9077",39,250668029,251376486),
 ("4","252/9479",81,200163007,200371406)]
rawrows=[(2,2,3),(3,2,4),(4,3,7),(5,4,13),(6,5,19)]
T_PRESS=[115187325630,86894727638,48694514624,26585089111]
def base():
    return dict(rows=[dict(r=r,p=p,H=H,old_bin=o,new_bin=n) for r,p,H,o,n in RDATA],
        pressure_witness=list(T_PRESS),raw=[list(x) for x in rawrows],mono=[17,9,48619],
        composition=[12,3,comb(12,3)*2**9,comb(12,3),str(Q(comb(12,3),2**3))],
        sample_ranks=[1,0,2],sample_splits=["1","0","1"],sample_mass="1",
        collar_L=9,collar_K=17,delta_den=24*9*17**8,
        epsilon_den=8,clock_L_power=4,tail_cut=1024,pressure_z="91/100",
        strict=True,tensor_last="1",tensor_nonfinal="1/2")
@cache
def old_opt(r,H,cutoff):
    ref=old(r,H)
    # Finite odd range; exact tail bound after cutoff (power of two).
    need(cutoff>H and cutoff>=4 and cutoff&(cutoff-1)==0,"tail split")
    upper=1/(r+1)+Q(cutoff.bit_length()-1,cutoff-1)/(r*(r+1)**2)
    need(upper < ref[0],"analytic tail below champion")
    for hh in range(3,cutoff,2):
        if hh!=H:need(old(r,hh)[1] < ref[0],"old champion mismatch")
    return ref
@cache
def exact_min(H,J,K):
    return cut(K,H)>=J and (K==H or cut(K-1,H)<J)
def validate(c):
    need(c["strict"] is True and c["tensor_last"]=="1" and Q(c["tensor_nonfinal"])==Q(1,2),"survival accounting")
    need(len(c["rows"])==len(c["pressure_witness"])==4,"four pressure rows")
    for row,t0 in zip(c["rows"],c["pressure_witness"]):
        r=Q(row["r"]);p=Q(row["p"]);H=row["H"]
        o=old_opt(r,H,c["tail_cut"]);g=type_g(r,p)
        for v,k in ((o,row["old_bin"]),(g,row["new_bin"])):
            need(enc(v,Q(k,10**9),Q(k+1,10**9)),"reported enclosure")
        need(g[0]>o[1]>1/(r+1),"true improvement")
        need(finite_type_lower(r,p)>Q(row["new_bin"],10**9),"explicit finite composition power")
        top=Q(row["new_bin"]+1,10**9); t=Q(t0,10**12)
        lam=1+1/r-(r+2)*top
        need(lam>0 and ln(t)[0]>-LN2[0]/(r*lam) and ln(1-t)[0]>-((r+1)*top-1)*LN2[0]/lam,"all-compositions upper boundary")
    for H,J,K in c["raw"]:
        need(1<=J<=H<=K and exact_min(H,J,K),"raw alphabet not minimum")
    H,j,k=c["mono"];need(H==2*j-1 and k==comb(2*j,j)-1,"mono Pascal count")
    m,l,K,N,J=c["composition"];w,n,s=block(m,l)
    need(N==n==comb(m,l) and K==n*2**(m-l) and K>=w and Q(J)==Q(n,2**l)<=s,"pruned calibration parameters")
    ranks=c["sample_ranks"]; vals=list(map(Q,c["sample_splits"]))
    need(sum(live(ranks,vals))==Q(c["sample_mass"]),"strict survivor mass")
    L=c["collar_L"]; kk=c["collar_K"]
    need(L>=2 and kk>=2 and c["delta_den"]==24*L*kk**(L-1),"shell separation bound")
    need(c["epsilon_den"]>=8,"persistence loss budget")
    need(c["clock_L_power"]>=4,"uniform supermartingale tail power")
    z=Q(c["pressure_z"]);need(z**7>Q(1,2) and z**4/8+z<1,"pressure upper witness")

def tamper(c):
    tests=[]
    def mod(path,v):
        cp=deepcopy(c);ref=cp
        for p in path[:-1]:ref=ref[p]
        ref[path[-1]]=v
        try:validate(cp)
        except Invalid:tests.append(1);return
        raise Invalid("accepted tamper "+str(path))
    mod(["rows",0,"new_bin"],415100201);mod(["rows",1,"new_bin"],340000000)
    mod(["rows",2,"old_bin"],250668030);mod(["rows",3,"new_bin"],200371405)
    mod(["rows",1,"H"],15);mod(["rows",2,"p"],"1/2")
    mod(["raw",1,2],3);mod(["raw",2,2],8)
    mod(["mono",2],131071);mod(["mono",0],18)
    mod(["composition",2],comb(12,3));mod(["composition",3],219)
    mod(["composition",4],str(comb(12,3)));mod(["sample_mass"],"2")
    mod(["sample_ranks"],[1,1,2]);mod(["sample_splits"],["1","-1","1"])
    mod(["delta_den"],c["delta_den"]//17);mod(["epsilon_den"],2)
    mod(["clock_L_power"],2);mod(["tail_cut"],16);mod(["pressure_z"],"9/10")
    mod(["pressure_z"],"19/20");mod(["strict"],False);mod(["tensor_last"],"1/2")
    mod(["tensor_nonfinal"],"1");mod(["pressure_witness",0],1151873300000//10+10000)
    return len(tests)
def main():
    src=ast.parse(Path(__file__).read_text()+"\n"+Path(__file__).with_name("raw17_certificate.py").read_text())
    need(not any(isinstance(x,ast.Assert) or (isinstance(x,ast.Constant) and
             type(x.value).__name__=="fl"+"oat") or (isinstance(x,ast.Call) and
             isinstance(x.func,ast.Name) and x.func.id=="fl"+"oat") for x in ast.walk(src)),"exact verifier source")
    c=base();validate(c)
    for K in range(1,9):
        for H in range(1,K+1):need(raw(K,H)==cut(K,H),"two independent DP mismatch")
    need(raw(7,6,True)>raw(7,6),"early and exact semantics must differ")
    for h,k in ((3,5),(5,19)):
        if h==3:
            need(raw(k,h,True,True)==2 and raw(k-1,h,True,True)<2,"mono cross-check")
    from itertools import product
    for m in range(1,13):
        for l in range(m+1):
            w,n,j=block(m,l)
            need(w<=n*2**(m-l) and n==comb(m,l) and j>=Q(n,2**l),"recurrence audit")
    count=0
    for m,l in ((2,1),(3,1),(3,2),(4,2)):
        w,n,j=block(m,l)
        for pool in product((Q(0),Q(1,3),Q(1,2),Q(1)),repeat=n):
            ranks,s,h=transcript(m,l,pool)
            need(h==n and min(ranks)>=0 and max(ranks)<w and sum(live(ranks,s))>=j,"physical path failed")
            count+=1
    # Pressure witness uniform over every composition, not a grid.
    g=Q(339534858,10**9); lam=Q(3,2)-4*g
    t=Q(86894727,10**9)
    need(ln(t)[0]>-Q(1,2)/lam*LN2[0] and ln(1-t)[0]>-(3*g-1)/lam*LN2[0],"sharp binary-type ceiling")
    # Direct local-clock drift tests including old ledgers of either sign.
    for theta in (Q(1,3),Q(1,2),Q(2,3)):
        for price in (Q(0),Q(2,5),theta,Q(7,9),Q(1)):
            sig=1 if price<=theta else -1
            for bal in (Q(-3),Q(-1,32),Q(0),Q(1,32),Q(3)):
                psi=lambda b: b*b+8*sig*b
                inc=theta*psi(bal+1-price)+(1-theta)*psi(bal-price)-psi(bal)
                need(inc>=theta*(1-theta),"stopped quadratic drift")
                pos=lambda b:max(0,sig*b)
                gain=theta*pos(bal+1-price)+(1-theta)*pos(bal-price)-pos(bal)
                need(gain>=0 and (abs(bal)>Q(1,32) or gain>Q(1,16)),"support credit drift")
    for d in range(1,13):
        for i in range(1,d+1):
            K=17;J=Q(7,2);R=(d+1)**4*K**d
            width=Q(1,3)*Q(d,(d+1)*K)**i
            need(width>=Q(1,12*K**i) and R**2*J**(d-i+1)*K**i<=R**2*J*K**d,"hierarchical shell charge")
    from raw17_certificate import verify_raw17, _negative_tests
    rawcert=verify_raw17()
    need(rawcert==((1722,66426),(667,667)),"full raw certificate audit")
    nbad=tamper(c)+_negative_tests()
    report=dict(status="PASS",job="gf1-v2.1",certificate=c,
                pathwise_exhaustive_test_words=count,negative_controls=nbad,
                raw17=dict(H=17,J=9,K_min=52,records_K51=rawcert[0][0],pivots_K51=rawcert[0][1],records_K52=rawcert[1][0],pivots_K52=rawcert[1][1]),
                claims=dict(certifies_r2_at_least_0340=False,oblivious_lower=False,
                            certified_unlogged_powers={row["r"]:str(Q(row["new_bin"],10**9)) for row in c["rows"]},
                            numerical_bin_denominator=10**9,alpha_upper_scope="constant-composition type formula only",
                            all_real_r="same type formula strictly improves the old optimized odd-median exponent for every fixed real r>1",
                            game="simultaneous adaptive binary point calibration"))
    if "--emit" in sys.argv:
        Path("RESULT.json").write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n")
    else:
        need(json.loads(Path("RESULT.json").read_text())==report,"stored result differs")
    print("PASS exact raw K_min rows (H,J,K):",*rawrows)
    print("PASS RAW_MIN(17,9)=52; K=51 LOSS 1722 records / 66426 pivots; K=52 WIN 667 records / 667 pivots")
    print("PASS 36 full-state/cut-state comparisons; early-stop distinction; Pascal(17,9)=48619 (mono only)")
    print("PASS deterministic fractional geometry; split words tested:",count)
    for row in c["rows"]:
        print("r={r} p={p} old_H={H} old_bin={old_bin} new_bin={new_bin} (strict 1e-9 bins)".format(**row))
    print("PASS nested shells and exact all-compositions optimum enclosures at all four r; r=2 < 17/50")
    print("NEGATIVE_CONTROLS=%d/%d"%(nbad,nbad))
if __name__=="__main__": main()
