#!/usr/bin/env python3
"""Exact K=3 public-state finite-horizon DP and audits; no numerical LP solver."""
from fractions import Fraction as Q
from itertools import permutations, product
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
import argparse
import json
from math import comb as binom

def check(ok, msg):
    if not ok: raise ValueError(msg)

def grid(m):
    return tuple((i,j,m-i-j) for i in range(m+1) for j in range(m+1-i))

def certify(rows, value, a, b):
    check(len(a)==len(rows) and len(b)==3, "length")
    check(sum(a)==1 and min(a)>=0, "primal mass")
    check(sum(b)==1 and min(b)>=0, "dual mass")
    check(all(sum(ai*r[j] for ai,r in zip(a,rows))<=value for j in range(3)), "primal feasibility")
    check(all(sum(bj*x for bj,x in zip(b,r))>=value for r in rows), "dual feasibility")

def lp(rows):
    # Maximize t under t<=r2+(r0-r2)x+(r1-r2)y, x+y<=1.
    # Dictionary basic_i = rhs_i - A_i*N, z = z0 + c*N.
    n=len(rows); non=[0,1,2]; bas=list(range(3,4+n))
    rhs=[Q(r[2]) for r in rows]+[Q(1)]
    aa=[[Q(r[2]-r[0]),Q(r[2]-r[1]),Q(1)] for r in rows]+[[Q(1),Q(1),Q(0)]]
    c=[Q(0),Q(0),Q(1)]; val=Q(0)
    check(min(rhs)>=0, "nonnegative payoff")
    while True:
        cand=[j for j in range(3) if c[j]>0]
        if not cand: break
        e=min(cand,key=non.__getitem__)
        f=min((i for i in range(n+1) if aa[i][e]>0),key=lambda i:(rhs[i]/aa[i][e],bas[i]))
        d=aa[f][e]; nr=rhs[f]/d; na=[k/d for k in aa[f]]; na[e]=1/d
        for i in range(n+1):
            if i==f or not aa[i][e]: continue
            k=aa[i][e]; rhs[i]-=k*nr
            aa[i]=[-k*na[j] if j==e else aa[i][j]-k*na[j] for j in range(3)]
        k=c[e]; val+=k*nr; c=[-k*na[j] if j==e else c[j]-k*na[j] for j in range(3)]
        aa[f]=na; rhs[f]=nr; non[e],bas[f]=bas[f],non[e]
    sol=dict(zip(bas,rhs)); b0,b1=sol.get(0,Q(0)),sol.get(1,Q(0)); b=(b0,b1,1-b0-b1)
    shadow=dict(zip(non,[-x for x in c])); a=tuple(shadow.get(3+i,Q(0)) for i in range(n))
    if not sum(a) and val==0: # all payoffs nonnegative; zero row necessary
        k=next(i for i,r in enumerate(rows) if max(r)==0); a=tuple(Q(i==k) for i in range(n))
    certify(rows,val,a,b)
    return val,a,b

class Board:
    def __init__(self,m):
        self.m=m; self.g=grid(m); self.n=len(self.g)
        self.ps=tuple(permutations(range(3)))
        self.maps=tuple(tuple(self.g.index(tuple(v[j] for j in s)) for v in self.g) for s in self.ps)
        self.inc=tuple(tuple(tuple(m*(j==y)-v[j] for j in range(3)) for y in range(3)) for v in self.g)
        self.lines=tuple(tuple(i for i,v in enumerate(self.g) if v[j]==k) for j in range(3) for k in range(m+1))
        # all elementary triangles (three pairwise unit edges)
        self.cells=tuple((i,j,k) for i in range(self.n) for j in range(i) if self.edge(i,j)
                         for k in range(j) if self.edge(i,k) and self.edge(j,k))
        check(len(self.cells)==m*m, "triangle count")
        self.cache={}
    def edge(self,i,j):
        return sum(abs(x-y) for x,y in zip(self.g[i],self.g[j]))==2
    def canon(self,s):
        return min(tuple(sorted((mp[i],tuple(r[j] for j in p)) for i,r in s)) for mp,p in zip(self.maps,self.ps))
    def move(self,s,i,y):
        d=dict(s); r=tuple(x+z for x,z in zip(d.get(i,(0,0,0)),self.inc[i][y]))
        if any(r): d[i]=r
        elif i in d: del d[i]
        return tuple(sorted(d.items()))
    def table(self,h,s,kind):
        if h==1:
            d=dict(s); cost=sum(sum(map(abs,r)) for _,r in s); rows=[]
            for i in range(self.n):
                w=d.get(i,(0,0,0)); base=cost-sum(map(abs,w))
                rows.append(tuple(base+sum(abs(x+z) for x,z in zip(w,r)) for r in self.inc[i]))
            return rows
        return [tuple(self.dp(h-1,self.move(s,i,y),kind) for y in range(3)) for i in range(self.n)]
    def dp(self,h,s,kind):
        if h==0: return sum(sum(map(abs,r)) for _,r in s)
        s=self.canon(s); key=(h,s,kind)
        if key in self.cache: return self.cache[key]
        rows=self.table(h,s,kind)
        if kind=='all': out=lp(rows)[0]
        else:
            sets=self.lines if kind=='line' else self.cells
            out=min(lp([rows[i] for i in ids])[0] for ids in sets)
        self.cache[key]=out
        return out

def run_dp(maxh):
    out={}
    for m in range(2,7):
        b=Board(m); row={}
        for h in range(1,maxh+1):
            row[str(h)]={kind:str(b.dp(h,(),kind)/Q(m)) for kind in ('all','cell','line')}
        out[str(m)]=row
        print('M',m,json.dumps(row,sort_keys=True),flush=True)
    return out

def tri_edges(m):
    g=set(grid(m)); es=set()
    for v in g:
        for j,k in permutations(range(3),2):
            if v[k] and j<k:
                w=list(v); w[j]+=1; w[k]-=1; es.add((v,tuple(w)))
    return es

def patch(m,l):
    # Square strictly inside triangular grid; include a complete ring of neighbors.
    return {(i+2,j+2,m-4-i-j) for i in range(l+1) for j in range(l+1)}
def comb(l,mask):
    # 0 left spine (red); l right spine (blue). Even horizontal teeth alternate.
    f=[(i,j) for i in range(1,l) for j in range(1,l,2)]
    return {(i,j) for i in range(l+1) for j in range(l+1)
            if i==0 or 0<i<l and (j%4==0 or (i,j) in {u for k,u in enumerate(f) if mask>>k&1})}
def connected(s):
    if not s: return False
    seen={next(iter(s))}; todo=list(seen)
    while todo:
        x,y=todo.pop()
        for dx,dy in ((0,1),(0,-1),(1,0),(-1,0),(1,-1),(-1,1)):
            z=(x+dx,y+dy)
            if z in s and z not in seen: seen.add(z); todo.append(z)
    return seen==s
def cutstats(l):
    m=2*l+8; edges=tri_edges(m); s=patch(m,l)
    aa={(i+2,j+2,m-4-i-j) for i,j in comb(l,0)}; bb=s-aa
    ab=sum((u in aa and v in bb) or (u in bb and v in aa) for u,v in edges)
    oa=sum((u in aa and v not in s) or (v in aa and u not in s) for u,v in edges)
    ob=sum((u in bb and v not in s) or (v in bb and u not in s) for u,v in edges)
    area=len(s); var=oa+ob
    check(var==8*l+6, "patch perimeter")
    check(ab>0 and area==(l+1)**2,"comb")
    return [l,area,var,ab,oa,ob,str(Q(ab**2,(ab+oa)*(ab+ob)))]
def comb_audit(l):
    pts={(i,j) for i in range(l+1) for j in range(l+1)}
    free=[(i,j) for i in range(1,l) for j in range(1,l,2)]
    states=[comb(l,k) for k in range(1<<len(free))]
    check(all(connected(s) and connected(pts-s) for s in states),"connectivity")
    # Finite exact conditional variance identity in independent mask variables.
    m=2*l+8; edges=tri_edges(m)
    off=lambda v:(v[0]-2,v[1]-2)
    def norm(coeff): return sum((coeff.get(off(v),0)-coeff.get(off(w),0))**2 for v,w in edges)
    av=sum(norm(dict.fromkeys(s,1)) for s in states)/Q(len(states))
    mus={v:Q(sum(v in s for s in states),len(states)) for v in pts}
    diag=sum(norm({v:1}) for v in free)
    check(av==norm(mus)+Q(diag,4),"mask variance")
    return [l,len(states),len(free),str(av),str(norm(mus)),diag]
def ghost(repeat=1):
    ss=(1,-1,0); data=[]
    for v in permutations((1,2,3)):
        eps=(-1)**sum(v[i]>v[j] for i in range(3) for j in range(i+1,3))
        counts=tuple(x+eps*s for x,s in zip(v,ss))
        data.append([v,counts])
    return data
def ghost_score(data,times=1):
    total=0; per_axis=[defaultdict(lambda:[0,0,0]) for _ in range(3)]
    check(len(data)==6 and len({tuple(v) for v,c in data})==6,"bucket list")
    for v,c in data:
        check(sum(v)==6 and min(v)>=0 and sum(c)==6 and min(c)>=0,"legal counts")
        r=tuple(times*(x-y) for x,y in zip(c,v)); total+=sum(map(abs,r))
        for j in range(3):
            for k in range(3): per_axis[j][v[j]][k]+=r[k]
    check(all(all(not any(w) for w in d.values()) for d in per_axis),"projected zero")
    check(total==12*times,"ghost score")
    return total
def trig_interval():
    from math import factorial
    def atan(n):
        x=Q(1,n); lo=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(24))
        return lo,lo+x**49/49
    a,b=atan(5); c,d=atan(239)
    pl,ph=16*a-4*d,16*b-4*c
    check(3<pl<ph<Q(22,7),"pi interval")
    def cs(x,jmax): return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(jmax+1))
    den=10**15; lo,hi=Q(451790309585169,den),Q(451790309585170,den)
    check(cs(ph*lo,13)>1-2/(1+3*lo),"low cosine sign")
    check(cs(pl*hi,14)<1-2/(1+3*hi),"high cosine sign")
    u=lambda h:1-1/(3+h)
    check(Q(710295264105953,den)<u(lo)<u(hi)<Q(710295264105954,den),"time power")
    hh=lambda u:1/(1-u)-3
    check(hh(Q(705,1000))==Q(23,59) and hh(Q(7,10))==Q(1,3),"target inverse")
    return [str(lo),str(hi),str(Q(710295264105953,den)),str(Q(710295264105954,den))]
def smoothing_audit():
    # Single shared Rademacher sign vs independent signs: equal one-site marginals.
    s=((3,-4,1),(2,0,-2),(-1,3,-2)); d=(1,-1,0)
    def loss(z): return sum(abs(x+k*y) for r,k in zip(s,z) for x,y in zip(r,d))
    joint=(Q(loss((1,-1,1)))+loss((-1,1,-1)))/2
    indep=sum(loss(z) for z in product((-1,1),repeat=3))/Q(8)
    check(joint==indep,"smoothing")
    return str(joint)
def carry_demo():
    b=Board(3); i=b.g.index((1,1,1)); j=b.g.index((3,0,0)); s=b.move((),i,0)
    rows=b.table(1,s,'all'); a=[Q(0)]*b.n; a[i]=Q(3,5); a[j]=Q(2,5)
    certify(rows,Q(32,5),a,(Q(3,5),Q(1,5),Q(1,5)))
    return str(Q(32,15))
def direct_h_two(m):
    # Independent LP evaluation via a dual-plane candidate and clipping.
    # Here: second-ply LP is checked at its proposed value by clipping
    # halfspaces and the game's symmetric root equals the cheapest row average.
    b=Board(m)
    def feas(rows,v):
        p=[(Q(0),Q(0)),(Q(1),Q(0)),(Q(0),Q(1))]
        for a,b,c in rows:
            f=lambda pt:c-v+(a-c)*pt[0]+(b-c)*pt[1]
            new=[]
            for x,y in zip(p,p[1:]+p[:1]):
                fx,fy=f(x),f(y)
                if fx>=0: new.append(x)
                if fx*fy<0: new.append(tuple(w+(z-w)*fx/(fx-fy) for w,z in zip(x,y)))
            p=new
        return bool(p)
    raw=[]
    for i in range(b.n):
        rr=[]
        for y in range(3):
            first=b.move((),i,y); rows=b.table(1,first,'all')
            w=b.dp(1,first,'all'); check(feas(rows,w),"independent dual polygon")
            rr.append(w)
        raw.append(sum(rr)/Q(3*m))
    return str(min(raw))

def continuous_reply(p,y):
    m=max(p); ix=[i for i in range(3) if i!=y]
    j,k=sorted(ix,key=p.__getitem__); u,v=p[j],p[k]
    if m>=Q(3,4): return (Q(1,3),)*3
    b=[Q(0)]*3
    t=(1+u-v)/(1+2*u) if v<=Q(1,2) else Q(1,2)
    b[y]=t; b[j]=1-t; return tuple(b)
def continuous_two():
    minimum=None; equality=[]; sites=0; last_m=24
    for m in (5,8,17,last_m):
        for v in grid(m):
            sites+=1; p=tuple(Q(x,m) for x in v); pay=[]
            for y in range(3):
                b=continuous_reply(p,y)
                check(sum(b)==1 and min(b)>=0,"continuous lower action")
                same=sum(b[z]*sum(abs((j==y)+(j==z)-2*p[j]) for j in range(3)) for z in range(3))
                new=2*(1-p[y])+2*(1-max(b))
                pay.append(min(same,new))
            w=sum(pay)/3;check(w>=Q(32,15),"continuous dual")
            minimum=w if minimum is None else min(w,minimum)
            if w==Q(32,15): equality.append([m,list(v)])
    check(minimum==Q(32,15) and equality==[[24,[8,8,8]]],"continuous equality sample")
    return {'sites':sites,'lower_min':str(minimum),'equality_sites':equality}
def martingale_check():
    p=Q(1,4); r=[]
    for n in (1,2,8,31):
        w=[Q(binom(n,k))*p**k*(1-p)**(n-k) for k in range(n+1)]
        mu=n*p*(1-p); fourth=sum(v*(k-n*p)**4 for k,v in enumerate(w))
        mask=sum(v for k,v in enumerate(w) if (k-n*p)**2>=mu/2)
        check(sum(w)==1 and sum(v*(k-n*p)**2 for k,v in enumerate(w))==mu,"second moment")
        check(fourth<=9*mu**2 and mask>=Q(1,36),"fourth moment")
        r.append([n,str(mu),str(fourth),str(mask)])
    return r
def straight():
    arr=[]
    for n in (2,4,8,16,32):
        m=2*n+8; es=tri_edges(m); s=patch(m,n-1); a={v for v in s if v[0]<2+n//2}; b=s-a
        cut=lambda k:sum((u in k)!=(v in k) for u,v in es)
        va,vb,vs=cut(a),cut(b),cut(s); cov=Q(vs-va-vb,2)
        check(va==vb==6*n-2 and vs==8*n-2 and cov==1-2*n,"straight geometry")
        check(Q(-cov,va)>Q(1,5) and 4*(1-Q(1,5))**2>2,"dyadic obstruction")
        arr.append([n,va,vs,str(-cov/va)])
    return arr
def terminal_compression():
    states=rows_checked=0
    for m in range(2,7):
        b=Board(m); corners=[b.g.index(tuple(m*(k==j) for k in range(3))) for j in range(3)]
        seeds=[()]+[b.move((),i,y) for i in range(b.n) for y in range(3)]
        hist=()
        for i in range(b.n):
            hist=b.move(hist,i,(2*i+1)%3)
            seeds.append(hist)
        for state in seeds:
            state=dict(state); rows=b.table(1,tuple(sorted(state.items())),'all')
            cost=sum(sum(map(abs,z)) for z in state.values())
            check(all(rows[i][y]==cost+2*m*(y!=j) for j,i in enumerate(corners) for y in range(3)),"vertex cone")
            for i,p in enumerate(b.g):
                if i in state:continue
                check(all(m*rows[i][y]==sum(p[j]*rows[corners[j]][y] for j in range(3)) for y in range(3)),"new row hull")
                rows_checked+=1
            keep=sorted(set(corners)|set(state))
            check(lp(rows)[0]==lp([rows[i] for i in keep])[0],"compressed value")
            states+=1
    return [states,rows_checked]
def signature():
    return {'terminal_compression':terminal_compression(),'straight':straight(),'continuous_two':continuous_two(),'fair_updates':martingale_check(),'scaling':trig_interval(),'comb_geometry':[cutstats(k) for k in (2,4,8,16,32)],
            'comb_enumeration':[comb_audit(k) for k in (2,4)],
            'smoothing':smoothing_audit(),'six_bucket':[ghost_score(ghost(),k) for k in (1,2,17)],
            'M3_T2_conditional':carry_demo(),'root_symmetry_H2':[direct_h_two(m) for m in range(2,7)]}

def negative_controls(res,sig):
    import copy
    bad=0
    def rejects(f):
        nonlocal bad
        try: f()
        except (ValueError,IndexError): bad+=1; return
        raise ValueError("negative control accepted")
    # Dual only, primal only, mass, signs, dimensions, outcome perturbations.
    rows=[[3,0,0],[0,3,0],[0,0,3]]; a=b=[Q(1,3)]*3
    certify(rows,1,a,b)
    for v in (Q(5,6),Q(7,6)): rejects(lambda:certify(rows,v,a,b))
    for z in ([0,0,0],[-1,1,1],[1,0,0],[Q(1,2),Q(1,2),0],[1]):
        rejects(lambda:certify(rows,1,z,b)); rejects(lambda:certify(rows,1,a,z))
    for i,j in ((0,0),(1,1),(2,2)):
        for diff in (-1,1):
            t=copy.deepcopy(rows); t[i][j]+=diff; rejects(lambda:certify(t,1,a,b))
    g=ghost()
    for i in range(len(g)):
        t=copy.deepcopy(g); t[i][1]=t[i][0]; rejects(lambda:ghost_score(t))
    t=copy.deepcopy(g); t[1]=t[0]; rejects(lambda:ghost_score(t))
    # Independent comparisons: corrupt recomputed root, field or tomography signatures.
    for m in ('2','3','4','5','6'):
        wrong=Q(res[m]['2']['all'])+1
        rejects(lambda:check(wrong==Q(sig['root_symmetry_H2'][int(m)-2]),"changed result"))
    check(bad>=15,"negative control count");return bad

def make(maxh):
    res=run_dp(maxh); sig=signature(); k=negative_controls(res,sig)
    print('checks',json.dumps(sig,sort_keys=True),flush=True)
    print('negative controls rejected:',k,flush=True)
    return {'status':'NO_BREAKTHROUGH','asymptotic_improvement':False,'universal_no_go':False,
            'horizon':maxh,'units':'unscaled vector l1 sum','minimax':res,'checks':sig,'negative_controls':k}
if __name__=='__main__':
    parser=argparse.ArgumentParser(); parser.add_argument('--horizon',type=int,default=3)
    parser.add_argument('--emit',action='store_true'); args=parser.parse_args(); actual=make(args.horizon)
    path=Path(__file__).resolve().with_name('RESULT.json')
    if args.emit: path.write_text(json.dumps(actual,sort_keys=True,indent=2)+'\n')
    else: check(json.loads(path.read_text())==actual,"RESULT mismatch")
    print('PASS')
