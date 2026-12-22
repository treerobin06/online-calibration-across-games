"""Exact proof checker. Run without arguments in situ; no search dependencies."""
import ast
import hashlib
import json
from copy import deepcopy
from functools import lru_cache
from fractions import Fraction as Q
from math import comb, factorial, lcm
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
def require(ok,why):
    if not ok: raise ValueError(why)
def inv(t):
    t=Q(t)
    return Q(t.denominator,t.numerator)
def eq(a,b):
    return a==b and type(a) is type(b)
def readj(p):
    def pairs(ps):
        d={}
        for k,v in ps:
            require(k not in d,'duplicate key'); d[k]=v
        return d
    return json.loads(p.read_text(),object_pairs_hook=pairs,parse_float=lambda _:require(False,'non-exact number'))
def mono(i,j,c=1): return {(i,j):c} if c else {}
ONE=mono(0,0); X=mono(1,0); U=mono(0,1)
def scl(p,c):return {ij:v*c for ij,v in p.items()} if c else {}
def add(*args):
    z={}
    for p in args:
        for ij,v in p.items():z[ij]=z.get(ij,0)+v
    return {ij:v for ij,v in z.items() if v}
def mul(p,q):
    z={}
    for (i,j),a in p.items():
        for (k,l),b in q.items():
            h=(i+k,j+l);z[h]=z.get(h,0)+a*b
    return {ij:v for ij,v in z.items() if v}
def powers(p,n):
    a=[ONE]
    for _ in range(n):a.append(mul(a[-1],p))
    return a
def der(p,k):
    return {ij:v*ij[k] for ij,v in p.items() if ij[k]}
def vals(p,x,u):return sum(v*x**i*u**j for (i,j),v in p.items())
def hpoly(d,coeff,scale):
    Y=powers(add(scl(X,4),scl(ONE,-5)),d);Z=powers(add(scl(U,4),scl(ONE,-3)),d)
    idx=[(i,j) for j in range(d+1) for i in range(d+1-j) if i+j]
    require(type(d) is int and 4<=d<=8 and len(coeff)==len(idx) and all(type(a) is int for a in coeff),'coefficient layout')
    require(type(scale) is int and scale>0,'coefficient scale')
    return add(*(scl(mul(Y[i],Z[j]),Q(c,scale)) for (i,j),c in zip(idx,coeff)))
def drift(th,h):
    F=add(scl(U,2+2*th),mono(0,2,-2),scl(ONE,Q(1,2)-th))
    G=add(mono(-1,2,6),mono(-1,1,3*th),mono(-2,2,Q(-9,2)),scl(ONE,Q(1,2)-th))
    A=add(mono(-1,1,3),ONE,scl(U,-4));B=add(scl(ONE,2),scl(U,-2))
    dx=der(h,0);du=der(h,1)
    L=add(F,mul(add(G,scl(F,-2)),dx),mul(add(scl(ONE,th-Q(1,2)),scl(F,-1)),du),
          scl(mul(mul(A,A),der(dx,0)),Q(1,2)),mul(mul(A,B),der(dx,1)),
          scl(mul(mul(B,B),der(du,1)),Q(1,2)))
    return du,L
# Laurent residual -> ordinary polynomial -> homogeneous pullback. Integer coordinates.
a=add(ONE,mono(2,0)); b=add(scl(ONE,100),mono(2,0,-29))
a2=mul(a,a);D=mul(a2,b);Um=mul(a,b)
Xm=add(mul(scl(a2,100),add(ONE,mono(0,1,-1))),mul(mono(0,1),mul(b,add(ONE,mono(2,0,3),mono(3,0,2)))))
XP=powers(Xm,13);UP=powers(Um,13);DP=powers(D,13)
@lru_cache(None)
def basis(i,j,k):
    return mul(mul(XP[i],UP[j]),DP[k])
def pull(p):
    shift=max([0]+[-i for i,j in p])
    p={(i+shift,j):Q(v) for (i,j),v in p.items()}
    n=max((i+j for i,j in p),default=0)
    den=lcm(*(v.denominator for v in p.values()))
    return add(*(scl(basis(i,j,n-i-j),v.numerator*(den//v.denominator)) for (i,j),v in p.items()))
def bern(poly):
    n=max((i for i,j in poly),default=0);m=max((j for i,j in poly),default=0)
    def mat(n):
        return [[comb(i,k)*factorial(k)*factorial(n-k) for k in range(i+1)] for i in range(n+1)]
    s=mat(n);t=mat(m)
    L=[[sum(v*poly.get((k,j),0) for k,v in enumerate(row)) for j in range(m+1)] for row in s]
    return [[sum(v*row[k] for k,v in enumerate(brow)) for brow in t] for row in L]
def split(row):
    d=len(row)-1;L=[];R=[]
    while row:
        p=len(row)-1;L.append(row[0]<<p);R.append(row[-1]<<p)
        row=[v+w for v,w in zip(row,row[1:])]
    return L,R[::-1]
def quads(M):
    C=[split(c) for c in zip(*M)]
    for k in range(2):
        T=[split(r) for r in zip(*(pair[k] for pair in C))]
        for j in range(2):yield [r[j] for r in T]
def prove(p,name):
    # Fast real counterexample rejection before subdivision; not the acceptance test.
    for s in (Q(0),Q(1,2),Q(1)):
        u=inv(1+s*s)
        for t in (Q(0),Q(1)):
            x=(1-t)*inv(1-Q(29,100)*s*s)+t*(1+3*s*s+2*s**3)*u*u
            require(vals(p,x,u)>0,name+' point counterexample')
    M=bern(pull(p)); n=len(M)-1;m=len(M[0])-1
    stack=[(0,M)];leaves=0;depth=0
    while stack:
        i,B=stack.pop()
        if min(min(r) for r in B)>0:
            leaves+=1;depth=max(depth,i);continue
        require(i<15,name+' no strict Bernstein cover')
        stack.extend((i+1,b) for b in quads(B))
    return [n,m,leaves,depth]
@lru_cache(None)
def side(d,coeff,scale,th,c,sign):
    du,L=drift(th,hpoly(d,coeff,scale))
    return [prove(scl(du,sign),'killing'),prove(scl(add(L,scl(ONE,-c)),sign),'generator')]
def ratio(th,k):
    a=Q(3,2)-th*th*k;r=Q(1,2)-(th-Q(1,2))*k
    rho=a*inv(a+r)
    return rho,(1+rho)*inv(2+rho)
def critical(t):
    return ratio(t,inv(2*t*t))[1]
# Relative to target's runs/ directory and sprint/ directory; independently pinned.
PINS={
'upstream_proofs/u23_k3_lb_PROOFS.md':'0503c6c880440a28c80a5d4d54523ce71935c2da0515259bf640083be42c6c0d',
'upstream_proofs/v58_slice_16_25_ref_PROOFS.md':'e6f1d4d5c42c7cbe276741d1ac9aef52802c2d21ed99a8915b98f332665c5100',
'upstream_proofs/v4_f5_PROOFS.md':'60a6305c089e8f7be24f830beb6b746119ff82d062f57d37e74b9d195e77b5bf'}
def sources(c):
    require(c==PINS,'source binding')
    for path,digest in c.items():
        require(hashlib.sha256(HERE.parent.joinpath(path).read_bytes()).hexdigest()==digest,'upstream bytes: '+path)
def param_basis(rec):
    return rec['d'],tuple(rec['coeff']),rec['scale']
def check(c,bound_claims=True):
    L,H=map(Q,c['theta_interval'])
    require(Q(5,4)<L<H<2,'theta order and strict transitions')
    p,q,z=[c[k] for k in ('phi_L','psi_L','psi_H')]
    f,g,h=map(Q,c['bounds'])
    det=-L*L*Q(1,2)+3*L*Q(1,2)-Q(3,4)
    require(det>0 and -H*H*Q(1,2)+3*H*Q(1,2)-Q(3,4)>0,'determinant endpoints')
    require(f>L*L,'left strict spreading');require(g>f and h<H*H and h>0,'right crossing')
    require(g<L+Q(1,2) and f>0,'fixed interval')
    lo=inv(2*g);hi=inv(2*f)
    amin=Q(3,2)-L*L*hi; rmin=Q(1,2)-(L-Q(1,2))*hi
    require(amin>1 and rmin>0 and lo<hi,'strict guards')
    covers={}
    covers['left_phi']=side(*param_basis(p),L,f,1)
    covers['left_psi']=side(*param_basis(q),L,g,-1)
    covers['right_psi']=side(*param_basis(z),H,h,-1)
    # Exclude outside critical band: left chord (concavity), right tangent (convexity).
    covers['phi_at_five_fourths']=side(*param_basis(p),Q(5,4),Q(25,16),1)
    covers['psi_at_two']=side(*param_basis(z),Q(2),h+2*H*(2-H),-1)
    rho,gfix=ratio(L,lo)
    rhoB,G=ratio(H,inv(2*H*H));cap=critical(L);old=Q(2972,4631)
    require(Q(9,14)-G<Q(1,1000) and G>Q(64186,100000) and cap<Q(6422,10000),'critical band thresholds')
    require(critical(Q(5,4))==Q(113,176) and critical(Q(5,4))<Q(6422,10000),'family envelope')
    rcrit=Q(1,2)-(H-Q(1,2))*inv(2*H*H)
    items=dict(K_lo=lo,K_hi=hi,a_min=amin,r_min=rmin,det=det,rho_fixed=rho,g_fixed=gfix,
               gap_fixed=Q(9,14)-gfix,critical_g_low=G,critical_g_high=cap,
               rho_record=rhoB,g_record=G,remaining_width=Q(9,14)-G,gain=G-old,
               family_ceiling=critical(Q(5,4)),right_guard=rcrit,left_a_margin=amin-1,
               right_a_ceiling=Q(3,2)-H*H*inv(2*h))
    ans={'rational':{k:str(v) for k,v in items.items()},'covers':covers}
    if bound_claims:require(c['derived']==ans,'recomputed arithmetic or cover')
    return ans
def neg(c):
    out=[]
    def trial(label,patch,why):
        cc=deepcopy(c);patch(cc)
        try:check(cc)
        except ValueError as e:
            require(why in str(e),'wrong rejection: '+label+': '+str(e));out.append(label);return
        raise ValueError('surviving mutation: '+label)
    def th(idx,v):return lambda d:d['theta_interval'].__setitem__(idx,v)
    def bd(idx,v):return lambda d:d['bounds'].__setitem__(idx,v)
    L,H=map(Q,c['theta_interval'])
    trial('theta_right_probability_zero',th(1,'2'),'theta order')
    trial('reversed_endpoint_order',th(1,str(L-Q(1,100))),'theta order')
    trial('zero_left_tilt',th(0,'0'),'theta order')
    trial('no_left_strict_spreading',bd(0,str(L*L)),'left strict')
    trial('inverted_K_enclosure',bd(1,c['bounds'][0]),'right crossing')
    trial('right_critical_nonstrict',bd(2,str(H*H)),'right crossing')
    trial('impossible_positive_K_lower',bd(2,'-1'),'right crossing')
    for key,sign in [('phi_L',1),('psi_L',-1),('psi_H',-1)]:
        def zeros(d,k=key):d[k]['coeff']=[0]*len(d[k]['coeff'])
        def negated(d,k=key):d[k]['coeff']=[-a for a in d[k]['coeff']]
        def baddu(d,k=key,s=sign):d[k]['coeff'][d[k]['d']]-=s*100*d[k]['scale']
        def baddrift(d,k=key,s=sign):d[k]['coeff'][0]+=s*100*d[k]['scale']
        trial(key+'_zero_strict_derivative',zeros,'killing')
        trial(key+'_reversed_kill',negated,'killing')
        trial(key+'_wrong_linear_u',baddu,'killing')
        trial(key+'_wrong_linear_x',baddrift,'generator')
    trial('phi_infeasible_stronger_uniform_drift',bd(0,'319/200'),'generator')
    trial('left_psi_understated_uniform_cap',bd(1,'8/5'),'generator')
    trial('right_psi_understated_uniform_cap',bd(2,'8/5'),'generator')
    trial('left_lower_potential_as_upper',lambda d:d.__setitem__('phi_L',deepcopy(d['psi_L'])),'killing')
    trial('right_upper_potential_as_lower',lambda d:d.__setitem__('psi_H',deepcopy(d['phi_L'])),'killing')
    # Distinct quantitative claims replaced by specific tempting but false formulas.
    wrong={
       'K_lo':c['derived']['rational']['K_hi'],'a_min':'1','r_min':'0','rho_record':str(Q(4,5)),
       'g_record':'9/14','remaining_width':'1/1000','family_ceiling':'9/14',
       'right_a_ceiling':'1','det':'0','gain':'0','g_fixed':c['derived']['rational']['g_record']}
    for key,w in wrong.items():
        trial('incorrect_'+key,lambda d,k=key,v=w:d['derived']['rational'].__setitem__(k,v),'recomputed arithmetic')
    require(len(out)>=22,'negative controls');return out
def main():
    tree=ast.parse(Path(__file__).read_text())
    for n in ast.walk(tree):
        require(not isinstance(n,(ast.Div,ast.Assert)),'AST purity')
        require(not(isinstance(n,ast.Constant) and type(n.value).__name__=='float'),'AST numeric literal')
        require(not(isinstance(n,ast.Name) and n.id=='float'),'AST numeric name')
    c=readj(HERE.joinpath('CERT.json'))
    require(c['schema']=='slice-critical-ivt-v1','schema');sources(c['sources'])
    ans=check(c); controls=neg(c)
    print(json.dumps(dict(status='PASS',**ans,negative_controls=controls,rejected=len(controls),
        ast_counts={'floating_literals':0,'assert_statements':0,'division_nodes':0},sources=c['sources']),sort_keys=True,separators=(',',':')))
if __name__=='__main__':main()
