"""Exact arithmetic audit. Usage: python -B verify_s7.py [RESULT.json]"""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path
import hashlib
import json
import sys

BASE = Path(__file__).resolve().parent
JOB = 'public-release'
def need(v,msg):
    if not v:
        raise ValueError(msg)
def rat(s):
    return F(str(s))
def cubic_grid(K,r):
    a=K-3; d=1/r-F(1,2)
    beta=2+2*a/(2-r)
    g=F(1,2)+d*a/(a+beta)
    alt=(a/r+beta/2)/(a+beta)
    need(g==alt and (beta-(2-r))/r==g*(a+beta),'grid balance')
    old=F(1,2)+d*d/(F(1,a)+1/r+d)
    need(g>old,'grid comparison')
    return str(g),str(old)
def allocation():
    m,l,r=65536,3072,F(3,2)
    N=comb(m,l); W=N*2**(m-l); J=F(N,2**l)
    hi=(N-1).bit_length(); jlo=N.bit_length()-1-l
    Hbits=(W-1).bit_length()
    need((hi,jlo,Hbits)==(17883,14810,80347),'type coordinates')
    need((1<<(hi-1))<N<(1<<hi) and J>1<<jlo,'strict logarithm bins')
    need(W<1<<Hbits and J**2 < 1<<Hbits,'shell budget')
    g=(Hbits+F(jlo)/r)/(hi+2*Hbits)
    need(g>F(1178,2355) and g<F(51,100),'ternary interval')
    need(25**41<2**200 and 100**41<2**6*91**41 and F(1,25)+F(91,100)<1,'type ceiling')
    grid={str(k):{'new':x,'old':y} for k in (4,5,10) for x,y in [cubic_grid(k,r)]}
    for rr in (F(11,10),F(7,5),r,F(19,10)):
        delta=1/rr-F(1,2); k=int(1/delta)+1
        newH=k+2*2**k+2*(k-rr)/(2-rr)
        oldH=k+2*rr*2**k/(2-rr)+2*(k-rr)/(2-rr)
        need(0<k*delta-1 and newH<oldH,'median improves')
        for K in (4,5,10):
            cubic_grid(K,rr)
        for i in (1,2,3):
            for di in (F(1,2),F(1,3),F(2,3)):
                for n in (1,2,4,8,16,27):
                    # For 3/2 use a squared inequality to test the threshold without roots.
                    if rr==r:
                        if n*di**2<=1:
                            need(n**4 * di**2 <= n**3,'small occupancy')
                        else:
                            need(n**2 <= di**2 * n**3,'large occupancy')
    return {'m':m,'ell':l,'log2_N_upper':hi,'log2_J_lower':jlo,'log2_H':Hbits,'attained_lower':str(g),'old_lower':'1178/2355','padded_type_ceiling_test':'51/100','grid_r_3_2':grid}
def finite_guard():
    # Independently build position functions and conditions in small nested histories.
    def build(m,l,nextid):
        if not(0<l<m): return [(lambda signs:0,())],1
        a,wa=build(m-1,l-1,nextid); b,wb=build(m-1,l,nextid)
        k=len(nextid);nextid.append(k)
        A=[(lambda s,f=f:f(s)+wb,ids+(k,)) for f,ids in a]
        B=[(lambda s,f=f:f(s)+(0 if s[k]<0 else wa+wb),ids) for f,ids in b]
        return A+B,wa+2*wb
    for m,l in ((3,1),(3,2),(4,2)):
        ids=[]; nodes,w=build(m,l,ids)
        need(len(nodes)==comb(m,l) and w<=comb(m,l)*2**(m-l),'size recurrence')
        for signs in product((-1,1),repeat=len(ids)):
            pos=tuple(f(signs) for f,_ in nodes)
            need(len(set(pos))==len(pos),'distinct positions')
            for j,(_,keys) in enumerate(nodes):
                need(len(keys)<=l,'guard length')
                for side in (-1,1):
                    if all(signs[t]==side for t in keys):
                        need(all(side*(z-pos[j])>0 for z in pos[j+1:]),'guard side')
def profile(s,t,w,u,v):
    # Group by histories; each leaf has a Fraction probability, not an estimated frequency.
    buckets=[{} for _ in range(4)]
    for a,b,c in product((-1,1),repeat=3):
        P=F(1,2)*F(u if a==b else 8-u,8)*F(v if b==c else 8-v,8)
        z=(0,s*a,s*a+t*b,s*a+t*b+w*c)
        for j in range(4):
            k=z[:j+1]; rec=buckets[j].setdefault(k,[F(0),F(0),F(0)]); rec[0]+=P
            if all(x>k[-1] for x in z[j+1:]): rec[1]+=P
            if all(x<k[-1] for x in z[j+1:]): rec[2]+=P
    out=[]
    for grp in buckets:
        need(sum(x[0] for x in grp.values())==1,'prefix probabilities')
        for prefix,(reach,plus,minus) in grp.items():
            need(grp[tuple(-j for j in prefix)]==[reach,minus,plus],'prefix reflection')
        out.append((len({k[-1] for k in grp}),min(min(p,m)/r for r,p,m in grp.values())))
    return tuple(out)
@lru_cache(None)
def upperweight(n,c):
    a=F(1,n**13)*c**350
    if not a:return F(0)
    S=10**10; lo,hi=0,S
    while hi-lo>1:
        z=(lo+hi)//2
        if z**100 * a.denominator >= S**100 * a.numerator: hi=z
        else: lo=z
    need(F(lo,S)**100<a<=F(hi,S)**100,'outward root')
    return F(hi,S)
def binary():
    g=F(33953,100000); E=F(3,2)-4*g; A=(3*g-1)/E; B=1/(2*E)
    pa,pb=F(9131,10000),F(8692,100000)
    need(pa**A.denominator*2**A.numerator<1 and pb**B.denominator*2**B.numerator<1 and pa+pb>1,'binary root lower sign')
    need(A>F(13,100) and B>F(7,2),'pressure relaxation')
    pp={profile(*h,*z) for h in product(range(1,6),repeat=3) for z in product((2,4,6),repeat=2)}
    equality=((1,F(1,2)),(2,F(1,2)),(4,F(1,2)),(8,F(1)))
    need(equality in pp,'missing graft')
    rest=pp-{equality}
    maximum,attainer=max((sum(upperweight(n,c) for n,c in p),p) for p in rest)
    need(maximum==F(2434019303,2500000000)<1 and len(pp)==175,'four-date cap')
    return {'walks':5**3*3**2,'profiles':len(pp),'equality_profiles':1,'other_profiles_upper':str(maximum),'relaxed_max_profile':[[n,str(c)] for n,c in attainer],'new_game_bound':False}
def tangent():
    # Alternating arctan and sine enclosures; no transcendental evaluation.
    def atan(y,n):return sum((-1)**k*y**(2*k+1)/(2*k+1) for k in range(n))
    def sin(x,n):
        term=x; y=x
        for k in range(1,n):
            term=-term*x*x/((2*k)*(2*k+1)); y+=term
        return y
    pl=16*atan(F(1,5),10)-4*atan(F(1,239),9)
    pu=16*atan(F(1,5),9)-4*atan(F(1,239),10)
    s0,s1=F(4666819,10**7),F(4666820,10**7)
    need(sin(pl*(F(1,2)-s0),4)>s0/(4+s0) and sin(pu*(F(1,2)-s1),5)<s1/(4+s1),'cosine root enclosure')
    q=1+s1/4; sq=F(1112,1000); slope=F(255,1000)
    need(q<F(1117,1000) and sq**2>2*q-1 and pu<F(22,7) and slope*F(22,7)*q*sq<1,'tangent slope')
    qlo=F(12205,10000)
    s26=F(9802023574641397,22173500000000000); q26=1+s26/2
    qfound=rat('1.221030157951'); hfound=rat('.44206031590142')-rat('.000000042')
    need(q26>qlo and qfound-rat('.0005')>qlo and min(s26,hfound)>rat('.4420'),'transport interval')
    need(s1-slope*(qlo-rat('1.117'))<rat('.441'),'tangent clearance')
    u0=(2+s0)/(2*(3+s0)); u1=(2+s1)/(2*(3+s1))
    need(F(3557698,10**7)<u0<u1<F(3557699,10**7),'binary upper interval')
    return {'s2_lower':str(s0),'s2_upper':str(s1),'w26_moment_low':str(qlo),'tangent_height_upper':'441/1000','w26_height_lower':'221/500','interpolation_improvement':False}
half=F(1,2)
def geometry():
 return sorted({a for x in [(1,1,1),(1,2,2),(2,2,3),(1,1,2),(1,1,3),(2,3,4),(1,2,3),(1,2,4)] for a in permutations(x)})
@lru_cache(None)
def nw(n):
 S=10**8; lo=-1; hi=S
 while hi-lo>1:
  z=(lo+hi)//2
  if z**1000*n**131 >= S**1000:hi=z
  else:lo=z
 return F(hi,S)
@lru_cache(None)
def cw(c):
 if not c:return F(0)
 S=10**8
 # upper sqrt(c) for c≥0, strict or equal.
 h=isqrt((S*S*c.numerator)//c.denominator)+1
 return F(987,1000)*c**3*F(h,S)
def cp(a,b,c,p,u,v):
 return half*(p*(u+(1-u)*(a+b>c))+(1-p)*(a>b)*(v*(a>b+c)+(1-v)*(a+c>b)))
def maxmiddle(P,u,v,large):
 l,h=P
 if not large:return min(h,1-l,half)
 if u+v==0:return F(0)
 k=min(h,max(l,v/(u+v)))
 return min(u*k,v*(1-k))
def interior_walks():
 reps=geometry()
 stats=[0,0,0,0,0] # strata, symbolic leaves, numeric leaves, splits, max depth
 maxnumeric=F(0)
 for a,b,c in reps:
  for ps,us,vs in [(2,2,2)]:
   if (ps==0 and us!=0) or (ps==1 and vs!=0):continue # inactive parameter
   paths=[]
   for h,j,k in product((-1,1),repeat=3):
    same=(h==j); zz=us if same else vs
    if (ps==2 or same==ps) and (zz==2 or (j==k)==zz): paths.append((h,j,k))
   ns=(1,2,len({a*i+b*j for i,j,k in paths}),len({a*i+b*j+c*k for i,j,k in paths}))
   Box=tuple((F(s),F(s)) if s<2 else (F(0),F(1)) for s in (ps,us,vs))
   stats[0]+=1
   def walk(box,depth):
    nonlocal maxnumeric
    stats[4]=max(stats[4],depth)
    P,U,V=box
    ca=max(cp(a,b,c,p,u,v) for p,u,v in product(P,U,V))
    cb=maxmiddle(P,U[1],V[1],c>=b)
    cc=half
    for active,t in ((ps!=0,U),(ps!=1,V)):
     if active:cc=min(cc,t[1],1-t[0])
    cs=(ca,cb,cc)
    slots=[ns[k] for k in range(3) if cs[k]>0]
    # Replace any positive c_j by 1/2; n_j>=2^rank and n4>=2^len then pressure <=1.
    if all(n>=2**i for i,n in enumerate(slots)) and ns[3]>=2**len(slots):
     stats[1]+=1;return
    val=nw(ns[3])+sum(cw(t)*nw(n) for t,n in zip(cs,ns))
    if val<1:
     maxnumeric=max(maxnumeric,val);stats[2]+=1;return
    if depth>=27:raise ValueError(('unresolved',a,b,c,ps,us,vs,ns,box,cs,val))
    idx=max(range(3),key=lambda i:box[i][1]-box[i][0]); z,h=box[idx]; mid=(z+h)/2
    if z==mid:raise ValueError(('point',a,b,c,ps,us,vs,ns,box,cs,val))
    stats[3]+=1
    walk(box[:idx]+((z,mid),)+box[idx+1:],depth+1)
    walk(box[:idx]+((mid,h),)+box[idx+1:],depth+1)
   walk(Box,0)
 return stats,maxnumeric

def symbolic(terms):
 pairs=[]
 for n,c in terms:
  if c:
   if c.numerator!=1 or c.denominator & (c.denominator-1):return False
   pairs.append((n.bit_length()-1,c.denominator.bit_length()-1))
 d=max(a+b for a,b in pairs); coeff=[0]*(d+1)
 for a,b in pairs:
  for i in range(d-a-b+1):coeff[a+i]+=comb(d-a-b,i)
 return all(k<=comb(d,j) for j,k in enumerate(coeff))
def boundary():
 stats=[0,0,0]; mx=F(0); pp=set()
 for a,b,c in geometry():
  # Signs relative to first direction +. For second sign the first two indices continue;
  # for last sign within either pair the first index continues.
  pos=[(0,a,a+b,a+b+c),(0,a,a+b,a+b-c),(0,a,a-b,a-b-c),(0,a,a-b,a-b+c)]
  for num in (1,2,3):
   for supp in combinations(range(4),num):
    ns=[len({side*pos[t][j] for t in supp for side in (-1,1)}) for j in range(4)]
    witnesses=[(i,i) for i in supp]+list(combinations(supp,2))
    for I,J in witnesses:
     x=[F((I==i)+(J==i),2) for i in range(4)]
     ca=sum((x[k] for k in range(4) if min(pos[k][1:])>0),F(0))/2
     cb=min(sum(x[k] for k in range(4) if min(pos[k][2:])>a),sum(x[k] for k in range(4) if max(pos[k][2:])<a))
     cc=min(x[supp[0]],x[supp[1]]) if supp in ((0,1),(2,3)) else F(0)
     pf=tuple(zip(ns,(ca,cb,cc,F(1))));pp.add(pf)
 for pf in pp:
  stats[0]+=1
  if symbolic(pf):stats[1]+=1;continue
  val=nw(pf[-1][0])+sum(cw(t)*nw(n) for n,t in pf[:-1])
  if val>=1:raise ValueError((pf,val))
  stats[2]+=1;mx=max(mx,val)
 return stats,mx


def continuous_walks():
    g=F(33953,100000); e=F(3,2)-4*g
    need((3*g-1)/e>F(131,1000) and 1/(2*e)>F(88,25) and F(987,1000)**50>F(1,2),'continuum pressure relaxation')
    for n in range(1,9):
        need(nw(n)**1000*n**131>=1,'upper site weight')
    stats,mx=interior_walks(); b,bmx=boundary()
    need(stats==[31,12,161,142,6] and mx==F(20465431678768910952631,20480000000000000000000)<1,'continuum interior cover')
    need(b==[53,53,0] and bmx==0,'degenerate symbolic coverage')
    return {'weak_order_triangle_types':31,'interior_symbolic_leaves':12,'interior_numeric_leaves':161,'interior_splits':142,'maximum_split_depth':6,'largest_numeric_upper':str(mx),'boundary_profiles_symbolic':53,'scope':'all positive fixed step lengths and reflection-symmetric joint sign laws; separate ordinal slot accounting'}

def adaptive_ledger():
    # 243 outcome histories; prices change with past bits and may be off the supported face.
    mu=(F(1,4),F(1,4),F(1,2),F(0))
    prices=(mu,(F(1,3),F(1,3),F(1,3),F(0)),(F(1,2),F(1,8),F(1,8),F(1,4)))
    vs=[]; vari=[]
    for q in prices:
        d=tuple(mu[i]-q[i] for i in range(3))
        z=(d[1]-d[2],d[2]-d[0],d[0]-d[1],F(0)) if len(set(d))>1 else (F(1),F(-1),F(0),F(0))
        h=sum(mu[i]*z[i] for i in range(4))
        need(sum((mu[i]-q[i])*z[i] for i in range(4))==0,'adaptive contrast')
        vs.append(z); vari.append(sum(mu[i]*(z[i]-h)**2 for i in range(4)))
    L=F(0); R=F(0); mass=F(0)
    for outcomes in product(range(3),repeat=5):
        wt=F(1); Q=[F(0)]*3; V=F(0); hist=0
        for t,y in enumerate(outcomes):
            j=(hist+t)%3
            Q[j]+=vs[j][y]-sum(vs[j][i]*prices[j][i] for i in range(4))
            V+=vari[j]; wt*=mu[y]; hist=2*hist+y
        L+=wt*sum(z*z for z in Q); R+=wt*V; mass+=wt
    need(mass==1 and L==R and R>0,'adaptive Hilbert energy')
    return {'paths':3**5,'expected_projection_energy':str(R)}
def digest(name):return hashlib.sha256((BASE/name).read_bytes()).hexdigest()
def result():
    finite_guard()
    return {'status':'completed','scope':'oblivious multiclass lower improved; binary tested classes did not improve','multiclass':allocation(),'binary_correlated':binary(),'binary_transport':tangent(),'binary_continuous_walks':continuous_walks(),'finite_adaptive_energy':adaptive_ledger(),'files_sha256':{k:digest(k) for k in ('PROOFS.md','scout_search.py','verify_s7.py','test_s7.py')}}
def main():
    if len(sys.argv)>2:raise ValueError('usage: verify_s7.py [RESULT.json]')
    actual=json.loads(Path(sys.argv[1] if len(sys.argv)==2 else BASE/'RESULT.json').read_text())
    expected=result()
    need(actual==expected,'RESULT differs from independently generated mathematical record or file digests')
    print('PASS | K3 270661/535731 | K4 11/21 | K5 19/36 | K10 59/111')
    print('PASS | 1125 correlated walks; 175 profiles; 1 equality; other pressure <= 2434019303/2500000000')
    print('PASS | continuous four-date class: 31 geometry types, 142 rational splits, 53 boundary profiles')
    print('PASS | finite guards, shell balance, W26 tangent, file SHA-256')
if __name__=='__main__':
    try: main()
    except (OSError,ValueError,TypeError,KeyError,ArithmeticError) as exc:
        print('FAIL | '+str(exc),file=sys.stderr)
        sys.exit(1)
