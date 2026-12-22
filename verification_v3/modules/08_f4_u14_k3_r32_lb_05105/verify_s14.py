"""Exact finite certificate component; the analytic arguments are in PROOFS.md."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import ast
import json
import sys

def need(condition, label):
    if not condition:
        raise ValueError(label)

def ratios():
    rows=[]
    r=F(3,2); delta=1/r-F(1,2)
    for a in (1,2,7):
        k=int((1+a/(2-r))/(r*delta))+1
        m=2**k
        A=a+F(k,m); t=F(1,m); b=2+2*(A-t)/(2-r)
        cap=(b/2+(A-t)/r)/(A+b)
        old=F(1,2)+delta*a/(a+2+2*a/(2-r)); attained=(old+cap)/2
        need(cap>attained>old,'mixed grid strict')
        rows.append({'K':a+3,'k':k,'old':str(old),'limit_lower':str(cap),'attained':str(attained),'limit_increment':str(cap-old)})
    return rows

def numeric_cert():
    m,l=65536,6704
    N=comb(m,l); n=N.bit_length()-1; P=N<<(m-l); B=(2*m+2)*P
    k=(8*B+8).bit_length()
    need(2**n<N<2**(n+1) and (2**k)>8*B+8,'space and count enclosure')
    h=3*k; j=3*n-2*l
    need(2*(3*(n+1)-2*l)<=h,'H at least J squared')
    g=F(3*h+2*j,3*(3*(n+1)+2*h))
    need(g>F(51,100)>F(270661,535731),'K3 crossing')
    g1=F(64821,100000)
    c1=2-3*F(561,1000)
    need(F(2,3)/c1==F(2000,951) and F(122,1000)/c1==F(122,317) and 1000**951<233**951*2**2000 and 1000**317<767**317*2**122,'endpoint pressure ceiling')
    c=F(5,3)-3*F(511,1000)
    need(F(4,9)/c==F(4000,1203) and F(11,500)/c==F(66,401) and 10**1203<2**4000 and 10**401<9**401*2**66,'rotated pressure ceiling')
    need(2-3*F(3,5)==2*F(3,5)-1 and F(2,3)>2*F(3,5)-1 and g1>F(3,5),'r1 padded obstruction')
    return {'m':m,'l':l,'floor_log2_N':n,'digit_base_log2':k,'log2_H':h,'log2_J_strict_lower':j,'attained_k3_r32':str(g),'target_k3_r32':'51/100','r32_padded_cap_strict':'511/1000','r1_padded_cap_strict':'561/1000','r1_previous':'64821/100000','r1_new_record':None,'mixed_grid':ratios()}

def scalar_shapes(m,l):
    if l==0 or l==m:
        return 1,[(0,)]
    c,cent=scalar_shapes(m-1,l-1); f,flank=scalar_shapes(m-1,l)
    n=comb(m,l)
    out=[]
    for C,A in product(cent,flank):
        mid=tuple(x+f+n for x in C)
        for high in (False,True):
            off=f+2*n+c if high else 0
            out.append(mid+tuple(x+off for x in A))
    return c+2*f+2*n,out

def vecs(xs,anchor):
    ans=[]
    for t,x in enumerate(xs):
        z=[0,0,0]; z[anchor]=t; z[(anchor+1)%3]=x;z[(anchor+2)%3]=-t-x
        ans.append(tuple(z))
    return tuple(ans)

def guards(boards, floors):
    n=len(boards[0]); counts=defaultdict(lambda:[0,0,0,0]); pairs=0
    for b in boards:
        need(len(set(b))==n,'distinct centers')
        for t,v in enumerate(b):
            need(sum(v)==0,'tangent vector')
            row=counts[b[:t+1]];row[0]+=1
            for i in range(3):
                row[i+1]+=int(all(w[i]>=v[i]+1 for w in b[t+1:]))
            pairs+=3*(n-1-t)
    for row in counts.values():
        for i,floor in enumerate(floors):
            need(F(row[i+1],row[0])>=floor,'conditional positive-coordinate guard')
    return len(boards),len(counts),pairs

def small():
    sums=[0,0,0]; cases=0
    for m in range(2,6):
        for l in range(1,m):
            V,rows=scalar_shapes(m,l); N=comb(m,l)
            need(V<=(2*m+1)*N*(2**(m-l)),'recursive width')
            need(len(rows)==2**(N-1),'iid flank coin count')
            for anchor in range(3):
                floor=[F(1,2**l)]*3;floor[anchor]=F(1)
                v=guards([vecs(row,anchor) for row in rows],floor)
                sums=[x+y for x,y in zip(sums,v)];cases+=1
    V,rows=scalar_shapes(2,1); B=(2*2+2)*(2<<1); base=2**((8*B+8).bit_length())
    def macro(a):
        if a==3:
            return [((0,0,0),)]
        kids=macro(a+1);z=[]
        for row in rows:
            now=vecs(row,a)
            for ch in product(kids,repeat=2):
                z.append(tuple(tuple(base**(2-a)*vv+ww for vv,ww in zip(v,w)) for v,child in zip(now,ch) for w in child))
        return z
    boards=macro(0); macro_stats=guards(boards,[F(1,4)]*3)
    return {'single_cases':cases,'single_realizations':sums[0],'single_prefixes':sums[1],'single_order_checks':sums[2],'macro_realizations':macro_stats[0],'macro_prefixes':macro_stats[1],'macro_order_checks':macro_stats[2]}

def grid_smoke():
    # Finite two-level median experiment: all independent three-coin root/child triples.
    # The outgoing dummy coin after each terminal ordinal is not discarded.
    m=3;W=2**m;T=m*m
    def mids(bits):
        lo,hi=1,W-1
        out=[]
        for bit in bits:
            j=(lo+hi)//2;out.append(j)
            if bit: lo=j+1
            else: hi=j-1
        return out
    qs=records=0
    for bits in product((0,1),repeat=m*(m+1)):
        root=bits[:m];rv=mids(root); subs=[bits[(j+1)*m:(j+2)*m] for j in range(m)]
        time=[W*rv[j]+xx for j in range(m) for xx in mids(subs[j])]
        need(len(set(time))==T,'grid distinct scalar leaves')
        for t,z in enumerate(time):
            i,j=divmod(t,m)
            for side in (0,1):
                if root[i]==side and subs[i][j]==side:
                    need(all((w>z) if side else (w<z) for w in time[t+1:]),'grid side')
                    qs+=1
            records+=1
    need(F(qs,2*records)==F(1,4),'grid exact pooled guard')
    # Projections on a K=4 mixed cell with arbitrary opening off-face direction.
    # For full-support means the deterministic grid factor drops out exactly.
    mu=[F(1,4)]*4; v=[F(1),-F(2),F(0),F(1)]
    grid=[1,0,0,-1];scalar=[0,1,0,-1]
    def dot(x,y):return sum(a*b for a,b in zip(x,y))
    # Construct a nonzero direction orthogonal to the contrast.
    dq=[F(1,100),F(1,100),-F(3,100),F(1,100)]
    need(sum(dq)==sum(v)==dot(v,dq)==dot(v,grid)==0,'grid orthogonality')
    need(dot(v,scalar)!=0,'nontrivial scalar slope')
    for u,s in product(range(-3,4),repeat=2):
        drift=[q+F(u,100)*g+F(s,100)*b for q,g,b in zip(dq,grid,scalar)]
        need(dot(v,drift)==F(s,100)*dot(v,scalar),'grid signed future drift')
    return {'geometry_realizations':2**(m*(m+1)),'ordinal_records':records,'guarded_sides':qs,'projected_drifts':49}

def check_source():
    tree=ast.parse(Path(__file__).read_text())
    need(not any(isinstance(x,ast.Assert) or isinstance(x,ast.Constant) and isinstance(x.value,float) for x in ast.walk(tree)),'nonexact source')
    need(not any(isinstance(x,ast.Call) and isinstance(x.func,ast.Name) and x.func.id in ('float','eval','exec') for x in ast.walk(tree)),'inexact constructor')

if __name__=='__main__':
    check_source()
    record=json.loads(Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('RESULT.json')).read_text())
    need(record['certificate']==numeric_cert(),'certificate differs')
    stats=small();stats['mixed_grid']=grid_smoke();need(record['finite_selftest']==stats,'finite selftest differs')
    need(record['status']=='CERTIFIED_K3_R32_GT_051_AND_STRICT_GRID_NO_R1_RECORD','status differs')
    print('PASS exact certificate:',json.dumps(record['certificate'],sort_keys=True))
    print('PASS exhaustive guards:',json.dumps(stats,sort_keys=True))
