"""Exact rational finite witnesses (integer numerator arithmetic for dense PSD).
The analytic quantifiers in PROOFS.md are not decided by this executable."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from collections import defaultdict
import json,copy
ROOT=Path(__file__).resolve().parent
def need(x,msg):
    if not x:raise ValueError(msg)
def pos(A,Q):
    # A/Q - LL^t/Q^2 is checked strictly diagonally dominant positive.
    n=len(A); L=[[0]*n for _ in A]; off=[0]*n; resid=[0]*n
    shift=max(1,Q*Q//10**8)
    for j in range(n):
        row=L[j]; x=Q*A[j][j]-sum(t*t for t in row[:j])-shift
        need(x>0,'nonpositive Schur numerator')
        s=isqrt(x); need(s>0,'zero pivot');row[j]=s;resid[j]=shift+x-s*s
        for i in range(j+1,n):
            u=L[i]; y=Q*A[i][j]-sum(a*b for a,b in zip(u[:j],row[:j]))
            u[j],rem=divmod(y,s);off[i]+=rem;off[j]+=rem
    need(all(d>e for d,e in zip(resid,off)),'uncertified residual')
def loadmatrix(w,d):
    n=w['n']; m=n-1; v=w['upper'];need(len(v)==m and all(len(row)==m-i for i,row in enumerate(v)),'triangle shape')
    need(all(type(a) is int for row in v for a in row),'integer numerator')
    X=[[v[min(i,j)][abs(j-i)] for j in range(m)] for i in range(m)]
    need(all(X[i][i]>=d for i in range(m)),'unit floor')
    V=max(sum(sum(row[i:j]) for row in X[i:j]) for i in range(m) for j in range(i+1,m+1))
    need(V==w['interval_R2_num'],'untrue interval variance')
    return X
def cutcert(X,d,r):
    need(0<r<1 and d>0,'invalid cut parameter')
    m=len(X)
    for k in range(1,m):
        A=[[x*(r.denominator if (i<k)!=(j<k) else r.numerator) for j,x in enumerate(row)] for i,row in enumerate(X)]
        pos(A,d*r.numerator)
def both(w,d,r):cutcert(loadmatrix(w,d),d,r)
def phase(T,k):
    m=len(T);a=abs(k)
    return sum((F(T[i][i+a],m) for i in range(m-a)),F(0)) if a<m else F(0)
def check_lags(T,stated):
    m=len(T); G=[phase(T,k) for k in range(m+2)]
    need(G==stated,'phase average')
    for a in range(-m-1,m+2):
        for i in range(-2,4):
            x=F(0)
            for shift in range(m):
                j=i+shift;h=j+a
                if j//m==h//m:x+=F(T[j%m][h%m],m)
            need(x==phase(T,a),'direct block-average identity')
def discrete(n):
    states={(0,0,0):F(1)}; r=F(1,5)
    for j in range(n-1):
        ne=defaultdict(F)
        for (s,h,b),mass in states.items():
            for a in (-1,1):
                t=F(1,2)*(1-(r*a*b if j%2 else 0))
                ne[(s+a,max(h,s+a),a)]+=mass*t
        states=ne
    need(sum(states.values())==1,'mass')
    return sum(h*p for (s,h,b),p in states.items()),sum(s*s*p for (s,h,b),p in states.items())
def check_row(row):
    m=row['n']-1; M,V=discrete(m+1)
    need(M==F(row['expected_max']),'max')
    need(V==F(row['terminal_variance'])==m-2*F(1,5)*(m//2),'terminal variance')
    need(M-F(1,2)==F(row['P0']),'initial residual')
def point(r,p):
    for a in range(4):
        for b in range(4):
            # left/right increments as raw signs; highest-probability cell is opposite signs.
            A=[s for k,s in enumerate((-1,1)) if a>>k&1]; B=[s for k,s in enumerate((-1,1)) if b>>k&1]
            J=sum(((1-r*s*t)/4 for s in A for t in B),F(0)); AB=F(len(A)*len(B),4)
            need(J**p.denominator<=AB**p.numerator,'rectangle violation')
def endpoint(h,vals):
    need(0<h<1,'height gap')
    need(vals==(h/2,h/2,h*F(3,10)),'endpoint masses')
def cost_ratio7(h): # [J/(AB)^(6/7)]^7
    a=h/2;j=h*F(3,10); return j**7/(a*a)**6
def rejected(fn):
    try:fn()
    except ValueError:return
    raise RuntimeError('invalid witness accepted')
def rootcheck():
    # Exact brackets: Machin identity and alternating-series remainders.
    def atanB(x,n=24):
        v=sum(((-1)**k*x**(2*k+1)/(2*k+1) for k in range(n)),F(0));u=v+(-1)**n*x**(2*n+1)/(2*n+1)
        return min(u,v),max(u,v)
    a,b=atanB(F(1,5));c,d=atanB(F(1,239));pl,ph=16*a-4*d,16*b-4*c
    def cosB(x):
        t=F(1);v=t
        for k in range(1,15):
            t=-t*x*x/((2*k-1)*(2*k));v+=t
        u=v-t*x*x/(29*30)
        return u,v
    left=F('0.442060315901415');right=F('0.442060315901416')
    need(cosB(ph*left)[0]>left/(2+left) and cosB(pl*right)[1]<right/(2+right),'root bracket')
    need(F('0.590509704658592')<(1+left)/(2+left)<(1+right)/(2+right)<F('0.590509704658594'),'g bracket')
def checkheavy(z,row):
    for k,scale in [('expected_max',F(3,2)),('P0',F(3,2)),('terminal_variance',3)]:
        need(F(z[k])==scale*F(row[k]),'heavy '+k)
    need(z['n']==row['n'],'size')
def main():
    data=json.loads((ROOT/'primal.json').read_text()); curves=json.loads((ROOT/'experiments.json').read_text())
    q=F(data['q']); need(q==F(122103,100000),'wrong q'); r=1-1/q; d=data['den']
    ns=[4,8,16,32,64];need([w['n'] for w in data['matrices']]==ns,'sizes')
    for w in data['matrices']:both(w,d,r)
    print('PSD_EXACT=5 CUT_LMIS_EXACT='+str(sum(n-2 for n in ns)))
    print('MAX_INTERVAL_VARIANCES='+','.join(str(F(w['interval_R2_num'],d)) for w in data['matrices']))
    T=[[4,-1,0],[-1,5,-2],[0,-2,9]]
    G=[F(6),F(-1),F(0),F(0),F(0)];check_lags(T,G)
    rows=curves['discrete'];need([z['n'] for z in rows]==list(range(4,33)),'ng sizes')
    for z in rows:check_row(z)
    heavy=curves['pareto3_shared_scale'];need(len(heavy)==29,'heavy sizes')
    for z,sr in zip(heavy,rows):checkheavy(z,sr)
    def heavy_ratio7(t):
        A=F(1,4*t*t);J=F(3,20*t*t);return J**7/(A*A)**6
    for k in range(15):need(heavy_ratio7(2**(k+1))==2**10*heavy_ratio7(2**k),'heavy endpoint')
    rootcheck()
    point(F(1,5),F(6,7));need(q/(2*q-1)<F(6,7) and r<F(1,5),'comparison gap')
    for k in range(1,16):
        h=F(1,2**k);endpoint(h,(h/2,h/2,h*F(3,10)))
        need(cost_ratio7(h/2)==32*cost_ratio7(h),'endpoint blowup')
    w=data['matrices'][1];bad=[]
    def corrupt(name,path,value):
        z=copy.deepcopy(w)
        if path=='R':z['interval_R2_num']=value
        elif path=='shape':z['upper'][0].pop()
        elif path=='diag':z['upper'][0][0]=value
        elif path=='type':z['upper'][0][1]=value
        bad.append((name,lambda:both(z,d,r)))
    corrupt('interval-undercount','R',w['interval_R2_num']-1)
    corrupt('missing-covariance','shape',0)
    corrupt('collapsed-step','diag',0)
    corrupt('nonrational-input','type','1e8')
    bad.append(('too-small-radius',lambda:cutcert(loadmatrix(w,d),d,F(1,20))))
    # Third matrix has pairwise cross entries below rho but a whole-cut norm above rho.
    for name,X,rr in [('indefinite',[[1,2],[2,1]],F(1,2)),
                      ('rank-one-common',[[1,1],[1,1]],F(1,2)),
                      ('pairwise-only',[[1,0,1,1],[0,1,1,1],[1,1,16,0],[1,1,0,16]],F(1,3)),
                      ('zero-cut-parameter',[[1,0],[0,1]],F(0))]:
        bad.append((name,lambda X=X,rr=rr:cutcert(X,1,rr)))
    for name,k,v in [('no-normalization',0,F(18)),('unbiased-lag-average',1,F(-3,2)),('circular-seam',2,F(-1)),('spurious-long-lag',4,F(1))]:
        a=G[:];a[k]=v;bad.append((name,lambda a=a:check_lags(T,a)))
    for key in ('expected_max','terminal_variance','P0'):
        row=rows[5].copy();row[key]=str(F(row[key])+F(1,16));bad.append(('dimer-'+key,lambda z=row:check_row(z)))
    bad.append(('rectangle-exponent-one',lambda:point(F(1,5),F(1))))
    bad.append(('too-strong-anticorrelation',lambda:point(F(4,5),F(6,7))))
    h=F(1,8)
    bad.append(('missing-joint-atom',lambda:endpoint(h,(h/2,h/2,h/4))))
    wrong=heavy[2].copy();wrong['terminal_variance']=rows[2]['terminal_variance']
    bad.append(('pareto-second-moment',lambda:checkheavy(wrong,rows[2])))
    for name,fn in bad:rejected(fn)
    print('DISCRETE_SIZES=29 PARETO3_SIZES=29 EXACT_RECTANGLES=16 ENDPOINT_SCALES_EACH=15 ROOT_BRACKET=PASS')
    print('NEGATIVE_CONTROLS='+str(len(bad))+' '+','.join(x for x,_ in bad))
    print('RC=0')
if __name__=='__main__':main()
