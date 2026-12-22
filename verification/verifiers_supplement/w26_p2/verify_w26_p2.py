#!/usr/bin/env python3
"""Read-only arithmetic and integrity checks for the W26 P2 certificates."""
from fractions import Fraction as F
from math import isqrt, factorial
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
import json
import sys
sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent

class Rejected(Exception):
    pass

def need(ok, field):
    if not ok:
        raise Rejected(field)

def decimals(x, places, upper=False):
    scale = 10 ** places
    n = -((-x.numerator * scale) // x.denominator) if upper else (x.numerator * scale) // x.denominator
    a, b = divmod(abs(n), scale)
    return ('-' if n < 0 else '') + str(a) + '.' + str(b).rjust(places, '0')

def geom(data):
    p, d, t, a, b, g, pieces = (F(data[k]) for k in
        ('p', 'end', 'long', 'diam', 'pack', 'cos', 'pieces'))
    need(0 < p <= 1 and 0 < d < 1 and 0 < t <= 1, 'range')
    need(0 < a < 1 and 0 < b < 1 and 0 < g <= F(1,2), 'geometry')
    diam = 1 / ((1 + a*a)*(1 - a*a/4))
    need(diam < p, 'diametral pair')
    need(a*a+(a+d)**2 < 1, 'far endpoint')
    turn = 4/(1-d)**2/(1+1/(a*a))
    need(turn < p, 'bounded turning')
    need((1-2*g)*b*b >= 1-t*t, 'cosine')
    near = (2-2*g)/t**2 / ((1+b*b)*(1-b*b/4))
    need(near < p,'near pair')
    need(t > b and 4*b*b-t*t < (t-b)**2, 'three pairs')
    need(pieces >= 5 and pieces.denominator == 1 and t<1,'partition')
    return [diam,turn,near]

GEOMETRY = dict(p='4231/5000',end='1/1000',long='999/1000',diam='516/1000',
                pack='54/100',cos='495/1000',pieces='5')

def atan_inv(m):
    a = sum((F((-1)**k,(2*k+1)*m**(2*k+1)) for k in range(32)), F(0))
    return a, a+F(1,65*m**65)

def machin():
    a,b=atan_inv(5)
    c,d=atan_inv(239)
    lo,hi=16*a-4*d,16*b-4*c
    need(3 < lo < hi < F(22,7),'pi')
    return lo,hi

def cos_box(x):
    need(0<x<2,'cosine argument')
    s=sum(((-1)**k*x**(2*k)/factorial(2*k) for k in range(20)),F(0))
    return s,s+x**40/factorial(40)

def g(s):
    return (1+s)/(2+s)

def p_for(q):
    return q/(2*q-1)

def critical(lo,hi):
    pl,ph=machin()
    need(0 < lo < hi < F(1,2),'s domain')
    need(cos_box(lo*ph)[0] > lo/(2+lo),'s lower')
    need(cos_box(hi*pl)[1] < hi/(2+hi),'s upper')
    need(p_for(1+hi/2)>F(GEOMETRY['p']),'power in theorem')
    need(Q0<1+lo/2<1+hi/2<Q1,'Bellman interval')
    need(g(lo)>F('0.5905097'),'benchmark')
    return (g(lo),g(hi))

Q0=F('1.22')
Q1=F('1.221031')
QG=F('1.22103')
LO=F('0.44206031590141')
HI=F('0.44206031590142')
BITS=64
SCALE=1<<96

@lru_cache(None)
def fractional_pow(x,c):
    need(F(0)<=x<=F(1) and 0<c<1, 'power domain')
    if x in (0,1):
        return (x,x)
    a=x.numerator*SCALE//x.denominator
    b=-((-x.numerator*SCALE)//x.denominator)
    p=r=SCALE
    num,den=c.numerator,c.denominator
    for _ in range(BITS):
        a=isqrt(a*SCALE)
        b=isqrt(b*SCALE-1)+1
        num*=2
        if num>=den:
            num-=den
            p=p*a//SCALE
            r=-((-r*b)//SCALE)
    p=p*a//SCALE
    need(0<=p<=r<=SCALE,'positive power enclosure')
    return F(p,SCALE),F(r,SCALE)

def powq(x,q,i):
    return x*fractional_pow(x,q-1)[i]

def phi(x,q,i):
    return powq(x*(1-x),q,i)

def w(x,q,i):
    return x*fractional_pow(x*(1-x),q-1)[i]

def B(x,y,q,i):
    return phi(x,q,i)*powq(y,q,i)+(1-x)*phi(y,q,i)

def rational_interval_B(q, tol):
    @lru_cache(None)
    def values(x,y):
        return B(x,y,q,0), B(x,y,q,1)
    best=F(0)
    arg=None
    stack=[(F(0),F(1),F(0),F(1))]
    upper=F(0)
    boxes=0
    while stack:
        l,r,a,b=stack.pop()
        boxes+=1
        need(boxes<200000,'rectangle cap')
        high=F(0)
        for x in (l,r):
            for y in (a,b):
                v,z=values(x,y)
                if v>best:
                    best=v
                    arg=(x,y)
                high=max(high,z)
        high+=q*((r-l)**2+(b-a)**2)/4
        if high<=best+tol:
            upper=max(upper,high)
            continue
        if r-l>=b-a:
            m=(l+r)/2
            stack.extend([(l,m,a,b),(m,r,a,b)])
        else:
            m=(a+b)/2
            stack.extend([(l,r,a,m),(l,r,m,b)])
    need(best<=upper<=best+tol,'rectangle enclosure')
    return best,upper,arg,boxes

def lowerD(x):
    c=Q0-1
    return 1+c*x+c*(1-c)*x*(1-x)/2

COEFF=dict(l='0.44',b='0.625',d='0.965',stop='0.453',small='0.31',
           high='0.46',tail='0.49',split='0.41',S='0.20357',
           maxphi='0.185',maxw='0.541')

@lru_cache(None)
def calc_grid(l,b):
    count=200
    x=[F(i,count) for i in range(count+1)]
    need(l in x and b in x,'grid coverage')
    p=[phi(t,Q0,1) for t in x]
    a=[powq(t,Q0,1) for t in x]
    y=[1-t for t in x]
    f=[max(p[i]*a[j]+y[i]*p[j] for j in range(count+1)) for i in range(count+1)]
    e=Q0/(4*count*count)
    ids=[i for i,t in enumerate(x) if l<=t<=b]
    corner=max(y[i]*f[j]+p[i]*a[j] for j in ids for i in range(count+1))
    return max(f)+2*e,corner+3*e,[(f[j]+2*e,a[j]) for j in ids]

def bellman(data):
    l,b,d,stop,small,high,tail,split,S,maxphi,maxw=(F(data[k]) for k in COEFF)
    need(0<l<b<d<1 and b<F('.70') and d>F('.80'),'segments')
    need(0<small<split<stop<=high<tail<1,'support order')
    need(B(F('.3468'),F('.658'),Q1,0)>S,'witness')
    need(phi(F(1,2),Q0,1)<maxphi,'phi cap')
    peak=p_for(Q0)
    need(w(peak,Q0,1)<maxw,'w cap')
    need(min(w(l,Q1,0),w(d,Q1,0))>small,'middle support')
    need(min(w(b,Q1,0),w(d,Q1,0))>stop,'outward support')
    need(d>peak and w(d,Q0,1)<high,'tail support')
    for i in range(100):
        x=F(i,100)
        arg=min(max(peak,x),x+F(1,100))
        need(w(arg,Q0,1)<stop*lowerD(x),'global stop')
    need(split*lowerD(d)>tail,'tail linear')
    need(maxw*powq(l,Q0,1)<S,'small t')
    need(maxphi+tail*(1-d)<S,'large t')
    need(phi(F('.8'),Q1,0)+split*powq(F('.8'),Q1,0)>split,'split competitor')
    upper,three,middle=calc_grid(l,b)
    need(three<S,'three-step')
    v=phi(F('.7'),Q1,0)+small*powq(F('.7'),Q1,0)
    need(max(upper+small*powq(l,Q0,1),max(z+small*y for z,y in middle))<v,'strip support')
    return upper,three,v


def check8(rows, tolerance=10):
    unit=10**9
    money=[k*10**6 for k in (0,25,90,185,310,445,540)]
    n=7**5
    cert={}
    for line in rows.splitlines():
        key,val,maskl,maskr=map(int,line.split())
        need(0<=key<3*n and key not in cert and 0<=val<=5*unit,'grid row')
        need(0<maskl<128 and 0<maskr<128 and maskl%2 and maskr%2,'grid masks')
        cert[key]=(val,maskl,maskr)
    need(len(cert)==36049 and all(k*n in cert for k in range(3)), 'grid size')
    def branches(state,idx,sign,mask):
        js=range(idx) if sign<0 else range(idx+1,6)
        # The child keeps exactly the bills compatible with its letter.
        leaf=sum(money[state[k]] for k in range(6) if (k-idx)*sign<0)
        lines=[]
        for r,W in enumerate(money):
            if not mask & (1<<r):continue
            price=leaf+W
            for j in js:
                s=list(state)
                for k in range(min(idx,j),max(idx,j)+1):s[k]=0
                s[idx]=r
                del s[j]
                if j>=3:s.reverse()
                code=sum(t*7**k for k,t in enumerate(s))+min(j,5-j)*n
                need(code in cert,'missing child')
                price=max(price,cert[code][0])
            while len(lines)>1:
                x,v=lines[-2]
                y,z=lines[-1]
                if (z-v)*(W-y)<(price-z)*(y-x):break
                lines.pop()
            lines.append((W,price))
        # Each point has rational coordinates x=num/den and an upper
        # bound for continuation value in units of 10^(-9), rounded up.
        vertices=[]
        for k,(x,v) in enumerate(lines):
            if k+1==len(lines):
                num=den=1
            else:
                y,z=lines[k+1]
                num=z-v;den=y-x
            if num<=0:continue
            if num>=den:num=den=1
            vertices.append((num,den,v-x*num//den))
            if num==den:break
        return lines[0][1],vertices
    shift=1<<40
    scale=(unit*shift)**50
    @lru_cache(maxsize=65536)
    def stationary(A,d,x,y):
        # Check ((x/y) t(1-t))^(61/50) <= (A+dt)/unit on [0,1/2].
        if d==0:lo=hi=shift//2
        else:
            b=122*A-11*d
            disc=b*b+4*72*d*61*A
            lo=(isqrt(disc*shift**2)-b*shift)//(144*d)
            hi=min(shift//2,lo+1)
        need(0<=lo<=hi<=shift//2,'root enclosure')
        return ((x*hi*(shift-hi))**61*scale <=
                (A*shift+d*lo)**50*(y*shift*shift)**61)
    tests=0
    for key,(score,l,r) in cert.items():
        i,z=divmod(key,n)
        s=[z//(7**k)%7 for k in range(5)]
        s.insert(i,0)
        need(score>=sum(money[k] for k in s),'terminal domination')
        left,L=branches(s,i,-1,l)
        right,R=branches(s,i,1,r)
        need(score>=max(left,right),'free erasure')
        for a,b,u in L:
            for c,d,v in R:
                tests+=1
                A=score-max(u,v)+tolerance
                e=abs(u-v)
                x=a*c;y=b*d
                if 1000*y*A>=185*x*unit or 1000*y*(A+e)>=541*x*unit:continue
                need(A>0 and stationary(A,e,x,y),'Bellman grid '+str(key))
    need(sum(l.bit_count()*r.bit_count() for _,l,r in cert.values())==652448,'all grid assignments')
    need(tests==545813,'positive vertex count')
    cap=max(cert[j*n][0] for j in range(3))
    return cap,tests,stationary.cache_info().misses

def tree8(raw,q):
    profiles=[]
    used=[]
    for line in raw.splitlines():
        i,l,r,P=map(int,line.split())
        need(1<=i<=8, 'letter')
        if (l,r)==(-1,-1):
            need(P==0,'leaf')
            x=[F(i>k) for k in range(9)]
            y=[F(i<k) for k in range(9)]
            z=F(1)
        else:
            need(0<=l<r<len(profiles) and 0<P<10**8,'tree nodes')
            used += [l,r]
            a=F(P,10**8)
            X,Y,Z=profiles[l]
            W,V,U=profiles[r]
            x=[a*g+(1-a)*h for g,h in zip(X,W)]
            y=[a*g+(1-a)*h for g,h in zip(Y,V)]
            z=a*Z+(1-a)*U+powq(x[i]*y[i],q,0)
            for k in range(9):
                if k>=i:x[k]=F(0)
                if k<=i:y[k]=F(0)
        profiles.append((x,y,z))
    need(len(profiles)>0 and sorted(used)==list(range(len(profiles)-1)), 'tree structure')
    return profiles[-1][-1]

import transport_arithmetic as ta
import heat_integral as hi
import large_sector as ls
import proof_constants as pc

PRIMARY=('PROOFS.md','RESULT.json','REPORT.md','verify_w26_p2.py',
         'proof_constants.py','transport_arithmetic.py','heat_integral.py','large_sector.py',
         'legendre.cert','primal8.cert','dual8.cert','heat_sums.cert','sector_sums.cert')

def read(name):
    return (ROOT/name).read_text(encoding='ascii')

def digest(data):
    return sha256(data).hexdigest()

def manifest(raw):
    names=set()
    for line in raw.splitlines():
        z,name=line.split('  ',1)
        f=ROOT/name
        need(not Path(name).is_absolute() and '..' not in Path(name).parts and
             f.resolve().is_relative_to(ROOT) and not f.is_symlink() and name not in names,'local path')
        need(len(z)==64 and f.is_file() and digest(f.read_bytes())==z,'manifest '+name)
        names.add(name)
    need(set(PRIMARY)<=names,'manifest coverage')
    return len(names)

def integer_copy(s):
    return [int(x) for x in s.split()]

def same(actual,copy,tag):
    need(actual==copy,tag+' mismatch')

def primal_value(raw,q,goal):
    z=tree8(raw,q)
    need(z>=F(goal),'tree lower score')
    return decimals(z,17)

def dual_value(raw):
    cap,t,k=check8(raw)
    need(cap<=437615354,'root cap')
    need(F(1,10**8)**36<=F(19,10**6)**61,'grid surplus exponent')
    need(1+F(cap,10**9)+7*F(19,10**6)/2<=F('1.437681854'),'global upper')
    return cap,t,k

def read_result(raw):
    def forbidden(value):
        raise Rejected('non-rational JSON number')
    def pairs(seq):
        d={}
        for k,v in seq:
            need(k not in d,'duplicate result key')
            d[k]=v
        return d
    return json.loads(raw,parse_float=forbidden,parse_constant=forbidden,object_pairs_hook=pairs)

def fields(result,count,s,upper,benchmark):
    need(result['verdict']=='STRICT_IMPROVEMENT' and result['beats_gG'] is True,'verdict')
    need(result['new_s_upper_fraction']==str(s),'word exponent')
    need(result['new_g_upper_fraction']==str(upper),'binary fraction')
    y=result['new_g_upper_decimal']
    need(y==decimals(upper,24,True) and upper<=F(y)<F('.5905097')<benchmark,'decimal upper')
    need(result['method_summary'] and result['negative_controls_passed']==count>=15,'summary')
    need(result['parameters']==pc.PARAMS,'parameters')

def rejected(name,fn,*args):
    try:
        fn(*args)
    except (Rejected,ta.CertificateError):
        return name
    raise Rejected('negative control accepted '+name)

def controls(raw8,tree,grid,sectors,result,s,upper,benchmark):
    tests=[]
    def test(name,fn,*args):
        tests.append(rejected(name,fn,*args))
    for k,v in [('p','.84'),('diam','.49'),('pack','.51'),('cos','.49'),('pieces','4')]:
        test('geometry '+k,geom,dict(GEOMETRY,**{k:v}))
    test('benchmark below',critical,F('.44201'),F('.44202'))
    test('benchmark above',critical,F('.4421'),F('.4422'))
    for k,v in [('maxw','.52'),('maxphi','.18'),('S','.21'),('small','.39')]:
        test('Bellman '+k,bellman,dict(COEFF,**{k:v}))
    test('fake tree leaf',tree8,tree.replace('1 -1 -1 0','1 -1 -1 1',1),Q0)
    test('fake lower score',primal_value,tree,Q0,'1.43')
    test('dual grid loses zero',dual_value,raw8.replace('0 437615354 1 127','0 437615354 2 127',1))
    test('dual grid lowered root',dual_value,raw8.replace('0 437615354 1 127','0 1000000 1 127',1))
    test('singular reciprocal',ta.Dy(-1,1).inv)
    test('missing quadrature weight',ta.rulecheck,[(a,b) for n,a,b in
         (map(int,l.split()) for l in read('legendre.cert').splitlines()) if n==10][1:],10)
    rules=[(x,y) for n,x,y in (map(int,l.split()) for l in read('legendre.cert').splitlines()) if n==10]
    x,y=rules[0]
    test('perturbed quadrature node',ta.rulecheck,[(x+(1<<100),y)]+rules[1:],10)
    for k,v in [('H','.442'),('q','1.2209'),('eta','.000000031'),('tau','.001'),
                ('xi','4.4e-8'),('low','.212'),('high','.2171'),('step','.015'),
                ('loss','1e-12'),('pressure','3.1e-8')]:
        test('insertion '+k,pc.conclusion,dict(pc.PARAMS,**{k:v}))
    test('compact corruption',same,grid,[grid[0]+1]+grid[1:],'heat')
    test('sector corruption',same,sectors,sectors[:-1]+[sectors[-1]-1],'sector')
    test('no heat payoff',hi.bern_check,[0]*len(grid))
    test('no exterior payoff',ls.sector_check,[0]*len(sectors))
    test('insufficient scale extent',ls.sector_check,sectors,2048,48,18)
    test('compact uncertainty',hi.bern_check,grid,60,50,F('.02'))
    forged=dict(result,new_g_upper_fraction='59/100')
    test('overclaim fraction',fields,forged,result['negative_controls_passed'],s,upper,benchmark)
    forged=dict(result,new_g_upper_decimal=decimals(upper,24,False))
    test('rounding down',fields,forged,result['negative_controls_passed'],s,upper,benchmark)
    need(len(set(tests))==len(tests)>=15,'independent controls')
    return tests

def finite():
    print('geometry', [decimals(z,12,True) for z in geom(GEOMETRY)])
    benchmark=critical(LO,HI)
    print('benchmark', [decimals(z,16,i) for i,z in enumerate(benchmark)])
    print('Bellman supports', [decimals(z,12,True) for z in bellman(COEFF)])
    for q,left,right in [(Q0,'1.20393435350690','1.20393435350699'),
                         (QG,'1.20357973883180','1.20357973883189')]:
        a,b,arg,k=rational_interval_B(q,F(1,10**13))
        need(F(left)<=1+a<=1+b<=F(right),'four-letter bounds')
        print('M(4)',q,decimals(1+a,14),decimals(1+b,14,True),'boxes',k)
    raw8,tree=read('dual8.cert'),read('primal8.cert')
    for q,goal in [(Q0,'1.42991617195902'),(QG,'1.42914744854616')]:
        print('M(8)',q,primal_value(tree,q,goal),'1.437681854')
    print('eight-letter cap, vertices, distinct branch tests',*dual_value(raw8),flush=True)
    return benchmark[0],raw8,tree

def transport():
    ta.constants()
    print('squared wavelet norms',ta.wavelets())
    print('angular bounds',ta.spectral_norms())
    ta.isotropic_bounds()
    pc.wc()
    pc.bands()
    pc.integration()
    pc.sector()
    print('Gaussian moment and mixed covariance checks',ta.matrixcheck(),flush=True)
    grid=hi.grid()
    same(grid,integer_copy(read('heat_sums.cert')),'compact recomputation')
    boxes,low=hi.bern_check(grid)
    need(low>4443000 and boxes==57,'compact Bernstein margin')
    print('compact boxes',boxes,'lower units of 1e-10',low,flush=True)
    sectors=ls.sector_sums()
    same(sectors,integer_copy(read('sector_sums.cert')),'exterior recomputation')
    boxes,lower,arg=ls.sector_check(sectors)
    need(boxes==1680 and F(lower)>F('.00657'),'sector margin')
    print('exterior boxes',boxes,'lower',lower,'cell',*arg[:3])
    boxes,b=ta.budget(pc.PARAMS['pressure'])
    need(boxes==1005 and F(b)>F('.0000000300012'),'pressure')
    print('pressure boxes',boxes,'lower',b)
    return grid,sectors

def main():
    result=read_result(read('RESULT.json'))
    benchmark,raw8,tree=finite()
    grid,sectors=transport()
    z,s,upper=pc.conclusion()
    tests=controls(raw8,tree,grid,sectors,result,s,upper,benchmark)
    fields(result,len(tests),s,upper,benchmark)
    print('negative controls',len(tests),'rejected')
    print('manifest entries',manifest(read('SHA256SUMS')))
    print('interpolation',z,'s upper',s)
    print('g upper',upper,decimals(upper,24,True))
    print('PASS  STRICT_IMPROVEMENT')

if __name__=='__main__':
    try:
        main()
    except (Rejected,ta.CertificateError,ValueError,KeyError,OSError) as err:
        print('REJECT',str(err),file=sys.stderr)
        sys.exit(1)
