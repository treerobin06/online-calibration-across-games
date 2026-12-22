#!/usr/bin/env python3
"""U23 exact certificate. P3 finite polynomial/walk routines adapted from the local F3A proof.
Arithmetic is integer/rational. Numeric discovery is deliberately not imported."""
import argparse, ast, hashlib, json, sys
from fractions import Fraction as F
def _zip_strict(*iters):
    seq = [list(x) for x in iters]
    if seq and any(len(x) != len(seq[0]) for x in seq): raise ValueError('length mismatch')
    return zip(*seq)
from itertools import product
from math import comb, factorial
from pathlib import Path
class Invalid(ValueError):
    pass


def check(ok, message):
    if not ok:
        raise Invalid(message)


# Bivariate polynomial in the power basis.
class P:
    def __init__(self, value=0):
        if isinstance(value, dict):
            self.co = {k:v for k,v in value.items() if v}
        elif isinstance(value, P):
            self.co = value.co
        else:
            self.co = {(0, 0):F(value)} if value else {}

    def __add__(self, other):
        co = self.co.copy()
        for k, v in P(other).co.items():
            co[k] = co.get(k, 0) + v
        return P(co)

    __radd__ = __add__

    def __neg__(self):
        return P({k:-v for k,v in self.co.items()})

    def __sub__(self, other):
        return self + (-P(other))

    def __rsub__(self, other):
        return P(other) - self

    def __mul__(self, other):
        out = {}
        terms = P(other).co
        for (i,j), v in self.co.items():
            for (k,l), w in terms.items():
                key = (i+k,j+l)
                out[key] = out.get(key,0) + v*w
        return P(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        check(type(n) is int and n >= 0, "invalid polynomial power")
        out = P(1)
        for _ in range(n):
            out = out*self
        return out

    def deriv(self, axis):
        return P({(i-1+axis,j-axis): (i,j)[axis]*v
                  for (i,j),v in self.co.items() if (i,j)[axis]})

    def deg(self):
        return tuple(max((k[j] for k in self.co),default=0) for j in range(2))

    def value(self, s, t):
        return sum((v*s**i*t**j for (i,j),v in self.co.items()), F(0))


XVAR = P({(1,0):F(1)})
YVAR = P({(0,1):F(1)})


def exp_numerator(sign, c):
    # e^(j*w) w^k is encoded as XVAR^j YVAR^k.
    def moment(j):
        poly = sum((sign**k * F(1,factorial(k))*YVAR**k for k in range(j+1)),P())
        if sign == 1:
            return factorial(j)*(XVAR-poly)
        return (-1)**j * factorial(j)*(XVAR*poly-1)
    a,b,d,h = map(moment,range(4))
    return (1+c)*b*b*h-b*d*d-c*a*d*h


def check_skew(c):
    # After index 48, each negative group is dominated by the positive leading
    # exponential. Falling powers of order <= 5 grow by at most (n+1)/(n-4).
    N = 48
    for sign in (1,-1):
        p = exp_numerator(sign,c)
        check(p.deg() == (3,5), "unexpected exponential degree")
        for n in range(N+1):
            term = sum(v*j**(n-k)*(factorial(n)//factorial(n-k))
                       for (j,k),v in p.co.items() if k<=n)
            check(term == 0 if n < 8 else term > 0, f"truncated exponential {sign}/{n}")
        if sign == 1:
            check(all(k==0 for j,k in p.co if j==3), "leading exponential")
            lead = p.co[3,0]*3**N
            cost = sum(-v*j**(N-k)*(factorial(N)//factorial(N-k))
                       for (j,k),v in p.co.items() if j<=2 and v<0)
            check(lead>cost and 2*(N+1)<3*(N-4), "positive tail")
        else:
            # For n=N+l and j>0 collect coefficients of j^l l^i separately.
            for j in (1,2,3):
                poly = P()
                for (a,k), v in p.co.items():
                    if a == j:
                        fac = P(v*j**(N-k))
                        for b in range(k):
                            fac = fac * (XVAR+N-b)
                        poly = poly + fac
                check(poly.co.get((0,0),0)>0 and min(poly.co.values())>0, "negative tail")
    return N


def moment_polys(theta, c, drift, coefficients):
    # First construct the potential in Y=4x-5 and Z=4u-3.
    d = len(coefficients)-1
    phi = P({(i,j):F(v,10**6) for j,row in enumerate(coefficients)
             for i,v in enumerate(row)})
    def dx(p):
        return (XVAR+5)*p.deriv(0)
    def du(p):
        return (YVAR+3)*p.deriv(1)

    # Power variables are now s and t in the unit square.
    s,t = XVAR,YVAR
    a = 1+s*s
    b = 1-c*s*s
    den = a*a*b
    xn = (1-t)*a*a+t*b*(1+3*s*s+2*s**3)
    un = a*b
    yn = 4*xn-5*den
    zn = 4*un-3*den

    def pull(p):
        return sum((v*(yn**i)*(zn**j)*(den**(d-i-j))
                    for (i,j),v in p.co.items()), P())
    # u=un/den, x=xn/den, v=un/xn. Clear common denominator den*xn.
    h = den*xn
    U,V = un*xn, un*den
    h2 = h*h
    ff = (2+2*theta)*U*h-2*U*U+(F(1,2)-theta)*h2
    gg = (6*U+3*theta*h)*V-F(9,2)*V*V+(F(1,2)-theta)*h2
    j = 3*V+h-4*U
    k = 2*(h-U)
    pu = pull(du(phi))
    test = ((ff-drift*h2)*den**d + pull(dx(phi))*(gg-2*ff)
            + pu*((theta-F(1,2))*h2-ff)
            + F(1,2)*(pull(dx(dx(phi)))*j*j + pull(du(du(phi)))*k*k)
            + pull(dx(du(phi)))*j*k)
    return pu,test


def bernstein(p):
    a,b = p.deg()
    return [[sum((c*F(comb(i,k),comb(a,k))*F(comb(j,l),comb(b,l))
                  for (k,l),c in p.co.items() if k<=i and l<=j),F(0))
             for j in range(b+1)] for i in range(a+1)]


def transpose(mat):
    return list(map(list,zip(*mat)))


def split_rows(mat):
    left,right = [],[]
    for row in mat:
        h = row
        l,r = [],[]
        while h:
            l.append(h[0])
            r.append(h[-1])
            h = [(a+b)/2 for a,b in zip(h,h[1:])]
        left.append(l)
        right.append(r[::-1])
    return left,right


def positive(p,label,max_depth=16):
    def visit(net,depth):
        if min(map(min,net)) > 0:
            return 1,depth
        check(min(net[i][j] for i,j in product((0,-1),repeat=2)) > 0,
              f"{label} corner nonpositive at depth {depth}")
        check(depth<max_depth, f"{label} needs deeper subdivision")
        leaves=0
        level=0
        for part in split_rows(net):
            for cell in split_rows(transpose(part)):
                count,deep = visit(transpose(cell),depth+1)
                leaves += count
                level=max(level,deep)
        return leaves,level
    size,depth=visit(bernstein(p),0)
    return {"degree":list(p.deg()), "leaves":size, "depth":depth}


# Directed logarithm bounds using 2 atanh((x-1)/(x+1)), reduced to [1,2].
def natural_small(x):
    x=F(x)
    check(1<=x<=2, "log argument outside reduced range")
    z=(x-1)/(x+1)
    n=20
    low=sum((2*z**(2*j+1)/(2*j+1) for j in range(n)),F(0))
    return low,low+2*z**(2*n+1)/((2*n+1)*(1-z*z))


def log2_interval(x):
    x=F(x)
    check(x>0, "nonpositive log argument")
    shift=0
    while x<1:
        x*=2
        shift-=1
    while x>2:
        x/=2
        shift+=1
    lo,hi=natural_small(x)
    l2,h2=natural_small(F(2))
    return shift+lo/h2,shift+hi/l2


def floor_bound(x,scale=10**10):
    return F((x*scale)//1,scale)


def ceil_bound(x,scale=10**10):
    return -floor_bound(-x,scale)


def check_rate(goal=None,theta=None,c=None,drift=None,rows=None,precision=10**9):
    check(F(1,2)<theta<1 and F(811,1250)<goal<1, "required strict lower power")
    if rows is None:
        raise Invalid("missing rows")
    z0,g0=rows[0][-2:]
    z1,g1=rows[1][-2:]
    check(z0<z1, "chord order")
    slope=(g1-g0)/(z1-z0)
    intercept=g0-z0*slope
    k0=1/(2+theta**2)
    k1=1/(2*drift)
    check(0<k0<k1<F(1,2),"profile interval")
    points=[]
    for k in (k0,k1):
        a=F(3,2)-theta**2*k
        e=F(3,2)-(theta-F(1,2))*k
        z=(a-1)/e
        check(a>1 and e>1 and z0<=z<=z1,"horizontal visits outside chord")
        gs=slope*z+intercept
        u=a/e-2*gs
        check(u>0 and 1+u>goal*(2+u),"lower power shortfall")
        power=(1+u)/(2+u)
        points.append(dict(k=str(k),z=str(z),power_floor=str(floor_bound(power,precision)),
                           margin_floor=str(floor_bound(power-goal,10**10))))
    return {"vertical":[list(map(str,row[:3])) for row in rows],"endpoints":points}


# Explicit check of the full disclosure filtration. Computation uses integer
# weights with a common denominator, including all unobserved edge coins.
def check_profile(depth=9):
    # R is the positive even gap. Histogram weights count fair lower paths.
    n=0
    def visit(hist,d):
        nonlocal n
        n+=1
        p,l,w,h=(sum(v*i**k for i,v in hist.items()) for k in range(4))
        b=F(p,l)
        u=F(l*l,p*w)
        x=F(h*l,w*w)
        check(0<b<=F(1,2) and F(1,2)<=u<=1 and x>=1, "positive moments")
        check(all(hist.get(i,0)**2>=hist.get(i-2,0)*hist.get(i+2,0)
                  for i in range(2,max(hist)+1,2)), "gap log concavity")
        if d==0:
            return
        for sig in (-1,1):
            child={}
            for i,wt in hist.items():
                for step in (-1,1):
                    g=i+sig-step
                    if g>0:
                        child[g]=child.get(g,0)+wt
            cp,cl,cw,ch=(sum(v*i**k for i,v in child.items()) for k in range(4))
            check(0<=1-F(cp,2*p)<=b, "killing loss")
            check(cl==2*(l+sig*p) and cw==2*(w+2*sig*l+2*p)
                  and ch==2*(h+3*sig*w+6*l+4*sig*p), "gap recurrence")
            visit(child,d-1)
    visit({2:1},depth)
    return n


def check_excursions(limit=8):
    # Direct first-hit probabilities from flipping slopes. The independent
    # comparison below enumerates every fair sign string in (14).
    count=0
    for r in range(1,limit+1):
        cache={}
        def travel(slopes,pos,direction):
            while 0<=pos+direction<=r and slopes[min(pos,pos+direction)]==direction:
                pos+=direction
            if pos==0 or pos==r:
                return F(pos==r)
            key=(slopes,pos)
            if key not in cache:
                check((slopes[pos-1],slopes[pos])==(1,-1), "not at a peak")
                changed=slopes[:pos-1]+(-1,1)+slopes[pos+1:]
                cache[key]=(travel(changed,pos,1)+travel(changed,pos,-1))/2
            return cache[key]
        for a in product((-1,1),repeat=r-1):
            actual=travel((1,)+a,0,1)/2
            survivors=0
            for other in product((-1,1),repeat=r-1):
                gap=0
                for s,t in _zip_strict(a,other):
                    gap+=s-t
                    if gap<0:
                        break
                else:
                    survivors+=1
            check(actual==F(survivors,1<<r), "excursion identity")
            count+=1
    return count


def reject_numeric_token(s):
    raise Invalid("noninteger number in certificate")


def unique_pairs(pairs):
    obj={}
    for key,value in pairs:
        check(key not in obj,"duplicate key "+key)
        obj[key]=value
    return obj


def exact_match(want,got,path="result"):
    check(type(want) is type(got),f"wrong type at {path}")
    if type(want) is dict:
        check(want.keys()==got.keys(),f"wrong fields at {path}")
        for key,value in want.items():
            exact_match(value,got[key],path+"."+key)
    elif type(want) is list:
        check(len(want)==len(got),f"wrong list length at {path}")
        for i,value in enumerate(want):
            exact_match(value,got[i],f"{path}[{i}]")
    else:
        check(type(want) in (int,bool,str) and want==got,f"wrong value at {path}")


def floorlog(x):return floor_bound(log2_interval(x)[0],10**14)
def ceillog(x):return ceil_bound(log2_interval(x)[1],10**14)
def literal_file(name):
    return json.loads(Path(__file__).with_name(name).read_text(),object_pairs_hook=unique_pairs,
                      parse_float=reject_numeric_token,parse_constant=reject_numeric_token)

def statepar(w):
    den,J,wi,jumps=w['ref'];n=len(jumps)-1;t=F(wi,100)
    check(0<t<=F(1,2) and n>=3 and J==max(jumps) and min(jumps)>=0 and 2*(n+J)<den,'state law invalid')
    return n,den,J,t,jumps
def move(i,s,w):
    n,den,J,t,js=statepar(w);j=js[abs(i)];p=i+s*j;v=max(-n,min(n,p))
    alpha=1-F(abs(p-v),1)/(F(den,2)-n)
    check(0<alpha<=1 and alpha*F(v,den)+(1-alpha)*F(s,2)==F(p,den),'activation/return')
    return v,alpha
def check_kernel(w,skip=False,wrong_guard=False):
    n,den,J,t,jumps=statepar(w)
    def rec(d,i):
        if not d:
            return [(F(1,2)+s*F(i,den),s,F(0),F(1),[((),F(0),F(1),F(1,2)+F(i,den),F(1,2)-F(i,den))]) for s in (-1,1)]
        out=[];cl=(1-t)/2
        for a,(m,s,l,r,early) in enumerate(rec(d-1,0)):
            v,A=move(i,s,w)
            if skip:A=F(1)
            L=cl+t*r if s==1 else F(0);R=F(1) if s==1 else cl+t*l;W=R-L
            j=jumps[abs(i)]+int(wrong_guard)
            traces=[((0,)+path,cl+t*x,cl+t*y,g*(F(1,2)+F(j+i,den)),h*(F(1,2)+F(j-i,den))) for path,x,y,g,h in early]
            if A<1:out.append((m*(1-A),s,(L+R)/2,(L+R)/2,traces))
            for m2,s2,l2,r2,later in rec(d-1,v):
                shifted=[((s,a)+path,L+x*W,L+y*W,g,h) for path,x,y,g,h in later]
                out.append((m*A*m2,s2,L+W*l2,L+W*r2,traces+shifted))
        return out
    count=hist=ghosts=0
    for i in range(-n,n+1):
        for d in (1,2,3):
            outcomes=rec(d,i); mass={}; mean=F(0);norm=F(0)
            for p,s,l,r,entries in outcomes:
                norm+=p;mean+=p*s;count+=1;ghosts+=int(l==r)
                for h,(path,a,b,gp,gm) in enumerate(entries):
                    check(0<=a<b<=1,'invalid leaf')
                    k=(path,);z=mass.setdefault(k,[F(0),F(0),F(0),a,b,gp,gm])
                    check(z[3:]==[a,b,gp,gm], 'hidden randomness leaked')
                    z[0]+=p
                    if s==1 and r>=b and all(x[1]>=b for x in entries[h+1:]):z[1]+=p
                    if s==-1 and l<=a and all(x[2]<=a for x in entries[h+1:]):z[2]+=p
            check(norm==1 and mean==2*F(i,den),'return moment')
            hist+=len(mass)
            for m,p1,p2,a,b,g,h in mass.values():check(p1>=m*g and p2>=m*h,'conditional guard')
    check(ghosts>0,'no boundary branches')
    return dict(depths=[1,2,3],trees=count,histories=hist,ghosts=ghosts)
def stationary_rates(w,row):
    n,den,J,t,jumps=statepar(w)
    check(len(row)==2 and len(row[0])==len(row[1])==n+1,'row length')
    qs=[];mat=[[F(0) for _ in range(n+1)] for _ in range(n+1)]
    for i,(iz,io) in enumerate(_zip_strict(*row)):
        z=F(iz,10**6);o=F(io,10**6);u=1-z-o;qs.append((z,o,u))
        check(min(z,o,u)>0 and (i!=0 or o==u),'auxiliary transitions')
        mat[i][0]+=z
        for s,rate in ((1,o),(-1,u)):mat[i][abs(move(i,s,w)[0])]+=rate
    eq=[[mat[i][j]-int(i==j) for i in range(n+1)]+[F(0)] for j in range(n)]
    eq+= [[F(1)]*(n+2)]
    for i in range(n+1):
        r=next((k for k in range(i,n+1) if eq[k][i]),None);check(r is not None,'singular weights')
        eq[i],eq[r]=eq[r],eq[i];v=eq[i][i];eq[i]=[f/v for f in eq[i]]
        for k in range(n+1):
            if k==i:continue
            a=eq[k][i]
            if a:eq[k]=[x-a*y for x,y in _zip_strict(eq[k],eq[i])]
    pi=[r[-1] for r in eq]
    check(min(pi)>=0 and sum(pi)==1 and [sum(pi[i]*mat[i][k] for i in range(n+1)) for k in range(n+1)]==pi,'stationarity')
    c=F(2*J,den);M=(1+2*t*c)/(3-2*t*t)
    for _ in range(3):M=(1+2*t*c+t*t*(M+M*M))/3
    lnlo,lnhi=natural_small(2)
    Fcost=1+t*c/lnlo+M*(-floorlog(1-t)-t/lnhi)
    W=R=S=F(0)
    for i,(z,o,u) in enumerate(qs):
        if not pi[i]:continue
        cost= -z*ceillog(z)
        for side,f in ((1,o),(-1,u)):
            v,alpha=move(i,side,w);cost+=f*floorlog(alpha/(2*f))
        G=(F(1,2)+F(jumps[i],den))**2-F(i,den)**2
        W+=pi[i]*cost;R+=pi[i]*(-z*floorlog(t)+(1-z)*Fcost);S-=pi[i]*z*floorlog(G)/2
    W=floor_bound(W,10**12);R=ceil_bound(R,10**12);S=ceil_bound(S,10**12)
    check(0<S<W<R,'rate signs')
    return W,R,S,W/(R+S),S/(R+S)
def wall(beta=F(64991,100000),b=F(3,50),r=F(1,24)):
    p,q=b.numerator,b.denominator
    check((1+r)**q<2**p,'root multiplier')
    x=F(1,2)*XVAR
    quintic=P(r)+4*x*x-(F(1,2)+x)**5
    cert=positive(quintic,'quintic')
    U=(2*beta-1)/(1-beta);D=U*(5-b)-2*b;E=3-b
    quads=((F(3,2)*D-E/2-2,-D,F(7,2)*D-3*E-4),(E/2,-D/2,F(7,4)*D-F(3,2)*E-2))
    discr=[B*B-4*A*C for A,B,C in quads]
    check(all(row[0]>0 and ds<0 for row,ds in _zip_strict(quads,discr)),'family quadratic')
    return dict(beta_strict_upper=str(beta),q='5/2',b=str(b),r=str(r),quintic=cert,discriminants=list(map(str,discr)))
def wide_wall(beta=F(6497,10000),b=F(81,2000),r=F(711,25000)):
    check((1+r)**b.denominator<2**b.numerator,'wide root multiplier')
    y=XVAR;H=(r+y*y)**2-(1+r)**2*((1+y)*F(1,2))**11
    co={};total=F(0)
    for i in range(11):total+=H.co.get((i,0),0);co[i,0]=total
    quot=P(co);check(not (quot*(1-y)-H).co,'factor identity')
    bern=positive(quot,'discounted row')
    g=F(11,2);D=(2*beta-1)/(1-beta)*(g-b)-2*b;E=g-b-2
    quad=((F(3,2)*D-E/2-2,-D,F(7,2)*D-3*E-4),(E/2,-D/2,F(7,4)*D-F(3,2)*E-2))
    disc=[B*B-4*A*C for A,B,C in quad]
    check(all(row[0]>0 and ds<0 for row,ds in _zip_strict(quad,disc)),'wide family quadratic')
    return dict(beta_strict_upper=str(beta),q='11/4',b=str(b),r=str(r),discounted_row_quotient=bern,discriminants=list(map(str,disc)),scope='return-bias and product directional witness; center free, space covers active flank frequency; P3 peak-walk/ledger transfer only')

def decimal_reduced(fr):
    n,d=fr.numerator,fr.denominator;u=d;c=0
    while (10**c)%d:
        c+=1;check(c<=25,'nonterminating decimal')
    val=n*10**c//d
    return str(val) if c==0 else f"{val//10**c}.{val%10**c:0{c}d}"
def struct(x):return dict(numerator=x.numerator,denominator=x.denominator,decimal=decimal_reduced(x))
def check_static():
    tree=ast.parse(Path(__file__).read_text())
    check(not any(isinstance(n,ast.Assert) or isinstance(n,ast.Constant) and type(n.value) not in (type(None),int,bool,str,bytes) or isinstance(n,ast.Name) and n.id=='float' for n in ast.walk(tree)),'static numeric discipline')
def altered(w,key,fn):
    m=json.loads(json.dumps(w));fn(m[key]);return m
def controls(w,t,d,base,rows):
    badpoly=[[ -x for x in row] for row in w['potential']]
    checks=[
        ('skew','truncated exponential',lambda:check_skew(F(2,5))),
        ('flip potential','monotonicity corner',lambda:positive(moment_polys(t,F(29,100),d,badpoly)[0],'monotonicity')),
        ('inflate drift','drift corner',lambda:positive(moment_polys(t,F(29,100),F(13,10),w['potential'])[1],'drift')),
        ('inflated conditional guard','conditional guard',lambda:check_kernel(w,wrong_guard=True)),
        ('skip missing','return moment',lambda:check_kernel(w,skip=True)),
        ('zero asymmetry','auxiliary transitions',lambda:stationary_rates(w,[w['rows'][0][0],[7]+w['rows'][0][1][1:]])),
        ('jump exceeds cap','state law invalid',lambda:statepar(altered(w,'ref',lambda x:x.__setitem__(1,2)))),
        ('reverse chord','chord order',lambda:check_rate(base,t,0,d,rows[::-1])),
        ('raise tier','lower power shortfall',lambda:check_rate(F(13,20),t,0,d,rows)),
        ('false family floor','family quadratic',lambda:wall(F(6498,10000))),
        ('overspend multiplier','root multiplier',lambda:wall(r=F(1,20))),
        ('invalid quintic','quintic corner',lambda:wall(r=F(1,32))),
        ('stronger wall overclaimed','wide family quadratic',lambda:wide_wall(beta=F(6496,10000))),
        ('undercharged wide row','discounted row corner',lambda:wide_wall(r=F(1,40))),
        ('overspend wide root','wide root multiplier',lambda:wide_wall(r=F(3,100))),
        ('noninteger JSON','noninteger',lambda:json.loads('0.25',parse_float=reject_numeric_token)),
    ]
    rej=[]
    for name,reason,fn in checks:
        try:fn()
        except Invalid as err:
            check(str(err).startswith(reason),f'unexpected failure in {name}: {err}');rej.append(name)
        else:raise Invalid('accepted mutation: '+name)
    return rej
def certificate(w):
    check_static();t=F(w['theta_hundredths'],100);d=F(w['drift_100000'],100000);c=F(29,100)
    check(0<c<F(1,3) and 1-c+2-(1+3*c)-2*c>0 and (1+c)*F(1,2)**2*F(1,4)-F(1,2)*F(1,3)**2-c*F(1,3)*F(1,4)>0,'moment parameter')
    check_skew(c);u,p=moment_polys(t,c,d,w['potential']);pc=[positive(u,'monotonicity'),positive(p,'drift')]
    rows=[stationary_rates(w,row) for row in w['rows']];base=F(649127,10**6)
    rr=check_rate(base,t,None,d,rows,precision=10**10)
    lo=min(F(r['power_floor']) for r in rr['endpoints']);check(lo>base,'strict interior')
    old=[(F(2151619406,10**10),F(10706226151,10**10),F(331305327,10**10)),(F(2231481947,10**10),F(10722196762,10**10),F(346957102,10**10))]
    orows=[(w,r,s,w/(r+s),s/(r+s)) for w,r,s in old]
    cons=F(649115,10**6);o=check_rate(cons,t,None,F(249,200),orows,precision=10**10)
    ab=check_rate(cons,t,None,d,orows,precision=10**10)
    prev=F(6491150905,10**10);check(min(F(r['power_floor']) for r in o['endpoints'])==prev,'P3 rates')
    # s=0 analytically forces u=x=1. This is an evaluation upper bound for P3's unchanged potential.
    oldpoly=[[0,-17220,-10655,2272],[4419,-1383,-2115],[-3136,-12725],[-6906]]
    cp=moment_polys(t,c,F(0),oldpoly)[1].value(F(0),F(0))
    aar={}
    for name,law in literal_file('ablations.json').items():
        z=[stationary_rates(law,row) for row in law['rows']]
        epts=check_rate(F(648800001,10**9),t,None,d,z,precision=10**10)['endpoints']
        aar[name]=struct(min(F(pt['power_floor']) for pt in epts))
    return dict(ablation_certified_liminf_floors=aar,status='PROVED_MODEST_IMPROVEMENT_AND_METHOD_WALL',all_horizon=struct(base),liminf_lower=struct(lo),all_horizon_gain_over_64907=struct(base-F(64907,100000)),all_horizon_gain_over_6488=struct(base-F(811,1250)),all_horizon_gain_over_latest_P3=struct(base-cons),liminf_gain_over_latest_P3=struct(lo-prev),P3=dict(latest_all_horizon=struct(cons),latest_liminf=struct(prev),unchanged_cubic_drift_upper_witness=str(cp),old_drift_headroom_at_most=str(cp-F(249,200)),old_rates=o['endpoints'],new_drift_only=ab['endpoints']),witness=w,rates=rr,finite=dict(bernstein=pc,profile=check_profile(),excursions=check_excursions(),state_law=check_kernel(w)),coarse_wall=wall(),method_wall=wide_wall(),new_tiers={'13/20':False,'131/200':False,'2/3':False},gpu=dict(batch_cells=5940,physical_card=1,device='NVIDIA GeForce RTX 5090',states=49,quantifier='discovery only, never a theorem'),negative_controls=controls(w,t,d,base,rows))
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--result',default=str(Path(__file__).with_name('RESULT.json')));ap.add_argument('--witness',default=str(Path(__file__).with_name('witness.json')));args=ap.parse_args()
    try:
        w=json.loads(Path(args.witness).read_text(),object_pairs_hook=unique_pairs,parse_float=reject_numeric_token,parse_constant=reject_numeric_token)
        result=json.loads(Path(args.result).read_text(),object_pairs_hook=unique_pairs,parse_float=reject_numeric_token,parse_constant=reject_numeric_token)
        expected=certificate(w);exact_match(expected,result)
        print('PASS',expected['status']);print('all horizons',expected['all_horizon'],'liminf',expected['liminf_lower']); print('method wall STRICT',expected['method_wall']['beta_strict_upper'])
        print('NEGATIVE CONTROLS',len(expected['negative_controls']),'/',len(expected['negative_controls']));return 0
    except (ValueError,KeyError,TypeError,OSError,ArithmeticError) as exc:print('FAIL',exc,file=sys.stderr);return 1
if __name__=='__main__':sys.exit(main())
