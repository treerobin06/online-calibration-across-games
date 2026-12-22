"""Exact arithmetic for the non-Gaussian path. All interval endpoints are
dyadic rationals. Unscaled inputs are integers or Fraction values."""
from fractions import Fraction as F
from math import isqrt, factorial
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent

class CertificateError(Exception):
    pass

def check(ok, label):
    if not ok:
        raise CertificateError(label)

def fixed(x):
    x=F(x)
    return x.numerator*ONE//x.denominator

BITS=172
ONE=1<<BITS
def display(x, digits=8):
    n=abs(x)*10**digits//ONE
    a,b=divmod(n,10**digits)
    return ('-' if x<0 else '')+str(a)+'.'+str(b).zfill(digits)

class Dy:
    __slots__=('l','r')
    def __init__(self,l,r):
        self.l=l
        self.r=r
    def __repr__(self):
        return '['+display(self.l,13)+','+display(self.r,13)+']'
    def __add__(x,y):
        if type(y)==int:
            k=y<<BITS
            return Dy(x.l+k,x.r+k)
        return Dy(x.l+y.l,x.r+y.r)
    __radd__=__add__
    def __neg__(x):
        return Dy(-x.r,-x.l)
    def __sub__(x,y):
        if type(y)==int:
            k=y<<BITS
            return Dy(x.l-k,x.r-k)
        return Dy(x.l-y.r,x.r-y.l)
    def __rsub__(x,y):
        return -x+y
    def __mul__(x,y):
        if type(y)==int:
            return Dy(x.l*y,x.r*y) if y>=0 else Dy(x.r*y,x.l*y)
        l,r=x.l,x.r
        v,w=y.l,y.r
        if l>=0 and v>=0:
            return Dy(l*v>>BITS,-(-r*w>>BITS))
        a=l*v;b=l*w;c=r*v;d=r*w
        return Dy(min(a,b,c,d)>>BITS,-(-max(a,b,c,d)>>BITS))
    __rmul__=__mul__
    def inv(x):
        check(x.l*x.r>0,'reciprocal interval')
        return Dy(ONE*ONE//x.r,-((-ONE*ONE)//x.l))
    def __truediv__(x,y):
        if type(y)==int:
            if y<0:return -x/(-y)
            return Dy(x.l//y,-((-x.r)//y))
        return x*y.inv()
    def __rtruediv__(x,y):
        return x.inv()*y
    def __abs__(x):
        if x.l>=0:return x
        if x.r<=0:return -x
        return Dy(0,max(-x.l,x.r))
    def __pow__(x,n):
        check(type(n)==int and n>=0,'integral exponent')
        if n==0:return unit
        if n==1:return x
        p=abs(x)
        z=Dy(p.l*p.l>>BITS,-(-p.r*p.r>>BITS))**(n//2)
        return x*z if n%2 else z
    def sqrt(x):
        check(x.l>=0,'nonnegative square root')
        return Dy(isqrt(x.l<<BITS),isqrt(x.r<<BITS)+1)
    def hull(x,y):
        return Dy(min(x.l,y.l),max(x.r,y.r))
    def widen(x,b):
        return Dy(x.l-b,x.r+b)
    def mid(x):
        return (x.l+x.r)//2

@lru_cache(None)
def I(x):
    if type(x)==int:return Dy(x<<BITS,x<<BITS)
    x=F(x)
    z=x.numerator<<BITS
    return Dy(z//x.denominator,-((-z)//x.denominator))

zero,unit=I(0),I(1)
def narrow(x,low,high,label):
    check(I(low).r<=x.l<=x.r<=I(high).l,label+' '+str(x))

def pi_bounds():
    def atan(m):
        x=sum((F((-1)**k,(2*k+1)*m**(2*k+1)) for k in range(48)),F(0))
        return I(x).hull(I(x+F(1,97*m**97)))
    return 16*atan(5)-4*atan(239)
PI=pi_bounds()

# Interval arithmetic including outward remainders.
def expd(x):
    if x.r!=x.l:return expd(Dy(x.l,x.l)).hull(expd(Dy(x.r,x.r)))
    k=max(0,abs(x.l).bit_length()-BITS+1)
    a=x/(1<<k)
    p=unit
    for i in range(36,0,-1):
        p=1+p*a/i
    p=p.widen(3)
    for _ in range(k):p=p**2
    return p

def atan_series_twice(y):
    z=y**2
    p=unit/111
    for k in range(109,0,-2):
        p=p*z+unit/k
    return (2*y*p).widen(4)

LN2=atan_series_twice(unit/3)
def logd(x):
    check(x.l>0,'positive logarithm')
    def end(n):
        k=n.bit_length()-BITS-1
        a,b=(n,ONE<<k) if k>=0 else (n<<(-k),ONE)
        u=I(a-b)/(a+b)
        return atan_series_twice(u)+k*LN2
    return end(x.l).hull(end(x.r))

def sincosd(x):
    if x.r!=x.l:
        a,b=sincosd(Dy(x.mid(),x.mid()))
        err=(x.r-x.l+1)//2
        return a.widen(err),b.widen(err)
    k=max(0,abs(x.l).bit_length()-BITS+1)
    t=x/(1<<k)
    z=-(t**2)
    a=b=unit
    for i in range(36,0,-2):
        a=1+a*z/(i*(i+1))
        b=1+b*z/(i*(i-1))
    a=(t*a).widen(4);b=b.widen(4)
    for _ in range(k):
        a,b=2*a*b,b**2-a**2
    return a,b

H=I('.44206031590142')
R=sincosd(H*PI)[1]
P=1/(1+R)
S=1-expd((2*H-2)*LN2)
KAPPA=(S/(1-S)).sqrt()

@lru_cache(None)
def kernel_coeffs():
    c=2*H
    a=[]
    for k in range(1,97):
        a.append(c)
        c=c*(k-2*H)/(k+1)
    return a

def kernel(o):
    # Lamperti autospectrum, |omega|<=1.
    check(abs(o).r<=ONE,'frequency for kernel')
    x=o**2
    a=H/(H**2+x)
    coeff=kernel_coeffs()
    for i in range(1,96):
        k=i-H
        a+=coeff[i-1]*k/(k**2+x)
    g=coeff[-1]
    r,s=unit,zero
    for k in range(1,49):
        a+=r*g/(k+2*H)
        r,s=r*(H+k)-s*o,s*(H+k)+r*o
        # Scale both the next numerator and the next denominator.
        r,s=r/(96+k),s/(96+k)
    err=unit
    for k in range(1,49):err=err*(k+2)/(96+k)
    return a.widen((err/95).r)

K0=kernel(zero)
A0=(K0*(1+R)/2).sqrt()
B0=(K0*(1-R)/2).sqrt()

def coshd(x):
    a=expd(x)
    return (a+1/a)/2

def constants():
    for x,lo,hi in [(PI,'3.14159265358979','3.14159265358980'),
                    (R,'.1809','.1811'),(K0,'3.89398','3.89401'),
                    (S,'.53858','.53860'),(KAPPA,'1.08040','1.08041'),
                    (A0**2,'2.2994','2.2995'),(B0**2,'1.5945','1.5946')]:
        narrow(x,lo,hi,'initial constants')
    # Series error checks at the maximum reduced arguments.
    check(2*ONE<2**37*factorial(37),'exponential truncation')
    check(4*ONE<113*3**113,'logarithm truncation')
    return [R,K0,S,A0,B0]

def rulecheck(rows,n):
    d=1<<220
    check(n%2==0 and 2*len(rows)==n,'quadrature size')
    check(all(0<x<d and 0<w<d for x,w in rows),'quadrature signs')
    # Exact scaled moments of T_{2j} under the symmetric rule.
    a=[1]*len(rows)
    q=[2*x*x-d*d for x,w in rows]
    h=q[:]
    scale=d
    for j in range(n):
        k=1-4*j*j
        z=sum(2*w*y for (x,w),y in zip(rows,a))
        check(abs(k*z-scale)*(1<<175)<abs(k)*scale,'Chebyshev moment')
        a,h=h,[2*b*c-(e<<880) for b,c,e in zip(q,h,a)]
        scale<<=440
    return [(I((d-x))/(2*d),I(w)/d) for x,w in rows]+[(I((d+x))/(2*d),I(w)/d) for x,w in rows]

@lru_cache(None)
def rule(n):
    lines=(ROOT/'legendre.cert').read_text(encoding='ascii').splitlines()
    return rulecheck([(x,w) for m,x,w in (map(int,r.split()) for r in lines) if m==n],n)

def quadrature_error(n,r,M):
    # If bounded by M on the Bernstein r-ellipse, use the absolute
    # Chebyshev coefficient bound 2M r^{-j} at degree j.
    r=F(r)
    return I(F(M)*(F(5)*r**(-2*n)+F(1,1<<173))*r/(r-1)).r

def positive_gamma(x):
    narrow(x,'1','3','gamma range')
    term=1/x
    acc=term
    for j in range(1,190):
        term=term*60/(x+j)
        acc+=term
    top=expd(x*logd(I(60))-60)
    return (top*acc).hull(top*(acc+term)+expd(I(-60))*(60*60+120+2))

def Icos(x):
    narrow(x,'.01','1.999','cosine integral')
    return PI/(2*positive_gamma(1+x)*sincosd(PI*x/2)[0])

def wavelets():
    c=PI/(2*Icos(2*H))
    v=expd(2*H*LN2)
    row=c*(2-v)*Icos(1+2*H)/2
    analysis=row+c*KAPPA**2*v*Icos(1+2*H)/2
    j=-Icos(1-2*H)/((3-2*H)*(2-2*H))
    syn=2/c*(2-4/v)*j
    tent=4/(PI*c)*(2-2/v)*Icos(2-2*H)
    for x,cap in [(analysis,I('2.31')**2),(row,I('.351')),(syn,I('1.39')),(tent,I('1.89'))]:
        check(0<x.l<x.r<cap.l,'wavelet norm')
    return [analysis,row,syn,tent]

def spectral_norms():
    # z=tanh u in the two moments of the difference filter.
    j=z=zero
    for t,w in rule(64):
        u=10*t
        q=10*w*expd(-(2+2*H)*logd(coshd(u)))
        j+=q
        z+=2*(u**2)*q
    err=quadrature_error(64,'1.25',4000)+I('0.00000001').r
    narrow(j.widen(err),'.803','.804','angle integral')
    narrow(z.widen(err),'.79','.795','angle moment')
    first=expd(2*H*LN2)/(1+2*H)
    tail=K0-1/H-2*H/(1-H)
    plus=minus=0
    for k in range(2001):
        o=I(k)/1000
        f=o**2
        ka=H/(H**2+f)+2*H*(1-H)/((1-H)**2+f)+tail
        scale=KAPPA**2*ka/4
        r=R/coshd(PI*o)
        if k==2000:
            r=Dy(0,r.r)
            lo=I('-.804')
        else:
            r=r.hull(R/coshd(PI*(o+unit/1000)))
            lo=Dy(max(I('-.804').l,(I('.803')-I('.795')*(o+unit/1000)**2).l),ONE)
        plus=max(plus,(scale*(1+r)*(first-lo)).r)
        minus=max(minus,(scale*(1-r)*(first+I('.804'))).r)
    check(plus<fixed('.248') and minus<fixed('1.68'),'spectral angular norms')
    vals=[F('.351')+F('.248'),F('.351')+F('1.68')]
    r=F('.182')
    check(vals[0]<F('.78')**2 and vals[1]<F('2.032'),'two rows')
    check((1+r)**2*vals[0]+(1-r*r)*vals[1]<4*F('.84')**2,'side projection plus')
    check(sum(vals)<4*F('.84')**2,'side projection minus')
    check((1+r)*F('1.39')<2*F('.91')**2,'side B')
    check(F('2.032')*F('.0259')<F('.153')*F('.78')**2,'anti gap')
    return [display(plus),display(minus)]

def span(a,b):
    return Dy(I(a).l,I(b).r)

# For |omega|<=.04, store (a+i omega b)+omega² (c+i omega d).
FREQ2=Dy(0,I('.0016').r)
class Jet:
    __slots__=('a','b','c','d')
    def __init__(self,a,b=zero,c=zero,d=zero):
        self.a=a
        self.b=b
        self.c=c
        self.d=d
    def __add__(x,y):
        return Jet(x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d)
    def __neg__(x):return Jet(-x.a,-x.b,-x.c,-x.d)
    def __sub__(x,y):
        return Jet(x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d)
    def __mul__(x,y):
        if type(y)!=Jet:return Jet(x.a*y,x.b*y,x.c*y,x.d*y)
        return Jet(x.a*y.a,x.a*y.b+x.b*y.a,
                   x.a*y.c+x.c*(y.a+FREQ2*y.c)-(x.b+FREQ2*x.d)*(y.b+FREQ2*y.d),
                   x.a*y.d+x.d*(y.a+FREQ2*y.c)+x.b*y.c+x.c*(y.b+FREQ2*y.d))
    def first2(x):return (x.b+FREQ2*x.d)**2+FREQ2*x.c**2
    def second2(x):return x.c**2+FREQ2*x.d**2

class Cx:
    __slots__=('a','b')
    def __init__(self,a,b=zero):
        self.a=a
        self.b=b
    def __add__(x,y):return Cx(x.a+y.a,x.b+y.b)
    def __neg__(x):return Cx(-x.a,-x.b)
    def __sub__(x,y):return Cx(x.a-y.a,x.b-y.b)
    def __mul__(x,y):
        if type(y)!=Cx:return Cx(x.a*y,x.b*y)
        return Cx(x.a*y.a-x.b*y.b,x.b*y.a+x.a*y.b)
    def dot(x,y):return x.a*y.a+x.b*y.b

def jr(o):
    return Jet(o)
def even_series(x,y):
    return Jet(x,zero,y)
def linear_factors():
    u=1-H
    j=H*u
    g=H**2+u**2+FREQ2
    y=(H**2+FREQ2)*(u**2+FREQ2)
    i=(1-2*H)/j**2
    return Jet(1/j,i,(1-g/j)/y,-i*g/y)

def reciprocal_ev(x,y):
    return even_series(1/x,-y/(x*(x+FREQ2*y)))

def jet_constants():
    a=I('.04')
    k1=(kernel(a)-K0)/a**2
    k2=-(1/H**3+sum(c/(i-H)**3 for i,c in enumerate(kernel_coeffs(),1)))
    kp=Dy(k2.l-fixed('.000002'),k1.r)
    narrow(kp,'-16.682','-16.56','kernel coefficient')
    val=coshd(PI*a)
    tau=Dy((PI**2/2).l,((val-1)/a**2).r)
    rp=-R*tau/Dy(ONE,val.r)
    k=even_series(K0,kp)
    r=even_series(R,rp)
    def halves(sign,root):
        t=k*(Jet(unit)+r*sign)
        c=t.c/2
        a=c/(root+((t.a+FREQ2*t.c)/2).sqrt())
        return even_series(root,a),reciprocal_ev(root,a)*I('.5')
    a,u=halves(1,A0)
    b,v=halves(-1,B0)
    return (r,a,b,u,v,reciprocal_ev(K0,kp),linear_factors())
JET=jet_constants()

def spatial_data(z):
    def elem(x):
        if not x.l:
            check(x.r<=I("1e-24").r,"endpoint cell")
            y=Dy(0,I("3e-11").r)
            v=Dy(0,I("5e-14").r)
            return None,y,v
        t=logd(x)
        a=expd(t*H)
        return t,a,x/a
    return (elem(1-z),elem(1+z),elem(z))

def jet_power(t):
    l,x,y=t
    if l is None:
        # All moments x^H |log x|^j through j=5 have their maximum
        # in this interval at the right endpoint.
        q=Jet(unit,span(-56,56),span(-1800,1800),span(-35000,35000))
        return q*x,q*y
    r=-(l**2)/2+Dy(0,(FREQ2*l**4/24).r)
    v=-(l**3)/6+FREQ2*l**5*Dy(0,(unit/120).r)
    return Jet(unit,l,r,v)*x,Jet(unit,l,r,v)*y

def frames(xx,fact,scaled):
    r,a,b,m,n,ik,inv=fact
    (u,d),(v,e),(t,g)=xx
    A=d*inv
    B=(e-g*2)*inv
    l=(u*I('.5'),u*(KAPPA/2))
    v=(v*I('.5')-t,v*(-KAPPA/2))
    left=(l[0]+v[0]*r,l[1]+v[1]*r,A*ik)
    right=(v[0]+l[0]*r,v[1]+l[1]*r,B*ik)
    if scaled:
        a=a*(1/A0)
        b=b*(1/B0)
        m=m*(1/A0)
        n=n*(1/B0)
    f0=(((l[0]+v[0])*a,(l[0]-v[0])*b),
        ((l[1]+v[1])*a,(l[1]-v[1])*b),((A+B)*m,(A-B)*n))
    return f0,tuple((x*a,x*b) for x in left),tuple((x*a,-x*b) for x in right)

def jets(data):
    return frames(tuple(jet_power(x) for x in data),JET,True)

@lru_cache(None)
def fourier_nodes(upper,n):
    out=[]
    for v,w in rule(n):
        o=I(upper)*v
        k=kernel(o)
        r=R/coshd(PI*o)
        a=(k*(1+r)/2).sqrt()
        b=(k*(1-r)/2).sqrt()
        den=(H**2+o**2)*((1-H)**2+o**2)
        inv=Cx((H*(1-H)+o**2)/den,o*(1-2*H)/den)
        out.append((o,I(upper)*w/PI,(r,a,b,1/(2*a),1/(2*b),1/k,inv)))
    return out

def covariances(data,upper,n,err):
    out=[[zero]*6 for _ in range(3)]
    inds=((0,0),(0,1),(1,1),(0,2),(1,2),(2,2))
    for o,w,f in fourier_nodes(upper,n):
        xx=[]
        for t,x,y in data:
            if t is None:
                si=co=span(-1,1)
            else:
                si,co=sincosd(t*o)
            q=Cx(co,si)
            xx.append((q*x,q*y))
        for ac,B in zip(out,frames(xx,f,False)):
            for m,(i,j) in enumerate(inds):
                ac[m]+=w*(B[i][0].dot(B[j][0])+B[i][1].dot(B[j][1]))
    return [[x.widen(err) for x in y] for y in out]

def isotropic_bounds():
    # H3, q H3', q² H3''. Use the common factor q at zero.
    for i in range(3000):
        q=Dy(I(i).l//1000,-(-I(i+1).r//1000))
        h=j=k=zero
        for m in range(30,0,-1):
            y=2*unit/factorial(m+2)
            h=y-q*h
            j=m*y-q*j
            k=m*(m-1)*y-q*k
        e=I('1e-13').r
        h=h.widen(e);j=j.widen(e);k=k.widen(e)
        check((q*(h**2)).r<fixed('.099225'),'H small')
        a=6*j+4*k;b=-6*j;d=2*j-8*h
        g=max((a**2+d**2).r,2*(b**2).r)
        check((q**2*Dy(0,g)).r<fixed('69.2224'),'radius Hessian small')
        check((q*Dy(0,g)).r<fixed('5.908'),'Hessian small')
        check((q**2*abs(a)*I('.287')).r<fixed('1.3'),'scale second small')
        check((q**3*Dy(0,max((a**2).r,(b**2).r))*I('1.148')/16).r<fixed('.9025'),'scale slope small')
    for i in range(1,6001):
        lo=F(i-1,18000);hi=F(i,18000)
        x=span(lo,hi)
        e=Dy(0,expd(-I(64)).r) if i<=280 else expd(-1/x)
        # When x≤1/64, e^{-1/x}/x≤64 e^{-64}.
        ex=e/x if i>280 else e*64
        h=1-2*x+2*(1-e)*x**2
        j1=2+2*e-4*(1-e)*x
        a1=-4-8*ex-20*e+24*(1-e)*x
        b1=-6*j1
        d=2*x*j1-8*h
        check((x*h**2).r<fixed('.099225'),'H large')
        g=max(((a1*x)**2+d**2).r,2*((b1*x)**2).r)
        check(g<fixed('69.2224'),'radius Hessian large')
        check((x*Dy(0,g)).r<fixed('5.908'),'Hessian large')
        check((abs(a1)*I('.287')).r<fixed('1.3'),'scale second large')
        check((x*Dy(0,max((a1**2).r,(b1**2).r))*I('1.148')/16).r<fixed('.9025'),'scale slope large')
    check(2*31*30*3**30*10**13<factorial(33),'H series')
    check(I('5.908').r<(16*I('.874')*I('.65')**2).l,'Hessian target')


def upper_mom(C,D,x,y):
    a,b,d,t,u,v=D
    a0,b0,d0,t0,u0,v0=C
    eig=((a0-d0)**2+4*b0**2).sqrt()
    tau=S+I('.05')-(a0+d0+eig)/2
    tr=a+d+eig
    dot=lambda xx,yy:sum(xx[k]*yy[k] for k in range(2))
    xm,wm=x[2],y[2]
    p=x[0]**2+x[1]**2
    r=y[0]**2+y[1]**2
    h=dot(x,y)
    def gu(o):return a*o[0]**2+2*b*o[0]*o[1]+d*o[1]**2
    def vr(o,k):
        return v*k+o[2]**2*tr+4*o[2]*(o[0]*t+o[1]*u)
    X0=v*tr+2*(t**2+u**2)
    Y0=tr**2+2*(a**2+d**2+2*b**2)
    va=(X0,vr(x,p),vr(y,r),xm**2*p,wm**2*r,xm**2*r+wm**2*p+4*xm*wm*h)
    vb=(Y0,2*tr*p+4*gu(x),2*tr*r+4*gu(y),p**2,r**2,2*p*r+4*h**2)
    return [val/(2*tau) for val in va+vb]

def angle_cells(n):
    # Cubic grid with geometrically refined end cells.
    cuts=[F(0)]+[F(1,10**j) for j in range(24,9,-1)]+[F(i**3,2*n**3) for i in range(1,n+1)]
    for x,y in zip(cuts,cuts[1:]):
        check(x<y,'angle partition')
        z=span(x,y)
        yield z,I(y-x)
        yield 1-z,I(y-x)

def matrixcheck(n=560):
    check(quadrature_error(10,10,10000)<fixed('1e-12'),'low covariance error')
    check(quadrature_error(16,3,10000)<fixed('1e-9'),'middle covariance error')
    sums=[[zero]*14 for _ in range(2)]
    mats=[[zero]*15 for _ in range(2)]
    peaks=[[0]*9 for _ in range(2)]
    for z,mass in angle_cells(n):
        data=spatial_data(z)
        op=jets(data)
        c=covariances(data,'.04',10,I('1e-12').r)
        c2=covariances(data,'.20',16,I('1e-9').r)
        for j,frame in enumerate(op):
            side=int(j>0)
            weight=mass/(2 if j else 1)
            C=c2[j]
            D=[u-v for u,v in zip(C,c[j])]
            check(D[5].r>=0,'mid variance')
            D[5]=Dy(max(0,D[5].l),D[5].r)
            x,y=zip(*[[h.a for h in row] for row in frame])
            check(all(abs(h.a).r<6*ONE for row in frame for h in row),'P entry size')
            check(sum(h.b**2 for row in frame for h in row).r<100*ONE,'Q norm')
            vals=upper_mom(C,D,x,y)
            caps=[]
            for Q in (C,c[j]):
                a,b,d,m,o,r=Q
                sc=(a+d+((a-d)**2+4*b**2).sqrt())/2
                caps+=[sc,(m**2+o**2).sqrt()]
                vals.append(m**2+o**2)
            bmax=abs(x[2])*I('1.5')+abs(y[2])*I('.4')
            caps+=[bmax,D[5],((bmax**2+D[5])/(2*(S+I('.05')-caps[0]))).sqrt()*I('.237')]
            caps+=[(x[0]**2+x[1]**2).sqrt(),(y[0]**2+y[1]**2).sqrt()]
            for k,val in enumerate(caps):peaks[side][k]=max(peaks[side][k],val.r)
            for k,val in enumerate(vals):sums[side][k]+=weight*val
            if j:
                ratio=abs(x[2])/(x[0]**2+x[1]**2).sqrt()
            elif z.r==ONE:
                # upper bound on the mean of K(z) on the terminal cell
                ratio=I('1e13')
            else:
                den=KAPPA*data[0][1]*(data[1][1]-data[2][1])
                ratio=((x[1]*y[2]-y[1]*x[2])**2+(x[0]*y[2]-y[0]*x[2])**2).sqrt()/den
            check(ratio.l>=0,'row ratio')
            row=[]
            for method in (lambda f:f.a**2,Jet.first2,Jet.second2):
                row.extend(sum(method(frame[k][l]) for k in inds) for l in (0,1) for inds in [(0,1),(2,)])
            row.extend(ratio*sum(frame[k][l].first2() for k in [0,1]) for l in (0,1))
            row.append(ratio)
            for k,val in enumerate(row):mats[side][k]+=weight*val
    caplist=[['.1515','.252','.032','.053','2.68','.38','.79','1.02','1.18'],
             ['.1515','.19','.032','.04','2.0','.24','.61','.82','.82']]
    normlist=[['.244','.57','1.254','.80','.70','1.50','1','3.60','1.1','1.9','5.4','5.3','1.7','2.4','2.3'],
              ['.30','.34','.30','.34','.4225','1.1025','.4225','1.1025','1.32','2','.50','.87','.8','.8','1.2']]
    reports=[]
    for group in range(2):
        for k,val in enumerate(peaks[group]):
            check(val<fixed(caplist[group][k]),'peak '+str((group,k,display(val))))
        for k,val in enumerate(mats[group]):
            check(val.r<fixed(normlist[group][k]),'integrated frame '+str((group,k,val)))
        z=sums[group]
        check(all(v.l>0 for v in z),'integrated moment signs')
        mcheck=[]
        for k,l in [(0,I('.237')),(6,I('.079'))]:
            mcheck.append((sum(z[k+j]*I(f) for j,f in enumerate(['1','1.374','.027','3.092','.00432','.061']))).sqrt()*l)
        mcheck.extend([z[-2].sqrt(),z[-1].sqrt()])
        caps=[['.268','.069','.125','.025'],['.189','.066','.084','.017']][group]
        for val,k in zip(mcheck,caps):
            check(val.r<fixed(k),'moment '+str(val))
        reports.append([display(t.r) for t in mcheck])
    return reports

def mkbudget():
    d=I
    eps=d('.000004')
    p=d('.847')
    g1=d('.00120');g2=d('.0259')
    AJ=d('.78');AL=d('.84');BJ=d('1.18');BL=d('.91')
    ss=d('.75');c=d('.68')
    high=zero;quad=zero
    for tau,A,B,S2,M,h,c2 in [(1,AJ,BJ,d('2.08'),d('1.10'),d('.125'),1),
                            (2*p,AL,BL,d('1.91'),d('.85'),d('.084'),d('.77'))]:
        high+=tau*(c2*(d('1.39')*(d('.54')*ss**2+S2**2/16)).sqrt()+A*(ss*M+d('2.69')*h))
        quad+=tau*(ss*A*B+c*A**2)
    high=high/g2.sqrt()
    quad=2*quad/g1
    check(quad.l>((1+2*p)*d('1.4')/g2).r,'upper quadratic error')
    return eps,p,g1,AJ,AL,BJ,BL,ss,high,quad

BUDGET=mkbudget()

def budget_interval(x,R):
    eps,p,g1,AJ,AL,BJ,BL,ss,high,quad=BUDGET
    X=x**2
    W=I('.143')+I('3.26')*x
    Sr=I('.0045')+I('3.26')*x
    mp=I('.00396')+I('2.49')*x
    wp=I('.00331')+I('.14')*x
    mp2=mp**2;wp2=wp**2;r2=R**2;st2=Sr**2
    def norm(a,b):return (I(a)*mp2+I(b)*wp2).sqrt()
    dy=norm('.70',1);db=norm('1.50','3.60')
    dyL=I('.65')*norm(1,1);dbL=I('1.05')*norm(1,1)
    e=dy+(I('.244')*r2+I('1.254')*st2).sqrt()
    f=db+(I('.57')*r2+I('.80')*st2).sqrt()
    eL=dyL+(I('.30')*(r2+st2)).sqrt()
    fL=dbL+(I('.34')*(r2+st2)).sqrt()
    u=I('.268')+ss*f+I('.79')*e+I('.003')+I('.66')*I('.125')
    v=I('.069')+ss*e
    uL=I('.189')+ss*fL+I('.61')*eL+I('.003')+I('.66')*I('.084')
    vL=I('.066')+ss*eL
    mid=(AJ*u+BJ*v+2*p*(AL*uL+BL*vL))/g1.sqrt()
    E1=I('.04')*(I('.72')*norm('1.1','5.4')+I('.16')*norm('1.9','5.3')+
            2*p*(I('.55')*norm('1.32','.50')+I('.17')*norm(2,'.87')))
    E2=I('1.9')*(I('1.7')*mp2+I('2.4')*wp2+2*p*I('.8')*(mp2+wp2))
    E2+=ss*(dy*db+2*p*dyL*dbL)+I('.06')*(dy**2+2*p*dyL**2)
    low=I('2.295')*(I('.528')-1680*X-I('.00242')+I('.99')*(I('.01273')-I('.588')*x))-308*x
    L0=I('.021')*low-I('.01195')-I('.035')*W**2-I('.70')*st2+I('.05')*r2-10*(mp2+wp2)-E1-E2
    return (I('.991')-eps*quad)*X+eps*(L0-x*(2*(mid**2+high**2)).sqrt())-33*eps**2

def budget(goal='0.000000030'):
    z=I(goal).r
    stack=[(span(0,'.00633'),span(0,'1.172'))]
    count=0
    worst=ONE
    while stack:
        x,r=stack.pop()
        count+=1
        check(count<200000,'pressure branch count')
        lower=budget_interval(x,r).l
        if lower>z:
            worst=min(worst,lower)
            continue
        check(x.r-x.l+r.r-r.l>100,'pressure margin')
        if (x.r-x.l)*2000>=r.r-r.l:
            stack.append((Dy(x.l,x.mid()),r))
            stack.append((Dy(x.mid(),x.r),r))
        else:
            stack.append((x,Dy(r.l,r.mid())))
            stack.append((x,Dy(r.mid(),r.r)))
    return count,display(worst,16)
