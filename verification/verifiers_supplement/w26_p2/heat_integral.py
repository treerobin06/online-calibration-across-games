"""Signed cubic Gaussian averages, enclosed using integer arithmetic."""
from transport_arithmetic import (I,Dy,F,BITS,ONE,S,P,PI,ROOT,check,fixed,display,
    quadrature_error,logd,expd,rule,sincosd,spatial_data,jets,covariances,
    zero,unit,span)
from functools import lru_cache
from math import factorial
# Fixed-point calculation of the costly cubature. The proof includes
# an a priori bound for every rounding in these loops.
Q=100
D=1<<Q
def center(x):
    check(x.r-x.l<1<<(BITS-86),'cubature input width '+str(x))
    check(abs(x).r < 100*ONE,'cubature input size')
    return x.mid()>>(BITS-Q)
def direction(jet):
    return tuple((u.b,v.b) for u,v in jet)

def cheb(n):
    return [sincosd(PI*(2*i+1)/(2*n))[1] for i in range(n//2)]

def cheb_tables(n,m):
    v=cheb(n);w=cheb(m)
    return [(center(4*x),center(y*5/2)*s) for x in v for y in w for s in (1,-1)]

def heat_forms(T,cp,zwt,count):
    (xm,xw),(ym,yw),(bm,bw)=[(u.a,v.a) for u,v in T]
    (dxm,dxw),(dym,dyw),(dbm,dbw)=direction(T)
    a,e,b,h,k,_=cp
    v=S+I('.05')
    for t,w in rule(count):
        l=t/v
        xx=1-l*b;xy=l*e;yy=1-l*a
        det=xx*yy-xy**2
        xx=xx/det;xy=xy/det;yy=yy/det
        um=xx*xm+xy*ym;uw=xx*xw+xy*yw
        vm=xy*xm+yy*ym;vw=xy*xw+yy*yw
        a1=bm+l*(h*um+k*vm);a2=bw+l*(h*uw+k*vw)
        u=xx*h+xy*k;v0=xy*h+yy*k
        q=yy*b-xx*a
        r=-2*(a*xy+e*yy)
        wt=w*zwt*(1-t)**2/(8*v*det.sqrt())
        check(max(abs(x).r for x in (u,v0,q,r))<ONE,'heat coefficients')
        check(abs(wt).r<fixed('.005'),'heat weight')
        L=[um,uw,vm,vw,a1,a2,u,v0,q,r,wt,l*xm/2,l*xw/2,l*ym/2,l*yw/2]
        for dx,dy,db in [(dxm,dym,dbm),(dxw,dyw,dbw)]:
            x=xx*dx+xy*dy;y=xy*dx+yy*dy
            f=db+l*(h*x+k*y)
            # Re(z g_j g_h) = zr * ur - zi * ui
            L.extend((x,y,f,6*(x*u-y*v0),6*(x*v0+y*u),l*dx,l*dy))
        yield tuple(map(center,L))

def heat_reduce(forms,xs,rs,cs,ds):
    # Every scaled product is rounded toward minus infinity.  Negative
    # exponents use a small-argument Taylor polynomial and 11 squarings.
    for (U,u,V,v,A,a,H,K,q,r,g,X,x,Y,y,
        i1,i2,i3,i4,i5,i6,i7,j1,j2,j3,j4,j5,j6,j7) in forms:
        for b,(m,w) in enumerate(xs):
            cx=(U*m+u*w)>>Q
            cy=(V*m+v*w)>>Q
            bt=(A*m+a*w)>>Q
            sx=(X*m+x*w)>>Q
            sy=(Y*m+y*w)>>Q
            raw=-(cx*sx+cy*sy)>>(Q+11)
            # exp(raw/2^Q), Taylor through degree 13
            t=D
            for j in range(13,0,-1):
                t=D+((t*raw>>Q)//j)
            for _ in range(11):t=t*t>>Q
            weight=t*g>>Q
            xx=cx*cx>>Q;yy=cy*cy>>Q
            cubic=(cx*(xx-3*yy+3*q)-3*cy*r)>>Q
            h1=3*(xx-yy+q);h2=3*((2*cx*cy>>Q)+r)
            val=(bt*cubic-h1*H+h2*K)>>Q
            rs[b]+=weight*val
            d1=(h1*i1-h2*i2)>>Q
            d2=(h1*j1-h2*j2)>>Q
            c1=(cx*i6+cy*i7)>>Q
            c2=(cx*j6+cy*j7)>>Q
            cs[b]+=weight*((i3*cubic+bt*d1-i4*cx+i5*cy-c1*val)>>Q)
            ds[b]+=weight*((j3*cubic+bt*d2-j4*cx+j5*cy-c2*val)>>Q)

def setup_z(index,n,nt):
    a=1/(1+expd(-2*I(index)/n))
    data=spatial_data(a)
    C=covariances(data,'.04',16,quadrature_error(16,10,10000))
    jet=jets(data)
    # spatial averaging includes a factor one half, and the other sign
    # is evaluated by reflection at -w.
    coeff=a*(1-a)/n
    return [row for f,cv,k in zip(jet,C,(1,-P,-P)) for row in heat_forms(f,cv,coeff*k,nt)]

def partial_grid(xs,N,n,nt,show_progress=False):
    rs=[0]*len(xs);cs=rs.copy();ds=rs.copy()
    for index in range(-N,N+1):
        terms=setup_z(index,n,nt)
        heat_reduce(terms,xs,rs,cs,ds)
        if show_progress and index%50==0:
            print('cubic integral',index,flush=True)
    return [(rs[i]+rs[i+1],cs[i]+cs[i+1],ds[i]-ds[i+1]) for i in range(0,len(xs),2)]

# The cubature is split into disjoint subsets. On POSIX the children
# send signed integer totals through unnamed pipes. No temporary files
# or shared-memory objects are used.
import os
from math import comb
def split_sum(count,func,workers):
    workers=max(1,min(count,workers))
    if workers==1 or not hasattr(os,'fork'):
        return func(range(count))
    children=[]
    for k in range(workers):
        rd,wr=os.pipe()
        pid=os.fork()
        if pid==0:
            os.close(rd)
            try:
                y=func(range(k,count,workers))
                z=' '.join(str(v) for v in y).encode('ascii')
                pos=0
                while pos<len(z):
                    pos+=os.write(wr,z[pos:])
                os.close(wr)
            except BaseException as e:
                os.write(2,('integer cubature '+str(e)+'\n').encode())
                os._exit(2)
            os._exit(0)
        os.close(wr)
        children.append((pid,rd))
    out=None
    good=True
    for pid,rd in children:
        u=[]
        while True:
            b=os.read(rd,262144)
            if not b:break
            u.append(b)
        os.close(rd)
        _,status=os.waitpid(pid,0)
        if status!=0:
            good=False
            continue
        y=list(map(int,b''.join(u).split()))
        if out is None:out=y
        else:
            check(len(y)==len(out),'parallel data length')
            out=[v+w for v,w in zip(out,y)]
    check(good and out is not None,'integer cubature failed')
    return out

def grid(n=60,m=50,N=224,step=16,degree=32,workers=24):
    xs=cheb_tables(n,m)
    rule(degree);rule(16)
    def segment(ids):
        rs=[0]*len(xs);cs=rs.copy();ds=rs.copy()
        for index in ids:
            heat_reduce(setup_z(index-N,step,degree),xs,rs,cs,ds)
        return [v for i in range(0,len(xs),2) for v in
                 (rs[i]+rs[i+1],cs[i]+cs[i+1],ds[i]-ds[i+1])]
    total=split_sum(2*N+1,segment,workers)
    check(len(total)*4==n*m*3,'cubature grid')
    return total

@lru_cache(None)
def dct(n,odd):
    data=[]
    for k in range(n):
        if k%2!=int(odd):
            data.append([])
            continue
        data.append([(2 if k else 1)*center(sincosd(PI*(2*i+1)*k/(2*n))[1]) for i in range(n//2)])
    return data

def dct2(g,n,m,idx):
    vals=[g[k] for k in range(idx,len(g),3)]
    check(max(map(abs,vals))<1000*D**2,'node bound')
    A=dct(n,idx==1)
    B=dct(m,idx==2)
    rows=[[sum(p*q for p,q in zip(vals[i*m//2:(i+1)*m//2],b)) for b in B]
          for i in range(n//2)]
    t=[[sum(p*q for p,q in zip(a,col)) for col in zip(*rows)] for a in A]
    return t, D**4*(n//2)*(m//2)

def trim(c,f):
    # Drop tiny coefficients with a checked total uniform error.
    n,m=len(c),len(c[0])
    e=0
    while n>4:
        u=sum(map(abs,c[n-1][:m]))
        if (e+u)*10**9>f:break
        e+=u;n-=1
    while m>4:
        u=sum(abs(row[m-1]) for row in c[:n])
        if (e+u)*10**9>f:break
        e+=u;m-=1
    return [r[:m] for r in c[:n]]

@lru_cache(None)
def basis(n):
    # n! times the Bernstein coefficients of T_i(x) on [0,1].
    u=[1];v=[0,1];lines=[]
    f=factorial(n)
    for _ in range(n+1):
        lines.append([sum(a*comb(j,k)*(f//comb(n,k)) for k,a in enumerate(u) if k<=j)
                      for j in range(n+1)])
        q=[0]+[2*t for t in v]
        for j,x in enumerate(u):q[j]-=x
        u,v=v,q
    return list(zip(*lines))

def bern(c,f):
    n,m=len(c)-1,len(c[0])-1
    rows=[[sum(p*q for p,q in zip(row,b)) for b in basis(m)] for row in c]
    out=[[sum(p*q for p,q in zip(r,col)) for col in zip(*rows)] for r in basis(n)]
    return out,f*factorial(n)*factorial(m)

def halve_column(r):
    n=len(r)-1
    left=[]
    right=[]
    for k in range(n+1):
        left.append(r[0]<<(n-k))
        right.append(r[-1]<<(n-k))
        r=[p+q for p,q in zip(r,r[1:])]
    return left,list(reversed(right))

def halve(table,direction):
    a,f=table
    if direction:a=list(zip(*a))
    g,h=zip(*(halve_column(r) for r in a))
    f<<=len(a[0])-1
    if direction:g,h=list(zip(*g)),list(zip(*h))
    return (g,f),(h,f)

def bern_check(gridvals,n=60,m=50,delta=F(1,10000)):
    polys=[]
    for j in range(3):
        c,f=dct2(gridvals,n,m,j)
        c=trim(c,f)
        a,d=bern(c,f)
        if j==0:
            k,l=len(a)-1,len(a[0])-1
            vals0=[F('.01195')-F('.021')*16*i*(i-1)/(k*(k-1)) for i in range(k+1)]
            vals1=[F('.035')*25*t*(t-1)/(4*l*(l-1)) for t in range(l+1)]
            sc=20000*k*(k-1)*l*(l-1)
            for i in range(k+1):
                for t in range(l+1):
                    q=(vals0[i]+vals1[t])*sc
                    check(q.denominator==1,'Bernstein scaling')
                    a[i][t]=a[i][t]*sc+d*q.numerator
            d*=sc
        polys.append((a,d))
    state=[(F(0),F(4),F(0),F('2.5'),polys)]
    boxes=0
    least=None
    while state:
        a,b,c,d,tables=state.pop()
        boxes+=1
        check(boxes<50000 and b-a+d-c>F(1,10**9),'Bernstein enclosure')
        J,h=tables[0]
        low=F(min(map(min,J)),h)-delta-F('.05')*max(0,b-F('1.5'))**2+F('.70')*max(0,c-F('.4'))**2
        for U,r in tables[1:]:
            high=F(max(max(map(max,U)),-min(map(min,U))),r)+delta
            low-=high**2/40
        if low>0:
            if least is None or least>low:least=low
            continue
        dm=(b-a)>=(d-c)
        u,v=zip(*(halve(z,dm) for z in tables))
        if dm:
            y=(a+b)/2
            state.extend([(a,y,c,d,u),(y,b,c,d,v)])
        else:
            y=(c+d)/2
            state.extend([(a,b,c,y,u),(a,b,y,d,v)])
    return boxes,least.numerator*10**10//least.denominator
