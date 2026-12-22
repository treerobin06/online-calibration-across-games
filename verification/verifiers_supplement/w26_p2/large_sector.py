"""Verification in the two unbounded sectors by rescaling to a square."""
from transport_arithmetic import (I,F,PI,Dy,LN2,H,jets,spatial_data,display,BITS,ONE,
    zero,unit,check,expd,fixed)
from heat_integral import center,split_sum

def mat(z):
    if z.l>0 and z.r<ONE:
        return jets(spatial_data(z))
    # Only degrees 0 and 1 are used here.
    y=list(spatial_data(Dy(z.r,z.r) if z.l==0 else Dy(z.l,z.l)))
    k=2 if z.l==0 else 0
    t,a,b=y[k]
    u=Dy(0,a.r);v=Dy(0,b.r)
    y=list(spatial_data(Dy(max(1,z.l),min(ONE-1,z.r))))
    for j in range(3):
        if j!=k:
            val=I(1) if z.l==0 or j==2 else I(2)
            root=unit if val.l==ONE else expd(LN2*H)
            log=zero if val.l==ONE else LN2
            y[j]=tuple(q.hull(r) for q,r in zip(y[j],(log,root,val/root)))
    y[k]=(t,u,v)
    return jets(y)

def variation(X,Y,is_side):
    x=[[u.a for u in row] for row in X];dx=[[u.b for u in row] for row in X]
    y=[[u.a for u in row] for row in Y];dy=[[u.b for u in row] for row in Y]
    def minus(a,b):return [[t-u for t,u in zip(r,q)] for r,q in zip(a,b)]
    def norm(A):
        return (sum((abs(row[0])+abs(row[1]))**2 for row in A[:2])).sqrt(),abs(A[2][0])+abs(A[2][1])
    def fn(A):
        return sum(r**2 for row in A[:2] for r in row).sqrt(),sum(r**2 for r in A[2]).sqrt()
    if is_side:
        k=abs(y[2][0])/(y[0][0]**2+y[1][0]**2).sqrt()
    else:
        l,r,b=y
        k=((r[1]*b[0]-r[0]*b[1])**2+(l[1]*b[0]-l[0]*b[1])**2).sqrt()/abs(l[0]*r[1]-l[1]*r[0])
    a,_=norm(x)
    _,b=norm(y)
    e,f=norm(minus(x,y))
    ca,_=fn(dx)
    ka,kb=fn(dy)
    da,db=fn(minus(dx,dy))
    return ((f*a+3*b*e)/4,
            (db*a+3*kb*e+3*f*ca+3*b*da+15*ka*k*e)/4)

def unpack_frames(m):
    y=[]
    for z in m:
        y.append(tuple(center(t.a) for row in z for t in row)+tuple(center(t.b) for row in z for t in row))
    return y

def stencils(n,indices):
    v=w=zero
    data=[]
    for i in indices:
        x=Dy(I(i).l//n,-(-I(i+1).r//n))
        y=I(2*i+1)/(2*n)
        zz=mat(x)
        yy=mat(y)
        for j,(a,b) in enumerate(zip(zz,yy)):
            q,r=variation(a,b,j>0)
            t=I('.847') if j else unit
            v+=t*q/n
            w+=t*r/n
        data.append(unpack_frames(yy))
    return v.r,w.r,data

from heat_integral import Q,D
from transport_arithmetic import P,span
def eval_flat(data,step,count):
    # Scores are in units of D^2, with the averaging over z undone.
    vals=[]
    one=D
    for orientation in (0,1):
        for i in range(step+1):
            for j in range(count+1):
                if orientation==0 and i*8<5*step and j*4>step:
                    vals.extend((0,0,0));continue
                m,w=(one,one*i//step) if orientation==0 else (one*i//step,one)
                t2=(1146*j*j*one)//(1000*step*step)
                js=gs=hs=0
                for seq in data:
                    for idx,(ax,ay,bx,by,cx,cy,f1,f2,k1,k2,r1,r2) in enumerate(seq):
                        for sign in (1,-1):
                            x=(ax*m+sign*ay*w)>>Q
                            y=(bx*m+sign*by*w)>>Q
                            b=(cx*m+sign*cy*w)>>Q
                            xx=x*x>>Q;yy=y*y>>Q;z=xx+yy
                            if z<(one>>36):
                                check(max(abs(x),abs(y),abs(b))<one>>36,'small harmonic radius')
                                continue
                            xy=x*y>>Q
                            if not t2:
                                h=l=one
                            else:
                                a=(z<<Q)//t2
                                if a<one>>4:
                                    # Taylor expansion H=sum (-1)^{k-1} 2q^k/(k+2)!
                                    # L=H+2qH'
                                    h=L=0
                                    for kk in range(12,0,-1):
                                        p0=TS[kk]
                                        h=((p0-h)*a)>>Q
                                        L=(((2*kk+1)*p0-L)*a)>>Q
                                    l=L
                                else:
                                    v=(one<<Q)//a
                                    e=0
                                    if a<64*one:
                                        t=-a>>11
                                        e=one
                                        for kk in range(12,0,-1):
                                            e=one+((e*t>>Q)//kk)
                                        for _ in range(11):e=e*e>>Q
                                    vv=((one-e)*v>>Q)*v>>Q
                                    h=one-2*v+2*vv
                                    l=one+2*v+4*(e*v>>Q)-6*vv
                            re=x*(xx-3*yy)>>Q
                            im=y*(3*xx-yy)>>Q
                            u=(h*re)//(4*z)
                            g=((x*re*l+3*y*im*h)//(4*z*z))
                            k=((y*re*l-3*x*im*h)//(4*z*z))
                            dg=((f1*g+k1*k)>>Q)*b+r1*u
                            dh=((f2*g+k2*k)>>Q)*b+r2*u
                            if idx==0:
                                js+=b*u;gs+=dg;hs+=sign*dh
                            else:
                                js-=b*u*PP>>Q;gs-=dg*PP>>Q;hs-=sign*(dh*PP>>Q)
                vals.extend((js,gs,hs))
    return vals
PP=center(P)
from math import factorial
TS=[2*D//factorial(i+2) for i in range(13)]

def sector_sums(n=2048,step=48,count=20,workers=24):
    def part(ix):
        v,w,data=stencils(n,ix)
        return [v,w]+eval_flat(data,step,count)
    return split_sum(n,part,workers)

def sector_check(out,n=2048,step=48,count=20):
    check(step%8==0 and count*5>=2*step,'radial coverage')
    check(out[0]<fixed('.0061') and out[1]<fixed('.045'),'angular mesh')
    check(len(out)==2+6*(step+1)*(count+1),'sector size')
    def sample(branch,i,j):
        ind=2+3*(((step+1)*branch+i)*(count+1)+j)
        return tuple(I(x)/(2*n*D*D) for x in out[ind:ind+3])
    boxes=0;worst=ONE;arg=None
    for branch in (0,1):
        for i in range(step):
            for j in range(count):
                if branch==0 and i*8<5*step and j*4>=step:continue
                corners=[sample(branch,i+u,j+v) for u in (0,1) for v in (0,1)]
                x=span(F(i,step),F(i+1,step));t=span(F(j,step),F(j+1,step))
                m,w=(unit,x) if branch==0 else (x,unit)
                a=(m**2+w**2).sqrt()
                Je=I('.00611')+I(19)/(8*step*step)+I('.023')*a*t+I('.041')*t**2
                Ce=I('.04501')+I(27)/(2*step)+I('.070')*a+I('.10')*t
                lo=Dy(min(k[0].l for k in corners),max(k[0].r for k in corners))-Je
                hi=max((k[1]**2+k[2]**2).sqrt().r for k in corners)
                lh=lo-(Dy(0,hi)+Ce)**2/40
                def positive(x):return Dy(max(x.l,0),max(x.r,0))
                rhs=I('.021')*m**2-I('.01195')*t**2-I('.035')*w**2-I('.70')*positive(w-I('.4')*t)**2+I('.05')*positive(m-I('1.5')*t)**2
                if (lh-rhs).l<worst:
                    worst=(lh-rhs).l
                    arg=(branch,i,j,lh,rhs)
                boxes+=1
    check(worst>0,'sector minimum '+str(arg)+' '+display(worst))
    return boxes,display(worst),arg
