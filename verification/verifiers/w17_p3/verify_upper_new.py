#!/usr/bin/env python3
"""Exact read-only checks of the finite claims in PROOFS.md.
No decimal numerics, sampling, external packages, file writes, or optimization.
This program does not claim to decide an infinite-dimensional optimization.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from copy import deepcopy
import json

class Invalid(ValueError):
    pass

def need(ok,where):
    if not ok:
        raise Invalid(where)

def forbid_decimal(_):
    raise Invalid('decimal-token')

def dot(x,y):
    need(len(x)==len(y),'dimensions')
    return sum((a*b for a,b in zip(x,y)),F(0))

def interval_atan(inv,n):
    s=sum((F((-1)**k,(2*k+1)*inv**(2*k+1)) for k in range(n)),F(0))
    d=F((-1)**n,(2*n+1)*inv**(2*n+1))
    return min(s,s+d),max(s,s+d)

def pi_bracket():
    # tan(4 atan(1/5)-atan(1/239))=1 in the first quadrant
    x=F(1,5)
    for _ in range(2):
        x=2*x/(1-x*x)
    need((x-F(1,239))/(1+x*F(1,239))==1,'machin')
    l,h=interval_atan(5,17)
    a,b=interval_atan(239,6)
    return 16*l-4*b,16*h-4*a

def cosine(x):
    need(0<x<F(3,2),'cos-range')
    t=F(1)
    y=t
    for k in range(1,15):
        t=-t*x*x/((2*k-1)*(2*k))
        y+=t
    return y-t*x*x/(29*30),y

def check_root(d):
    lo,hi=pi_bracket()
    need(3<lo<hi<F(22,7),'pi')
    a,b,t=[F(d[k]) for k in ('slo','shi','target')]
    need(0<a<b<F(1,2) and b-a<=F(1,10**14),'root-width')
    need(cosine(hi*a)[0]>a/(2+a),'root-left')
    need(cosine(lo*b)[1]<b/(2+b),'root-right')
    need(t==F(5905097,10**7),'target')
    need(t<(1+a)/(2+a)<(1+b)/(2+b)<F(5905097047,10**10),'gaussian-gap')

def normalized(e,m):
    r=[F(1)]
    for k in range(1,2*m+1):
        r.append(r[-1]*(k-1-e)/(k+e))
    sv=[F(0)]
    for ell in range(1,2*m+1):
        sv.append(ell+2*sum((ell-d)*r[d] for d in range(1,ell)))
    for ell in range(1,2*m+1):
        need(sv[ell]>0,'variance-positive')
    return sv

def check_supremum(e):
    s=normalized(e,10)
    need(s[10]>F(44,7),'ten-step-variance')

def check_example(c,e,m):
    need(F(c['e'])==e and c['m']==m,'case')
    need(c['N']==m*m,'tail-length')
    need(c['R']==m**8,'height-scale')
    s=normalized(e,m)
    w=list(map(F,c['weights']))
    d=list(map(F,c['contacts']))
    need(len(w)==len(d)==m,'contact-size')
    need(sum(w)==1 and min(w)>0,'positive-weights')
    tails=[sum(w[j:]) for j in range(m)]
    h=F(1,2)-e
    need(all(tails[k]*k==(k-h)*tails[k-1] for k in range(1,m)),'binomial-tail')
    # Covariances of drops from sums of the normalized variogram.
    K=[]; C=[]
    for i in range(1,m+1):
        L=[]; R=[]
        for j in range(1,m+1):
            x=(s[i]+s[j]-s[abs(i-j)])/2
            y=(s[i]+s[j]-s[i+j])/2
            need(0<y<=x<=s[min(i,j)] and 2*x>=s[min(i,j)],'drop-order')
            L.append(x); R.append(y)
        K.append(L); C.append(R)
    u=[dot(row,w) for row in K]
    z=[dot(row,w) for row in C]
    v,b=dot(w,u),dot(w,z)
    need(v==F(c['variance']) and v>0,'variance')
    need(b==F(c['cross']) and 0<b<v,'cross')
    need(d==[x+y for x,y in zip(u,z)] and min(d)>0,'contacts')
    need(dot(w,d)==v+b,'contact-average')
    Y=F(c['Y2'])
    need(Y==9*s[m]*v and all(y*y<Y for y in d),'height-square')
    k=dot(w,d)**2/v
    need(Y/s[m]==F(c['early_rate2']) and Y/s[m]>k,'early-exit')
    need(F(c['projection_rate2'])==k,'linear-rate')
    need(F(c['contact_power'])==(v+b)/k,'contact-ratio')
    for t in sorted(set([0,1,m//2,m-1,m])):
        sub=[F(0)]*t+w[t:]
        dr=[dot([x+y for x,y in zip(a,crow)],sub) for a,crow in zip(K,C)]
        leak=2*dot(w[:t],s[1:t+1])
        need(all(0<=a-b0<=leak for a,b0 in zip(d,dr)),'truncation')
        need(dot(sub,d)>=dot(sub,dr),'retained')
    return F(c['contact_power'])

def check_moment(c):
    q,a=F(c['q']),F(c['a'])
    need(q==F(1221,1000) and a==F(1,5),'moment-input')
    b=q/(2*q-1)
    # Integral of the affine upper bound to z^(a-1) times the squared correction.
    J=(2*q-1)**2/(q-1)*((1-b)**3/3+(1-b)**4/(12*b))
    lower=(q-1)/a-2*(2*q-1)*(1/(a+1)-1/(a+2))-J
    need(lower>0 and lower==F(c['lower']),'moment-lower')
    need(c['bound']==1427 and (q-1)/a<lower*c['bound'],'moment-constant')
    for k in range(33):
        z=F(k,32)
        u=1-z
        x=max(-z,-q*u/(q-1))
        formula=q-1-2*(2*q-1)*z*(1-z)-max(0,(2*q-1)*z-q)**2/(q-1)
        need(formula==(q-1)*(u*u+x*x)+2*q*u*x,'quadratic-minimum')

def check_stop(c):
    p=list(map(F,c['child'])); w=list(map(F,c['mass']))
    t=F(c['threshold'])
    need(len(w)==len(p)==4 and sum(w)==1 and min(w)>0,'child-weights')
    need(t==F(1,2) and min(p)==0 and max(p)==1,'stopping-level')
    mean=dot(w,p)
    need(0<mean<t and mean==F(c['posterior']),'posterior')
    a=F(c['low_fraction'])
    flagged=[u*(a if x<t else 1) for u,x in zip(w,p)]
    need(0<a<1 and dot(flagged,p)==t*sum(flagged),'overshoot')
    need(dot([u-v for u,v in zip(w,flagged)],p)+t*sum(flagged)==mean,'flag-mean')

def check_branch(c):
    paths=c['paths']; law=list(map(F,c['weights']))
    need(paths==[[2,1],[2,3,2],[2,3,4]] and len(law)==3 and sum(law)==1,'branch-paths')
    q=c['q']
    need(q==2 and type(q) is int,'branch-power')
    prefixes=sorted({tuple(x[:i]) for x in paths for i in range(1,len(x))})
    need(len(prefixes)==2,'prefix-count')
    def mean(x,mask):
        den=dot(law,mask)
        need(den>0,'positive-event')
        return dot(law,[a*b for a,b in zip(x,mask)])/den
    Z=[]; groups=[]; weights=[]
    for p in prefixes:
        k=len(p)
        active=[int(tuple(x[:k])==p and len(x)>k) for x in paths]
        z=[(1 if x[k]>p[-1] else -1) if a else 0 for x,a in zip(paths,active)]
        need(dot(law,z)==0,'balanced-split')
        Z.append(z)
        plus=[a*int(all(j>p[-1] for j in x[k:])) for x,a in zip(paths,active)]
        minus=[a*int(all(j<p[-1] for j in x[k:])) for x,a in zip(paths,active)]
        weights.append(dot(law,active)*(mean(plus,active)*mean(minus,active))**q)
        groups.append((active,plus,minus))
    A=[[mean(z,l)-mean(z,m) for z in Z] for m,l,_ in groups]
    B=[[mean(z,m)-mean(z,r) for z in Z] for m,_,r in groups]
    need(A==c['A'],'sector-A')
    need(B==c['B'],'sector-B')
    need(weights==list(map(F,c['mu'])),'sector-mu')
    rho=1-F(1,q)
    def S(i,j):
        return sum(weights[k]*(A[k][i]*B[k][j]+B[k][i]*A[k][j]-
                      rho*(A[k][i]*A[k][j]+B[k][i]*B[k][j])) for k in range(2))
    need(A[1][0]==B[0][1]==0 and all(A[i][i]*B[i][i]==1 for i in range(2)),'triangular')
    need(S(0,1)==S(1,0) and S(0,0)>0 and S(0,0)*S(1,1)>S(0,1)**2,'sector-PSD')

def check_dyadic(c):
    u,v,d,t=(F(c[k]) for k in ('U','V','D','slope'))
    need(u==v and u*v==F(1,64),'insertion-uv')
    need(u<t<d and 2*u+d<1 and d==F(1,4),'dyadic-slope')
    need(c['sizes']==[16,32,64,128],'dyadic-sizes')
    for n in c['sizes']:
        pivots=list(range(7,n-3,4))
        need(len(pivots)==n//4-2 and len(pivots)//2==n//8-1,'packing-size')
        for i in pivots:
            j=i-2
            need(1<j<i<n and (i-1)//2!=(j-1)//2,'background')
            l=4
            while l<=n:
                need((i-1)//l==(j-1)//l,'larger-block')
                l*=2

def check_paths():
    # Exhaust the six-site lattice example by direct run enumeration, and
    # compare the height maximum with the insertion and cut costs.
    tested=0
    for inc in product((-1,0,1),repeat=5):
        s=[0]
        for x in inc:s.append(s[-1]+x)
        n=len(s); i=2
        for a,b,d in product((0,1,3,8),repeat=3):
            barriers=[0,a,8,b,d,0]
            def cap(direction):
                U=8; result=0
                for k in range(i+direction,n if direction>0 else -1,direction):
                    drop=s[i]-s[k]
                    result=max(result,min(U,drop))
                    U=min(U,drop+barriers[k])
                return result
            L,H=cap(-1),cap(1)
            billL=billR=joint=0
            for y in range(1,6):
                # Heights have half-integral shifts so equality with
                # an integer barrier is never a boundary issue.
                heights=[F(2*(h-s[i]+y)-1,2) for h in s]
                l=r=i
                while l>0 and heights[l-1]>0:l-=1
                while r<n-1 and heights[r+1]>0:r+=1
                p=l>0 and all(heights[j]<barriers[j] for j in range(l,i))
                q=r<n-1 and all(heights[j]<barriers[j] for j in range(i+1,r+1))
                need(p==(y<=L) and q==(y<=H),'first-crossing')
                billL+=int(p and y>1); billR+=int(q and y>1)
                joint+=int(p and q and y>1)
            need(billL==max(0,L-1) and billR==max(0,H-1),'bill-integrals')
            need(joint==max(0,min(L,H)-1),'joint-integral')
            tested+=1
    return tested

def check_document(doc):
    need(doc['schema']=='W17-P3-FRACTION-1','schema')
    need(doc['eps']==['2897/50000','1/10'],'parameters')
    check_root(doc['root'])
    sizes=(2,3,5,8,16,32,64)
    need(len(doc['examples'])==2*len(sizes),'example-count')
    pos=0
    for e in map(F,doc['eps']):
        check_supremum(e)
        last=F(1)
        for m in sizes:
            v=check_example(doc['examples'][pos],e,m)
            need(F(1,2)<v<last,'finite-rates')
            last=v
            pos+=1
    for key,fn in [('moment',check_moment),('stop',check_stop),
                   ('branch',check_branch),('dyadic',check_dyadic)]:
        fn(doc[key])

def controls(doc):
    trials=[]
    for key,new,reason in [
        ('m',3,'case'),('N',5,'tail-length'),('R',1,'height-scale'),
        ('weights',['1','0'],'positive-weights'),
        ('weights',['1/2','1/2'],'binomial-tail'),
        ('contacts',['1','1'],'contacts'),('variance','0','variance'),
        ('cross','0','cross'),('Y2','1','height-square'),
        ('early_rate2','0','early-exit'),('projection_rate2','0','linear-rate'),
        ('contact_power','1','contact-ratio')]:
        trials.append((('examples',0,key),new,reason,lambda d:check_example(d['examples'][0],F(2897,50000),2)))
    for block,fn,mut in [
        ('root',check_root,[('target','3/5','target'),('slo','1/4','root-width')]),
        ('moment',check_moment,[('q','6/5','moment-input'),('a','1/4','moment-input'),
             ('lower','1','moment-lower'),('bound',1426,'moment-constant')]),
        ('stop',check_stop,[('mass',['1/3']*4,'child-weights'),('posterior','1/4','posterior'),
             ('threshold','1/3','stopping-level'),('low_fraction','1/2','overshoot')]),
        ('branch',check_branch,[('A',[[1,0],[0,1]],'sector-A'),
             ('B',[[1,1],[0,1]],'sector-B'),('mu',['1/32','1/32'],'sector-mu'),
             ('weights',['1/2','1/8','3/8'],'balanced-split'),
             ('paths',[[2,1],[2,3,1],[2,3,4]],'branch-paths')]),
        ('dyadic',check_dyadic,[('D','1/8','dyadic-slope'),('V','1/4','insertion-uv'),
             ('sizes',[16,32],'dyadic-sizes')])]:
        for key,new,reason in mut:
            trials.append(((block,key),new,reason,lambda d,b=block,f=fn:f(d[b])))
    for path,val,tag,fn in trials:
        x=deepcopy(doc)
        obj=x
        for k in path[:-1]:obj=obj[k]
        obj[path[-1]]=val
        try:fn(x)
        except Invalid as err:
            need(str(err)==tag,'wrong-rejection-'+tag)
        else:raise Invalid('accepted-tamper-'+tag)
    return len(trials)

def main():
    doc=json.loads(Path(__file__).with_name('certificate.json').read_text(encoding='utf-8'),
                   parse_float=forbid_decimal,parse_constant=forbid_decimal)
    check_document(doc)
    paths=check_paths()
    count=controls(doc)
    need(count>=15,'controls')
    print('PASS exact finite checks')
    print('contact cases',len(doc['examples']),'first-crossing arrays',paths)
    print('moment 1/5 at 1221/1000 bound 1427')
    print('sector and dyadic accounting examples PASS')
    print('tamper controls rejected',count)
    print('scope arithmetic and finite identities only')
if __name__=='__main__':
    main()
