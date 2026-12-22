#!/usr/bin/env python3
"""Offline exact finite certificates. All arithmetic is integer or Fraction."""
import copy
import json
import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

class Invalid(ValueError):
    pass

def need(ok, msg):
    if not ok:
        raise Invalid(msg)

def r(a,b=None):
    return F(a) if b is None else F(a,b)
def Q(a=0,b=0):
    return (r(a),r(b))
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[0],-a[1])
def sub(a,b): return add(a,neg(b))
def mul(a,b): return (a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def inv(a):
    t=a[0]*a[0]-2*a[1]*a[1]
    return (a[0]/t,-a[1]/t)
def ge0(a):
    x,y=a
    if x>=0 and y>=0: return True
    if x<=0 and y<=0: return x==y==0
    if x>=0: return x*x>=2*y*y
    return 2*y*y>=x*x
def p4(a):
    b=mul(a,a)
    return mul(b,b)
ZERO=Q(); ONE=Q(1)
C=Q(0,r(1,8))
A=mul(C,inv(mul(Q(2),sub(ONE,C))))
B=r(1,32)
SP_A=mul(Q(r(64,97)),C)
def fmt(a): return str(a)
def qfmt(x): return [fmt(t) for t in x]

def p52(x):
    """Exactly x^(5/2) when sqrt(x) is rational or rational times sqrt(2)."""
    x=r(x)
    if x==0: return ZERO
    for t in (1,2):
        y=x/t
        a,b=isqrt(y.numerator),isqrt(y.denominator)
        if a*a==y.numerator and b*b==y.denominator:
            w=x*x*r(a,b)
            return Q(w) if t==1 else Q(0,w)
    raise Invalid('unrepresented quadratic element')

def hinge(s):
    return (1-B)*s*s+B*max(2*s-1,r(0))**2
def edgep(n,z):
    need(all(1<=i<=j<=n for (i,j) in z if (i,j)!=(0,0)), 'interval out of bounds')
    need(all(v>=0 for v in z.values()) and sum(z.values())==1, 'bad law')
    return [sum((v for (i,j),v in z.items() if i>0 and i<=e and e+1<=j),r(0)) for e in range(1,n)]
def push(z,x):
    w={}
    for (i,j),v in z.items():
        ij=(x,x) if i==0 else (min(i,x),max(j,x))
        w[ij]=w.get(ij,r(0))+v
    return w
def arms(z,x):
    d=z.get((0,0),r(0))
    u=sum((v for (i,j),v in z.items() if i>x),r(0))
    v=sum((v for (i,j),v in z.items() if j and j<x),r(0))
    return d,u,v
def delta(n,z,x,typ):
    old=edgep(n,z)
    w=push(z,x)
    new=edgep(n,w)
    d,u,v=arms(z,x)
    need(arms(w,x)==(0,0,0),'wrong hull')
    if typ=='spline':
        gain=sum((hinge(1-a)-hinge(1-b) for a,b in zip(old,new)),r(0))
        return add(Q(d),mul(SP_A,Q(gain)))
    gain=ZERO
    for a,b in zip(old,new):
        gain=add(gain,sub(p52(1-a),p52(1-b)))
    return add(Q(d),mul(A,gain))
def balanced(n,x,m):
    return {(1,n):1-m,(x-1,x-1):m/2,(x+1,x+1):m/2}

# Outward power on a fixed rational grid. Increasing exponent decreases base^exponent.
D=1<<95
E=1<<55
def fl(x): return x.numerator//x.denominator
def ce(x): return -fl(-x)
def rt(v,upper):
    s=isqrt(v*D)
    return s+int(upper and s*s!=v*D)
def gridpow(x,j):
    lo,hi=fl(x*D),ce(x*D)
    a,b=D,D
    for _ in range(j//E):
        a,b=a*lo//D,(b*hi+D-1)//D
    rem=j%E
    mask=E//2
    while mask:
        lo,hi=rt(lo,False),rt(hi,True)
        if rem & mask:
            a,b=a*lo//D,(b*hi+D-1)//D
        mask//=2
    return r(a,D),r(b,D)
def bounds(x,y):
    need(0<x<=1 and y>=0,'power domain')
    return gridpow(x,ce(y*E))[0],gridpow(x,fl(y*E))[1]
def decpair(lo,hi):
    K=10**12
    need(0<=lo<=hi,'reversed bounds')
    return [fl(lo*K),ce(hi*K)]

def standard():
    return {'format':'v52.edge.dual.1','q_target':'500/411','q_U34_self':'2436009/2000000',
       'q_U34_import_min':'243597/200000','s_U34':'436009/1000000','g_U34':'1436009/2436009',
       'g_target':'589/1000','spline_hinge':'1/2','spline_b':'1/32','spline_a_over_c':'64/97',
       'q_sharp_replay':'5/4','q_power_closed':['1','3/2'],'q_spline_closed':['6/5','3/2'],
       'jump_exponents':[0,1,2,4,8,16,32],'probe_n':[4,5,6,8,12],'finite_n':list(range(4,17)),
       'decimal_scale':10**12,'stop_price':'1','other_edges':'unchanged_on_sharp_witness',
       'q52_field':'rational_plus_rational_times_sqrt2',
       'intervals':'inclusive_letter_extrema','source_v4':'1639554629df981cb5f312a7d78404c3a1ee32aa4fd194b543cdb7ef54666cd3',
       'source_U34':'3ea1f61f81b8a7112c2e941868b12ffd23ee3c51b2c7560e0e5eb163c35663a1'}
def certificate(c):
    need(c.keys()==standard().keys(),'certificate keys')
    q,s,g=r(c['q_target']),r(c['s_U34']),r(c['g_target'])
    need((2*q-1)/(2*q)==g,'incorrect target map')
    need(1+s/2==r(c['q_U34_self']) and (1+s)/(2+s)==r(c['g_U34']),'U34 map')
    need(2*r(c['spline_a_over_c'])/(r(3)+r(c['spline_b']))>0,'spline sign')
    need(r(c['spline_a_over_c'])*(r(3,2)+r(c['spline_b'])/2)==1,'unsharp spline')
    need((r(12,5)-2)*r(3,2)*(1-B)>8*B,'spline derivative')
    need(3*(1-B)>=1+B,'spline balance')
    need(p4(C)==Q(r(1,4)**5) and mul(Q(2),mul(A,sub(ONE,C)))==C,'quadratic field')
    need(c==standard(),'certificate content')
def measures(c):
    counts={}
    for n in c['probe_n']:
        sharp=0
        at1=0
        nsmall=0
        varied=0
        for x in range(2,n):
            for j in c['jump_exponents']:
                m=r(1,4**j)
                z=balanced(n,x,m)
                d,u,v=arms(z,x)
                need((d,u,v)==(0,m/2,m/2),'mass or arm')
                inc=delta(n,z,x,'power')
                need(inc==mul(C,p52(m)), 'power not exactly contact')
                need(p4(inc)==Q(((d+u)*(d+v))**5),'fourth power not reward')
                si=delta(n,z,x,'spline')
                need(ge0(sub(si,inc)) and (si==inc)==(j==0),'spline contact')
                before=edgep(n,z); after=edgep(n,push(z,x))
                need([i+1 for i,(a,b) in enumerate(zip(before,after)) if a!=b]==[x-1,x],
                     'sharp witness not supported on incident edges')
                sharp+=1
                at1+=int(j==0)
                nsmall+=int(j>0)
        # Full stopped laws and arbitrary overlaps, independent of reduced inequality.
        for x in range(1,n+1):
            for t in range(11):
                entries=[(0,0)]+[(i,j) for i in range(1,n+1) for j in range(i,n+1)]
                wt=[(i*17+j*7+x*(i+j+1)+t*(2*i+j+3))%19 for i,j in entries]
                tot=sum(wt)
                z={ij:r(k,tot) for ij,k in zip(entries,wt) if k}
                d,u,v=arms(z,x)
                inc=delta(n,z,x,'spline')
                need(ge0(inc) and ge0(sub(p4(inc),Q(((d+u)*(d+v))**5))),'whole law violates spline')
                varied+=1
        counts[str(n)]={'exact_power_contacts':sharp,'atomic_spline_contacts':at1,
                        'positive_spline_slack_at_smaller_mass':nsmall,'whole_law_spline_checks':varied}
    return counts
def power_value(n,z):
    total=ZERO
    for p in edgep(n,z):
        total=add(total,sub(ONE,p52(1-p)))
    return add(Q(1-z.get((0,0),r(0))),mul(A,total))
def reveal_probes(c):
    # Rational points on U^2+V^2=1 approaching the diagonal.
    specs=[('atomic',r(0))]+[('weak',r(a,b)) for a,b in ((2,5),(5,12),(12,29),(29,70),(70,169),(169,408))]
    curv=Q(0,r(15,16))  # G''(1/2)/2
    rows={}
    for n in c['probe_n']:
        mx=0; mn=0
        for x in range(2,n):
            for m in (r(1),r(1,4)):
                z=balanced(n,x,m); out=push(z,x)
                ov=power_value(n,out)
                for label,t in specs:
                    u=(1-t*t)/(1+t*t); v=2*t/(1+t*t)
                    pp=u*u; eps=abs(pp-r(1,2))
                    need(u*u+v*v==1 and eps>0,'incorrect symmetric posterior')
                    def posterior(p):
                        return {(1,n):1-m,(x-1,x):m*p,(x,x+1):m*(1-p)}
                    p1,p2=posterior(pp),posterior(1-pp)
                    need(all((p1.get(i,0)+p2.get(i,0))/2==out[i] for i in out),'nonmartingale posterior')
                    jensen=sub(ov,mul(Q(r(1,2)),add(power_value(n,p1),power_value(n,p2))))
                    unit=mul(mul(Q(2),A),p52(m))
                    expected=mul(unit,sub(Q((u**5+v**5)/2),C))
                    need(jensen==expected and ge0(jensen) and jensen!=ZERO,'bad full reveal cost')
                    # The unsplit prepend was exactly tight; Jensen is the whole revealed slack.
                    need(delta(n,z,x,'power')==mul(C,p52(m)),'base contact')
                    norm=mul(jensen,inv(mul(unit,Q(eps*eps))))
                    if label=='weak':
                        need(eps<r(1,4) and ge0(sub(curv,norm)) and
                             ge0(sub(norm,sub(curv,Q(r(5,16)*eps*eps)))),'diffusive second variation')
                        mn+=1
                    else:
                        need(eps==r(1,2) and norm!=curv,'atomic Hessian treated as exact')
                        mx+=1
        rows[str(n)]={'finite_posterior_splits':mx,'symmetric_weak_splits':mn}
    return rows

def portfolio_probes(c):
    out={}
    for n in c['probe_n']:
        I=[(i,j) for i in range(1,n+1) for j in range(i,n+1)]
        patterns=[(v,) for v in I]
        patterns+=[(I[k],I[(k*7+3)%len(I)],I[(k*11+5)%len(I)]) for k in range(len(I))]
        worst=0
        for T in patterns:
            def val(i,j): return int(any(i<=a and b<=j for a,b in T))
            hits=0
            for x in range(2,n):
                pre=val(1,x-1)+val(x+1,n)
                post=val(1,x)+val(x,n)
                need(post>=pre,'not upward-closed')
                hits+=int(post>pre)
            worst=max(hits,worst)
            need(hits<=2,'chain switch count')
        out[str(n)]=[len(patterns),worst]
    return out
def table(c,qq):
    q=r(qq)
    lo,hi=bounds(r(1,4),q)
    vals={}
    for n in c['finite_n']:
        a,b=1+(n-1)*lo/(2*(1-lo)),1+(n-1)*hi/(2*(1-hi))
        v,w=1+(n-1)*r(64,97)*lo,1+(n-1)*r(64,97)*hi
        af,bf=1+(n-2)*lo,1+(n-2)*hi
        nl,nh=bounds(r(1,n),r(c['s_U34']))
        need(b<v and w<af and b*b<n and b<1/nh,'table strict separation')
        vals[str(n)]={'power_upper_enclosure':decpair(a,b),'spline_upper_enclosure':decpair(v,w),
                      'affine_upper_enclosure':decpair(af,bf),'U34_numeric_rhs_enclosure':decpair(1/nh,1/nl)}
    return vals
def ancillary():
    # Strict rational sandwich for the halfspace counterexample, as detailed in PROOFS.
    need(r(25,8)<r(22,7) and r(1,2)+r(1,5)==r(7,10) and 2*r(7,10)**2<1,'Gaussian upper')
    need(r(7,8)**2>2*r(22,7)/9 and r(8,9)**2<2*r(2,3)**2,'Gaussian lower')
    # Exact branch words for the 7-letter Ehrhard obstruction.
    words=[(4,2,1),(4,2,3),(4,6,5),(4,6,7)]
    for pref in ((4,),(4,2),(4,6)):
        w=[p[len(pref):] for p in words if p[:len(pref)]==pref]
        a=sum(all(y>pref[-1] for y in tail) for tail in w)
        b=sum(all(y<pref[-1] for y in tail) for tail in w)
        need(a*2==b*2==len(w),'arms-only obstruction')
def result(c):
    certificate(c)
    ancillary()
    return {'status':'FINITE_BOUND_AND_CLASS_OBSTRUCTIONS','no_asymptotic_improvement':True,
            'restricted_optimality':'all homogeneous nondecreasing concave edge prices; heterogeneous total exact only at odd n',
            'target_U34_rhs_comparison_only':True,'U34_rhs_applies_at_U34_self_q':True,'scale':c['decimal_scale'],
            'one_step':measures(c),'genuine_posterior_reveals':reveal_probes(c),'upward_feature_probes_count_and_max_active_pivots':portfolio_probes(c),
            'q_target_table':table(c,c['q_target']),'q_U34_self_table':table(c,c['q_U34_self']),
            'q52_a_basis':qfmt(A),'q52_c_basis':qfmt(C),'q52_spline_a_basis':qfmt(SP_A),
            'last_test_mass':fmt(r(1,4**32)),'last_contact_times_1_over_c':fmt(r(1,2**160)),
            'all_n_g_target_proved':False,'actual_diffusion_limit_claim':False}
def validate_output(z,exp):
    need(z==exp,'invalid result')
def mutate(c,z,exp):
    edits=[
        ('c',('q_target',),'5/4'),('c',('q_U34_self',),'243597/200000'),
        ('c',('q_U34_import_min',),'6/5'),('c',('s_U34',),'43/100'),('c',('g_target',),'589/999'),
        ('c',('g_U34',),'3/5'),('c',('spline_hinge',),'1/3'),('c',('spline_b',),'1/16'),
        ('c',('spline_a_over_c',),'2/3'),('c',('q_spline_closed',0),'1'),('c',('q_power_closed',1),'2'),
        ('c',('jump_exponents',-1),31),('c',('probe_n',2),7),('c',('finite_n',-1),17),
        ('c',('decimal_scale',),10**11),('c',('stop_price',),'0'),('c',('other_edges',),'all active'),
        ('c',('q_sharp_replay',),'1'),('c',('source_U34',),'0'*64),('c',('source_v4',),'f'*64),
        ('z',('no_asymptotic_improvement',),False),('z',('all_n_g_target_proved',),True),
        ('z',('actual_diffusion_limit_claim',),True),('z',('target_U34_rhs_comparison_only',),False),
        ('z',('U34_rhs_applies_at_U34_self_q',),False),('z',('q52_a_basis',0),'0'),
        ('z',('last_test_mass',),'1'),('z',('last_contact_times_1_over_c',),'0'),
        ('z',('one_step','4','exact_power_contacts'),0),('z',('one_step','12','positive_spline_slack_at_smaller_mass'),0),
        ('z',('q_target_table','4','power_upper_enclosure',1),0),
        ('z',('q_U34_self_table','16','affine_upper_enclosure',0),0),
        ('z',('upward_feature_probes_count_and_max_active_pivots','8',1),3)]
    rejects=0
    for kind,keys,value in edits:
        test=copy.deepcopy(c if kind=='c' else z)
        leaf=test
        for k in keys[:-1]: leaf=leaf[k]
        need(leaf[keys[-1]]!=value,'ineffective mutant')
        leaf[keys[-1]]=value
        try:
            if kind=='c': certificate(test)
            else: validate_output(test,exp)
        except Invalid:
            rejects+=1
        else:
            raise Invalid('surviving mutant '+repr(keys))
    return rejects

def core_smoke():
    n=5; x=3
    law={(0,0):r(1,7),(1,5):r(2,7),(2,2):r(1,7),(4,4):r(3,7)}
    need(arms({(0,0):r(1,4),(1,1):r(3,4)},x)==(r(1,4),0,r(3,4)),'asymmetric stop and left')
    need(arms(law,x)==(r(1,7),r(3,7),r(1,7)),'separate stop')
    need(edgep(n,law)==[r(2,7)]*4,'edge coverage')
    want={(3,3):r(1,7),(1,5):r(2,7),(2,3):r(1,7),(3,4):r(3,7)}
    need(push(law,x)==want and edgep(n,want)==[r(2,7),r(3,7),r(5,7),r(2,7)],'prepend')
    need(push({(2,2):r(1,2),(2,3):r(1,2)},3)=={(2,3):r(1)},'coalesce')
    need(p52(r(1,4))==Q(r(1,32)) and p52(r(1,2))==Q(0,r(1,8)),'power evaluator')
    need(hinge(r(1,4))==r(31,512) and hinge(r(3,4))==r(283,512) and hinge(1)==1,'spline knots')
    need(C==Q(0,r(1,8)) and A==Q(r(1,62),r(2,31)) and SP_A==Q(0,r(8,97)),'prices')
    need(ge0(Q(3,-2)) and not ge0(Q(-3,2)) and ge0(Q(-1,1)) and not ge0(Q(1,-1)),'field sign')
    need(mul(Q(1,2),Q(3,4))==Q(19,10) and inv(Q(1,1))==Q(-1,1),'field operations')
    need(p4(Q(1,1))==Q(17,12),'payoff power')
    need(balanced(5,3,r(1,4))=={(1,5):r(3,4),(2,2):r(1,8),(4,4):r(1,8)},'sharp law')
    need(rt(2,True)*rt(2,True)>=2*D and rt(2,False)**2<=2*D,'directed square root')
    need(decpair(r(1,3),r(2,3))==[333333333333,666666666667],'outward reporting')
def code_mutations():
    orig_arms,orig_edge,orig_push,orig_hinge=arms,edgep,push,hinge
    orig_p52=p52
    variants=[
        ('arms',lambda z,x:(r(0),)+orig_arms(z,x)[1:]),
        ('arms',lambda z,x:tuple(reversed(orig_arms(z,x)))),
        ('arms',lambda z,x:(orig_arms(z,x)[0],orig_arms(z,x)[2],orig_arms(z,x)[1])),
        ('arms',lambda z,x:tuple(v+orig_arms(z,x)[0] for v in orig_arms(z,x))),
        ('edgep',lambda n,z:[r(0)]*(n-1)),
        ('edgep',lambda n,z:orig_edge(n,z)[:-1]),
        ('edgep',lambda n,z:orig_edge(n,z)[::-1]),
        ('push',lambda z,x:z),
        ('push',lambda z,x:{(x,x):r(1)}),
        ('push',lambda z,x:{k:v for k,v in orig_push(z,x).items() if k!=(x,x)}),
        ('p52',lambda x:Q(x*x)),
        ('p52',lambda x:orig_p52(x)[::-1]),
        ('hinge',lambda s:s*s),
        ('hinge',lambda s:(1-B)*s*s+B*max(2*s-1,r(0))),
        ('hinge',lambda s:(1-B)*s*s+B*(2*s-1)**2),
        ('C',Q(0,r(1,4))),('A',Q(r(1,62),r(1,31))),('SP_A',Q(0,r(1,12))),
        ('ge0',lambda a:a[0]>=0),('ge0',lambda a:a[1]>=0),
        ('mul',lambda a,b:(a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0])),
        ('inv',lambda a:(a[0],-a[1])),
        ('p4',lambda a:mul(a,a)),
        ('balanced',lambda n,x,m:{(1,n):1-m,(x-1,x-1):m}),
        ('decpair',lambda a,b:[fl(a*10**12),fl(b*10**12)])]
    core_smoke()
    rejected=0
    for key,repl in variants:
        saved=globals()[key]
        globals()[key]=repl
        try:
            core_smoke()
        except Invalid:
            rejected+=1
        finally:
            globals()[key]=saved
    need(rejected==len(variants),'code mutant survived: %d of %d rejected'%(rejected,len(variants)))
    return rejected

def read(path):
    def unique(pairs):
        out={}
        for k,v in pairs:
            need(k not in out,'duplicate json key')
            out[k]=v
        return out
    def bad(x):
        raise Invalid('noninteger JSON number')
    return json.loads(path.read_text(),object_pairs_hook=unique,parse_float=bad,parse_constant=bad)
def run():
    root=Path(__file__).resolve().parent
    c=read(root/'CERT.json'); z=read(root/'RESULT.json')
    exp=result(c); validate_output(z,exp)
    nr=mutate(c,z,exp)
    nc=code_mutations()
    sc=sum(v['exact_power_contacts'] for v in exp['one_step'].values())
    vc=sum(v['whole_law_spline_checks'] for v in exp['one_step'].values())
    print('PASS V52 | exact power contacts %d | whole-law spline checks %d | finite rows 26 | rejected data mutations %d/%d | rejected code mutations %d/%d | no asymptotic improvement'%(sc,vc,nr,nr,nc,nc))
if __name__=='__main__':
    try: run()
    except (ValueError,KeyError,OSError,TypeError) as err:
        print('FAIL V52:',err,file=sys.stderr)
        sys.exit(2)
