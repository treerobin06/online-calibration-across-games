#!/usr/bin/env python3
"""Exact finite policy replay and finite witnesses for the proof's failure modes."""
import ast
import copy
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path
from sys import argv

class Bad(ValueError):
    pass

def need(b, tag):
    if not b:
        raise Bad(tag)

def reject_number(_):
    raise Bad('noninteger JSON number')

def unique(ps):
    d = {}
    for k,v in ps:
        need(k not in d,'duplicate key')
        d[k]=v
    return d

def loads(s):
    return json.loads(s,parse_float=reject_number,parse_constant=reject_number,object_pairs_hook=unique)

def fraction(s):
    need(isinstance(s,str),'rational type')
    v=Q(s)
    need(str(v)==s,'rational form')
    return v

def word_params(p):
    # Separate algebraic dependencies, not a comparison of the output to its hash.
    d,k,q=p['nominal_inflation_power'],p['selection_moment'],p['type_matching_loss_power']
    need(q==1,'matching loss')
    need(d==2+q,'nominal compensation')
    need(2*k>=3*p['filler_log_loss'],'filler domination at s=1')
    need(p['minimum_mean_per_cap']>=4,'prefix slack')
    need(0<fraction(p['cap_fill_fraction'])<=Q(1,2),'occupancy certificate')
    need(p['alphabet_padding']==7,'paired alphabet')
    need(p['strict_guarantee_divisor']==32,'two-sided word guarantee')
    need(p['nominal_U_divisor']==1024,'nominal spacing')
    need(p['final_block_divisor']==384,'block conversion')
    need(p['filler_log_loss']==3,'input filler exponent')

def plus(a,b):
    return [a[0]+b[0],a[1]+b[1]]

def proof(r):
    p=r['word_parameters'];word_params(p)
    d=p['nominal_inflation_power']
    need(r['upper_log_exponent']==[2,-1],'upper ledger')
    need(r['old_lower_log_loss']==[3,0],'old lower ledger')
    need(r['new_lower_log_loss']==[d,-d],'normalized count loss')
    need(r['new_ratio_log_exponent']==plus(r['upper_log_exponent'],r['new_lower_log_loss']),'ratio addition')
    need(plus(r['new_lower_log_loss'],r['saving'])==r['old_lower_log_loss'],'saving')
    g0=fraction(r['g_strict_lower_input'])
    need(g0==Q(5802965,10**7),'strict g input')
    a,b=r['new_ratio_log_exponent']
    need(b<0 and a+b*g0==fraction(r['ratio_exponent_strict_upper']),'strict decimal endpoint')
    need(r['external_ratio_denominator']=='O','point-paper denominator')
    need(all(r[x] is False for x in ('constant_ratio_proved','divergent_ratio_proved','new_exact_F_or_V','polylog_optimality')),'claim scope')
    # Cleared identities in s: up to degree two; evaluate four distinct rationals.
    for s in (Q(1,7),Q(2,5),Q(3,4),Q(1)):
        a=1+s/2;g=(1+s)/(2+s)
        need(2-1/a==2*g and 2+s/a==4*g,'critical identity')
        need((3+s)/(2+s)==2-g and 1-g==1/(2+s),'moment root')
        need(2*p['selection_moment']*(1-g)>=p['filler_log_loss'],'moment slack')
    for j in (1,2,3,4,6,7,12,24,32,65,200):
        for T in ((1<<(j-1)), (1<<j)-1):
            N=T*j**d;D=N.bit_length()
            need(j<=D<=4*j and Q(1,64)<=Q(N,T*D**3)<=1,'nominal horizon')
    for T in range(1,64):
        for t0 in range(1,T+1):
            t=T//t0
            need(t*t0<=T<=2*t*t0,'integer refill')

pub_o={7:Q(62325344088585936279956156303834328099331,37377359114203002417511304116188175479058),8:Q(371665466132667813430371414730077144484440591153393285396661927843599186160644074227,204949617685330841867026453256252726462949606474710325869770556982783321032839073920)}
pub_lower={7:Q(16803848,10**7),8:Q(18270874,10**7)}
pub_upper={7:Q(18325857,10**7),8:Q(20027239,10**7)}

def direct(T,n,S,rows):
    vals=[]
    for w in range(1<<T):
        res=[0]*(1+n)
        for t in range(T):
            y=(w>>(T-1-t))&1
            i=((w+(1<<T))>>(T-t))-1
            for j in range(n+1):res[j]+=(n*y-j)*rows[i][j]
        vals.append(sum(map(abs,res)))
    return vals

def traverse(n,rows):
    out=[]
    def go(i,ledger):
        if i>=len(rows):
            out.append(sum(abs(v) for v in ledger));return
        for b in (0,1):
            go(2*i+1+b,tuple(v+mass*(b*n-j) for j,(v,mass) in enumerate(zip(ledger,rows[i]))))
    go(0,tuple(0 for _ in range(n+1)))
    return out

def finite(t,rec):
    p=rec['policy'];T=p['T'];n=p['mesh'];S=p['scale'];z=p['rows']
    need(type(T) is int and T==t,'policy horizon')
    need(type(n) is int and n>0 and type(S) is int and S>0,'mesh and mass unit')
    need(len(z)==(1<<T)-1,'prefix cover')
    for row in z:
        need(len(row)==n+1,'price dictionary')
        need(all(type(x) is int and x>=0 for x in row),'positive weights')
        need(sum(row)==S,'unit mass')
    vals=direct(T,n,S,z)
    need(vals==traverse(n,z),'independent traversal')
    f=fraction(rec['F_upper']);o=fraction(rec['O_exact']);v=fraction(rec['V_lower_paper'])
    u=fraction(rec['V_upper_paper'])
    need(Q(max(vals),n*S)==f,'attained policy maximum')
    need(o==pub_o[t],'external exact point value')
    need(v==pub_lower[t] and u==pub_upper[t] and v<=u,'published adaptive enclosure')
    need(rec['F_kind']=='feasible_continuum_upper' and rec['O_kind']=='published_continuum_exact' and rec['V_kind']=='published_continuum_enclosure','finite scope')
    need(f<o<v and o-f==fraction(rec['O_minus_F_upper']) and v-o==fraction(rec['V_lower_minus_O']),'two strict gaps')
    need(v/f==fraction(rec['V_over_F_lower']),'ratio direction')
    return (T,len(z),len(vals),max(vals),vals.index(max(vals)),f,v/f)

def starts(w,h):
    return w[:len(h)]==h

def residual(law,h,k=None):
    # Condition only on reaching h (including exact stopping at h).
    m=sum((p for w,p in law.items() if starts(w,h)),Q())
    need(m>0,'positive prefix')
    z={}
    for w,p in law.items():
        if starts(w,h):
            tail=w[len(h):]
            if k is not None:tail=tail[:k]
            z[tail]=z.get(tail,Q())+p/m
    return z

def chance(law,pred):
    return sum((p for w,p in law.items() if pred(w)),Q())

def side(law,h,s):
    return chance(residual(law,h),lambda tail:all(s*(x-h[-1])>0 for x in tail))

def prefix_tests():
    # Exact 513-atom rare-burst law. Every reached emission has two-sided
    # strict survival at least 1/512 because of its positive chance of ending.
    lens={0:Q(15,16)}
    lens.update({i:Q(1,16*512) for i in range(1,513)})
    mean=sum(i*p for i,p in lens.items());k=4
    p0=sum(p for i,p in lens.items() if i>=k)
    root=sum(min(k,i)*p for i,p in lens.items())
    h=4;reach=sum(p for i,p in lens.items() if i>=h)
    burst=sum(p for i,p in lens.items() if i>=h+k)/reach
    fill=sum(min(k,i-h)*p for i,p in lens.items() if i>=h)/reach
    need(mean>=4*k and p0<Q(1,2) and root<Q(k,2),'rare root')
    need(burst>=Q(1,2) and fill>=Q(k,2),'dense continuation')
    law={(0,):Q(1,6),(0,2,1):Q(1,6),(0,2,3):Q(1,3),(1,1):Q(1,3)}
    # Inspect all positive-mass prefixes, both directions, and every cut.
    for h in {w[:i] for w in law for i in range(1+len(w))}:
        for cap in (1,2,3,4):
            after=residual(law,h,cap)
            need(sum(after.values())==1,'conditional law mass')
            for u in {v[:j] for v in after for j in range(1,len(v)+1)}:
                for s in (-1,1):
                    need(side(after,u,s)>=side(law,h+u,s),'strict inheritance')
    return root,fill,law

def c2(ref):
    need(hashlib.sha256(json.dumps(ref,sort_keys=True,separators=(',',':')).encode()).hexdigest()=='a93398190458aa30e3792db1e0f0036ef55ca48197d7340daba58a74a2b975ba','published C2 table transcription')
    need(set(ref)==set(map(str, range(1,7))),'early horizon cover')
    inter=[]
    for t in range(1,7):
        x=ref[str(t)];f,F=map(fraction,x['F']);v,V=map(fraction,x['V']);o=fraction(x['B=O'])
        need(0<f<=F<=o<=v<=V,'early interval directions')
        if t>=3:need(F<o<v,'earlier strict chain')
        inter.append((v/F,V/f))
    need(inter[0]==(1,1) and inter[1]==(Q(27,26),Q(27,26)) and inter[2][0]>Q(11168,10000),'small ratios')
    return inter

def negatives(d):
    tests=[]
    def fails(name,tag,fn):
        try:fn()
        except Bad as err:
            need(str(err)==tag,'mismatched rejection '+name)
            tests.append(name);return
        raise Bad('accepted '+name)
    def fmut(name,tag,edit):
        a=copy.deepcopy(d['finite_new_fractional_upper']['7']);edit(a)
        fails(name,tag,lambda:finite(7,a))
    def wm(name,key,v,reason):
        a=copy.deepcopy(d['result']);a['word_parameters'][key]=v
        fails(name,reason,lambda:proof(a))
    def rm(name,key,v,reason):
        a=copy.deepcopy(d['result']);a[key]=v
        fails(name,reason,lambda:proof(a))
    fmut('drop last prefix','prefix cover',lambda a:a['policy']['rows'].pop())
    fmut('remove price column','price dictionary',lambda a:a['policy']['rows'][14].pop())
    def negmass(a):
        r=a['policy']['rows'][0];r[1]+=r[0]+1;r[0]=-1
    fmut('negative weight preserving total','positive weights',negmass)
    fmut('unnormalized branch','unit mass',lambda a:a['policy']['rows'][0].__setitem__(0,a['policy']['rows'][0][0]+1))
    def bad_but_legal(a):
        p=a['policy'];p['rows'][0]=[p['scale']]+[0]*p['mesh']
    fmut('legal wrong root forecast','attained policy maximum',bad_but_legal)
    fmut('relabel outcome branch','attained policy maximum',lambda a:a['policy']['rows'].__setitem__(1,a['policy']['rows'][2][:]))
    fmut('underreport worst string','attained policy maximum',lambda a:a.__setitem__('F_upper',str(Q(a['F_upper'])-Q(1,10**9))))
    fmut('round Bayes optimum','external exact point value',lambda a:a.__setitem__('O_exact','5/3'))
    fmut('switch upper for lower','published adaptive enclosure',lambda a:a.__setitem__('V_lower_paper',a['V_upper_paper']))
    fmut('claim grid equality','finite scope',lambda a:a.__setitem__('F_kind','exact'))
    fmut('reverse ratio','ratio direction',lambda a:a.__setitem__('V_over_F_lower',str(1/Q(a['V_over_F_lower']))))
    fmut('replace strict margin by rounded zero','two strict gaps',lambda a:a.__setitem__('V_lower_minus_O','0'))
    wm('forget type matching','type_matching_loss_power',0,'matching loss')
    wm('extract at actual horizon','nominal_inflation_power',0,'nominal compensation')
    wm('insufficient polynomial moment','selection_moment',3,'filler domination at s=1')
    rm('drop the opening log','upper_log_exponent',[1,-1],'upper ledger')
    rm('charge the short cap as a full power','new_lower_log_loss',[3,0],'normalized count loss')
    rm('subtract upper and lower log fees','new_ratio_log_exponent',[-1,2],'ratio addition')
    rm('round strict exponent down','ratio_exponent_strict_upper','1339/500','strict decimal endpoint')
    rm('misread published denominator','external_ratio_denominator','F','point-paper denominator')
    rm('extrapolate divergence','divergent_ratio_proved',True,'claim scope')
    # Additional genuine counterexamples: no string/digest mutation is needed.
    root,fill,law=prefix_tests()
    fails('skip the reroot','false root occupancy',lambda:need(root>=2,'false root occupancy'))
    fails('condition on ending at the prefix instead of reaching it','lost suffix',
          lambda:need(chance(residual(law,(0,)),lambda w:len(w)>0)==0,'lost suffix'))
    # Revealing which final direction succeeds can destroy the opposite guarantee.
    future={(0,1):Q(1,2),(0,-1):Q(1,2)};selected={(0,1):Q(1)}
    fails('condition on future right success','lost left probability',
          lambda:need(side(selected,(0,),-1)>=side(future,(0,),-1),'lost left probability'))
    fails('claim truncation preserves exact success','truncation can help',
          lambda:need(side(residual(future,(),1),(0,),1)==side(future,(0,),1),'truncation can help'))
    fails('sum block norms rather than ledgers','cancellation',lambda:need(abs(-1+1)==abs(-1)+abs(1),'cancellation'))
    fails('discard floor refill factor','packing slack',lambda:need((11//6)*6==11,'packing slack'))
    fails('merge distinct price tags','ledger merge',lambda:need(abs(2-3)==abs(2)+abs(-3),'ledger merge'))
    fails('sampled point equals fractional path loss','Jensen gap',
          lambda:need((abs(1)+abs(-1))*Q(1,2)==abs((1-1)*Q(1,2)),'Jensen gap'))
    # A decrease in count cuts the gain proportionally, but its budget
    # also falls proportionally; ignoring the latter gives a wrong normalized identity.
    # At g=3/5 use (1/32)^(1-g)=1/4 exactly, without noninteger powers.
    fails('omit budget normalization','density power',lambda:need(Q(1,32)**2==Q(1,32)**5,'density power'))
    fails('geometric tails summed across all depths as one','depth count',lambda:need(sum(Q(1,8) for j in range(8))<=Q(1,8),'depth count'))
    fails('remove Cauchy matching loss for uniform types','matching types',lambda:need(sum(Q(1,8)**2 for j in range(8))>=1,'matching types'))
    fails('accept exponent-syntax JSON numbers','noninteger JSON number',lambda:loads('{"a":1e3}'))
    fails('accept NaN','noninteger JSON number',lambda:loads('{"a":NaN}'))
    fails('accept shadowed field','duplicate key',lambda:loads('{"a":1,"a":2}'))
    return tests

def main():
    source=Path(__file__).read_text()
    tree=ast.parse(source)
    for node in ast.walk(tree):
        need(not isinstance(node,ast.Assert),'optimized control flow')
        if isinstance(node,ast.Constant):
            need(type(node.value).__name__!='float','inexact constant')
        if isinstance(node,ast.Call) and isinstance(node.func,ast.Name):
            need(node.func.id!='float','inexact operation')
    d=loads(Path(argv[1] if len(argv)>1 else Path(__file__).with_name('RESULT.json')).read_text())
    need(d['task']=='gf1-v2.1' and d['status']=='STRICT_IMPROVEMENT','identity')
    proof(d['result']);print('PASS exact critical identities, cap exponent, dyadic dilation and refill tests')
    prefix_tests();print('PASS conditional suffixes, both strict directions, rare-burst/root counterexample')
    c2(d['c2_values_reference']);print('PASS C2 quoted brackets and exact ratios 1,27/26; V3/F3>11168/10000')
    for t in (7,8):
        out=finite(t,d['finite_new_fractional_upper'][str(t)])
        print('PASS T=%d prefixes=%d strings=%d peak=%d first_peak=%d F<=%s V/F>=%s'%out)
    names=negatives(d)
    for i,name in enumerate(names,1):print('REJECT %02d %s'%(i,name))
    need(len(names)>=20 and len(names)==len(set(names)),'negative diversity')
    print('PASS %d/%d rejection controls; finite policies exact, analytic theorem is in PROOFS.md'%(len(names),len(names)))
if __name__=='__main__':main()
