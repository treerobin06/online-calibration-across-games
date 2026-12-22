#!/usr/bin/env python3
"""Exact Fraction checker for the v55 K=3 outer-r=3/2 eight-ray S19 route."""
from fractions import Fraction as F
from itertools import product, permutations
import json
Z=F(0); ONE=F(1); R=F(3,2); C=R-ONE; Q=F(212,125); H=F(731,2000); KAP=C*C
TVAL=R*(2*Q-ONE)-H; APRIME=ONE+3*H-2*Q+2*Q*KAP
PI_LO=F(333,106); X_LO=PI_LO*H
COS8=ONE-X_LO*X_LO*F(1,2)+X_LO**4*F(1,24)-X_LO**6*F(1,720)+X_LO**8*F(1,40320)
PRESSURE_RHS=ONE-ONE/Q; PRESSURE_GAP=PRESSURE_RHS-COS8
ANGLE_B=2-4*(ONE-ONE/Q)*(ONE-ONE/Q); ANGLE_SLACK=2-ANGLE_B*ANGLE_B
BASELINE=F(46,81); RATE=(ONE-(2-R)/(3+H))/R; PURE=F(5677,10000)
def need(value,message):
    if not value: raise ValueError(message)
def reserve(a,b): return max(a+b,F(3,2)*a-F(5,3)*b)
def costs(a,b):
    dval=reserve(a,b); shared=(-APRIME-C)*a-b+(ONE-H)*(dval-2*a)
    both=[shared+min(KAP*a+(TVAL-C)*w,a-(ONE+C)*w) for w in (Z,b)]
    return both+[(-APRIME+2*H)*a-b-(H+C)*dval]
def raw(a,b,xval):
    meanfree=xval-a; ns=[meanfree,meanfree-b]; dval=reserve(a,b); unit=(2+H)*xval
    logs=[-(ONE-KAP)*a-R*(meanfree-nval) for nval in ns]
    allrun=ns[1]+H*ns[0]+(ONE-H)*dval-2*Q*logs[0]; out=[]
    for j in (0,1):
        direct=ns[1-j]+(H+R)*ns[j]+(ONE-H)*dval+(ONE-2*Q)*logs[j]-C*xval
        cross=allrun+R*ns[j]-C*xval; out.append(min(direct,cross)-unit)
    return out+[allrun+xval-R*dval-unit]
def pressure_check():
    need(F(333,106)<F(355,113),"pi bracket"); need(Z<H<F(1,2),"h domain"); need(Q>ONE,"q domain"); need(ANGLE_B>Z and ANGLE_SLACK>Z,"angle pressure")
    need(PRESSURE_GAP>Z,"cosine pressure"); need(COS8<PRESSURE_RHS,"cosine upper")
    return {"pi_lower":str(PI_LO),"x_lower":str(X_LO),"cos_upper_order8":str(COS8),"rhs":str(PRESSURE_RHS),"gap":str(PRESSURE_GAP)}
def finite_shapes():
    cases=0; capcases=0; coupon_checks=0
    for x0 in range(5,29):
        xval=F(x0)
        for m0 in range(5,x0+1):
            mval=F(m0); aval=xval-mval; hcap=(2-R)*xval+R*mval
            need(2*mval<=hcap<=xval+mval,"capacity range"); need(R*mval-C*xval-hcap==-xval,"powered opening"); capcases+=1
            for n0 in range(5,m0+1):
                bval=mval-n0; got=costs(aval,bval); need(got==raw(aval,bval,xval),"raw bill identity"); need(max(got)<=Z,"cone bill"); cases+=1
                for nval in (mval,mval-bval):
                    wval=mval-nval; need(C*(hcap-xval-nval)==-KAP*aval+C*wval,"placement multiplier"); need(-(ONE-KAP)*aval-R*wval<=Z,"placement floor")
                    for ell in range(int(nval)+1): need(R*ell-C*xval<=ell+C*(nval-xval),"coupon"); coupon_checks+=1
    return cases,capcases,coupon_checks
def game():
    first=(F(1,3),)*3; future=(F(1,6),F(1,2),F(1,3)); profiles=[(F(1,4),F(1,4),F(1,2)),(F(3,10),F(3,10),F(2,5)),future]; direction=(1,-1,0); names=("mass","end_abs","terminal_signed","signed_drift","harm","root_score","miss","tagged"); stats=dict.fromkeys(names,Z)
    for outcomes in product(range(3),repeat=4):
        balances=[[Z]*3 for profile in profiles]; probability=ONE; drift=Z; harm=Z; miss=Z; tagged=Z
        for index,outcome in enumerate(outcomes):
            mean=first if index<2 else future
            if index==0: selected=0
            elif index==1: selected=0 if outcomes[0]==0 else 1
            else:
                options=[idx for idx,sign in enumerate(signs) if sign>0]; selected=options[0] if options and (index==2 or outcomes[2]!=0) else 2
                if selected<2:
                    delta=signs[selected]*sum(direction[a]*(mean[a]-profiles[selected][a]) for a in range(3)); harm+=max(Z,-delta); drift+=delta; tagged+=1
                else: miss+=1
            probability*=mean[outcome]
            for a in range(3): balances[selected][a]+=int(outcome==a)-profiles[selected][a]
            if index==1: ends=[bal[0]-bal[1] for bal in balances[:2]]; signs=[(val>Z)-(val<Z) for val in ends]
        for balance in balances: need(sum(balance)==Z,"ledger")
        signed=sum(sign*(balance[0]-balance[1]) for sign,balance in zip(signs,balances)); score=sum(abs(value) for balance in balances for value in balance); need(score>=signed,"dual norm")
        for name,value in zip(names,[ONE,sum(map(abs,ends)),signed,drift,harm,score,miss,tagged]): stats[name]+=probability*value
    need(stats["mass"]==ONE,"mass"); need(stats["end_abs"]+stats["signed_drift"]==stats["terminal_signed"],"predictability"); need(stats["harm"]==-stats["signed_drift"] and stats["harm"]>Z,"adverse billing"); need(stats["miss"]+stats["tagged"]==2,"tags"); need(stats["root_score"]>=stats["end_abs"]-stats["harm"],"signed transfer")
    return {name:str(stats[name]) for name in names}
def planar():
    corners=((2,0),(-1,1),(-1,-1)); laws=[(path,F(1,6)) for path in permutations(corners,1)]+[(path,F(1,12)) for path in permutations(corners,2)]; directions=[(i,j) for i in range(-12,13) for j in range(-12,13) if i or j]
    def positive(path,direction): return all(direction[0]*xval+direction[1]*yval>0 for xval,yval in path)
    root=min(sum(weight for path,weight in laws if positive(path,direction)) for direction in directions); need(root==F(1,6),"planar guard")
    return {"paths":len(laws),"directions":len(directions),"min_root_one_sided":str(root),"mean_children":str(sum(weight*(1+len(path)) for path,weight in laws))}
def expected_certificate():
    pressure=pressure_check(); x1=(ONE-KAP)/(TVAL+ONE); rays=[[1,0],[6,1],[563,100],[50,9],[16,3],[3,1],[2,1],[0,1]]; ray_costs=[[str(value) for value in costs(F(a),F(b))] for a,b in rays]
    need(x1==F(100,563),"first knot"); need(x1<F(3,16),"knot order"); need(F(3,16)<F(1,2),"second knot"); need(TVAL==F(1289,400),"t parameter"); need(APRIME==-F(179,400),"a parameter"); need(all(max(costs(F(a),F(b)))<=Z for a,b in rays),"cone rays")
    cases,capcases,coupon_checks=finite_shapes(); need(RATE==F(11462,20193),"rate"); need(RATE<BASELINE,"strict improvement"); need(RATE<PURE,"pure power"); witness=game(); star=planar(); interp_n=16; interp_t=64; p1=ONE-F(1,16); probs=[(p1,(ONE-p1)*F(i,interp_n),(ONE-p1)*(ONE-F(i,interp_n))) for i in range(interp_n)]; ys=[interp_t*sum(abs(int(k0==0)-aval) for k0,aval in enumerate(prob)) for prob in probs]; need(len(set(probs))==interp_n,"interpolation distinct"); need(all(sum(prob)==ONE for prob in probs),"interpolation mass"); need(ys==[8]*interp_n,"interpolation balance"); need(sum(value*value for value in ys)==interp_n*interp_t,"interpolation square")
    return {"theorem":"s19-route-b-k3-r32-v55","route":"B-shape-kappa-fan-optimization","r":str(R),"q":str(Q),"h":str(H),"kappa":str(KAP),"t":str(TVAL),"A_prime":str(APRIME),"angle_squared_slack":str(ANGLE_SLACK),"pressure":pressure,"cone_rays":rays,"cone_costs":ray_costs,"dyadic_shapes":cases,"capacities":capcases,"coupon_checks":coupon_checks,"upper_limsup":str(RATE),"baseline":str(BASELINE),"pure_power":str(PURE),"signed_paths":81,"signed_witness":witness,"star":star,"exact_interp":{"T":interp_n*interp_t,"N":interp_n,"b":8}}
def check_certificate(data): need(data==expected_certificate(),"certificate mismatch")
def negative_controls(data):
    mutations=[]
    for key,value in (("q","169/101"),("h","367/1001"),("r","4/3"),("kappa","1/3"),("t","3"),("A_prime","-1/2"),("dyadic_shapes",2599),("capacities",299),("coupon_checks",76049),("upper_limsup","46/81"),("baseline","5/9"),("pure_power","5676/10000")):
        bad=json.loads(json.dumps(data)); bad[key]=value; mutations.append(bad)
    for key,value in (("pi_lower","3"),("x_lower","1"),("cos_upper_order8","1"),("rhs","1/2"),("gap","0")):
        bad=json.loads(json.dumps(data)); bad["pressure"][key]=value; mutations.append(bad)
    for index in range(8):
        bad=json.loads(json.dumps(data)); bad["cone_rays"][index][0]+=1; mutations.append(bad)
    for index in range(8):
        bad=json.loads(json.dumps(data)); bad["cone_costs"][index][0]="0"; mutations.append(bad)
    for key,value in (("paths",8),("directions",623),("min_root_one_sided","1/5"),("mean_children","2")):
        bad=json.loads(json.dumps(data)); bad["star"][key]=value; mutations.append(bad)
    bad=json.loads(json.dumps(data)); bad["signed_witness"]["harm"]="0"; mutations.append(bad)
    bad=json.loads(json.dumps(data)); bad["exact_interp"]["T"]=1023; mutations.append(bad)
    killed=0
    for bad in mutations:
        try: check_certificate(bad)
        except ValueError: killed+=1
    need(killed==len(mutations) and killed>=20,"negative controls"); return killed
def main():
    with open("CERT.json","r",encoding="utf8") as handle: cert=json.load(handle)
    with open("RESULT.json","r",encoding="utf8") as handle: result=json.load(handle)
    check_certificate(cert); need(result["certificate"]==cert,"result certificate"); killed=negative_controls(cert); output={"module":"v55_k3_r32_push_below_0565","status":"PROMOTE_L1","upper_limsup":cert["upper_limsup"],"baseline":cert["baseline"],"pure_power":cert["pure_power"],"negative_controls":killed,"dyadic_shapes":cert["dyadic_shapes"],"capacities":cert["capacities"],"coupon_checks":cert["coupon_checks"]}; print(json.dumps(output,sort_keys=True,indent=2))
if __name__=="__main__": main()
