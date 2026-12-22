"""Independent integer-weight finite test of all seven guided-prefix couplings."""
from collections import Counter
from itertools import product
from fractions import Fraction as F
from math import prod

def need(ok,msg):
    if not ok:raise ValueError(msg)

def run():
    keys=[(),(0,),(1,),(0,0),(0,1),(1,0),(1,1)]
    real={s:Counter() for s in keys}; shadow={s:Counter() for s in keys}
    total=0;states=0
    for flags,lens in product(product((0,1),repeat=3),product((0,1,2),repeat=4)):
        weight=prod((2,1)[f] for f in flags)*prod((3,1,2)[l] for l in lens)
        tokens=[(j,)*lens[j] for j in range(4)]
        for root,a,b in product(range(4),range(2),range(2)):
            total+=weight;states+=1
            which=(a,b)
            def child(i,last):
                return sum(tokens[2*i:2*i+last+1],())
            def ordinary(i):
                return child(i,which[i] if flags[i+1] else 1)
            def prefix(i,j):
                return (() if i==0 else ordinary(0))+child(i,j)
            if flags[0]:real[()][prefix(*divmod(root,2))]+=weight
            for i in range(2):
                if not flags[0] and flags[1+i]:real[i,][prefix(i,which[i])]+=weight
                for j in range(2):
                    tr=prefix(i,j)
                    if not flags[0] and not flags[1+i]:real[i,j][tr]+=weight
                    shadow[()][tr]+=weight;shadow[i,][tr]+=weight;shadow[i,j][tr]+=weight
    histograms=0
    for s in keys:
        sr,ss=sum(real[s].values()),sum(shadow[s].values())
        need(F(sr,total)==(F(1,3),F(2,9),F(4,9))[len(s)],'selection rate')
        need(real[s].keys()==shadow[s].keys(),'probe support equality')
        for path,w in real[s].items():
            need(w*ss==sr*shadow[s][path],'conditional transcript law')
        histograms+=len(real[s])
    return states,len(keys),histograms
if __name__=='__main__':
    print('PASS exact mixed-length probe prefixes: states=%d nodes=%d histogram_entries=%d'%run())

def stopped_ledger():
    # Integer units (multiply all simplex points and categorical outcomes by 12).
    mu=(4,4,4); prices=[mu,(4,3,5),(4,5,3),(5,4,3)]
    vectors=[]
    for q in prices:
        drift=tuple(a-b for a,b in zip(mu,q))
        v=(drift[1]-drift[2],drift[2]-drift[0],drift[0]-drift[1]) if any(drift) else (1,-1,0)
        need(sum(v)==0 and sum(a*b for a,b in zip(drift,v))==0,'local transverse')
        vectors.append(v)
    vv=uu=0;states=0;used=set()
    for path in product(range(3),repeat=6):
        counts=[0]*4;B=[[0]*3 for q in prices];M=[[0]*3 for q in prices];W=[0]*4
        for j,y in enumerate(path):
            p=(j+sum((t+1)*v for t,v in enumerate(path[:j])))%4
            counts[p]+=1;used.add(p)
            for h in range(3):
                b=12*int(h==y)-prices[p][h];m=12*int(h==y)-mu[h]
                B[p][h]+=b;M[p][h]+=m;W[p]+=vectors[p][h]*b
            if abs(W[p])>=40:break
        for p,q in enumerate(prices):
            need(all(B[p][h]-M[p][h]==counts[p]*(mu[h]-q[h]) for h in range(3)),'local drift decomposition')
            need(W[p]==sum(a*b for a,b in zip(vectors[p],M[p])),'masked local martingale')
        vv+=sum(x*x for x in W)
        uu+=sum(48*counts[p]*sum(z*z for z in vectors[p]) for p in range(4))
        states+=1
    need(vv==uu and vv>0 and len(used)==4,'exact stopped quadratic variation')
    return states,len(used),F(vv,states)
if __name__=='__main__':
    print('PASS adaptive exact-price stopped ledger: paths=%d distinct_prices=%d E_sum_W2=%s'%stopped_ledger())
