"""Design search only; never imported by the certificate. CPU/Python stdlib."""
from math import log2
def scan(r, f, q):
    best = (-1,None)
    for i in range(1,10000):
        p=i/10000; h=-p*log2(p)-(1-p)*log2(1-p)
        j=h+p*log2(q); w=h+(1-p)*log2(f); H=max(w,j/(2-r))
        if j>0: best=max(best,((H+j/r)/(h+2*H),p))
    return best
if __name__=='__main__':
    for r in [1,1.5]:
        for name,f,q in [('line',2,.5),('triangle',3,2/3),('rotating',2,2**(-2/3))]:
            g,p=scan(r,f,q); print('%s r=%s grid=9999 top=%.12f p=%.4f'%(name,r,g,p))

def mixed_scan(r):
    # Finite heterogeneous product screen. Includes the symmetric choice. The
    # guard entries are the actual registered per-coordinate probabilities.
    from itertools import product
    from math import comb
    choices=[(128,l,theta) for l in (8,14,30) for theta in (.3,.5,.7)]
    choices += [(256,l,theta) for l,theta in ((12,.4),(26,.5),(60,.5))]
    best=(-1,()); total=0
    for parts in product(choices,repeat=3):
        a=0;w=0;fees=[0,0,0]
        for anchor,(m,l,theta) in enumerate(parts):
            h=log2(comb(m,l)); a+=h;w+=(8*(2*m+2)*(comb(m,l)<<(m-l))+8).bit_length()
            fees[(anchor+1)%3]+=l*log2(theta);fees[(anchor+2)%3]+=l*log2(1-theta)
        j=a+min(fees);H=max(w,j/(2-r));g=(H+j/r)/(a+2*H)
        total+=1;best=max(best,(g,parts))
    return total,best
if __name__=='__main__':
    for r in (1,1.5):
        k,(g,v)=mixed_scan(r);print('heterogeneous finite types r=%s count=%s top=%.12f parts=%s'%(r,k,g,v))
