"""A second evaluation of both primal policies; independent of backward and primal()."""
from fractions import Fraction as Q
from itertools import product

def fractional(seal, f):
    def unpack(v):
        q = f.K(v[1:],v[0])
        f.need(f.encode(q)==v, "noncanonical tower element")
        return q
    laws = [[(unpack(p),unpack(z)) for p,z in row] for row in seal["policy"]]
    prices = {p for row in laws for p,_ in row}
    value = unpack(seal["value"])
    f.need(len(laws)==7 and len(prices)==11)
    for row in laws:
        f.need(len({p for p,_ in row})==len(row) and all(0<=p<=1 and z>0 for p,z in row)
               and sum(z for _,z in row)==1)
    for word in product(range(2),repeat=3):
        h = 0
        ledger = dict.fromkeys(prices,0)
        for bit in word:
            for p,z in laws[h]:
                ledger[p] += z*(bit-p)
            h = 2*h+1+bit
        f.need(sum(map(abs,ledger.values()))==value, "forward F3 leaf")
    return value

def adaptive(c, v):
    # Group states bottom-up, choose a maximizing outcome at each public history;
    # then transport probability forward under that chosen opponent.
    nodes=c["policy"]
    depth={0:0}
    ledger={0:{}}
    rows={}
    for i,row in enumerate(nodes):
        v.need(i in depth and (not row)==(depth[i]==5), "topology")
        rows[i]=[]
        for p,w,l,r in row:
            x=v.exact(p); weight=v.exact(w)
            for y,k in enumerate((l,r)):
                v.need(k>i and k not in depth, "non-tree branch")
                depth[k]=depth[i]+1
                b=dict(ledger[i]); b[x]=b.get(x,0)+y-x; ledger[k]=b
            rows[i].append((weight,l,r))
        if row: v.need(sum(w for w,l,r in rows[i])==1)
    J={}; arg={}
    for i in reversed(range(len(nodes))):
        if not rows[i]:
            J[i]=sum(map(abs,ledger[i].values())); continue
        left=sum(w*J[l] for w,l,r in rows[i])
        right=sum(w*J[r] for w,l,r in rows[i])
        arg[i]=int(right>left); J[i]=max(left,right)
    path={0:1}; prob=cost=0
    for i in range(len(nodes)):
        h=path.get(i,0)
        if not rows[i]:
            prob+=h;cost+=h*sum(map(abs,ledger[i].values()));continue
        for w,l,r in rows[i]:
            path[(l,r)[arg[i]]]=h*w
    v.need(prob==1 and cost==J[0]==v.exact(c["upper"]), "forward V5 transport")
    return sum(not r for r in nodes), sum(not nodes[i] and p>0 for i,p in path.items())
