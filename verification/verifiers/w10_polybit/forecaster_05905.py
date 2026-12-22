"""Exact private-draw binary forecaster. Noarov v1 Algorithms 1-3 with a
different uniform phase table budget (#raw states <= phase size). No priors.
predict() advances the proposal clock; finish() uses the sampled price only.
Supply an independent getrandbits(k) to play(). Fractions and integers only."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache

def power(k):
    return F(1 << k) if k >= 0 else F(1, 1 << -k)
def floorlog(i):
    if i < 1: raise ValueError("positive integer required")
    return i.bit_length()-1
def chosen_B(N):
    if N < 1: raise ValueError("bad phase")
    B=2
    while (2+2*floorlog(2*B))**(2*B)<=N: B*=2
    return B
def succ(B, state, rank, w):
    # encoded values: 0 = absent; j=1,...,2b+1 means weight 2^(j-b-1)
    n=B//2; b=floorlog(B)
    p=list(state[:n]); m=list(state[n:])
    for i in range(rank+1,n): p[i]=0
    for i in range(rank): m[i]=0
    p[rank]=max(p[rank],w); m[rank]=max(m[rank],2*b+2-w)
    return tuple(p+m)
def class_(B, state):
    n=B//2
    def mass(s): return sum(1<<(j-1) for j in s if j)
    # Entries scaled by B. Return exponent of upward-rounded maximum.
    return max(0,(max(B,mass(state[:n]),mass(state[n:]))-1).bit_length()-floorlog(B))
@lru_cache(None)
def tables(B):
    if B==2: return None
    b=floorlog(B); n=B//2; E=2*b+2
    states=list(product(range(E),repeat=B))
    # Direct base-E indexing avoids any need for a hash-time assumption.
    def ix(s):
        a=0
        for d in s:a=a*E+d
        return a
    cls=[class_(B,s) for s in states]
    trans=[[[ix(succ(B,s,a,w)) for w in range(1,E)] for a in range(n)] for s in states]
    S=len(states); eternal=S+1; life=[eternal]*S
    for j in range(S):
        new=[i for i in range(S) if life[i]==eternal and
             any(all(cls[k]>cls[i] or (cls[k]==cls[i] and life[k]<j)
                     for k in choices) for choices in trans[i])]
        if not new: break
        for i in new:life[i]=j
    def select(choices):
        j=min(range(E-1),key=lambda j:(cls[choices[j]],-life[choices[j]],j))
        return j-b,choices[j]
    return [[select(choices) for choices in row] for row in trans]
class Node:
    def __init__(self,B):
        self.side=['R']*B; self.cnt=[0]*B; self.child=[None]*B; self.game={}
class Grid:
    def __init__(self): self.q=0
    def query(self,xi):
        if not 0<xi<1: raise ValueError("query outside open interval")
        self.q+=1; q=self.q
        if q&(q-1)==0:
            self.B=chosen_B(q); self.table=tables(self.B); self.root=Node(self.B)
        B=self.B; N=self.root; n=1; z=0
        while True:
            n*=B; absolute=int(xi*n); r=absolute%B
            for j in range(r%2,B,2):
                side='L' if j<r else 'R' if j>r else N.side[r]
                if side!=N.side[j]:
                    N.side[j]=side; N.cnt[j]=0; N.child[j]=None
            k=N.cnt[r]+1; M=1<<floorlog(k); key=(r%2,N.side[r],M)
            if B>2:
                w,new=self.table[N.game.get(key,0)][r//2]; N.game[key]=new; z+=w
            N.cnt[r]=k
            if M==k:N.child[r]=None
            if M<=n*n*max(1<<(2*abs(z)),floorlog(n)**3):
                shifted=min(n-1,max(0,absolute+(-1 if z>=0 else 1)))
                return F(2*shifted+1,2*n)
            if N.child[r] is None:N.child[r]=Node(B)
            N=N.child[r]
def denom(p): return p.denominator//2
def score(t,p,R,D):
    Q=1<<(2*floorlog(t)); h=F(1,denom(p))
    x=h*max(F(0),abs(R)-2-4*h*D)/64
    if x>=floorlog(Q):return F(Q)
    k=int(x); return power(k)*(1+x-k)
def ticks(q,x):
    a,b=divmod(q*x.numerator,x.denominator)
    return a+int(2*b>x.denominator)
class Forecaster:
    def __init__(self):
        self.t=0; self.g=Grid(); self.R={}; self.D={}; self.pending=None
    def predict(self):
        if self.pending is not None: raise ValueError("unfinished round")
        self.t+=1; t=self.t
        pos=[p for p,r in self.R.items() if r>1]
        neg=[p for p,r in self.R.items() if r< -1]
        def left(p):return p-F(1,2*denom(p))
        def right(p):return p+F(1,2*denom(p))
        a=min(pos,key=lambda p:(-left(p),p)) if pos else None
        b=min(neg,key=lambda p:(right(p),p)) if neg else None
        L=left(a) if a is not None else F(0); U=right(b) if b is not None else F(1)
        prop=None; sole=None
        if L<U:
            prop=self.g.query((L+U)/2); bal=self.R.get(prop,0)
            if abs(bal)<=1:sole=prop
            elif bal>0:a=prop
            else:b=prop
        if sole is None:
            if a is None:sole=b
            if b is None:sole=a
        Q=1<<(2*floorlog(t))
        if sole is not None: prices=((sole,Q),)
        else:
            if a is None or b is None:raise RuntimeError("no candidates")
            f=score(t,a,self.R[a],self.D[a]); s=score(t,b,self.R[b],self.D[b])
            j=ticks(Q,s/(f+s)); prices=tuple((p,m) for p,m in ((a,j),(b,Q-j)) if m)
        self.pending=prop,prices,Q
        return prices,Q
    def finish(self,p,y):
        if self.pending is None or y not in (0,1):raise ValueError("invalid round")
        prop,prices,_=self.pending
        if p not in dict(prices):raise ValueError("unoffered price")
        self.R[p]=self.R.get(p,0)+y-p
        self.D[p]=0 if abs(self.R[p])<=1 else self.D.get(p,0)+int(p==prop)
        self.pending=None
    def draw(self,getrandbits):
        if self.pending is None:raise ValueError("call predict first")
        _,ps,Q=self.pending
        if len(ps)==1:return ps[0][0]
        return ps[0][0] if getrandbits(floorlog(Q))<ps[0][1] else ps[1][0]
    def play(self,choose_y,getrandbits):
        """Opponent selects outcome from public distribution, before fresh private coins."""
        prices,Q=self.predict(); y=choose_y(prices,Q); p=self.draw(getrandbits)
        self.finish(p,y); return p,y
