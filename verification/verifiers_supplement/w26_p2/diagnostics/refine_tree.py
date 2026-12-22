"""Primal optimization for fixed oriented trees with exact postorder output."""
import numpy as np,sys,math
def read(path):
    a=[]
    for line in open(path):
        i,l,r,p=map(int,line.split())
        a.append((i,l,r,p/10**8))
    return a

def prune(tree):
    out=[]
    def visit(j):
        i,l,r,p=tree[j]
        if l<0:out.append((i,l,r,p))
        elif p<1.e-9:return visit(r)
        elif 1-p<1.e-9:return visit(l)
        else:
            a=visit(l);b=visit(r)
            out.append((i,a,b,p))
        return len(out)-1
    visit(len(tree)-1)
    return out

def oracle(t,q=1.22,n=8):
    # relative to arbitrary suffix interval conditions. M_j also holds if the
    # first child and the rest are strictly in the required direction.
    nodes=[k for k,(_,l,_,_) in enumerate(t) if l>=0]
    N=len(nodes)
    a=np.array([t[k][3] for k in nodes])
    idx={k:j for j,k in enumerate(nodes)}
    def run(p):
        X=np.zeros((len(t),2*n+2)); val=np.zeros(len(t))
        g=np.zeros((len(t),2*n+2));dval=np.zeros(len(t))
        L=np.zeros(len(t));R=np.zeros(len(t))
        for k,(i,l,r,_) in enumerate(t):
            if l<0:
                X[k,:i]=1;X[k,n+1+i+1:]=1
                continue
            a=p[idx[k]]
            m=X[l]*a+X[r]*(1-a)
            X[k,:i]=m[:i];X[k,n+1+i+1:]=m[n+1+i+1:]
            L[k]=m[i];R[k]=m[n+1+i]
            val[k]=(L[k]*R[k])**q+a*val[l]+(1-a)*val[r]
        dval[-1]=1
        grad=np.zeros(N)
        for k in nodes[::-1]:
            i,l,r,_=t[k];a=p[idx[k]]
            z=g[k].copy()
            z[i:n+1+i+1]=0
            v=dval[k]*q*(L[k]*R[k])**(q-1)
            z[i]=v*R[k];z[n+1+i]=v*L[k]
            grad[idx[k]]=dval[k]*(val[l]-val[r])+z@(X[l]-X[r])
            dval[l]+=a*dval[k];dval[r]+=(1-a)*dval[k]
            g[l]+=a*z;g[r]+=(1-a)*z
        return val[-1],grad,dval[nodes]
    z,g,w=run(a)
    for k in range(1500):
        direction=g/np.maximum(1e-20,w)
        d=1
        while d>=1.e-9:
            b=(a+direction*d).clip(0,1)
            j,h,c=run(b)
            if j>z+1e-15:break
            d*=.5
        else:break
        a,z,g,w=b,j,h,c
    print('vertices',len(t),'score',1+z,'steps',k)
    return [(i,l,r,a[idx[k]] if l>=0 else 0) for k,(i,l,r,_) in enumerate(t)]
def write(path,t):
    with open(path,'w') as f:
        for i,l,r,p in t:print(i,l,r,round(p*10**8),file=f)
if __name__=='__main__':
    a=read('trial8.tree')
    t=prune(a)
    t=prune(oracle(t))
    t=prune(oracle(t))
    write('primal8.cert',t)
