"""Extract a sparse rational dual from the exploratory 8-letter iteration."""
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
unit=10**9
W=[z*10**6 for z in [0,25,90,185,310,445,540]]
B=len(W);m=6;N=B**(m-1)
with open('candidate_grid.txt') as f:
    f.readline();f.readline()
    table=[round(F(v)*unit) for v in f]
if len(table)!=m*N:raise ValueError('states')
def rev(z):return sum((z//B**i%B)*B**(4-i) for i in range(5))
flip=[rev(z) for z in range(N)]
bill=[sum(W[z//B**i%B] for i in range(5)) for z in range(N)]
for i in range(3):
    for z in range(N):
        a=i*N+z;b=(m-i-1)*N+flip[z]
        table[a]=table[b]=max(table[a],table[b],bill[z])
def child(i,z,j,a):
    if j<i:return j*N+z%B**j+(z//B**i)*B**i+a*B**(i-1)
    return j*N+z%B**i+(z//B**j)*B**j+a*B**i
def mirror(id):
    i,z=divmod(id,N)
    return id if i<3 else (5-i)*N+flip[z]
for k in range(10):
    changed=0
    for id in range(3*N):
       i,z=divmod(id,N)
       v=max(table[child(i,z,j,0)] for j in range(m) if j!=i)
       if v>table[id]:
           table[id]=table[(5-i)*N+flip[z]]=v
           changed+=1
    print('closure',k,changed)
    if not changed:break
def useful(price):
    h=[]
    for t in range(B):
        while len(h)>1:
            a,b=h[-2:]
            if (price[b]-price[a])*(W[t]-W[b]) < (price[t]-price[b])*(W[b]-W[a]):break
            h.pop()
        h.append(t)
    ans=1
    for a,b in zip(h,h[1:]):
        if price[b]-price[a]>=W[b]-W[a]:break
        ans|=1<<b
    return ans
stack=set(i*N for i in range(3));cert={};cnt=Counter()
while stack:
    id=stack.pop()
    if id in cert:continue
    i,z=divmod(id,N)
    bits=[]
    for left in (True,False):
        js=range(i) if left else range(i+1,m)
        fixed=bill[z//B**i] if left else bill[z%B**i]
        price=[]
        for a in range(B):
            price.append(max([fixed+W[a]]+[table[child(i,z,j,a)] for j in js]))
        mask=useful(price)
        bits.append(mask)
        for a in range(B):
            if mask & (1<<a):
                for j in js:
                    node=mirror(child(i,z,j,a))
                    if node not in cert:stack.add(node)
    cert[id]=(table[id],*bits)
    cnt[tuple(b.bit_count() for b in bits)]+=1
print(len(cert),'of',3*N,'vertices',sum((a*b)*n for (a,b),n in cnt.items()),'F0',cert[0])
print(cnt)
with open('dual8.cert','w') as f:
    for k,v in sorted(cert.items()):
        print(k,*v,file=f)
