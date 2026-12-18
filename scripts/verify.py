"""Exact certificate for the parity graph and both reductions. Python 3.9+."""
from collections import Counter
from itertools import product, combinations
from math import comb
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Checks require Python without -O.")

def unit(e=0,d=0,m=0):
    return Counter({(e,d,m):1})

def mul(A,B):
    out=Counter()
    for (e,d,m),a in A.items():
        for (g,f,n),b in B.items():
            out[e+g,d+f,m+n]+=a*b
    return out

def T(U,V,W):
    out=[Counter(),Counter()]
    for i,j,k in product(range(2),repeat=3):
        h=(i+j+k)%2
        out[h].update(mul(mul(U[i],V[j]),mul(W[k],unit(m=int(h+i+j+k==2)))))
    return out

def tree():
    X=unit(),unit(e=1)
    P=unit(),unit(d=1)
    L=T(X,X,X)
    E=T(L,L,P)
    C=T(E,X,X)
    H=T(C,L,P)
    return mul(C[0],H[0])+mul(C[1],H[1])

def independent_tree():
    # Enumerate all 2^9 choices on the spine edges and leaf edges.
    # For each vertex enumerate possible counts of external ones locally.
    spine=[(i,i+1) for i in range(4)]
    edges=spine+[(0,5),(0,6),(2,7),(4,8),(4,9)]
    free=[0,2,0,2,0,3,3,3,3,3]
    ports=[1,0,1,0,1,0,0,0,0,0]
    W=Counter()
    for bits in product(range(2),repeat=len(edges)):
        deg=[0]*10
        for (i,j),bit in zip(edges,bits):
            deg[i]+=bit
            deg[j]+=bit
        val=unit()
        for f,p,h in zip(free,ports,deg):
            R=Counter()
            for e in range(f+1):
                for d in range(p+1):
                    if (h+e+d)%2==0:
                        R[e,d,int(h+e+d==2)]+=comb(f,e)
            val=mul(val,R)
        W.update(val)
    return W

def certificate(W,row):
    P,F=Counter(),Counter()
    for (e,d,m),w in W.items():
        if row==1:
            P[e+2*m-2*d]+=w*10**(10+d-m)
        else:
            P[e+11-4*d]+=w*17**(10-m)
    assert min(P)==0
    if row==1:
        assert P[0]==10**10 and P[1]==0 and P[2]==22*10**9
    for i in range(20):
        if row==1:
            F[2*i]+=10**20*comb(19,i)
        else:
            F[10+2*i]+=17**17*comb(19,i)
    for i,c in P.items():
        for j,d in P.items():
            F[i+j]-=c*d
    D,a,b,skip=((56,0,1,2) if row==1 else (58,1,2,0))
    assert max(F)==D and F[D]!=0
    G=[0]*(D+1)
    for i,c in F.items():
        for j in range(i+1):
            for l in range(D-i+1):
                G[j+l]+=c*2**(D-i)*comb(i,j)*a**(i-j)*b**j*comb(D-i,l)
    assert G[:skip]==[0]*skip and min(G[skip:])>0
    assert sum(G)==sum(c*(a+b)**i*4**(D-i) for i,c in F.items())
    print("Row",row, "degree P",max(P),"degree F",D,"positive indices",skip,"through",D)
    print("smallest positive",min(G[skip:]),"at",G.index(min(G[skip:])))
    print("G[0], G[2], G[D]",G[0],G[2],G[D])
    print("smallest normalized",min(Q(G[i],comb(D,i)) for i in range(skip,D+1)))
    print("scaled P coefficients in ascending order", [P[i] for i in range(max(P)+1)])

def local():
    checks=0
    for p,q in product((1,2),repeat=2):
        for u,v,w,t in product(range(2),repeat=4):
            i,j=u+v,w+t
            if (i+p+q)%2 or (j+p+q)%2:
                continue
            r=i+2-j
            assert r%2==0
            assert p+q+Q(i+j,2)+2*int(i+j==0)>=3+int(r==2)
            checks+=1
    print("Labelled checker profiles",checks)
    pairs=list(combinations(range(4),2))
    for model in ['star','clique']:
        count=0
        for rails in product(range(2),repeat=3):
            h=sum(rails)
            best=100
            for s in (1,2):
                for vec in product(range(3),repeat=3 if model=='star' else 6):
                    deg=[*rails,s]
                    for (i,j),r in zip([(0,3),(1,3),(2,3)] if model=='star' else pairs,vec):
                        deg[i]+=r
                        deg[j]+=r
                    if any(v%2 for v in deg):
                        continue
                    count+=1
                    assert (h+s)%2==0
                    value=Q(h,2)+2*deg.count(0)
                    if model=='star':
                        value+=s+Q(sum(vec),2)
                        assert value>=4+int(h%2==0)
                    else:
                        value+=Q(3*s,2)+sum(vec)
                        assert value>=5+int(h%2==0)
                    best=min(best,value)
            assert best==(4 if model=='star' else 5)+int(h%2==0)
        print(model,"equation profiles after removal of doubled rails",count)
    for L,w in [(3,Q(1)),(5,Q(3))]:
        for a in product(range(3),repeat=L):
            if a.count(0)>1 or any((e+f)%2 for e,f in zip(a,a[1:])):
                continue
            assert sum(a)>=L-w+w*(1 if a[0]%2 else 2)
    print("Graphic path projection checks passed")
    assert Q(2*34+1,2*34)==Q(69,68)
    assert (35+20*2+1+Q(1,2))/(35+20*2+1)==Q(153,152)
    print("Limiting ratios",Q(69,68),Q(153,152))

if __name__=='__main__':
    W=tree()
    assert W==independent_tree()
    assert sum(W.values())==2**21
    assert all(W[19-e,3-d,m]==c for (e,d,m),c in W.items())
    print("Agreed on",len(W),"monomials from",sum(W.values()),"local assignments")
    for row in (1,2):
        certificate(W,row)
    local()
