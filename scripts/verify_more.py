"""Independent small-gadget and all-assignment certificate checks. Python 3.9+."""
from itertools import product,combinations
from math import comb
from fractions import Fraction as Q
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O.")

def all_bits():
    # a indicates no unanimous zero triple, t counts split triples,
    # c indicates that the two unanimous colours both occur.
    block=Counter()
    for bits in product(range(2),repeat=9):
        triples=[sum(bits[j:j+3]) for j in range(0,9,3)]
        a=int(0 not in triples)
        t=sum(0<i<3 for i in triples)
        c=int(0 in triples and 3 in triples)
        block[sum(bits),a,t,c]+=1
        for s in product(range(2),repeat=3):
            for port in range(2):
                mixed=sum(triples[i]+s[i] in (1,2,3) for i in range(3))
                mixed+=int(sum(s)+port in (1,2,3))
                assert mixed>=t+c
                assert port-mixed<=a-t
    print("All 8192 local star assignments passed")
    for row in (1,2):
        P=Counter()
        F=Counter()
        D,l,h,prefix=(28,0,3,2) if row==1 else (18,3,5,0)
        for (j,a,t,c),number in block.items():
            if row==1:
                P[j+4*(t-a)]+=number*Q(4)**(2+a-t)
            else:
                P[j+3-6*(a+c)]+=number*Q(32)**(3-t-c)
        assert min(P)==0 and all(v.denominator==1 for v in P.values())
        for i in range(10):
            F[2*i]+=(256 if row==1 else 32**5)*comb(9,i)
        for i,A in P.items():
            for j,B in P.items():
                F[i+j]-=A*B
        assert max(F)==D
        G=[0]*(D+1)
        for i,v in F.items():
            for j in range(i+1):
                for k in range(D-i+1):
                    G[j+k]+=v*5**(D-i)*comb(i,j)*l**(i-j)*h**j*comb(D-i,k)
        assert G[:prefix]==[0]*prefix and min(G[prefix:])>0
        print("Row",row,"integer P",[int(P[i]) for i in range(max(P)+1)])
        print("positive range",prefix,"to",D,"minimum",min(G[prefix:]),"at",G.index(min(G[prefix:])))
        assert min(G[prefix:])==[30899047851562500000000,829200969547092328448][row-1]

checker=[(0,4),(4,2),(2,5),(5,6),(6,3),(3,7),(7,1),(0,6),(1,5)]
equation=[(0,1),(0,5),(1,4),(2,4),(2,5),(3,4),(3,5)]
def zero_deficit(n,edges):
    table=Counter()
    for mask in product(range(2),repeat=len(edges)):
        parent=list(range(n))
        def root(i):
            while parent[i]!=i:
                i=parent[i]
            return i
        deg=[0]*n
        for bit,(i,j) in zip(mask,edges):
            if bit:
                a,b=root(i),root(j)
                if a==b:
                    break
                parent[a]=b
                deg[i]+=1
                deg[j]+=1
        else:
            if all(x==2 for x in deg[4:]) and all(x in [1,2] for x in deg[:4]):
                table[tuple(i for i in range(4) if deg[i]==1)]+=1
    return dict(table)

def verify_graphic():
    patterns=0
    for vec in product(range(3),repeat=len(checker)):
        deg=[0]*8
        adj=[set() for _ in range(8)]
        for f,(i,j) in zip(vec,checker):
            deg[i]+=f
            deg[j]+=f
            if f:
                adj[i].add(j)
                adj[j].add(i)
        if any(x%2 or not x for x in deg[4:]):
            continue
        ext=[x%2 for x in deg[:4]]
        seen=set()
        credit=0
        for i in range(8):
            if i in seen:
                continue
            part=set()
            todo=[i]
            while todo:
                j=todo.pop()
                if j not in part:
                    part.add(j)
                    todo.extend(adj[j]-part)
            seen.update(part)
            if not any(ext[j] for j in part if j<4):
                credit+=2
        mix=(ext[0]+ext[1]+2-ext[2]-ext[3]==2)
        assert sum(vec)+Q(sum(ext),2)+credit>=8+int(mix)
        patterns+=1
    print("Graphic eight-vertex checker profiles",patterns)
    for t in product(range(3),repeat=5):
        if t.count(0)<=1 and all((a+b)%2==0 for a,b in zip(t,t[1:])):
            assert sum(t)>=(5 if t[0]%2 else 8)
    for vec in product(range(3),repeat=len(equation)):
        deg=[0]*6
        for f,(i,j) in zip(vec,equation):
            deg[i]+=f
            deg[j]+=f
        if any(x%2 or not x for x in deg[4:]):
            continue
        h=sum(x%2 for x in deg[:3])
        assert h%2==deg[3]%2
        assert sum(vec)+Q(h,2)+2*deg[:3].count(0)+(Q(5,2) if h%2 else 4)>=8+int(h%2==0)
    print("Graphic stem and subcubic equation checks passed")

if __name__=='__main__':
    all_bits()
    C=zero_deficit(8,checker)
    E=zero_deficit(6,equation)
    print("Spanning path covers by endpoints",C,E)
    assert set(C)=={(0,1),(2,3)}
    assert {(0,3),(1,3),(2,3),(0,1,2,3)}<=set(E)
    verify_graphic()
    for n,d in [(88,2),(Q(201,2),4),(Q(205,2),4)]:
        print("Baseline",n,"ratio",1+1/(Q(d)*n))
