from fractions import Fraction as Q
from itertools import combinations
from math import lcm
import sys
def pair(pts):  # interlaced z0<...<z_{n+1}; returns (F,D): F on z1,z3.. (top positive), D on others
    c={}
    for z in pts:
        p=Q(1)
        for u in pts:
            if u!=z: p*=(z-u)
        c[z]=1/p
    T=sum(v for v in c.values() if v>0)
    return [(z,v/T) for z,v in c.items() if v>0],[(z,-v/T) for z,v in c.items() if v<0]
def Jf(X,k):
    pts=sorted({0}|{a for a,_ in X}); g=[float(sum(p*(a-x) for a,p in X if a>x)) for x in pts]
    return sum((v-u)*sum(A**i*B**(k-i) for i in range(k+1))/(k+1) for u,v,A,B in zip(pts,pts[1:],g,g[1:]))
def J(X,k):
    pts=sorted({Q(0)}|{Q(a) for a,_ in X}); g=[sum(p*(a-x) for a,p in X if a>x) for x in pts]
    return sum((v-u)*sum(A**i*B**(k-i) for i in range(k+1))/(k+1) for u,v,A,B in zip(pts,pts[1:],g,g[1:]))
if __name__=='__main__':
    for N in range(5,19):
        res=[]
        for t in combinations(range(1,N),4):
            pts=(0,)+t+(N,)
            F,D=pair(pts); r=Jf(F,2)/Jf(D,2)-1
            if r>0: 
                d=lcm(*[p.denominator for _,p in F]),lcm(*[p.denominator for _,p in D]); res.append((r,pts,d))
        res.sort(reverse=True)
        print(N,len(res),[(round(r*100,4),p,d) for r,p,d in res[:3]])
        s=sorted(res,key=lambda x:max(x[2]))[:3]; print('   small den',[(round(r*100,4),p,d) for r,p,d in s])
