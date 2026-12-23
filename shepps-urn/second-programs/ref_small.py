# exact small checks: hitting-time identity of (L3), harmonicity and ratio identities of (L9), f of Theorem 4, ln H_b
from fractions import Fraction as Fr
from math import comb, lgamma, sqrt
from itertools import combinations
bad=0
for (M,P) in [(5,4),(6,3),(4,4),(7,5)]:
    n=M+P
    for i in (1,2):
        first=[0]*(n+1); at=[0]*(n+1)
        for pos in combinations(range(n),P):
            s=set(pos); g=0; hit=False
            for t in range(1,n+1):
                g+=1 if (t-1) in s else -1
                if g==i:
                    at[t]+=1
                    if not hit: first[t]+=1; hit=True
        for t in range(1,n+1):
            if Fr(first[t])!=Fr(i,t)*at[t]: bad+=1
print('L3 hitting-time identity P(sigma_i=t)=(i/t)P(gain_t=i): failures',bad)
def H(M,P,b): return Fr(comb(M+P,P-b),comb(M+P,P)) if P>=b else Fr(0)
bad=0
for b in (1,2,5):
    for M in range(1,14):
        for P in range(1,14):
            n=M+P
            if H(M,P,b)!=Fr(P,n)*H(M,P-1,b)+Fr(M,n)*H(M-1,P,b): bad+=1
            if P>b:
                if H(M,P-1,b)!=(1-Fr(b,P))*H(M,P,b) or H(M-1,P,b)!=(1+Fr(b,M))*H(M,P,b) or H(M-1,P-1,b)!=(1-Fr(b*(M-P+b),P*M))*H(M,P,b): bad+=1
            if M==P-b and H(M,P,b)!=1: bad+=1
            # f of Theorem 4 with e
            for e in (1,3):
                f=lambda M,P: Fr(comb(M+P,P-b)-(comb(M+P,P+b+e) if P+b+e<=M+P else 0),comb(M+P,P)) if P>=b else Fr(-(comb(M+P,P+b+e) if P+b+e<=M+P else 0),comb(M+P,P))
                if f(M,P)!=Fr(P,n)*f(M,P-1)+Fr(M,n)*f(M-1,P): bad+=1
                if M-P==e and f(M,P)!=0: bad+=1
print('L9 / Theorem 4 identities: failures',bad)
for p in (10**4,10**6):
    d=int(0.84*sqrt(2*p)); m=p+d; N=m+p; r=[]
    for y in (1,3,N**(1/6)):
        b=int(y*sqrt(N)); r.append(round(lgamma(p+1)+lgamma(m+1)-lgamma(p-b+1)-lgamma(m+b+1)+2*b*(b+d)/N,3))
    print('ln H_b + 2b(b+d)/N at p=%d, b=sqrt N,3 sqrt N,N^(2/3):'%p,r)
