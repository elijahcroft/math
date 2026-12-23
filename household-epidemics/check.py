# Exact check of the lemma: generation means from a chain (n <= 9) and from all contact graphs (n = 3, 4), random infectious-period laws.
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
import random
random.seed(1)
def law():
    k=random.randint(1,4); w=[random.randint(1,9) for _ in range(k)]; return [(F(random.randint(0,20),20),F(a,sum(w))) for a in w]
def miss(L,s): return sum(w*(1-p)**s for p,w in L)              # one person contacts nobody in a given set of size s
def step(L,a,s):                                                  # law of the number infected among s by a independent infectives
    m=[miss(L,j)**a for j in range(s+1)]                          # P(given j people all escape)
    return [comb(s,y)*sum((-1)**i*comb(y,i)*m[s-y+i] for i in range(y+1)) for y in range(s+1)]
def means(L,n):
    mu=[F(0)]*n; st={(1,n-1):F(1)}
    for g in range(n):
        new={}
        for (a,s),p in st.items():
            mu[g]+=p*a
            if s==0: continue
            for y,q in enumerate(step(L,a,s)):
                if y and q: new[(y,s-y)]=new.get((y,s-y),0)+p*q
        st=new
    return mu
def brute(L,n):
    mu=[F(0)]*n; rows=[]
    for i in range(n):
        others=[j for j in range(n) if j!=i]; rows.append([(set(c),sum(w*p**len(c)*(1-p)**(n-1-len(c)) for p,w in L)) for r in range(n) for c in combinations(others,r)])
    for ch in product(*rows):
        w=F(1)
        for _,q in ch: w*=q
        if not w: continue
        seen={0}; cur={0}; g=0
        while cur: mu[g]+=w*len(cur); nxt=set().union(*(ch[i][0] for i in cur))-seen; seen|=nxt; cur=nxt; g+=1
    return mu
for _ in range(4):
    L=law(); assert means(L,3)==brute(L,3) and means(L,4)==brute(L,4)
bad=n0=badg=0
for _ in range(260):
    n=random.randint(3,9); L=law(); mu=means(L,n); T=[sum(mu[j:]) for j in range(n+1)]
    if T[1]==0: continue
    for j in range(2,n): n0+=1; bad+=mu[1]*T[j+1]>T[2]*mu[j]
    b=T[2]/T[1]
    for lam in (F(21,20),F(3,2),F(4)): 
        x=1/lam; h0=sum(mu[k]*x**(k+1) for k in range(n)); h2=x*(1+mu[1]*x/(1-b*x)); badg+=h2>h0
print('inequality tested',n0,'violations',bad,'| g_2<g_0 above 1:',badg)
