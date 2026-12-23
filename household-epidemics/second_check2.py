# Program 2 (separate from check1.py): brute force over all epidemic graphs, no Markov chain.
# Every vertex draws Q from a finite law and then a contact list; weights are exact integers/Fractions.
# Finds rank generations by breadth-first search. Checks mu_k, tail bound, R0/R2 bracketing by bisection,
# and the lemma: phi_m(p)=P(vertex 1 reached | seeds with prob p)/p is nonincreasing in p, nondecreasing in m.
from fractions import Fraction as F
from itertools import product
import random, time
from second_check1 import model        # only used for the final cross-comparison

def outw(law,d):   # probability of one given contact list with exactly k out of d names
    return [sum(w*v**k*(1-v)**(d-k) for v,w in law) for k in range(d+1)]

def layers_count(n):
    # integer table: number of graphs by (out-degree multiset profile, generation sizes)
    # vertex out-lists as bitmasks not containing the vertex itself
    lists=[[m for m in range(1<<n) if not m>>i&1] for i in range(n)]
    pc=[bin(m).count('1') for m in range(1<<n)]
    tab={}
    for g in product(*lists):
        seen=1; cur=1; sizes=[1]
        while cur:
            nx=0
            for i in range(n):
                if cur>>i&1: nx|=g[i]
            cur=nx&~seen; seen|=cur; sizes.append(pc[cur])
        prof=[0]*n
        for m in g: prof[pc[m]]+=1
        key=(tuple(prof),tuple(sizes)); tab[key]=tab.get(key,0)+1
    return tab

def means(tab,law,n):
    w=outw(law,n-1); mu=[F(0)]*n
    for (prof,sizes),c in tab.items():
        pr=F(c)
        for k,e in enumerate(prof): pr*=w[k]**e
        for k,s in enumerate(sizes):
            if s: mu[k]+=pr*s
    return mu

def anc_dist(m,law):   # law of |C_m| = number of vertices with a path to vertex 0 in the graph on m vertices
    if m==1: return {1:F(1)}
    w=outw(law,m-1); lists=[[a for a in range(1<<m) if not a>>i&1] for i in range(m)]; D={}
    for g in product(*lists):
        C=1
        while True:
            new=C
            for i in range(m):
                if g[i]&C: new|=1<<i
            if new==C: break
            C=new
        pr=F(1)
        for a in g: pr*=w[bin(a).count('1')]
        c=bin(C).count('1'); D[c]=D.get(c,0)+pr
    return D

def root(fn,lo,hi):
    for _ in range(80):
        mid=(lo+hi)/2
        if fn(mid)<0: lo=mid
        else: hi=mid
        lo=F(lo.numerator*2**100//lo.denominator,2**100); hi=F(-((-hi.numerator*2**100)//hi.denominator),2**100)
    return lo,hi

rng=random.Random(5)
laws=[[(F(1,2),F(1))],[(F(1,50),F(1))],[(F(49,50),F(1))],[(F(0),F(99,100)),(F(1),F(1,200)),(F(1,2),F(1,200))],
      [(F(0),F(9,10)),(F(9,10),F(1,10))],[(F(1,10),F(9,10)),(F(1),F(1,10))],[(F(0),F(1,2)),(F(1),F(1,2))]]
for _ in range(12):
    ws=[rng.randint(1,9) for _ in range(3)]
    laws.append([(F(rng.randint(0,12),12),F(w,sum(ws))) for w in ws])
if __name__=="__main__":
    t0=time.time()
    for n in (3,4,5):
        tab=layers_count(n); assert sum(tab.values())==2**(n*(n-1))
        mn=None
        for law in laws:
            mu=means(tab,law,n)
            assert mu==model(law,n)[2]
            if mu[1]==0: continue
            T1=sum(mu[1:]); b=1-mu[1]/T1
            for j in range(1,n): assert sum(mu[j+1:])<=b*sum(mu[j:])
            for G in (F(1,5),F(1,2),F(9,10),F(3,2),F(5)):
                g0=lambda x:1-G*sum(m/x**(k+1) for k,m in enumerate(mu))
                g2=lambda x:1-G/x*(1+mu[1]/(x-b))
                R0=root(g0,F(1,100),F(60)); R2=root(g2,b+F(1,10**9),F(60)); Rs=G*(1+T1)
                if b==0 or Rs==1: continue
                if Rs>1: assert R0[0]>R2[1]
                else: assert R0[1]<R2[0]
                gap=abs(R0[0]-R2[0]); mn=gap if mn is None else min(mn,gap)
        print("n",n,"graphs",2**(n*(n-1)),"laws",len(laws),"ok; smallest |R0-R2|",float(mn),"t",round(time.time()-t0))
    for law in laws:                         # lemma on phi
        Ds=[anc_dist(m,law) for m in (1,2,3,4)]
        prev=None
        for D in Ds:
            row=[sum(pr*sum((1-F(p,20))**i for i in range(c)) for c,pr in D.items()) for p in range(21)]
            assert all(row[i]>=row[i+1] for i in range(20))
            if prev: assert all(a>=q for a,q in zip(row,prev))
            prev=row
    print("phi monotone in p and m: ok, t",round(time.time()-t0))
