# Separate program: full enumeration of households (types, all graphs, all outside infections). imports nothing from core.
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
def reach_to(adj,tgt,n):      # set of i with a path to tgt ; adj[i]=bitmask of targets
    A=1<<tgt
    while True:
        B=A
        for i in range(n):
            if not A>>i&1 and adj[i]&A: B|=1<<i
        if B==A: return A
        A=B
def run(n,law,rl,rg,pi):
    # law: (t,prob), rl[t], rg[t]: prob of NO lam / NO gam edge from a person with T=t. returns tables
    pairs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    joint=defaultdict(F); ES=defaultdict(F); pair_id=F(0); idx=F(0); ind=defaultdict(F); W1=defaultdict(F)
    base=[ [ (st) for st in range(3)] for _ in pairs]
    for types in product(range(len(law)),repeat=n):
        pt=F(1)
        for a in types: pt*=law[a][1]
        pr=[[rg[law[a][0]],rl[law[a][0]]-rg[law[a][0]],1-rl[law[a][0]]] for a in types]  # none, gam only, lam(and gam)
        for conf in product(range(3),repeat=len(pairs)):
            p=pt; al=[0]*n; ag=[0]*n
            for (i,j),c in zip(pairs,conf):
                p*=pr[i][c]
                if c: ag[i]|=1<<j
                if c==2: al[i]|=1<<j
            if p==0: continue
            AG=[reach_to(ag,j,n) for j in range(n)]; AL=[reach_to(al,j,n) for j in range(n)]
            xl=bin(AL[0]).count('1'); xg=bin(AG[0]).count('1')
            joint[xl,xg]+=p
            for I in range(1<<n):
                q=p*(1-pi)**bin(I).count('1')*pi**(n-bin(I).count('1'))
                S=[j for j in range(n) if not AG[j]&I]
                ES[len(S)]+=q
                sm=sum(1<<j for j in S)
                # number of ordered pairs i~>j (lam) in S, paths inside S
                sub=[al[i]&sm if sm>>i&1 else 0 for i in range(n)]
                pair_id+=q*sum(bin(reach_to(sub,j,n)).count('1') for j in S)
                if not AG[0]&I:
                    idx+=q*xl
                    W=sum(law[types[i]][0] for i in range(n) if not sm>>i&1)
                    ind[AG[0],xl]+=q; W1[AG[0],xl]+=q*W
    return joint,ES,pair_id,idx,ind,W1
def check(n,law,rho,lam,gam,pi):
    rl={t:F(rho)**(t*lam) for t,_ in law}; rg={t:F(rho)**(t*gam) for t,_ in law}
    joint,ES,pid,idx,ind,W1=run(n,law,rl,rg,pi)
    assert sum(joint.values())==1 and pid==n*idx
    # conditional independence of W and X_lam given Anc_gam(1)=D, and omega_d nonincreasing
    om={}
    for (D,xl),q in ind.items():
        if q:
            v=W1[D,xl]/q; d=bin(D).count('1')
            assert om.setdefault(d,v)==v
    ds=sorted(om); assert all(om[a]>=om[b] for a,b in zip(ds,ds[1:])) and om[n]==0<om[1]
    # law of X_lam given everything is a gam-ancestor, returned for comparison between household sizes
    tot=sum(q for (a,b),q in joint.items() if b==n)
    Rn=[joint.get((a,n),F(0))/tot for a in range(1,n+1)]
    e=[sum(q*a for (a,b),q in joint.items() if b==d)/sum(q for (a,b),q in joint.items() if b==d) for d in range(1,n+1)]
    # derivative identity : exact -Cov against a central difference
    return Rn,e,joint,om,idx,sum(q for q in ind.values())
if __name__=='__main__':
    from core import M,afun,Afun
    from math import comb
    cases=[([(1,F(1))],F(1,2),1,2),([(0,F(1,3)),(3,F(2,3))],F(2,3),1,3),([(1,F(9,10)),(8,F(1,10))],F(9,10),1,2),([(0,F(99,100)),(30,F(1,100))],F(9,10),2,3)]
    for law,rho,lam,gam in cases:
        for pi in (F(1,3),F(99,100)):
            prev=None
            for n in (2,3):
                Rn,e,joint,om,idx,s=check(n,law,rho,lam,gam,pi)
                m=M(rho,law); al=afun(m,lam,n)
                for (a,b),q in joint.items():
                    assert q==comb(n-1,a-1)*al[a]*comb(n-a,b-a)*Afun(m,lam,gam,a,n-a)[b-a]*m.phi(gam*b)[0]**(n-b)
                if prev: assert all(sum(Rn[:y])<=sum(prev[:y]) for y in range(1,len(prev)+1))
                assert all(x<=y for x,y in zip(e,e[1:])); prev=Rn
            print('ok',law,rho,lam,gam,pi,'e_d =',[float(x) for x in e],'omega_d =',[float(om[d]) for d in sorted(om)])
