# Appendix F of arXiv:1410.4469: E exp(-r tau_v) <= P(open path 0->v), vertices open w.p. p = E exp(-rT). Exact fractions.
from fractions import Fraction as F
from itertools import product, combinations
from functools import lru_cache
import random, math
def fp_exp(n,out,r):
    # T ~ Exp(1), 0 active: E sum_{v!=0} exp(-r tau_v), by the race of latent periods (memoryless)
    @lru_cache(None)
    def V(act,unt):          # expected discounted number of FUTURE infections; act, unt bitmasks
        if not act or not unt: return F(0)
        k=bin(act).count("1"); s=F(0)
        for i in range(n):
            if act>>i&1:
                new=out[i]&unt
                s+=bin(new).count("1")+V(act&~(1<<i)|new,unt&~new)
        return s/(k+r)
    return V(1,(1<<n)-2)
def reach(n,out,openm):      # vertices reached from 0 using open vertices (0 taken open)
    seen=1; st=[0]
    while st:
        i=st.pop(); new=out[i]&openm&~seen; seen|=new
        st+=[j for j in range(n) if new>>j&1]
    return seen
def vacc(n,out,p):
    s=F(0)
    for m in range(1<<(n-1)):
        o=m<<1; k=bin(m).count("1")
        s+=p**k*(1-p)**(n-1-k)*(bin(reach(n,out,o)).count("1")-1)
    return s
def fp_disc(n,out,vals,probs):   # T discrete: x=exp(-rT) in vals with probs; brute force
    s=F(0)
    for xs in product(range(len(vals)),repeat=n):
        pr=F(1)
        for a in xs: pr*=probs[a]
        best=[F(0)]*n; best[0]=F(1)
        for _ in range(n):
            for i in range(n):
                for j in range(1,n):
                    if out[i]>>j&1: best[j]=max(best[j],best[i]*vals[xs[i]])
        s+=pr*sum(best[1:])
    return s
# n=4: all digraphs on {0,1,2,3} (edges into 0 irrelevant): 2^9
eq=lt=bad=0
for r in (F(1,10),F(1),F(7)):
    p=1/(1+r)
    for bits in range(1<<9):
        E=[(i,j) for i in range(4) for j in range(1,4) if i!=j]
        out=[0]*4
        for b,(i,j) in enumerate(E):
            if bits>>b&1: out[i]|=1<<j
        a=fp_exp(4,out,r); g=vacc(4,out,p)
        if a==g: eq+=1
        elif a<g: lt+=1
        else: bad+=1
print("n=4 all graphs: equal",eq,"less",lt,"violations",bad)
# paper's n=4 term: only mu_22 part differs, by p^3(2-p) - p*2/(2+r)... per vertex with two paths
r=F(3); p=1/(1+r); out=[0b0110,0b1000,0b1000,0]
print("double path graph:",fp_exp(4,out,r)," formula",2*p+p*F(2)/(2+r)," vacc",vacc(4,out,p)," formula",2*p+p**2*(2-p)) 
random.seed(5); c=[0,0,0]
for t in range(1500):
    n=random.choice([5,6,7]); q=random.random(); r=F(random.randint(1,40),random.randint(1,20))
    out=[sum(1<<j for j in range(1,n) if j!=i and random.random()<q) for i in range(n)]
    d=vacc(n,out,1/(1+r))-fp_exp(n,out,r); c[0 if d<0 else 1 if d==0 else 2]+=1
print("random n=5..7, Exp latent: viol/eq/less",c)
c=[0,0,0]
for t in range(700):
    n=random.choice([4,5]); q=random.random(); k=random.choice([2,3])
    out=[sum(1<<j for j in range(1,n) if j!=i and random.random()<q) for i in range(n)]
    vals=[F(random.randint(0,12),12) for _ in range(k)]; w=[random.randint(1,9) for _ in range(k)]; probs=[F(a,sum(w)) for a in w]
    p=sum(a*b for a,b in zip(vals,probs))
    d=vacc(n,out,p)-fp_disc(n,out,vals,probs); c[0 if d<0 else 1 if d==0 else 2]+=1
print("random n=4,5, discrete latent: viol/eq/less",c)
