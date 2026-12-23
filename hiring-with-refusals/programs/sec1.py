# Tamaki & Ohno 2000: rank-dependent rejection q_1>=...>=q_n ; is the optimal policy a threshold rule?
# H = bitmask of relative ranks (bit i-1 = rank i among first r) of applicants who rejected
import random, sys, time
from fractions import Fraction as F
def shift(H,i): # insert newcomer at relative rank i
    low=H&((1<<(i-1))-1); return low|((H>>(i-1))<<i)
def solve(q,num=float):
    n=len(q); one=num(1)
    prod=lambda H,qq: __import__('math').prod([qq[i] for i in range(len(qq)) if H>>i&1],start=one)
    def table(N,qq):
        A=[None]*(N+1); A[N]=[prod(H,qq) for H in range(1<<N)]
        for r in range(N-1,-1,-1):
            A[r]=[sum(A[r+1][shift(H,i)] for i in range(1,r+2))/(r+1) for H in range(1<<r)]
        return A
    B=table(n-1,q[1:])   # b_r(H), subpopulation without the best
    V=[None]*(n+1); V[n]=[num(0)]*(1<<n); D=[None]*(n+1)
    for r in range(n,0,-1):
        Vr=[num(0)]*(1<<(r-1)); Dr=[num(0)]*(1<<(r-1))
        for H in range(1<<(r-1)):
            offer=num(r)/n*B[r-1][H]+V[r][shift(H,1)|1]; pas=V[r][shift(H,1)]
            Dr[H]=offer-pas
            Vr[H]=((offer if offer>pas else pas)+sum(V[r][shift(H,i)] for i in range(2,r+1)))/r
        V[r-1]=Vr; D[r]=Dr
    return V[0][0],D,B
def threshold_value(q,D,num=float):
    pass
def check(q,num=float,eps=1e-12):
    v,D,B=solve(q,num); n=len(q)
    # walk reachable states under optimal policy (ties -> both); find a violation: offered earlier/pass later
    # history empty: signs of D[r][0]; first r with D>0
    r0=next((r for r in range(1,n+1) if D[r][0]>eps),None)
    bad=[]
    for r in range(1,n+1):
        if r0 and r>r0 and D[r][0]<-eps: bad.append((r,0,D[r][0]))
    seen={(r0,0)} if r0 else set(); cur={0}
    # states: before arrival r, history H, reached with offers to every candidate from r0
    for r in range(r0 or n+1,n+1):
        nx=set()
        for H in cur:
            if D[r][H]<-eps: bad.append((r,H,D[r][H]))
            nx.add(shift(H,1)|1)
            for i in range(2,r+1): nx.add(shift(H,i))
        cur=nx
    return v,r0,bad,D
if __name__=="__main__":
    t0=time.time(); rnd=random.Random(int(sys.argv[1])); c=0; nb=0
    while time.time()-t0<float(sys.argv[2]):
        n=rnd.randint(3,8); k=rnd.randint(1,4)
        if rnd.random()<.5: vals=sorted([rnd.random() for _ in range(n)],reverse=True)
        else:
            lv=sorted([rnd.choice([rnd.random(),1-10**-rnd.uniform(0,4),10**-rnd.uniform(0,4)]) for _ in range(k)],reverse=True)
            vals=sorted([rnd.choice(lv) for _ in range(n)],reverse=True)
        v,r0,bad,D=check(vals); c+=1
        if bad:
            nb+=1
            if nb<=8: print(n,[round(x,5) for x in vals],"r0",r0,"bad",[(r,bin(H),float('%.3g'%d)) for r,H,d in bad[:4]],flush=True)
    print("cases",c,"violations",nb)
