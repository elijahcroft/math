# structural tests for a proof. all-offer values U_r(H), psi; monotonicities
import sys; sys.path.insert(0,'code')
from sec1 import *
def allU(q,num=float):
    n=len(q); v,D,B=solve(q,num)
    U=[None]*(n+1); U[n]=[num(0)]*(1<<n); G=[None]*(n+1)
    for r in range(n,0,-1):
        W=[];g=[]
        for H in range(1<<(r-1)):
            off=num(r)/n*B[r-1][H]+U[r][shift(H,1)|1]; pas=U[r][shift(H,1)]
            g.append((pas-U[r][shift(H,1)|1]))   # loss if offered now
            W.append((off+sum(U[r][shift(H,i)] for i in range(2,r+1)))/r)
        U[r-1]=W; G[r]=g
    return U,G,B,D
rnd=random.Random(int(sys.argv[1])); t0=time.time(); c=0; cnt={}
def rq(n):
    if rnd.random()<.5: return sorted([rnd.random() for _ in range(n)],reverse=True)
    k=rnd.randint(1,4); lv=[rnd.choice([rnd.random(),1-10**-rnd.uniform(0,4),10**-rnd.uniform(0,4)]) for _ in range(k)]
    return sorted([rnd.choice(lv) for _ in range(n)],reverse=True)
ex={}
def hit(k,info):
    cnt[k]=cnt.get(k,0)+1; ex.setdefault(k,info)
while time.time()-t0<40:
    n=rnd.randint(3,7); q=rq(n); U,G,B,D=allU(q); c+=1; e=1e-10
    for r in range(1,n+1):
        for H in range(1<<(r-1)):
            # A: psi ratio G/B vs empty
            if G[r][H]/B[r-1][H]>G[r][0]/B[r-1][0]+e: hit('A: G(H)/b(H)<=G(0) fails',(q,r,H))
            if D[r][H]/B[r-1][H]<D[r][0]-e: hit('B: D(H)/b(H)>=D(0) fails',(q,r,H))
            for i in range(r-1):
                if not H>>i&1:
                    K=H|1<<i
                    if G[r][K]/B[r-1][K]>G[r][H]/B[r-1][H]+e: hit('C: G/b decreasing in H fails',(q,r,H,K))
        # D: G_r(0) decreasing in r?
        if r<n and G[r+1][0]>G[r][0]+e: hit('E: G_r(0) decreasing in r fails',(q,r))
print(c,cnt); 
for k,v in ex.items(): print(k,v)
