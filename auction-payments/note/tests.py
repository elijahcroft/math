import random,time,sys
from fractions import Fraction as Q
from verify2 import auction,mask
# 1. general family of Theorem 2: slope nk/(n+k^2)
for n in range(5,17):
    for k in range(2,n):
        s=Q(n*k,n+k*k)
        if s<=1: continue
        B=Q(1); lam=(Q(1,n+k)+Q(1,n))/2; K=(n+k*k)*lam; e=Q(1,10**4)
        f=lambda b0:auction([b0]+[B]*n,[(mask(0,j),B) for j in range(1,n+1)]+[(mask(0,*[(i+t)%n+1 for t in range(k)]),K) for i in range(n)])[0][0]
        g=(f(B)-f(B-e))/e; assert g==s,(n,k,g,s)
print("family slopes n k/(n+k^2) confirmed exactly, n=5..16; n=16,k=4 gives",Q(64,32))
# 2. minimum-revenue family
for m,s,r in ((2,3,4),(2,4,3),(3,3,8),(3,4,6),(4,4,12)):
    n=m*s; B=Q(2*m+1,2); kap=Q(1,m); xg=B-1-(m-1)*kap; xe=B; be=xe+1; x0=Q(1,2)
    G=[list(range(i*s+1,(i+1)*s+1)) for i in range(m)]; E=list(range(n+1,n+r+1))
    KA=B+s*B-(x0+s*xg); KC=(m-1)*s*(B-xg)+r*(be-xe)
    L=[(mask(0,g),B) for g in range(1,n+1)]
    for i in range(m):
        L.append((mask(0,*G[i]),KA)); L.append((mask(*[g for h in range(m) if h!=i for g in G[h]],*E),KC))
    f=lambda b0:auction([b0]+[B]*n+[be]*r,L,'mrc')[0][0]
    e=Q(1,10**4); g=(f(B)-f(B-e))/e; want=Q(m)/(1+Q(m,s)+Q((m-1)**2,r)); print("MRC family m,s,r",m,s,r,"winners",n+r+1,"slope",g,float(g)); assert g==want
# 3. random search against the upper bounds
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
best={'core':{},'mrc':{}}; cnt={}; t0=time.time(); e=Q(1,10**6)
while time.time()-t0<80:
    w=random.randint(2,8); mode=random.choice(['core','mrc']); 
    wb=[Q(random.randint(1,12)) for _ in range(w)]
    if random.random()<.6: wb=[wb[0]]+[wb[1%w]]*(w-1)
    L=[]
    if random.random()<.7:
        for j in range(1,w):
            if random.random()<.9: L.append((mask(0,j),wb[j]-random.choice([0,0,0,1,-1])*(wb[j]>1)))
    for _ in range(random.randint(1,7)):
        S=[j for j in range(w) if random.random()<random.choice([.3,.5,.7])]
        if random.random()<.7 and 0 not in S: S.append(0)
        if not S: continue
        tot=int(sum(wb[j] for j in S)); L.append((mask(*S)|(1<<w)*random.randint(0,1),Q(random.randint(0,tot))))
    try: a=auction([wb[0]-e]+wb[1:],L,mode)[0][0]; b=auction(wb,L,mode)[0][0]
    except AssertionError: continue
    g=(b-a)/e; cnt[mode,w]=cnt.get((mode,w),0)+1
    lo,hi=best[mode].get(w,(0,0)); best[mode][w]=(min(lo,g),max(hi,g))
    assert g*g<=max(Q(1),Q(w-1,4)),(mode,wb,L,g)
    if mode=='mrc' and w<=9: assert g<=1,(wb,L,g)
for mode in best:
    print(mode,{w:(cnt[mode,w],str(best[mode][w][0]),str(best[mode][w][1])) for w in sorted(best[mode])})
