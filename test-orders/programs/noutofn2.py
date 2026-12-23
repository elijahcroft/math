# repaired Theorem 2 (lambda(Bi\Bj)), single step and iterated S (Proposition 1) with Theorems 1, 2', 3
import random,sys
from noutofn import *
def tests2(n,E,S,c,p,i,j,rep=True):
    N=set(range(n)); B=lambda x:{a for a,b in S if b==x}; A=lambda x:{b for a,b in S if a==x}
    Bi,Bj,Ai,Aj=B(i),B(j),A(i),A(j)
    BE={a for a,b in E if b==i}-{a for a,b in E if b==j}; AE={b for a,b in E if a==j}-{b for a,b in E if a==i}
    t1=all(ratio(k,c,p)<=ratio(q,c,p) for k in {i}|BE for q in {j}|AE)
    L=c[j]*(1-p[i])*P(N-({j}|Aj|{i}|Ai),p)
    lam=cfmin((Bi-Bj) if rep else Bi,E,c,p); th=maxsub(set(),N-({j}|Bj|Aj|{i}|Bi|Ai),c,p)
    t2=L>=(c[i]*P(Bj|Bi,p)+P(Bj,p)*lam)*(1-p[j]*P(N-({j}|Bj|{i}|Bi|Ai),p))+P(Bj|Bi,p)*th*max(F(0),p[i]-p[j]*P(Aj,p))
    ph=maxsub(Bi-Bj,N-({j}|Bj|Aj|{i}|Ai),c,p)
    t3=L>=(c[i]*P(Bj|Bi,p)+P(Bj,p)*ph)*(1-p[j]*P(Aj,p))
    return t1,t2,t3
random.seed(int(sys.argv[1])); one=[0]*4; bad1=[0]*4; it=[0]*3; badit=[0]*3; ex={}
for trial in range(int(sys.argv[2])):
    n=random.choice([4,4,5]); E=closure(n,[(a,b) for a in range(n) for b in range(a+1,n) if random.random()<.35])
    c=[F(random.choice([0,1,1,2,3,5,10,20,50])) for _ in range(n)]; p=[F(random.choice([1,2,5,9,10,15,18,19]),20) for _ in range(n)]
    best=min(cost(s,c,p) for s in feas(range(n),E))
    for i in range(n):
        for j in range(n):
            if i==j or (i,j) in E or (j,i) in E: continue
            t=tests2(n,E,E,c,p,i,j); t0=tests2(n,E,E,c,p,i,j,False)[1]
            tt=[t[0],t[1],t[2],t0]
            if any(tt):
                ok=min(cost(s,c,p) for s in feas(range(n),closure(n,E|{(i,j)})))==best
                for k in range(4):
                    if tt[k]: one[k]+=1; bad1[k]+=not ok
    for mode in range(3): # which theorems used: 0: only 1; 1: only 2',3 ; 2: all
        S=set(E); ch=True
        while ch:
            ch=False
            prs=[(i,j) for i in range(n) for j in range(n) if i!=j and (i,j) not in S and (j,i) not in S]; random.shuffle(prs)
            for i,j in prs:
                t=tests2(n,E,S,c,p,i,j)
                if (mode==0 and t[0]) or (mode==1 and (t[1] or t[2])) or (mode==2 and any(t)):
                    S=closure(n,S|{(i,j)}); ch=True; break
        if len(S)>len(E):
            it[mode]+=1; v=min(cost(s,c,p) for s in feas(range(n),S))
            if v!=best:
                badit[mode]+=1
                if mode not in ex or n<ex[mode][0]: ex[mode]=(n,sorted(E),sorted(S),[str(x) for x in c],[str(x) for x in p],str(best),str(v))
print('single step thm1, thm2 repaired, thm3, thm2 original(exact lambda): used',one,'wrong',bad1); print('iterated (1; 2r+3; all): used',it,'wrong',badit); print(ex)
