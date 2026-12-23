# tightest allowed bounds: lambda, theta, phi = exact values of the subproblems (max over all subsets of the min cost)
import random,sys,time
from noutofn import *
def mm(low,up,E,c,p):
    up=[x for x in up if x not in low]; return max(cfmin(list(low)+list(T),E,c,p) for r in range(len(up)+1) for T in combinations(up,r))
random.seed(int(sys.argv[1])); t0=time.time(); u=[0]*3; b=[0]*3; small=None
while time.time()-t0<float(sys.argv[2]):
    n=random.choice([4,4,5]); E=closure(n,[(a,x) for a in range(n) for x in range(a+1,n) if random.random()<.35])
    c=[F(random.choice([0,1,1,2,3,5,10,20,50])) for _ in range(n)]; p=[F(random.choice([1,2,5,9,10,15,18,19]),20) for _ in range(n)]
    best=min(cost(s,c,p) for s in feas(range(n),E)); N=set(range(n)); B=lambda x:{a for a,q in E if q==x}; A=lambda x:{q for a,q in E if a==x}
    for i in range(n):
        for j in range(n):
            if i==j or (i,j) in E or (j,i) in E: continue
            Bi,Bj,Ai,Aj=B(i),B(j),A(i),A(j); L=c[j]*(1-p[i])*P(N-({j}|Aj|{i}|Ai),p)
            th=mm(set(),N-({j}|Bj|Aj|{i}|Bi|Ai),E,c,p); R=lambda lam:(c[i]*P(Bj|Bi,p)+P(Bj,p)*lam)*(1-p[j]*P(N-({j}|Bj|{i}|Bi|Ai),p))+P(Bj|Bi,p)*th*max(F(0),p[i]-p[j]*P(Aj,p))
            t=[L>=R(cfmin(Bi,E,c,p)),L>=R(cfmin(Bi-Bj,E,c,p)),L>=(c[i]*P(Bj|Bi,p)+P(Bj,p)*mm(Bi-Bj,N-({j}|Bj|Aj|{i}|Ai),E,c,p))*(1-p[j]*P(Aj,p))]
            if any(t):
                ok=min(cost(s,c,p) for s in feas(range(n),closure(n,E|{(i,j)})))==best
                for q in range(3): u[q]+=t[q]; b[q]+=t[q] and not ok
                if t[0] and not ok: assert Bi&Bj and Bi-Bj
print('Thm2 as printed, Thm2 repaired, Thm3: used',u,'wrong',b)
