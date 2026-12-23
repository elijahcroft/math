# Scan every SPR size profile (p; multiset q_0..q_{r+1}), n = p + sum q <= Nmax:
# check D_k > 0 for all 1 <= k <= (n-3)/3, and record the largest n-3k at which some profile has D_k <= 0 (with A_k nonempty side: W_{k-1}>0).
import sys,time
from spr_formula import *
Nmax=int(sys.argv[1]); K=(Nmax)//2+1 if len(sys.argv)>2 and sys.argv[2]=="full" else (Nmax-3)//3+2
t0=time.time()
worst={}   # r_class -> (max n-3k with failure, example)
viol=[]; nprof=[0]
def leaf(parts,state):
    n0=sum(parts); r=len(parts)-2
    V=[0]*(K+1)
    for l,pol in enumerate(state):
        if any(pol):
            a=trunc_mul(pol,nu(l,K),K)
            for i in range(K): V[i+1]+=a[i]
    for p in range(1,Nmax-n0+1):
        n=n0+p; nprof[0]+=1
        W=trunc_mul(V,Gp(p,K),K)
        for k in range(1,K+1):
            if W[k]<=W[k-1] and W[k-1]>0:
                key=1 if r==1 else 2
                if key not in worst or n-3*k>worst[key][0]: worst[key]=(n-3*k,n,k,p,tuple(parts),2*(W[k]-W[k-1]))
                if n>=3*k+3: viol.append((n,k,p,tuple(parts)))
                break   # coefficients are checked from below; first failure is the smallest k
def rec(parts,state,remaining_max,total):
    if len(parts)>=3: leaf(parts,state)
    for q in range(1,min(remaining_max,Nmax-1-total)+1):
        g=Gp(q,K); h=Hp(q,K)
        new=[[0]*(K+1) for _ in range(len(state)+1)]
        for l,pol in enumerate(state):
            if any(pol):
                a=trunc_mul(pol,g,K); b=trunc_mul(pol,h,K)
                for i in range(K+1): new[l+1][i]+=a[i]; new[l][i]+=b[i]
        rec(parts+[q],new,q,total+q)
rec([],[[1]+[0]*K],Nmax,0)
print("Nmax",Nmax,"profiles",nprof[0],"violations with n>=3k+3:",len(viol),viol[:5])
print("largest n-3k with a failing profile: NNI (r=1):",worst.get(1),"; SPR r>=2:",worst.get(2))
print("sec",round(time.time()-t0,1))
