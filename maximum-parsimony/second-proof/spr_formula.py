# Exact SPR difference by subtree sizes.
# T: path  Q_0 - w_1(Q_1) - ... - w_r(Q_r) - Q_{r+1}, P attached on the edge between Q_0 and w_1.
# T': P attached on the edge between w_r and Q_{r+1}.   (r=1 is an NNI move.)
# D_k = l(A_k(T),T') - l(A_k(T),T) = 2 [x^k] (1-x) G_p(x) V(x),
# V(x) = x * sum_{S subset of {0..r+1}} nu_{r+2-|S|}(x) prod_{i in S} 2x G_{q_i-1}(x) prod_{i not in S} G_{q_i}(x),
# nu_l(x) = sum_{m=1}^{l-2} G_m(x) (1+x+...+x^{floor((l-2-m)/2)}),  G_m(x)=sum_j C(m-j-1,j) 2^j x^j  (G_0 = 0).
import sys
from math import comb
from functools import lru_cache
K=None
def trunc_mul(p,q,K):
    r=[0]*(K+1)
    for i,a in enumerate(p):
        if a:
            for j,b in enumerate(q):
                if i+j>K: break
                if b: r[i+j]+=a*b
    return r
@lru_cache(None)
def Gp(m,K):
    if m<=0: return tuple([0]*(K+1))
    return tuple(comb(m-j-1,j)*2**j if m-j-1>=j else (1 if j==0 else 0) for j in range(K+1))
@lru_cache(None)
def Hp(m,K):  # 2x G_{m-1}
    g=Gp(m-1,K); return tuple([0]+[2*c for c in g[:K]])
@lru_cache(None)
def nu(l,K):
    r=[0]*(K+1)
    for m in range(1,l-1):
        g=Gp(m,K)
        for s in range((l-2-m)//2+1):
            for j in range(K+1-s): r[j+s]+=g[j]
    return tuple(r)
def Vpoly(qs,K):
    state=[[1]+[0]*K]   # state[l] = sum over choices with l non-S letters
    for q in qs:
        g=Gp(q,K); h=Hp(q,K)
        new=[[0]*(K+1) for _ in range(len(state)+1)]
        for l,pol in enumerate(state):
            if any(pol):
                a=trunc_mul(pol,g,K); b=trunc_mul(pol,h,K)
                for i in range(K+1): new[l+1][i]+=a[i]; new[l][i]+=b[i]
        state=new
    V=[0]*(K+1)
    for l,pol in enumerate(state):
        if any(pol):
            a=trunc_mul(pol,nu(l,K),K)
            for i in range(K): V[i+1]+=a[i]
    return V
def D(p,qs,K):
    W=trunc_mul(Vpoly(qs,K),Gp(p,K),K)
    return [2*(W[k]-(W[k-1] if k else 0)) for k in range(K+1)]
if __name__=="__main__":
    # validation against brute force
    import random
    from pars import *
    rng=random.Random(5)
    def rsub(leaves):
        if len(leaves)==1: return leaves[0]
        rng.shuffle(leaves); c=rng.randint(1,len(leaves)-1); return (rsub(leaves[:c]),rsub(leaves[c:]))
    tested=0
    for rep in range(int(sys.argv[1]) if len(sys.argv)>1 else 150):
        n=rng.randint(5,14); r=rng.randint(1,min(5,n-4))
        # random composition of n into r+3 positive parts
        cuts=sorted(rng.sample(range(1,n),r+2)); parts=[b-a for a,b in zip([0]+cuts,cuts+[n])]
        p,qs=parts[0],parts[1:]
        lab=list(range(n)); rng.shuffle(lab); it=iter(lab)
        P=rsub([next(it) for _ in range(p)]); Q=[rsub([next(it) for _ in range(q)]) for q in qs]
        def build(pos):
            # caterpillar of Q_0..Q_{r+1} with P inserted next to Q_0 (pos=0) or next to Q_{r+1} (pos=1)
            seq=list(Q)
            if pos==0: seq[0]=(seq[0],P)
            else: seq[-1]=(seq[-1],P)
            t=seq[0]
            for s in seq[1:-1]: t=(t,s)
            return (t,seq[-1])
        def relabel(t):
            return t
        T=tree_from_nested(build(0)); U=tree_from_nested(build(1))
        s1=char_scores(T,n).astype(int); s2=char_scores(U,n).astype(int)
        Kk=n//2+1; d=D(p,qs,Kk)
        for k in range(1,Kk+1):
            brute=2*int((s2[s1==k]-k).sum())
            assert brute==d[k],(p,qs,k,brute,d[k])
            tested+=1
    print("SPR size formula agrees with brute force in",tested,"cases")
