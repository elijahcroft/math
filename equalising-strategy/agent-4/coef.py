# Exact proof of L2 for m <= M and all y >= 0 at once:  POS_m(y) - NEG_m(y) has only nonnegative coefficients as a polynomial in y.
# POS and NEG have nonnegative integer coefficients, so each is recovered exactly from its value at y = 2^B (B larger than the bit length of the value at y = 1).
import sys, time
from math import comb
def build(y, M):
    w = 1 + y
    wp=[w**k for k in range(M+1)]
    C = [0]*(M+1)
    for N in range(1, M+1):
        C[N] = w**comb(N,2) - sum(comb(N-1,k-1)*C[k]*w**comb(N-k,2) for k in range(1,N))
    def mul(a,b):
        r=[0]*(M+1)
        for i in range(M+1):
            if a[i]==0: continue
            for j in range(M+1-i):
                if b[j]: r[i+j]+=comb(i+j,i)*a[i]*b[j]
        return r
    l  = [k*C[k] for k in range(M+1)]
    lw = [l[k]*wp[k] for k in range(M+1)]
    d  = [l[k]*(wp[k]-1) for k in range(M+1)]
    D2 = [l[k]*(wp[k]-1)**2 for k in range(M+1)]
    d2=mul(d,d); d3=mul(d2,d)
    pos=[2*d[k]+4*d2[k]+2*d3[k] for k in range(M+1)]
    neg=mul(lw,mul(D2,D2))
    return pos,neg
M=int(sys.argv[1]); t=time.time()
p1,n1=build(1,M)
B=max(max(x.bit_length() for x in p1),max(x.bit_length() for x in n1))+2
pos,neg=build(1<<B,M)
mask=(1<<B)-1; allok=True
for m in range(1,M+1):
    P=pos[m]; Nn=neg[m]; ok=True; i=0; nneg=0; minratio=None
    while P or Nn:
        a=P&mask; b=Nn&mask
        if a<b: ok=False; nneg+=1
        if a>0:
            r=(a-b)/a if a.bit_length()<1000 else (a-b)*10**6//a/10**6
            if minratio is None or r<minratio: minratio=r
        P>>=B; Nn>>=B; i+=1
    allok&=ok
    if not ok or m%5==0 or m==M: print("m",m,"deg",i-1,"all coefficients of POS-NEG >= 0:",ok,"negatives",nneg,"min coefficient ratio (POS-NEG)/POS",minratio,flush=True)
print("M",M,"B",B,"ALL OK",allok,"time",round(time.time()-t,1))
