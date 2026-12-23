# High-precision (mpmath) scan of the local inequality L2, in probability normalisation.
# rho(m,p) = S_m / POS_m.  Usage: python l2mp.py M invy [dps]
import sys, time
from mpmath import mp, mpf, binomial
M=int(sys.argv[1]); invy=int(sys.argv[2]); mp.dps=int(sys.argv[3]) if len(sys.argv)>3 else 800
y=mpf(1)/invy; w=1+y; q=1/w
t=time.time()
# g_k = P(G(k,p) connected):  sum_k C(N-1,k-1) g_k q^{k(N-k)} = 1
qp=[q**k for k in range(M+2)]
g=[mpf(0)]*(M+1)
binom=[[mpf(1)]]
for N in range(1,M+1):
    row=[mpf(1)]*(N+1)
    for k in range(1,N): row[k]=binom[N-1][k-1]+binom[N-1][k]
    binom.append(row)
for N in range(1,M+1):
    s=mpf(0)
    for k in range(1,N): s+=binom[N-1][k-1]*g[k]*qp[k]**(N-k)
    g[N]=1-s
u=[1-qp[k] for k in range(M+1)]
# normalised EGF coefficients:  A[k] = (coefficient of z^k/k!) * q^{C(k,2)} * q^k  (graph on k vertices plus attachments to a)
# convolution of normalised arrays: C[m] = sum_k binom(m,k) A[k] B[m-k] q^{k(m-k)}
def conv(A,B):
    Cc=[mpf(0)]*(M+1)
    for i in range(M+1):
        if A[i]==0: continue
        for j in range(M+1-i):
            if B[j]!=0: Cc[i+j]+=binom[i+j][i]*A[i]*B[j]*qp[i]**j
    return Cc
d =[mpf(0)]+[k*g[k]*u[k] for k in range(1,M+1)]          # delta   (attached to a, nonempty)
lw=[mpf(0)]+[k*g[k] for k in range(1,M+1)]               # l_w     (attached to a arbitrarily)
D2=[mpf(0)]+[k*g[k]*u[k]**2/qp[k] for k in range(1,M+1)] # Delta_2 (attached to a and to b nonempty; b is in K0, so one factor w^k is not normalised away)
one=[mpf(1)]+[mpf(0)]*M
opd=[one[k]+d[k] for k in range(M+1)]
d2=conv(d,d); d3=conv(d2,d)
pos=[2*d[k]+4*d2[k]+2*d3[k] for k in range(M+1)]
# neg: l_w * Delta_2^2 ; edges between K0\b and K1,K2 absent, b's edges to K1,K2 are inside the Delta_2 weights:
# with the convention above conv() puts q^{k0 k1}; the true factor is q^{(k0-1)k1}, compensated by the 1/q^k in D2.
neg=conv(lw,conv(D2,D2))
rho=[(pos[k]-neg[k])/pos[k] for k in range(1,M+1)]
mn=min(rho); km=rho.index(mn)+1
print("1/y",invy,"M",M,"min rho",float(mn),"at m",km,"s=m^1.5*y",float(km**1.5*y),"rho(M)",float(rho[-1]),"time",round(time.time()-t,1),flush=True)
if len(sys.argv)>4:
    print([ (k,round(float(rho[k-1]),4)) for k in range(1,M+1,max(1,M//25))])
