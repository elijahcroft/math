# Referee test of Theorems 4 and 5 of proof.md against the referee's certified k*(p), p<=10000, and of the claim psi<=V.
import csv,glob,math,numpy as np
from math import lgamma,exp,sqrt,log
al=0.8399236756923727
rows={}
for f in glob.glob('out_*.csv'):
    for r in csv.DictReader(open(f)): rows[int(r['p'])]=r
def lnH(m,p,b):  # ln C(N,p-b)/C(N,p)
    if b>p: return -1e300
    return lgamma(p+1)+lgamma(m+1)-lgamma(p-b+1)-lgamma(m+b+1)
bad4=bad5=0; tight4=1e9; tight5=1e9; minb5=[]; 
for p in sorted(rows):
    if p<10: continue
    r=rows[p]; m=int(r['m=beta(p)']); k=int(r['k']); v=float(r['Vlo']); d=m-p; N=m+p; bs=k-d   # G>0 iff b>=bs
    if k>m: continue
    # Theorem 4: smallest b>=1 for which the hypothesis holds must be >= bs
    b4=None
    for b in range(1,min(p,4*bs+50)):
        rhs=exp(lnH(m,p,b))*(d+2*b+1)*(b+1+sqrt(p))/((m+b+1)*(1-exp(-2*b*b/N)))
        if v>rhs: b4=b; break
    if b4 is not None and b4<bs: bad4+=1
    if b4: tight4=min(tight4,(b4-bs)/sqrt(N))
    # Theorem 5: all b in [1,p/2] with v<=b^2(m+b)H_b/(Np) must be < bs.  Record violations and at which b/sqrt N
    viol=[b for b in range(1,p//2+1) if b>=bs and v<=b*b*(m+b)*exp(lnH(m,p,b))/(N*p)]
    if viol: bad5+=1; minb5.append((p,min(viol)/sqrt(N),max(viol)/sqrt(N)))
    ok=[b for b in range(1,min(bs,p//2+1)) if v<=b*b*(m+b)*exp(lnH(m,p,b))/(N*p)]
    if ok: tight5=min(tight5,(bs-max(ok))/sqrt(N))
print('Theorem 4: violations',bad4,' smallest (b4-b*)/sqrt N',round(tight4,4))
print('Theorem 5 (hypothesis applied for ALL b>=1, although proved for b>=beta0 sqrt N): urns with a violation',bad5,minb5[:5],' smallest (b*-b5)/sqrt N',round(tight5,4))
# psi<=V on the table for p<=1150 at the largest b allowed by Theorem 5
V=np.load('ref_V.npy')
for p in [88,317,522,826,1000,1150]:
    r=rows[p]; m=int(r['m=beta(p)']); v=V[m,p]; d=m-p; N=m+p
    bb=max(b for b in range(1,p//2) if v<=b*b*(m+b)*exp(lnH(m,p,b))/(N*p))
    for b in sorted({bb,max(1,bb//2),max(1,int(1.0*sqrt(N)))}):
        if not v<=b*b*(m+b)*exp(lnH(m,p,b))/(N*p): continue
        Hs=exp(lnH(m-1,p-1,b)); a=N*v*p/(b*(m+b)*exp(lnH(m,p,b))); worst=1e9; cnt=0
        for P in range(0,p+1):
            for M in range(max(0,P-b),m):
                psi=a*((exp(lnH(M,P,b)) if P>=b else 0.0)-Hs); cnt+=1
                worst=min(worst,V[M,P]-psi)
        print(' p',p,'b',b,'= %.2f sqrt N'%(b/sqrt(N)),' a/b=%.3f'%(a/b),' min(V-psi) over',cnt,'states: %.3e'%worst)
# the source's c(p)
c1=1.5*log(2)-2.5*log(al); print('c1=(3/2)ln2-(5/2)ln alpha =',round(c1,4),' sqrt(c1+0.5 ln 1000)=',round(sqrt(c1+0.5*log(1000)),4))
cnt=0;tot=0
for p in sorted(rows):
    if p<100: continue
    r=rows[p]; tot+=1
    if int(r['k'])-1>=sqrt(c1+0.5*log(p))*sqrt(2*p): cnt+=1     # G(m,p,k*-1)=0 with k*-1 >= c(p) sqrt(2p): the bound fails at this p
print('p in [100,10000] where the explicit bound c(p)sqrt(2p) fails at m=beta(p):',cnt,'of',tot)
