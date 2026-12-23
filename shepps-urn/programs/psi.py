# core comparison of Theorem 4: psi=a(H-H*) <= V at all states (M<=m-1,P<=p,S>=-b), for the largest b with v<=b^2(m+b)H_b/(Np)
import sys
from math import *
def vals(p,top,floor):
    prev={};rows=[]
    prev=[0.0]*(floor+top+2)
    for q in range(p+1):
        cur=[0.0]*(floor+top+2); s0=max(-floor,-q); cur[s0+floor]=float(q if s0==-q else floor); pr=cur[s0+floor]
        if q==0: pr=0.0;cur[floor]=0.0
        for S in range(s0+1,top+1):
            M=q+S;N=M+q; x=(-S+q*prev[S+1+floor]+M*pr)/N
            if x<=0: break
            cur[S+floor]=x;pr=x
        rows.append(cur);prev=cur
    return rows
def lH(P,M,b): return -inf if b>P else lgamma(P+1)+lgamma(M+1)-lgamma(P-b+1)-lgamma(M+b+1)
T={int(l.split()[0]):l.split() for l in open('t20000.txt').read().split('\n')[1:] if l}
for p in [int(x) for x in sys.argv[1:]]:
    m=int(T[p][1]);v=float(T[p][2]);k=int(T[p][4]);d=m-p;N=m+p
    fl=int(4.5*sqrt(N)); rows=vals(p,d+4,fl)
    b=k-d
    while not v<=b*b*(m+b)*exp(lH(p,m,b))/(N*p): b-=1
    H1=exp(lH(p,m-1,b)); Hs=exp(lH(p-1,m-1,b)); a=N*v/m/(H1-Hs)
    worst=-1;arg=None;cnt=0
    for P in range(p+1):
        for S in range(-b,d+4):
            M=P+S
            if M<0 or M>m-1: continue
            psi=a*(exp(lH(P,M,b))-Hs); Vv=rows[P][S+fl]; cnt+=1
            if psi>0:
                r=psi/Vv if Vv>0 else inf
                if r>worst: worst=r;arg=(P,S)
    print('p',p,'d',d,'v*sqrt(p)=%.4f'%(v*sqrt(p)),'b/sqrtN=%.3f'%(b/sqrt(N)),'a/b=%.3f'%(a/b),'max psi/V over',cnt,'states: %.4f'%worst,'at (p-P,d-S)=',(p-arg[0],d-arg[1]),flush=True)
