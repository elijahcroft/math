# Referee tests (the referee's own code) of the lemmas L1-L10 of proof.md on a float table of V(M,P), P<=PM.
import numpy as np, math, sys
from math import comb, sqrt, log
PM=int(sys.argv[1]) if len(sys.argv)>1 else 1200
MM=PM+int(1.4*sqrt(2*PM))+12
V=np.zeros((MM+2,PM+2)); T=np.zeros((MM+2,PM+2))   # T = expected number of draws of the optimal rule (stop when V=0)
for n in range(1,MM+PM+1):
    m=np.arange(max(0,n-PM),min(n,MM)+1); p=n-m
    a=np.where(m>0,V[np.maximum(m-1,0),p],0.0); b=np.where(p>0,V[m,np.maximum(p-1,0)],0.0)
    v=((p-m)+p*b+m*a)/n; v=np.where(v>1e-13,v,0.0); V[m,p]=v
    ta=np.where(m>0,T[np.maximum(m-1,0),p],0.0); tb=np.where(p>0,T[m,np.maximum(p-1,0)],0.0)
    T[m,p]=np.where(v>0,1+(p*tb+m*ta)/n,0.0)
al=0.8399236756923727
beta=[0]*(PM+1)
for P in range(1,PM+1): beta[P]=max(M for M in range(P,MM) if V[M,P]>0)
# L1
M=np.arange(1,MM-1)[:,None]; P=np.arange(1,PM-1)[None,:]
print('L1a',(V[M+1,P]<=V[M,P]+1e-12).all(),'L1b',((V[M,P]<=V[M,P+1]+1e-12)&(V[M,P+1]<=V[M,P]+1+1e-12)).all(),'L1c',(V[M,P]<=V[M+1,P+1]+1e-12).all(),'L1d',(V[M,P]<=V[M+1,P-1]+2+1e-12).all())
# L2
worst=0;bad=0
for Pq in range(1,PM-1):
    for Mq in range(Pq,beta[Pq]+3):
        D=V[Mq+1,Pq+1]-V[Mq,Pq]; n=Mq+Pq
        bd=((Mq-Pq)*T[Mq+1,Pq+1]+(n+2)*V[Mq+1,Pq+1])/(2*(Mq+1)*(Pq+1))
        if D>bd+1e-12 or D<-1e-12: bad+=1
        if bd>0: worst=max(worst,D/bd)
print('L2: violations',bad,'max D/bound',round(worst,4))
# L3: E sigma_i by exact formula pieces vs direct simulation-free DP on (t,gain) for a few urns; report E sigma_i/sqrt n
def Esig(Mq,Pq,i):
    n=Mq+Pq
    # DP over number drawn t and pluses drawn a; alive mass = paths not yet at gain i
    alive={0:1.0}; E=0.0   # key a (pluses drawn), value prob
    for t in range(0,n):
        new={}
        for a,pr in alive.items():
            mdrawn=t-a
            pp=(Pq-a)/(n-t); 
            if pp>0:
                if 2*(a+1)-(t+1)==i: E+=(t+1)*pr*pp
                else: new[a+1]=new.get(a+1,0)+pr*pp
            if pp<1: new[a]=new.get(a,0)+pr*(1-pp)
        alive=new
    return E+n*sum(alive.values())
r=[]
for Pq in [50,200,800]:
    for e in [0,int(sqrt(2*Pq)),int(2*sqrt(2*Pq))]:
        for i in (1,2): r.append(round(Esig(Pq+e,Pq,i)/sqrt(2*Pq+e),3))
print('L3: E sigma_i/sqrt(n) for P=50,200,800; e=0,sqrt n,2sqrt n; i=1,2:',r)
# L4, L5
print('L4:',all(sqrt(Pq)/5<=V[Pq,Pq]<=sqrt(Pq) for Pq in range(1,PM)),' L5:',all(V[Mq,Pq]<=(Mq+1-Pq)/(Mq+1)+1e-12 for Pq in range(1,PM) for Mq in [beta[Pq]]))
# first entries
pe={}
for Pq in range(1,PM+1):
    d=beta[Pq]-Pq
    for e in range(0,d+1):
        if e not in pe: pe[e]=Pq
es=sorted(pe); emax=es[-1]
print('first entries p_e (e=1..12):',[pe[e] for e in range(1,13)],' emax',emax,' p_e*2al^2/e^2 at emax:',round(pe[emax]*2*al*al/emax**2,3))
# L6 (i): increments on diagonal e for P<=p_{e+1}; (ii) on diagonal d-1 for P<=p<p_{d+1} -> same as diagonal e for P<p_{e+2}
w1=0;w2=0
for e in range(5,emax-1):
    for Pq in range(max(pe[e],2),pe[e+1]+1):
        w1=max(w1,(V[Pq+e,Pq]-V[Pq-1+e,Pq-1])*Pq)
    for Pq in range(max(pe[e],2),pe[e+2]):
        w2=max(w2,(V[Pq+e,Pq]-V[Pq-1+e,Pq-1])*Pq)
print('L6: max P*increment, (i)',round(w1,4),' (ii) up to p_{e+2}-1:',round(w2,4))
# L7 gaps
g=[(pe[e+1]-pe[e])/e for e in range(5,emax)]
print('L7: (p_{e+1}-p_e)/e min',round(min(g),3),'max',round(max(g),3),'  1/al^2=',round(1/al**2,3))
# L8 recursion B(M,P)>=S/M+(P/M)B(M+1,P) in C ; identity M*B=S+P*A
bad=0;idb=0
for Pq in range(2,PM):
    for Mq in range(Pq,beta[Pq]+1):
        B=V[Mq-1,Pq]-V[Mq,Pq]; A=V[Mq,Pq]-V[Mq,Pq-1]; B1=V[Mq,Pq]-V[Mq+1,Pq]; S=Mq-Pq
        if abs(Mq*B-S-Pq*A)>1e-9: idb+=1
        if B<S/Mq+Pq/Mq*B1-1e-12: bad+=1
        if A<-1e-12 or A>1+1e-12: bad+=1
print('L8: identity failures',idb,'inequality failures',bad)
# L8 consequence, eta=1/20: largest l/sqrt(P) for which it holds, at M*=beta(P)
for Pq in [300,PM-1]:
    Ms=beta[Pq]; Ss=Ms-Pq; b0=V[Ms,Pq]-V[Ms+1,Pq]; l=1
    while Ms-l>0 and V[Ms-l,Pq]-V[Ms+1-l,Pq]>=0.95*(l*Ss/Ms+b0): l+=1
    print('  L8 with eta=1/20 at P=%d holds up to l=%d = %.3f sqrt P'%(Pq,l-1,(l-1)/sqrt(Pq)))
# L10: D on diagonal d between first entries, and recursion for D
mn=9;mx=0;bad=0
for Pq in range(30,PM-1):
    d=beta[Pq]-Pq
    if Pq+1<=PM and beta[Pq+1]-(Pq+1)==d or True:
        D=V[Pq+1+d,Pq+1]-V[Pq+d,Pq]; mn=min(mn,D*Pq); mx=max(mx,D*Pq)
for Pq in range(2,PM-1):
    for Mq in range(Pq,beta[Pq]+1):
        n=Mq+Pq; Dm=lambda a,b: V[a+1,b+1]-V[a,b]
        A=V[Mq,Pq]-V[Mq,Pq-1]; r=(Mq-Pq)*(1-A)/(Mq*(n+2))
        if Dm(Mq,Pq)<((Pq+1)*Dm(Mq,Pq-1)+(Mq+1)*Dm(Mq-1,Pq))/(n+2)+r-1e-12: bad+=1
print('L10: P0*D(P0+d,P0) over 30<=P0<%d: min %.4f max %.4f ; recursion failures %d'%(PM-1,mn,mx,bad))
# Theorem 6(i): v p/i
lo=9;hi=0;hi0=0
for Pq in range(30,PM):
    d=beta[Pq]-Pq; i=Pq-pe[d]; v=V[beta[Pq],Pq]
    if i>=1: lo=min(lo,v*Pq/i); hi=max(hi,v*Pq/i)
    else: hi0=max(hi0,v*Pq)
print('Thm 6(i): v p/i in [%.3f, %.3f] for i>=1; max v p at i=0: %.3f'%(lo,hi,hi0))
np.save('ref_V.npy',V)
