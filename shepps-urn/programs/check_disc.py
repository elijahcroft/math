import numpy as np, math
from math import lgamma, log, exp, sqrt
rows=[l.split() for l in open('t20000.txt').read().split('\n')[1:] if l]
al=0.8399236756923727
def lH(p,m,b): # log C(N,p-b)/C(N,p)
    if b>p: return -1e9
    return lgamma(p+1)+lgamma(m+1)-lgamma(p-b+1)-lgamma(m+b+1)
badU=badL=0; exU=[];exL=[]; R=[]; first=[]; dmax=0; viol=[]
worstslackU=0;worstslackL=0
pd={}
for r in rows:
    p,m=int(r[0]),int(r[1]); v=float(r[2]); k=int(r[4])
    if v<=0: continue
    d=m-p; N=m+p; bs=k-d
    if d not in pd: pd[d]=p
    if not d<al*sqrt(2*p): viol.append(p)
    # T3: smallest b with condition
    f3=lambda b: math.exp(lH(p,m,b))*(d+2*b+1)*(b+1+sqrt(p))/((m+b+1)*(1-exp(-b*b/N)))
    f4=lambda b: b*b*(m+b)*exp(lH(p,m,b))/(N*p)
    b=bs
    # sufficient-for-play must fail for b<bs ; check b=bs-1..: condition at b implies G>0 so for all b<bs must be false
    for b in range(1,bs):
        if v>f3(b): badU+=1; exU.append((p,b,bs)); break
    # T4: condition at b implies G=0 so for all b>=bs must be false
    for b in range(bs,bs+60):
        if v<=f4(b): badL+=1; exL.append((p,b,bs)); break
    # locate
    bU=bs
    while not v>f3(bU): bU+=1
    bL=bs-1
    while bL>0 and not v<=f4(bL): bL-=1
    worstslackU=max(worstslackU,(bU-bs)/sqrt(N)); worstslackL=max(worstslackL,(bs-1-bL)/sqrt(N))
    if p>=bs: R.append((p,v*N/(bs*bs*exp(lH(p,m,bs))),bs/sqrt(N)))
print('cases',len(R),'T3 violated',badU,exU[:5],'T4 violated',badL,exL[:10])
print('max slack in b/sqrt(N): U',worstslackU,'L',worstslackL)
R=np.array(R); 
for lo,hi in [(2,100),(100,1000),(1000,5000),(5000,20001)]:
    s=R[(R[:,0]>=lo)&(R[:,0]<hi)]; print(lo,hi,'v N/(b^2 H_b) at critical b: min %.3f max %.3f'%(s[:,1].min(),s[:,1].max()),'b/sqrt N min %.3f max %.3f'%(s[:,2].min(),s[:,2].max()))
print('p with beta(p)-p >= alpha*sqrt(2p):',viol[:20],len(viol))
# v bounds
import collections
V={int(r[0]):(int(r[1]),float(r[2])) for r in rows}
print('max p*v at first entries p_d', max((pd[d]*V[pd[d]][1],d) for d in pd if d>0), 'min p^1.5 v', sorted((pd[d]**1.5*V[pd[d]][1],pd[d]) for d in pd if d>0)[:6])
last=[pd[d+1]-1 for d in sorted(pd) if d>3 and d+1 in pd]
print('v*(m+1)/(d+1) at last entries p_{d+1}-1: min,max',min(V[p][1]*(V[p][0]+1)/(V[p][0]-p+1) for p in last),max(V[p][1]*(V[p][0]+1)/(V[p][0]-p+1) for p in last))
g=[(pd[d+1]-pd[d])/(d/al**2) for d in sorted(pd) if d>5 and d+1 in pd]; print('gap/(d/al^2) min max',min(g),max(g))
