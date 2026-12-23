from fractions import Fraction as Fr
# exact test of: D(M,P)>=[(P+1)D(M,P-1)+(M+1)D(M-1,P)]/(N+2)+S(1-(V(M,P)-V(M,P-1)))/(M(N+2)) for (M,P) in C, M>=P>=1 ; A<=1 ; A-step
P=40;Mx=56;V={}
for p in range(P+1):
    for m in range(Mx+1):
        if m+p==0: V[m,p]=Fr(0); continue
        x=Fr(p-m,m+p)
        if p: x+=Fr(p,m+p)*V[m,p-1]
        if m: x+=Fr(m,m+p)*V[m-1,p]
        V[m,p]=max(Fr(0),x)
D=lambda m,p:V[m+1,p+1]-V[m,p]
n=[0]*4;f=[0]*4
for p in range(1,P):
    for m in range(p,Mx):
        S=m-p;N=m+p
        if V[m,p]>0:
            n[0]+=1; f[0]+= not D(m,p)>=((p+1)*D(m,p-1)+(m+1)*D(m-1,p))/(N+2)+Fr(S,m*(N+2))*(1-(V[m,p]-V[m,p-1]))
            if m<Mx-1:
                n[1]+=1; f[1]+= not V[m-1,p]-V[m,p]>=Fr(S,m)+Fr(p,m)*(V[m,p]-V[m+1,p])
        n[2]+=1; f[2]+= not 0<=V[m,p]-V[m,p-1]<=1
        A=lambda a,b:V[a,b]-V[a,b-1]
        n[3]+=1; f[3]+= not A(m-1,p)<=A(m,p)+Fr(S,m)+D(m-1,p-1)
print('exact: increment recursion, row recursion, 0<=A<=1, A step: cases',n,'failures',f)
rows=[l.split() for l in open('t20000.txt').read().split('\n')[1:] if l]
pd={};lo=(9,0);hi=(0,0);lo2=(9,0)
import math
X=[]
for r in rows:
    p,m,v,k=int(r[0]),int(r[1]),float(r[2]),int(r[4]);d=m-p
    if d not in pd: pd[d]=p
    i=p-pd[d]
    if p>30:
        if i: lo=min(lo,(v*p/i,p)); X.append((k/math.sqrt(2*p)-math.sqrt(0.5*math.log(p/i))-.41996,p,i))
        hi=max(hi,(v*p/(i+1),p))
print('p>30: min v p/i (i>=1)',lo,' max v p/(i+1)',hi)
for a,b in ((30,300),(300,3000),(3000,20001)):
    s=[x for x in X if a<x[1]<=b]; print(a,b,'k*/sqrt(2p)-sqrt(ln(p/i)/2)-alpha/2: min %.3f max %.3f'%(min(s)[0],max(s)[0]))
print('largest k*/sqrt(2p ln p) for p>3000 not first entry',max((int(r[4])/math.sqrt(2*int(r[0])*math.log(int(r[0]))),int(r[0])) for r in rows if int(r[0])>3000 and int(r[0]) not in pd.values()),' first entries',max((int(r[4])/math.sqrt(2*int(r[0])*math.log(int(r[0]))),int(r[0])) for r in rows if int(r[0])>3000 and int(r[0]) in pd.values()))
print('number of first entries up to 20000:',len(pd))
