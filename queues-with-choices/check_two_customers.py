# own chain for Benelli-Hassin: two customers, one FCFS server; type low (service m, activity ends at rate a) or high (M, b).
import itertools,random
from fractions import Fraction as F
def U(p,al,be):  # p=(p1,p2) prob of low; al,be = service rates / activity-end rates per type (0 low,1 high)
    st=[('A',s,t) for s in(0,1) for t in(0,1)]+[('S',i,s,t) for i in(0,1) for s in(0,1) for t in(0,1)]+[('Q',i,s) for i in(0,1) for s in(0,1)]
    ix={x:n for n,x in enumerate(st)}; N=len(st); A=[[F(0)]*(N+1) for _ in range(N)]
    def tr(x,y,r): A[ix[y]][ix[x]]+=r; A[ix[x]][ix[x]]-=r
    pr=lambda i,s: p[i] if s==0 else 1-p[i]
    for x in st:
        if x[0]=='A':
            for s in(0,1):
                tr(x,('S',0,s,x[2]),be[x[1]]*pr(0,s)); tr(x,('S',1,s,x[1]),be[x[2]]*pr(1,s))
        elif x[0]=='S':
            _,i,s,t=x; y=('A',s,t) if i==0 else ('A',t,s); tr(x,y,al[s]); tr(x,('Q',i,s),be[t])
        else:
            _,i,s=x; j=1-i
            for u in(0,1): tr(x,('S',j,u,s),al[s]*pr(j,u))
    A[0]=[F(1)]*(N+1)
    for c in range(N):
        q=next((r for r in range(c,N) if A[r][c]!=0),None); A[c],A[q]=A[q],A[c]
        iv=1/A[c][c]; A[c]=[v*iv for v in A[c]]
        for r in range(N):
            if r!=c and A[r][c]!=0: f=A[r][c]; A[r]=[v-f*w for v,w in zip(A[r],A[c])]
    return sum(A[ix[x]][N] for x in st if x[0]=='A' or (x[0]=='S' and x[1]==1))
g=lambda x:(1+2*x+2*x*x)/(1+x)
random.seed(5); bad8=bad16=0;n=0; e=F(0); o=F(1)
import time; T=time.time()
while time.time()-T<75:
    R=lambda: F(random.randint(1,60),random.randint(1,60))
    m=F(1);a=R();b=R();M=1+R(); al=(m,M);be=(a,b); n+=1
    u11=U((o,o),al,be);u00=U((e,e),al,be)
    if n<=20: assert u11==1/g(a) and u00==1/g(b/M)
    # Conj 8: interior p never beats both ends
    p=F(random.randint(1,19),20)
    if U((p,p),al,be)>max(u11,u00): bad8+=1; print("8",a,b,M,p)
    # Conj 16: if low is not a best reply to low (U(0,1)>U(1,1)) then high is a strict best reply to high (U(1,0)<U(0,0))
    if U((e,o),al,be)>=u11 and not U((o,e),al,be)<u00: bad16+=1; print("16",a,b,M)
print("cases",n,"bad8",bad8,"bad16",bad16)
