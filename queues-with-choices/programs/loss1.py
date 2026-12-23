# Loss system, k servers with shares d1>=...>=dk (sum 1), arrival rate rho (mu=1), join fastest free server.
# beta = P(all busy) from the 2^k-state chain, exact fractions.
from fractions import Fraction as F
import sys
def beta(d,rho):
    k=len(d); N=1<<k
    # unknown pi[s]; solve pi Q=0, sum=1 ; bit i = server i busy
    A=[[F(0)]*(N+1) for _ in range(N)]
    def add(a,b,r):  # transition a->b rate r : balance eq rows
        A[b][a]+=r; A[a][a]-=r
    for s in range(N):
        for i in range(k):
            if not s>>i&1: add(s,s|1<<i,rho); break
        for i in range(k):
            if s>>i&1: add(s,s^(1<<i),d[i])
    A[N-1]=[F(1)]*N+[F(1)]
    for c in range(N):
        p=next(r for r in range(c,N) if A[r][c]!=0)
        A[c],A[p]=A[p],A[c]
        iv=1/A[c][c]; A[c]=[x*iv if x else x for x in A[c]]
        for r in range(N):
            if r!=c and A[r][c]!=0:
                m=A[r][c]; rc=A[c]; ar=A[r]
                A[r]=[x-m*y if y else x for x,y in zip(ar,rc)]
    return A[N-1][N]
def erl(k,rho):  # identical: offered load k*rho
    a=F(k)*rho; b=F(1)
    for n in range(1,k+1): b=a*b/(n+a*b)
    return b
def f(k,rho): # indifference between k-1 and k identical servers
    b0,b1=erl(k-1,rho),erl(k,rho); return k+(1-b0)/(b0-b1)
if __name__=="__main__":
    for rho in (F(1,100),F(1,20),F(1,10)):
        assert beta([F(1,4)]*4,rho)==erl(4,rho)
        e=f(5,rho); Zb=(e-4)*(1-erl(4,rho))
        print("rho",rho,"f(5)=",float(e),"Zbar4",float(Zb))
        for t in (F(24,100),F(23,100),F(22,100)):
            d=[1-3*t,t,t,t]; b=beta(d,rho); Z=(e-1/t)*(1-b)
            print("  t",t,"Z-Zbar",float(Z-Zb),Z>Zb)
