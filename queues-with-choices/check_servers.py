# own exact check: k servers, rates d_i (sum 1), arrivals rate rho, fastest free server first (ties: lowest index). P(all busy) by elimination.
from fractions import Fraction as F
def beta(d,rho):
    k=len(d); N=1<<k; full=N-1
    order=sorted(range(k),key=lambda i:(-d[i],i))
    # balance: for each state s: pi_s*(out) = inflow
    A=[[F(0)]*(N+1) for _ in range(N)]
    for s in range(N):
        if s!=full:
            i=next(j for j in order if not s>>j&1); t=s|1<<i
            A[t][s]+=rho; A[s][s]-=rho
        for i in range(k):
            if s>>i&1: t=s^(1<<i); A[t][s]+=d[i]; A[s][s]-=d[i]
    A[0]=[F(1)]*N+[F(1)]          # normalisation
    for c in range(N):
        p=next(r for r in range(c,N) if A[r][c]!=0); A[c],A[p]=A[p],A[c]
        iv=1/A[c][c]; A[c]=[x*iv for x in A[c]]
        for r in range(N):
            if r!=c and A[r][c]!=0:
                f=A[r][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return A[full][N]
def erl(k,a):
    b=F(1)
    for j in range(1,k+1): b=a*b/(j+a*b)
    return b
def Z(d,rho,e): return (e-1/min(d))*(1-beta(d,rho))
def Zb(k,rho,e): return (e-k)*(1-erl(k,k*rho))
rho=F(1,100); e=F(9999000); d=[F(103,400)]+[F(99,400)]*3
b=beta(d,rho); print("beta",b,b==F(30401,308982174946))
assert beta([F(1,4)]*4,rho)==erl(4,4*rho)
eq={K:Zb(K,rho,e) for K in range(1,9)}; best=max(eq,key=eq.get)
g=Z(d,rho,e)-eq[4]; print("best equal number",best,"gain",g,float(g),g==F(11214918903664900,21319825224592227861))
f=lambda k:k+(1-erl(k-1,(k-1)*rho))/(erl(k-1,(k-1)*rho)-erl(k,k*rho)); print("f(4),f(5)",float(f(4)),float(f(5)),f(4)<=e<=f(5))
for k,r,ee,dd in [(5,F(1,20),F(178900),[F(11,51)]+[F(10,51)]*4)]:
    eq={K:Zb(K,r,ee) for K in range(1,12)}; best=max(eq,key=eq.get); print(k,"best equal",best,"gain",float(Z(dd,r,ee)-eq[best]))
# best of a small grid for k=3 near small loads (no failure expected)
