# Exact verification, two independent programs, of three sequences phi (nonincreasing, phi(0)=1) with Delta_n<0.
#  program 1: recursion for g_k from sum_k C(n-1,k-1) g_k phi(k)^(n-k) = 1   (core.a_seq)
#  program 2: direct dynamic programme for the threshold (Sellke) construction with boundary U_k = 1-phi(k)  (sellke.EY)
import sys, time
from fractions import Fraction as F
from core import a_seq
from sellke import EY
def check(name, phi, n):
    t=time.time()
    a,g=a_seq(phi,n+1)
    d1=a[n+1]-2*a[n]+a[n-1]
    U=[1-p for p in phi[1:]]
    b=[m*EY(U,m) for m in (n-1,n,n+1)] if n>1 else None
    d2=b[2]-2*b[1]+b[0]
    print(name,"n=%d"%n,"Delta(program 1) = %.6f"%float(d1),"Delta(program 2) = %.6f"%float(d2),"identical:",d1==d2,"negative:",d1<0,"time %.1fs"%(time.time()-t))
    print("   monotone:",all(phi[k]>=phi[k+1] for k in range(len(phi)-1)),
          " log-convex:",all(phi[k]**2<=phi[k-1]*phi[k+1] for k in range(1,len(phi)-1)))
    if len(str(d1))<200: print("   Delta =",d1)
    sys.stdout.flush()
which=sys.argv[1]
if which=="A":
    xs=[F(s) for s in "589/1000 369/500 829/1000 103/125 391/500 92/125 687/1000 569/1000 77/200 0 11/500 1".split()]
    phi=[F(1)]
    for x in xs: phi.append(phi[-1]*x)
    check("A (ratios found by search)",phi,11)
    # simplified
    xs=[F(s) for s in "3/5 3/4 4/5 4/5 4/5 3/4 7/10 3/5 2/5 0 0 0".split()]
    phi=[F(1)]
    for x in xs: phi.append(phi[-1]*x)
    check("A' (rounded ratios 3/5,3/4,4/5,4/5,4/5,3/4,7/10,3/5,2/5,0)",phi,11)
if which=="B":
    phi=[F(1)]+[F(1,10) if k<14 else F(0) for k in range(1,19)]
    check("B  phi=1/10 for k<14, 0 for k>=14",phi,17)
if which=="C":
    q=F(19,20); phi=[q**min(k,34) for k in range(45)]
    check("C  phi=(19/20)^min(k,34)",phi,43)
