# Section 11 tests: explicit solution after the hop of firm m to the left of firm m-1
from core import *
import core, random, sys
random.seed(4)
def R(s,g):
    r=F(0)
    for _ in range(s): r=1/(2+2/g-r)
    return r
def omega(m,g): return g*(1/R(m,g)-1)
def H(m,g): return g*(g-2*m+3)-(m-1)*(g+1)*omega(m,g)
def hop(n,g):
    """explicit places/shares after the hop; returns (y, shares in sorted order, Delta)"""
    m=n//2; x=cand(n,g); r=g/(1+g); l=[x[0]]+[x[i]-x[i-1] for i in range(1,m)]   # l[i-1]=l_i
    lm=l[m-1]; om=omega(m,g); assert om==g*(1-R(m-1,g))+2
    kap=(g-m+2)/(g*(m-1)); Om=(1+1/g)*om+1; Den=kap*(g+om)+Om
    Delta=lm*(Om/g-kap)/Den; eta=lm*(2+om/g)/Den; Wm=lm*(kap+2+1/g)/Den
    lam=lm+Delta; y=x[m-2]-eta
    tau=eta*(1+1/g)/(m-1)
    # shortfalls W_i = C sinh((n-i)t), i=m..n : backward recursion from W_n=0
    w=[F(0),F(1)]                       # W_n, W_{n-1}
    while len(w)<m+1: w.append((2+2/g)*w[-1]-w[-2])
    sc=Wm/w[m]; W={n-t:w[t]*sc for t in range(m+1)}      # W[i], i=m..n
    L=[l[i]-tau for i in range(m-2)]+[lam, lam-eta/g]
    for i in range(m+1,n+1):            # old firm i (right half), old share l_{n+1-i}
        L.append(l[n-i]+W[i-1]-W[i])
    ys=x[:m-2]+[y]+[x[m-2]]+x[m:]
    return y,ys,L,Delta,eta,Wm,lm
cnt=0
for n in range(4,22,2):
    m=n//2
    for g in [F(m-2)+F(1,7),F(m),F(3*m),F(m*m),F(2*m*(m-1))+1,F(m**3,2),F(2*m**3,3),F(m**3),F(5*m**3),F(10**6)]+[F(random.randint(m-1,3*m**3),random.randint(1,5)) for _ in range(6)]:
        if g<=m-2: continue
        y,ys,L,Delta,eta,Wm,lm=hop(n,g)
        assert ys==sorted(ys) and 0<eta and 0<=Wm<=lm
        assert solve(ys,g)==L,(n,g)
        assert (Delta>0)==(H(m,g)<0) and (Delta==0)==(H(m,g)==0)
        # this place is the best one in the slot [X_{m-2},X_{m-1}] whenever g>g_loc
        cnt+=1
print('explicit hop solution = exact solution in',cnt,'cases; sign of gain = -sign H')
# H/(g+1) convex, H<0 at g_loc, single sign change
for m in range(2,16):
    f=lambda g: H(m,g)/(g+1)
    gs=[F(t,3) for t in range(1,40)]+[F(t) for t in range(14,4000,37)]
    for a,b,c in zip(gs,gs[1:],gs[2:]):
        assert (f(c)-f(b))/(c-b)>=(f(b)-f(a))/(b-a)
    signs=[H(m,g)>0 for g in gs]; assert signs==sorted(signs)
    # at g_loc: omega=g/(m-1) and H=-2(m-1)g
    lo,hi=F(1),F(10**7)
    for _ in range(50):
        mid=(lo+hi)/2
        if F(m-2,m-1)+2/mid<=R(m-1,mid): hi=mid
        else: lo=mid
    assert H(m,hi)<0
print('H/(g+1) convex on samples, one sign change, H(g_loc)<0')
# slot m-1 for firm m: the maximum over the slot is at the explicit place (g>g_loc)
from t7 import root, loc_ok, hop_ok
for n in (4,6,8,10,12):
    m=n//2; gl=root(loc_ok,n,F(1),F(10**7)); gs=root(hop_ok,n,F(1),F(10**7))
    for g in [gl*F(11,10),(gl+gs)/2,gs*F(999,1000),gs*F(1001,1000),gs*2,gs*50]:
        g=F(g).limit_denominator(1000); x=cand(n,g)
        y,ys,L,Delta,eta,Wm,lm=hop(n,g); rest=x[:m-1]+x[m:]
        lo_=x[m-3] if m>=3 else F(0); best=max(share_at(rest,lo_+(x[m-2]-lo_)*F(t,300),g) for t in range(301))
        assert best<=lm+Delta and share_at(rest,y,g)==lm+Delta
    print(n,'slot check ok',flush=True)
