# Exact tests (fractions) for the lost cow theorems.
import random, itertools, sys
from fractions import Fraction as F
from functools import lru_cache
def value(pts):
    """pts[i] = list of (distance, mass) on ray i, increasing distances. Exact optimum of E[time], from the definition:
    state = how many points of each ray are found; a leg goes from the origin to a further point of one ray and back."""
    k=len(pts); ntot=[len(q) for q in pts]
    @lru_cache(None)
    def V(s):
        # expected remaining cost: sum over unfound mass of time from now
        if all(s[i]==ntot[i] for i in range(k)): return F(0)
        best=None
        rem=sum(m for i in range(k) for d,m in pts[i][s[i]:])
        for i in range(k):
            for j in range(s[i]+1,ntot[i]+1):
                found=pts[i][s[i]:j]; x=pts[i][j-1][0]
                c=sum(d*m for d,m in found)+2*x*(rem-sum(m for d,m in found))+V(s[:i]+(j,)+s[i+1:])
                if best is None or c<best: best=c
        return best
    return V((0,)*k)
def exhaustive(pts):
    k=len(pts); best=None
    for o in itertools.permutations(range(k)):
        t=F(0);c=F(0)
        for i in o:
            c+=sum((t+d)*m for d,m in pts[i]); t+=2*pts[i][-1][0]
        if best is None or c<best: best=c
    return best
def randdist(rng,k,mx,big):
    pts=[]
    for i in range(k):
        n=rng.randint(1,mx); ds=sorted(rng.sample(range(1,big+1),n)); pts.append([(F(d),F(rng.randint(1,rng.choice([2,9,40])))) for d in ds])
    s=sum(m for q in pts for d,m in q); return [[(d,m/s) for d,m in q] for q in pts]
def cdf(q,x): return sum(m for d,m in q if d<=x)
def Kcond(pts):   # K_i(x) >= K_i(b_i): F_i(x)(x + b_i(1-p_i)/p_i) <= x ; enough at the support points
    for q in pts:
        b=q[-1][0]; p=sum(m for d,m in q)
        for d,m in q:
            if cdf(q,d)*(d+b*(1-p)/p)>d: return False
    return True
def two(pts):     # (x+y)(1-F1(x)) >= (b1+y)F2(y), ray 1 = larger p/b
    q=sorted(pts,key=lambda q:-sum(m for d,m in q)/q[-1][0]); A,B=q; b1=A[-1][0]
    for x in [F(0)]+[d for d,m in A[:-1]]:
        for y in [F(0)]+[d for d,m in B]:
            if (x+y)*(1-cdf(A,x))<(b1+y)*cdf(B,y): return False
    return True
if __name__=="__main__":
    rng=random.Random(int(sys.argv[1])); N=int(sys.argv[2]); from collections import Counter; C=Counter()
    for _ in range(N):
        pts=randdist(rng,2,4,rng.choice([6,12,40])); opt=value(pts)==exhaustive(pts); K=Kcond(pts); T=two(pts)
        assert T==opt; assert (not K) or opt; C["2 rays",("not turning optimal" if opt else "turning better"),("K-condition" if K else "no K-condition")]+=1
    for _ in range(N//4):
        k=rng.choice([3,3,4]); pts=randdist(rng,k,3 if k==3 else 2,rng.choice([6,12,40])); 
        opt=value(pts)==exhaustive(pts); K=Kcond(pts); assert (not K) or opt
        C[f"{k} rays",("not turning optimal" if opt else "turning better"),("K-condition" if K else "no K-condition")]+=1
    # extremal distributions: atoms placed so that F_i touches x/(x+c_i) at every support point (hardest case of the if-part)
    for _ in range(N//4):
        k=rng.choice([2,3,3,4]); w=[F(rng.randint(1,20)) for _ in range(k)]; p=[x/sum(w) for x in w]; pts=[]
        for i in range(k):
            ds=sorted(rng.sample(range(1,30),rng.randint(1,3 if k<4 else 2))); b=F(ds[-1]); c=b*(1-p[i])/p[i]; prev=F(0); q=[]
            for d in ds: h=F(d)/(d+c); q.append((F(d),h-prev)); prev=h
            pts.append(q)
        assert Kcond(pts) and value(pts)==exhaustive(pts); C["extremal"]+=1
    # Bellman step used in the proof
    for _ in range(20*N):
        k=rng.randint(2,6); b=F(rng.randint(1,30)); c=F(rng.randint(1,60),rng.randint(1,5)); p=b/(b+c)
        u=b*F(rng.randint(0,9),10); x=u+(b-u)*F(rng.randint(1,10),10); G=lambda z:p-z/(z+c)
        g,g1=G(u),G(x); Q=(1-p)*F(rng.randint(0,12),12); SB=F(rng.randint(0,200),rng.randint(1,4)); QA=Q*F(rng.randint(0,5),5)
        d1=x*(g1+Q)-(g-g1)*SB; d2=x*g1-(b-x)*Q+g1*SB+b*QA
        assert d1>=0 or d2>=0
    for a in sorted(C.items(),key=str): print(*a)
    ex=[[(F(1),F(9,10))],[(F(1,5),F(1,20)),(F(1),F(1,20))]]
    print("example: optimum",value(ex),"exhaustive",exhaustive(ex),"K-condition",Kcond(ex),"two-ray test",two(ex))
