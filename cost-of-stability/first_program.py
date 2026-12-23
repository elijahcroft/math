# Independent exact check (Fractions, brute-force vertex enumeration) of the 4-player counterexample
# to Conjecture 10 of Meir-Rosenschein-Malizia (IJCAI 2011) = Conjecture 3.16 of Meir's thesis.
from fractions import Fraction as F
from itertools import combinations
N=(1,2,3,4)
v={(4,):1,(2,3):1,(1,2,3):1,(1,4):1,(2,4):1,(3,4):1,(1,2,4):2,(1,3,4):2,(2,3,4):1,(1,2,3,4):2}
coals=[c for r in range(1,5) for c in combinations(N,r)]
val=lambda S: F(v.get(S,0))
# monotone, nonnegative
for S in coals:
    for T in coals:
        if set(S)<=set(T): assert val(S)<=val(T)
def solve(M,b):
    n=len(M); A=[list(map(F,r))+[F(x)] for r,x in zip(M,b)]
    for c in range(n):
        piv=next((r for r in range(c,n) if A[r][c]!=0),None)
        if piv is None: return None
        A[c],A[piv]=A[piv],A[c]
        A[c]=[x/A[c][c] for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0: A[r]=[x-A[r][c]*y for x,y in zip(A[r],A[c])]
    return [A[r][n] for r in range(n)]
def lpmin(rows,rhs,eqs,eqrhs,c):
    # min c.x s.t. rows x >= rhs, eqs x = eqrhs ; returns (value, list of optimal vertices)
    d=len(c); k=d-len(eqs); best=None; verts=[]
    for comb in combinations(range(len(rows)),k):
        x=solve([rows[i] for i in comb]+eqs,[rhs[i] for i in comb]+eqrhs)
        if x is None: continue
        if all(sum(a*y for a,y in zip(r,x))>=h for r,h in zip(rows,rhs)):
            val_=sum(a*y for a,y in zip(c,x))
            if best is None or val_<best: best=val_; verts=[x]
            elif val_==best and x not in verts: verts.append(x)
    return best,verts
ind=lambda S:[1 if i in S else 0 for i in N]
proper=[S for S in coals if len(S)<4]
# 1. strong least core: min eps s.t. p(S)+eps>=v(S) (S proper), p(N)=v(N); vars p1..p4,eps
eps,V=lpmin([ind(S)+[1] for S in proper],[val(S) for S in proper],[[1,1,1,1,0]],[val(N)],[0,0,0,0,1])
print("eps_S =",eps,"SLC vertices:",[[str(t) for t in x[:4]] for x in V])
# 2. addCoS(G): min q(N) s.t. q(S)>=v(S) all S
tot,Q=lpmin([ind(S) for S in coals],[val(S) for S in coals],[],[],[1,1,1,1])
print("min stable total =",tot," addCoS(G) =",tot-val(N), "optimal stable vertices:",[[str(t) for t in x] for x in Q])
# 3. addCoS(p,G) for each SLC vertex p: min q(N) s.t. q stable, q>=p
I4=[[1 if i==j else 0 for j in range(4)] for i in range(4)]
for x in V:
    p=x[:4]
    t2,Q2=lpmin([ind(S) for S in coals]+I4,[val(S) for S in coals]+p,[],[],[1,1,1,1])
    print("p =",[str(t) for t in p]," addCoS(p,G) =",t2-val(N)," > addCoS(G):",t2-val(N)>tot-val(N), " ext:",[[str(t) for t in q] for q in Q2])
