# Independent exact check (no LP solver): explicit primal/dual certificates, all 2^n coalitions enumerated.
from fractions import Fraction as F
from itertools import combinations
def check(w,q,p,name):
    n=len(w); N=range(n)
    coal=[c for r in range(1,n+1) for c in combinations(N,r)]
    win=[c for c in coal if sum(w[i] for i in c)>=q]
    # superadditive simple game <=> no two disjoint winning coalitions
    assert all(set(a)&set(b) for a in win for b in win), "not superadditive"
    assert sum(w)>=q and max(w)<q
    # primal: p stable
    assert all(x>=0 for x in p) and all(sum(p[i] for i in c)>=1 for c in win)
    # dual: y on minimal winning coalitions, found by solving the small symmetric system by search over
    # weights that are constant on "types" (multiset of member weights)
    mw=[c for c in win if all(sum(w[i] for i in c)-w[j]<q for j in c)]
    types=sorted({tuple(sorted(w[i] for i in c)) for c in mw})
    # brute force rational grid for type weights with denominators up to 12
    import itertools
    grid=[F(a,d) for d in range(1,13) for a in range(0,d+1)]
    grid=sorted(set(grid))
    target=sum(p); found=None
    for ys in itertools.product(grid,repeat=len(types)):
        y={t:v for t,v in zip(types,ys)}
        tot=sum(y[tuple(sorted(w[i] for i in c))] for c in mw)
        if tot!=target: continue
        if all(sum(y[tuple(sorted(w[i] for i in c))] for c in mw if j in c)<=1 for j in N):
            found=y;break
    assert found is not None, "no dual certificate on grid"
    bound=F(2*n,n+1)
    print(name,"[w;q]=",w,q,"n=",n,"min stable total = CoSx =",target,"(primal p=",[str(x) for x in p],", dual y by type=",{k:str(v) for k,v in found.items()},")",
          "conjectured max 2-2/(n+1) =",bound,"exceeded:",target>bound)
check([2,1,1,1],3,[F(2,3),F(1,3),F(1,3),F(1,3)],"A")
check([2,2,1,1,1],4,[F(1,2),F(1,2),F(1,4),F(1,4),F(1,4)],"B")
check([3,2,2,1,1],5,[F(3,5),F(2,5),F(2,5),F(1,5),F(1,5)],"C")
