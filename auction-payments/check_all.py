# Own check of the auction examples, from the bundles and bids. Exact fractions only.
from fractions import Fraction as F
from itertools import combinations
def solve(M,y):                                  # least structure: exact solve of a consistent system, free variables 0
    M=[r[:]+[c] for r,c in zip(M,y)]; piv=[]; r=0; n=len(M[0])-1
    for c in range(n):
        k=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; M[r]=[z/M[r][c] for z in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0: M[i]=[a-M[i][c]*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
    assert all(row[n]==0 for row in M[r:]); x=[F(0)]*n
    for i,c in enumerate(piv): x[c]=M[i][n]
    return x
def auction(w,winbids,losers):
    """winner j wants item j. losers: (set of items, bid). Returns Vickrey prices and all core constraints."""
    b=[F(x) for x in winbids]; L=[(frozenset(s),F(c)) for s,c in losers]; best={frozenset():F(0)}
    def rec(i,used,val):                         # all sets of losers with disjoint bundles
        for k in range(i,len(L)):
            s,c=L[k]
            if not used&s: u=used|s; best[u]=max(best.get(u,F(0)),val+c); rec(k+1,u,val+c)
    rec(0,frozenset(),F(0))                      # displaced winners = items used by the losers
    tot=sum(b); assert all(v<sum(b[j] for j in s) for s,v in best.items() if s),'winners not optimal'
    v=[]
    for j in range(w):                           # best total without j, minus the bids of the other winners
        opt=max([tot-b[j]]+[val+sum(b[i] for i in range(w) if i not in s and i!=j) for s,val in best.items()])
        v.append(opt-(tot-b[j]))
    return b,v,best
def nearest(w,b,v,best,tight,signs=True):
    A=[[F(int(j in s)) for j in range(w)] for s in tight]; c=[best[frozenset(s)] for s in tight]
    G=[[sum(x*y for x,y in zip(r,q)) for q in A] for r in A]
    lam=solve(G,[ci-sum(x*y for x,y in zip(r,v)) for r,ci in zip(A,c)])
    p=[v[j]+sum(l*r[j] for l,r in zip(lam,A)) for j in range(w)]
    assert all(0<=p[j]<=b[j] for j in range(w)) and all(sum(p[j] for j in s)>=val for s,val in best.items()),'not in the core'
    assert all(sum(p[j] for j in s)==best[frozenset(s)] for s in tight)
    if signs: assert all(l>=0 for l in lam),'wrong multiplier sign'
    return p
def show(name,w,others,losers,tight,b0s,mrc=False):
    out=[]
    for b0 in b0s:
        b,v,best=auction(w,[b0]+others,losers); out.append((F(b0),nearest(w,b,v,best,tight,not mrc)[0]))
    print(name,'| winners',w,'losers',len(losers),'|',', '.join('bid %s pays %s'%(x,y) for x,y in out),'| rates',[str((q[1]-p[1])/(q[0]-p[0])) for p,q in zip(out,out[1:])])
H=F(1,2)
show('small numbers',7,[4]*6,[({0,j},4) for j in range(1,7)]+[({0,1,2,3},8),({0,4,5,6},8)],[{0,1,2,3},{0,4,5,6}],[3,3+H,4])
cyc=[{0,j,j%5+1} for j in range(1,6)]
show('six winners',6,[4]*5,[({0,j},4) for j in range(1,6)]+[(s,6) for s in cyc],cyc,[3,3+H,4])
big=[{0,1,2,3},{0,4,5,6},{0,7,8,9}]
show('ten winners',10,[12]*9,[({0,j},12) for j in range(1,10)]+[(s,21) for s in big],big,[10,11,12])
for n in (16,25,36):                              # family with rate sqrt(w-1)/2
    k=int(n**.5); win=[{0}|{(i+t)%n+1 for t in range(k)} for i in range(n)]; B=F(1); th=(F(1,n+k)+F(1,n))/2; K=th*(n+k*k)
    show('family n=%d'%n,n+1,[B]*n,[({0,j},B) for j in range(1,n+1)]+[(s,K) for s in win],win,[1-F(1,1000*n),1])
Ps=[{1,2},{3,4},{5,6}]; A=[({0}|set(range(1,7))-P,26) for P in Ps]; C=[(P|{7,8,9},19) for P in Ps]; six=[s for s,_ in A+C]
# every winner lies in exactly 3 of these six sets, so total revenue >= (3*26+3*19)/3 = 45, with equality only if all six are tight
assert all(sum(j in s for s in six)==3 for j in range(10))
show('minimum revenue version',10,[8]*6+[4]*3,[({0,j},8) for j in range(1,7)]+A+C,six,[5,6,7,8],mrc=True)
