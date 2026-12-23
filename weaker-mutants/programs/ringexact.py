# program 1 on rings with one doubled site: ALL mutant sets, exact, sparse elimination over Fractions
from fractions import Fraction as Fr
import sys, time
def ringW(w):   # w = [a->b1, b1->b2, ..., b_L->a (same to a')]; sites 0,1 = a,a'; 2.. = b
    n=len(w)+1; W=[[Fr(0)]*n for _ in range(n)]
    W[0][2]=W[1][2]=w[0]
    for k in range(1,len(w)-1): W[k+1][k+2]=w[k]
    W[n-1][0]=W[n-1][1]=w[-1]
    for x in range(n): W[x][x]=1-sum(W[x]); assert W[x][x]>=0
    return W
def fix_sparse(W,r):
    n=len(W); full=(1<<n)-1; rows={}
    for S in range(1,full):
        row={}; tot=Fr(0)
        for y in range(n):
            if S>>y&1: c=sum(W[x][y] for x in range(n) if W[x][y] and not S>>x&1)
            else: c=r*sum(W[x][y] for x in range(n) if W[x][y] and S>>x&1)
            if c: tot+=c; row[S^1<<y]=c
        rows[S]={t:c/tot for t,c in row.items() if t}
    keep={1<<v for v in range(n)}
    for S in sorted((s for s in rows if s not in keep),key=lambda s:-s):
        row=rows.pop(S); 
        for ro in rows.values():
            a=ro.pop(S,None)
            if a is None: continue
            for t,p in row.items(): ro[t]=ro.get(t,0)+a*p
        # remove self loops created
        for q,ro in rows.items():
            if q in ro:
                l=ro.pop(q); f=1/(1-l)
                for t in ro: ro[t]*=f
    ks=sorted(keep); 
    A=[[Fr(int(i==j))-rows[a].get(b,0) for j,b in enumerate(ks)]+[Fr(rows[a].get(full,0))] for i,a in enumerate(ks)]
    m=len(ks)
    for k in range(m):
        q=1/A[k][k]; A[k]=[a*q for a in A[k]]
        for i in range(m):
            if i!=k and A[i][k]:
                f=A[i][k]; A[i]=[a-f*b for a,b in zip(A[i],A[k])]
    return [A[i][m] for i in range(m)]
def report(W,r):
    n=len(W); x=fix_sparse(W,r); T=[sum(W[u][v] for u in range(n)) for v in range(n)]
    s=sum((1-t)*y for t,y in zip(T,x)); u=sum(x)/n; h=sum(t*y for t,y in zip(T,x))/n
    print('r',r,'sites',n,'T',[str(t) for t in T]); print('  sum',float(s),'digits',len(str(s.numerator)),len(str(s.denominator)),'uniform start',float(u),'temperature start',float(h),'NEGATIVE' if s<0 else 'ok',flush=True)
    return s,x
if __name__=="__main__":
    t=time.time()
    s,_=report(ringW([Fr(1),Fr(1),Fr(1,8),Fr(1,25)]),Fr(1,30)); print('  ',s)
    s,_=report(ringW([Fr(1,100)*a for a in (100,100,100,100)]),Fr(1,30))if 0 else (None,None)
    print(time.time()-t)
    s,_=report(ringW([Fr(a,20) for a in (10,18,16,15,15,16,18,10)]),Fr(1,2)); open('nine_sum.txt','w').write(str(s)); print(str(s)[:60]); print(time.time()-t)
