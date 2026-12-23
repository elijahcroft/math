# cluster lemma: replace each site by k well-mixed sites with weak arrows between clusters; x -> rho_k(r) * X(r^k)
from ringexact import fix_sparse, Fr
def blow(w,k,eps):
    m=len(w); n=m*k; W=[[Fr(0)]*n for _ in range(n)]
    for i in range(m):
        o=sum(w[i][j] for j in range(m) if j!=i)
        for a in range(k):
            for b in range(k):
                for j in range(m): W[i*k+a][j*k+b]=(1-eps*o)/k if j==i else eps*w[i][j]/k
        assert sum(W[i*k])==1
    return W
z=Fr(0)
for w,k,r in (([[z,Fr(1)],[Fr(1,3),z]],3,Fr(1,2)),([[z,Fr(1),Fr(1,5)],[Fr(1,7),z,Fr(1,2)],[Fr(1,3),Fr(1,9),z]],2,Fr(1,3))):
    eps=Fr(1,10**8); W=blow(w,k,eps); x=fix_sparse(W,r); m=len(w)
    lw=[[w[i][j] if i!=j else z for j in range(m)] for i in range(m)]
    X=fix_sparse(lw,r**k); rho=(1-1/r)/(1-r**-k)
    print([float(x[i*k]/rho) for i in range(m)],[float(a) for a in X])
    S=sum((1-sum(W[u][v] for u in range(m*k)))*x[v] for v in range(m*k))
    print('  sum/(eps k rho)',float(S/eps/k/rho),'cluster-level sum',float(sum((sum(lw[i])-sum(lw[j][i] for j in range(m)))*X[i] for i in range(m))))
