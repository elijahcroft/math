from exact1 import *
import sys
# (1) test of the expansion on K_{2,3} itself (m=1): S/(eps^2 Delta0) -> - sum delta delta E T
def W23(eps):
    W=[[Fr(0)]*5 for _ in range(5)]
    for a in (0,1):
        for b in (2,3,4): W[a][b]=Fr(1,4); W[b][a]=Fr(1,4)-eps
    for x in range(5): W[x][x]=1-sum(W[x])
    return W
for eps,r in ((Fr(1,10**6),Fr(1,10**2)),(Fr(1,10**6),Fr(1,10**4)),(Fr(1,10**6),Fr(1,2))):
    s,x,T=test(W23(eps),r); rho=lambda j:(1-r**-j)/(1-r**-5)
    print('eps',eps,'r',r,'d/eps',[str((1-t)/eps) for t in T],'S/(eps^2 Delta0)=',float(s/eps**2/(rho(2)-rho(1))))
# (2) exact passage times on K_{2,3} with edges replaced by m-paths, unit rates
def times(m):
    from functools import lru_cache
    sys.setrecursionlimit(100000)
    # T_aa' : race of three fronts of length 2m
    L=2*m; f={}
    for i in range(L-1,-1,-1):
        for j in range(L-1,-1,-1):
            for k in range(L-1,-1,-1): f[i,j,k]=(1+f.get((i+1,j,k),0)+f.get((i,j+1,k),0)+f.get((i,j,k+1),0))*Fr(1,3)
    taa=f[0,0,0]
    # T_bb' (b1 -> b2). after a and a' are both reached: two fronts u,v of length m
    g={}
    for u in range(m-1,-1,-1):
        for v in range(m-1,-1,-1): g[u,v]=(1+g.get((u+1,v),0)+g.get((u,v+1),0))*Fr(1,2)
    # a reached, a' not: u on a->b2, j on b1->a', z on a->b3->a'
    h={}
    for u in range(m-1,-1,-1):
        for j in range(m-1,-1,-1):
            for z in range(2*m-1,-1,-1):
                h[u,j,z]=(1+h.get((u+1,j,z),0)+(h[u,j+1,z] if j+1<m else g[u,0])+(h[u,j,z+1] if z+1<2*m else g[u,0]))*Fr(1,3)
    e={}
    for i in range(m-1,-1,-1):
        for j in range(m-1,-1,-1):
            e[i,j]=(1+(e[i+1,j] if i+1<m else h[0,j,0])+(e[i,j+1] if j+1<m else h[0,i,0]))*Fr(1,2)
    return taa,e[0,0]
for m in (1,2,10,11,12):
    taa,tbb=times(m); q=9*taa+12*tbb-36*m   # T_ab <= m, so this is a lower bound for half of sum delta delta E T
    print('m',m,'sites',5+6*(m-1),'Taa/m',float(taa/m),'Tbb/m',float(tbb/m),'lower bound of 9Taa+12Tbb-36Tab =',float(q),'positive' if q>0 else 'not positive',flush=True)
