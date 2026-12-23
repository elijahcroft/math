# n=3: N - r^3 u^2 v^2 (u+v)(X-Y)^2 must have only nonnegative coefficients, u=par0, v=par1, X=p5+p8, Y=p6+p7
from three import *
for case in 'AB':
    N=run(case); V=[var(i) for i in range(10)]
    X=add(V[5],V[8]); Y=add(V[6],V[7]); D=add(X,Y,-1)
    q=mul(D,D)
    for i in (0,0,1,1): q=mul(q,V[i])
    q=mul(q,add(V[0],V[1]))
    for _ in range(3): q=mul(q,V[9])
    M=add(N,q,-1)
    print(case,'after removing the square: min coeff',min(M.values()),'terms',len(M))
