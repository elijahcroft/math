# the polynomial of three.py against direct exact fixation probabilities
import three, random
from exact1 import test, Fr
import io, contextlib
random.seed(1)
for case in 'AB':
    with contextlib.redirect_stdout(io.StringIO()): N=three.run(case)
    rays=[[(0,1),(1,0)],[(0,2),(2,0)],[(1,2),(2,1)],[(0,1),(1,2),(2,0)],[(0,2),(2,1),(1,0)]]
    paths=[[(0,1)],[(0,2)],[(0,1),(1,2)],[(0,2),(2,1)]]
    if case=='B': paths=[[(y,x) for x,y in p] for p in paths]
    for t in range(3):
        p=[Fr(random.randint(0,5),60) for _ in range(9)]; r=Fr(random.randint(1,30),10)
        W=[[Fr(0)]*3 for _ in range(3)]
        for a,ray in zip(p,rays+paths):
            for x,y in ray: W[x][y]+=a
        for x in range(3): W[x][x]=1-sum(W[x])
        s,x,T=test(W,r); q=p+[r]; val=Fr(0)
        for k,c in N.items():
            m=Fr(c)
            for i in range(10): m*=q[i]**(k>>(5*i)&31)
            val+=m
        # determinant for the ratio, by Fractions
        from poly4 import Fr as _f
        A=[[Fr(0)]*6 for _ in range(6)]
        for S in range(1,7):
            for y in range(3):
                if S>>y&1: c=sum((W[u][y] for u in range(3) if not S>>u&1),Fr(0))
                else: c=r*sum((W[u][y] for u in range(3) if S>>u&1),Fr(0))
                A[S-1][S-1]+=c; S2=S^1<<y
                if 0<S2<7: A[S-1][S2-1]-=c
        d=Fr(1)
        for k in range(6):
            d*=A[k][k]
            for i in range(k+1,6):
                f=A[i][k]/A[k][k]; A[i]=[a-f*b for a,b in zip(A[i],A[k])]
        print(case,'polynomial = det * sum:',val==d*s, float(s))
