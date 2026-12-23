# exact fractions. GI/M/c, mu=1, interarrival = mixture of exponentials/Erlangs with rational rates.
# checks (1) m_{n+1}-m_n>=1/c for n>=c, m_n=1 for n<=c, p increasing; (2) Conjecture II example
from fractions import Fraction as F
import random,sys
def solve(A,b):
    n=len(A);M=[r[:]+[x] for r,x in zip(A,b)]
    for i in range(n):
        p=next(r for r in range(i,n) if M[r][i]!=0);M[i],M[p]=M[p],M[i];v=M[i][i];M[i]=[x/v for x in M[i]]
        for r in range(n):
            if r!=i and M[r][i]!=0:
                f=M[r][i];M[r]=[x-f*y for x,y in zip(M[r],M[i])]
    return [r[-1] for r in M]
def death(N,c,mix): # law of state after a random time started from i: resolvent of the death chain, powers for Erlang
    T=[[F(0)]*(N+1) for _ in range(N+1)]
    for w,k,a in mix:
        # one exponential stage of rate a
        R=[[F(0)]*(N+1) for _ in range(N+1)]
        for i in range(N+1):
            pr=F(1)
            for j in range(i,-1,-1):
                d=min(j,c);R[i][j]=pr*a/(a+d);pr=pr*d/(a+d)
        P=R
        for _ in range(k-1): P=[[sum(P[i][l]*R[l][j] for l in range(j,i+1)) for j in range(N+1)] for i in range(N+1)]
        for i in range(N+1):
            for j in range(N+1): T[i][j]+=w*P[i][j]
    return T
def stat(n,c,T):
    P=[[T[min(i+1,n)][j] for j in range(n+1)] for i in range(n+1)]
    A=[[P[i][j]-(i==j) for i in range(n+1)] for j in range(n+1)];A[-1]=[F(1)]*(n+1)
    x=solve(A,[F(0)]*n+[F(1)])
    return sum(x[:n]),sum(x[i]*(F(1) if i<c else F(i+1,c)) for i in range(n))
def ms(N,c,mix):
    T=death(N,c,mix);S=[(F(0),F(0))]+[stat(n,c,T) for n in range(1,N+1)]
    return [None]+[(S[n][1]-S[n-1][1])/(S[n][0]-S[n-1][0]) for n in range(1,N+1)],S
if __name__=="__main__":
    random.seed(1);cnt=0;mn=None
    for _ in range(250):
        c=random.randint(1,4);N=c+4;K=random.randint(1,3);w=[random.randint(1,30) for _ in range(K)];s=sum(w)
        mix=[(F(x,s),random.randint(1,3),F(random.choice([1,2,3,7,20,100,1000]),random.choice([1,2,3,7,20,100]))) for x in w]
        m,S=ms(N,c,mix)
        assert all(m[n]==1 for n in range(1,c+1)) and all(S[n+1][0]>S[n][0] for n in range(N))
        for n in range(c,N):
            g=(m[n+1]-m[n])*c;assert g>1,(c,mix,n,g);cnt+=1;mn=g if mn is None else min(mn,g)
    print('Conjecture I key step: c*(m_{n+1}-m_n)>1 in',cnt,'exact cases; smallest',float(mn))
    # Conjecture II
    base=lambda lam:[(F(9,10),1,F(100)*lam),(F(1,10),1,lam*F(1,1))]
    for lam in [F(1,1000),F(1,100),F(1,20),F(1,10),F(1,5),F(1,2),F(1),F(2),F(5),F(20),F(100)]:
        m,_=ms(5,1,base(lam));print('lam factor',lam,[round(float(x),4) for x in m[1:]])
