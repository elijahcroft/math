"""Exact certificates (Fractions) for Ku-Jordan 2002."""
import time
from kj import *
F=Fr
def T(par,al,X=None,show=True):
    lam,mu,P,m,r,R=par; n=len(m)-1
    st,idx,V,g,ties,gap=solve(par,al,True)
    D=lambda s: V[idx[s[:n]+(s[n]+1,)]]-V[idx[s]]
    def thr(i,x):   # i=0..n-1 upstream customer leaving from x (x_i>=1); i=n new target customer
        y=list(x)
        if i<n: y[i]-=1
        rew=R[i] if i<n else r[n]
        for t in range(m[n]):
            if D(tuple(y)+(t,))>rew: return t
        return m[n]
    return thr,D,g,ties,gap,len(st)
if __name__=="__main__":
    ex={"A discounted":(([F(1)]*4,[F(100),F(2),F(10),F(1)],[F(9,10),F(9,10),F(0)],[1,1,1,2],[F(1)]*4,[F(50),F(10),F(9)]),F(1)),
        "B average":(([F(2),F(5),F(2),F(10)],[F(100),F(2),F(100),F(5)],[F(9,10),F(1,2),F(0)],[1,1,1,1],[F(1)]*4,[F(50),F(10),F(9)]),F(0))}
    for name,(par,al) in ex.items():
        t0=time.time(); thr,D,g,ties,gap,N=T(par,al)
        print(name,"states",N,"ties",ties,"smallest gap",float(gap),"g",float(g),"time",round(time.time()-t0,1))
        X=(1,1,1); m=par[3]
        print("  T1,T2,T3,T4 at",X,[thr(i,X) for i in range(4)])
        for t in range(m[3]):
            a=D((1,0,1,t)); b=D((1,1,0,t)); print("  t",t,"Delta(X-e2)=",a if len(str(a))<60 else '',float(a),">R2=10?",a>par[5][1],"; Delta(X-e3)=",float(b),"<R3=9?",b<par[5][2])
    print("Theorem 6 clauses, n=2")
    base=lambda R2,r3:(( [F(1)]*3,[F(1)]*3,[F(0),F(0)],[1,1,1],[F(1),F(1),F(r3)],[F(10),F(R2)]),F(1))
    for R2,r3 in [(2,1),(9,1),(4,0),(4,1),(4,2),(4,3),(F(39,10),0),(F(39,10),3)]:
        par,al=base(R2,r3); thr,D,g,ties,gap,N=T(par,al); print("  R2",R2,"r3",r3,"T2(1,1)=",thr(1,(1,1)),"Delta(1,0,0)=",D((1,0,0)),float(D((1,0,0))),"ties",ties)
