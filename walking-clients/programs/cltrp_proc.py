# Second program, other formulation (from the paper's definition): general processing times.
# For every order and every pattern of travel directions: LP in travel lengths D_i>=0 and waits W_i>=0,
#   t_i = c_{i-1}+D_i+W_i, x_i = x_{i-1}+d_i D_i, |x_i-s(a_i)| <= v t_i, c_i = t_i+tau_i,  min sum c_i.
# Wait-free = the same LP with all W_i=0.  Exact dual simplex in Fractions.
import itertools, random, sys
from fractions import Fraction as F
def dual_simplex(A,b,c):
    # min c x, A x >= b, x>=0, c>=0.  returns (value,x) or None if infeasible
    m,n=len(A),len(c)
    # rows: s_k = A_k x - b_k ; tableau T with nonbasic x
    T=[[-a for a in A[k]]+[ -b[k]] for k in range(m)]   # s_k + sum(-A)x = -b
    z=list(c)+[F(0)]
    basis=[n+k for k in range(m)]; non=list(range(n))
    while True:
        r=None
        for k in range(m):
            if T[k][-1]<0 and (r is None or basis[k]<basis[r]): r=k
        if r is None: break
        e=None
        for j in range(n):
            if T[r][j]<0:
                q=z[j]/(-T[r][j])
                if e is None or q<bq or (q==bq and non[j]<non[e]): e=j;bq=q
        if e is None: return None
        p=T[r][e]; row=[a/p for a in T[r]]; row[e]=1/p
        for k in range(m):
            if k!=r and T[k][e]!=0:
                f=T[k][e]; T[k]=[T[k][j]-f*row[j] if j!=e else -f/p for j in range(n+1)]
        f=z[e]; z=[z[j]-f*row[j] if j!=e else -f/p for j in range(n+1)]
        T[r]=row; basis[r],non[e]=non[e],basis[r]
    x=[F(0)]*(n+m)
    for k in range(m): x[basis[k]]=T[k][-1]
    return -z[-1],x[:n]
def best(s,tau,v,wait):
    n=len(s); opt=None
    for o in itertools.permutations(range(n)):
        for d in itertools.product((1,-1),repeat=n):
            A=[];b=[]
            nv=2*n if wait else n
            const=F(0)
            cc=[F(n-i) for i in range(n)]*(2 if wait else 1)
            pre=F(0)
            for i in range(n):
                a=o[i]
                T=[F(1) if j<=i else F(0) for j in range(n)]*(2 if wait else 1)
                X=[F(d[j]) if j<=i else F(0) for j in range(n)]+([F(0)]*n if wait else [])
                # v t_i - (x_i - s) >=0 ; v t_i + (x_i - s) >=0 ; t_i = T.x + pre
                A.append([v*T[j]-X[j] for j in range(nv)]); b.append(-s[a]-v*pre)
                A.append([v*T[j]+X[j] for j in range(nv)]); b.append(s[a]-v*pre)
                pre+=tau[a]; const+=pre
            r=dual_simplex(A,b,cc)
            if r is None: continue
            val=r[0]+const
            if opt is None or val<opt[0]: opt=(val,o,d,r[1])
    return opt
if __name__=="__main__":
    if sys.argv[1]=="ex":
        for v in (F(4),F(3),F(31,10),F(2)):
            for s,tau in (([F(1),F(-1),F(0)],[F(0),F(0),F(1)]),):
                w=best(s,tau,v,True); nw=best(s,tau,v,False)
                print("v",v,"s",s,"tau",tau,"\n  with waiting allowed",w[0],w[1:],"\n  wait-free",nw[0],nw[1:])
        # v just above 1 needs more long jobs: k>2/(v-1)
        s=[F(1),F(-1),F(0),F(0)];tau=[F(0),F(0),F(4),F(4)]
        for v in (F(2),F(21,10)):
            print("k=2 v",v,best(s,tau,v,True)[0],best(s,tau,v,False)[0])
    else:
        # random: zero processing (theorem) and v=1 with processing
        random.seed(int(sys.argv[2])); N=int(sys.argv[3]); bad=0
        for it in range(N):
            n=random.choice([2,3,3,4]) if N<2000 else 3
            M=random.choice([2,5,12])
            s=[F(random.randint(-M,M)) for _ in range(n)]
            if sys.argv[1]=="zero":
                v=random.choice([F(1),F(5,4),F(2),F(4),F(12)]); tau=[F(0)]*n
            else:
                v=F(1); tau=[F(random.choice([0,0,1,3,10])) for _ in range(n)]
            a=best(s,tau,v,True)[0]; b=best(s,tau,v,False)[0]
            assert a<=b
            if a<b: bad+=1; print("waiting better",v,s,tau,a,b)
        print(sys.argv[1],"cases",N,"waiting strictly better in",bad)
