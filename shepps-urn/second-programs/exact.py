# Second, separately written program: exact integer arithmetic.
# U(m,p,f) = C(m+p,m) * V(m,p,f) is an integer:  U = max( f*C(m+p,m), U(m-1,p,f-1) + U(m,p-1,f+1) ),  U=0 at f=0.
# Unrestricted: Uu(m,p) = C(m+p,m)*V(m,p) = max(0, Uu(m-1,p)+Uu(m,p-1) + (p-m)/(m+p)*C(m+p,m)) -> use C(n-1,m)-C(n-1,m-1) (integer).
import sys
from math import comb, isqrt
from fractions import Fraction
def unrestricted_table(P, M):
    # W[m][p] = C(m+p,m)*V(m,p) exact integers, 0<=m<=M, 0<=p<=P
    W=[[0]*(P+1) for _ in range(M+1)]
    for p in range(P+1): W[0][p]=p
    for m in range(1,M+1):
        Wm=W[m]; Wm1=W[m-1]
        for p in range(1,P+1):
            n=m+p
            v=Wm1[p]+Wm[p-1]+comb(n-1,m)-comb(n-1,m-1)   # C(n-1,p-1)-C(n-1,m-1): +1 on a plus, -1 on a minus
            Wm[p]=v if v>0 else 0
    return W
def restricted_sign(m,p,k):
    # returns exact C(m+p,m)*G(m,p,k) as an integer (gain form):  g(m',p',f)=max(0, g(m'-1,p',f-1)+g(m',p'-1,f+1)+C(n-1,p'-1)-C(n-1,m'-1)), g=0 if f=0
    # rows by m' (0..m), columns p' (0..p); fortune f=k-(m-m')+(p-p')
    prev=[0]*(p+1)          # m'=0: gain = p' if f>0 : C=1
    for pp in range(p+1):
        f=k-m+(p-pp); prev[pp]=pp if f>0 else 0
    for mm in range(1,m+1):
        cur=[0]*(p+1)
        # binomials C(n-1,mm) and C(n-1,mm-1) for n=mm+pp
        c1=1  # C(mm+pp-1, mm-1) at pp=0 -> C(mm-1,mm-1)=1
        c0=0  # C(mm+pp-1, mm) at pp=0 -> C(mm-1,mm)=0
        for pp in range(0,p+1):
            n=mm+pp
            f=k-(m-mm)+(p-pp)
            if pp>0:
                # update binomials: C(n-1,mm-1) and C(n-1,mm)
                c0=c0+c1            # C(n-1,mm)=C(n-2,mm)+C(n-2,mm-1)
                c1=c1*(n-1)//(pp)   # C(n-1,mm-1)=C(n-2,mm-1)*(n-1)/(n-mm) ; n-mm=pp
            if f<=0 or pp==0: cur[pp]=0; continue
            v=prev[pp]+cur[pp-1]+c0-c1
            cur[pp]=v if v>0 else 0
        prev=cur
    return prev[p]
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='small':
        # exhaustive exact check, p<=Pmax: beta(p), Theorem 5 (G=V for k>m), question 3 (G<V for 1<=k<=m when V>0), monotonicity in k
        Pmax=int(sys.argv[2]); M=Pmax+int(1.3*(2*Pmax)**0.5)+6
        W=unrestricted_table(Pmax,M); bad=0; cnt=0; betas=[]
        for p in range(1,Pmax+1):
            beta=max(m for m in range(M+1) if W[m][p]>0); betas.append(beta)
            assert beta<M
            for m in range(1,beta+1):
                last=0
                for k in range(1,m+3):
                    g=restricted_sign(m,p,k); cnt+=1
                    if g<last: bad+=1
                    last=g
                    if k<=m and not (g<W[m][p]): bad+=1; print('Q3 fails',m,p,k)
                    if k>m and g!=W[m][p]: bad+=1; print('Thm5 fails',m,p,k)
        print('exact check p<=',Pmax,'cases',cnt,'failures',bad); print('beta:',betas)
    else:
        # exact confirmation of k(m,p) for listed triples p:m:k  (G(m,p,k)>0 and G(m,p,k-1)=0), and beta
        for tok in sys.argv[2:]:
            p,m,k=map(int,tok.split(':'))
            a=restricted_sign(m,p,k); b=restricted_sign(m,p,k-1)
            print(p,m,k,'G(k)>0:',a>0,'G(k-1)==0:',b==0, 'G(k)=%.6e'%(Fraction(a,comb(m+p,m))))
