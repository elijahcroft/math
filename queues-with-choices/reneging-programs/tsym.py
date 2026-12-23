# T for small m: Phi_n(top)-Phi_n(m) >= 0, n=1..m, by positivity of coefficients
# variables: th, A (up rate at m), lam=A+l, q=1/(1+u), eps=u/(1+u), D=(q r)= q+eps/(1+w)  (general D in [q,1])
import sympy as sp,sys,time
th,A,l,u,w=sp.symbols('theta A l u w',positive=True)
def run(m,theta=th):
    M=m+1;lam=A+l;q=1/(1+u);e=u/(1+u);D=q+e/(1+w)
    L=[None]+[lam]*(m-1)+[A,0]
    # unknown psi_j ; Phi_n(j) linear in psi : vectors
    P={}
    def lin(c,v): return [sp.together(c*x) for x in v]
    def add(*vs): return [sp.together(sum(t)) for t in zip(*vs)]
    for n in range(1,M+1):
        for j in range(M,0,-1):
            if n>j: continue
            if n==1: rhs=[sp.Integer(1) if k==j else sp.Integer(0) for k in range(1,M+1)]
            else:
                qj=q if j<=m else D
                rhs=lin(1-qj,P[n-1,j]) if n-1<=j else [0]*M
                rhs=add(rhs,lin(qj,P[n-1,j-1]))
            if j<=m: rhs=add(rhs,lin(L[j],P[n,j+1]))
            P[n,j]=[sp.factor(x/(1+theta+L[j])) for x in rhs]
    psi=sp.symbols('s1:%d'%(M+1))
    Mx=sp.Matrix(M,M,lambda i,k:(1 if i==k else 0)-e*P[i+1,i+1][k]);b=sp.zeros(M,1);b[M-1]=1
    sol=Mx.LUsolve(b); sol=[sp.cancel(x) for x in sol]
    for n in range(1,m+1):
        d=sp.cancel(sp.together(sum((P[n,M][k]-P[n,m][k])*sol[k] for k in range(M))))
        nu,de=sp.fraction(d); cn=sp.Poly(sp.expand(nu),th,A,l,u,w).coeffs();cd=sp.Poly(sp.expand(de),th,A,l,u,w).coeffs()
        print('m',m,'n',n,'num terms',len(cn),'pos',sum(int(bool(c>0)) for c in cn),'neg',sum(int(bool(c<0)) for c in cn),'den',len(cd),sum(int(bool(c>0)) for c in cd),sum(int(bool(c<0)) for c in cd),flush=True)
for m in [int(a) for a in sys.argv[1:]]:
    t=time.time();run(m);print('time',time.time()-t,flush=True)
