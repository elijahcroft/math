import sympy as sp, sys
from sympy import Rational as R
l,q,p=sp.symbols('l q p',positive=True)
def D(m):
    st=[(i,j) for j in range(1,m+2) for i in range(1,j+1)]; ix={s:k for k,s in enumerate(st)}; n=len(st)
    A=sp.zeros(n,n)
    for (i,j),k in ix.items():
        def t(s,r):
            A[k,k]-=r
            if s: A[k,ix[s]]+=r
        a=l if j<m else (l*p if j==m else 0)
        if a!=0: t((i,j+1),a)
        if i==1: t(None,q); t((j,j),1-q)
        else: t((i-1,j-1),q); t((i-1,j),1-q)
    from sympy.polys.matrices import DomainMatrix
    dA=DomainMatrix.from_Matrix(A).to_field(); b=DomainMatrix.from_Matrix(sp.Matrix([-1]*n)).convert_to(dA.domain)
    x=dA.lu_solve(b).to_Matrix()
    return sp.factor(x[ix[m+1,m+1]]-x[ix[m,m]])
if __name__=="__main__":
  for m in (1,2,3):
      d=D(m); dp=sp.factor(sp.diff(d,p)); num,den=sp.fraction(dp)
      print(m,"diff" ,d if m==1 else ''); 
      s=sp.symbols('s',positive=True)
      f=sp.expand(sp.cancel(sp.together(num.subs(q,1/(1+s)))*(1+s)**sp.degree(num,q)))
      c=sp.Poly(f,l,p,s).coeffs(); print("  derivative numerator (q=1/(1+s)) signs: min",min(c),"max",max(c),"terms",len(c),"den",sp.factor(den))
      sys.stdout.flush()
  