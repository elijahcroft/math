import sys,time
from sympy.polys.fields import field
from sympy import ZZ
K,th,A,l,u,w=field('th,A,l,u,w',ZZ)
def run(m):
    M=m+1;lam=A+l;q=1/(1+u);e=u/(1+u);D=q+e/(1+w);one=K.one;zero=K.zero
    L=[None]+[lam]*(m-1)+[A,zero];P={}
    for n in range(1,M+1):
        for j in range(M,0,-1):
            if n>j: continue
            r=[zero]*M
            if n==1: r[j-1]=one
            else:
                qj=q if j<=m else D
                if n-1<=j: r=[x+(1-qj)*y for x,y in zip(r,P[n-1,j])]
                r=[x+qj*y for x,y in zip(r,P[n-1,j-1])]
            if j<=m: r=[x+L[j]*y for x,y in zip(r,P[n,j+1])]
            P[n,j]=[x/(1+th+L[j]) for x in r]
    # Gauss for (I - e R) psi = e_top
    T=[[(one if i==k else zero)-e*P[i+1,i+1][k] for k in range(M)]+[one if i==m else zero] for i in range(M)]
    for c in range(M):
        iv=1/T[c][c];T[c]=[x*iv for x in T[c]]
        for r in range(M):
            if r!=c and T[r][c]!=0:
                t=T[r][c];T[r]=[x-t*y for x,y in zip(T[r],T[c])]
    s=[T[i][M] for i in range(M)]
    for n in range(1,m+1):
        d=sum(((P[n,M][k]-P[n,m][k])*s[k] for k in range(M)),zero)
        a=list(d.numer.coeffs());b=list(d.denom.coeffs())
        sg=1 if all(x>0 for x in b) else -1 if all(x<0 for x in b) else 0
        print('m',m,'n',n,'numerator terms',len(a),'neg',sum(sg*x<0 for x in a),'min coeff',min(sg*x for x in a),'denominator terms',len(b),'one sign',sg!=0,flush=True)
for m in [int(a) for a in sys.argv[1:]]:
    t=time.time();run(m);print('time',round(time.time()-t,1),flush=True)
