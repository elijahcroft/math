# Exact positivity certificate on the cube [0,1]^n for Q_n = Delta_n/(1-x_1), by Bernstein coefficients and
# dyadic subdivision (integer arithmetic only).  usage: python bern.py n [seconds]
import sys, time, pickle, os
import sympy as sp, numpy as np
from math import comb
n=int(sys.argv[1]); TL=float(sys.argv[2]) if len(sys.argv)>2 else 50
ck="bern_%d.pkl"%n
def build():
    x=sp.symbols('x1:%d'%(n+1))
    v=[sp.Integer(1)]
    for i in range(n): v.append(sp.expand(v[-1]*x[i]))
    v.append(sp.Integer(0))   # phi(n+1) not needed (only enters with exponent 0)
    g=[None]*(n+2); a=[sp.Integer(0)]*(n+2)
    for m in range(1,n+2):
        g[m]=sp.expand(1-sum(comb(m-1,k-1)*g[k]*v[k]**(m-k) for k in range(1,m)))
        a[m]=sp.expand(sum(m*k*comb(m-1,k-1)*g[k]*v[k]**(m-k) for k in range(1,m)) + m*m*g[m])
    D=sp.expand(a[n+1]-2*a[n]+a[n-1])
    Q,R=sp.div(sp.Poly(D,*x),sp.Poly(1-x[0],*x))
    assert R.is_zero
    degs=[Q.degree(t) for t in x]
    C=np.zeros([d+1 for d in degs],dtype=object)
    for mon,c in Q.terms(): C[mon]=sp.Rational(c)
    # monomial -> Bernstein, axis by axis; scale by prod C(d,i) lcm to stay integral
    for ax,d in enumerate(degs):
        C=np.moveaxis(C,ax,0); new=np.zeros_like(C)
        L=1
        for i in range(d+1): L=sp.ilcm(L,comb(d,i))
        for i in range(d+1):
            for j in range(i,d+1):
                new[j]=new[j]+C[i]*(int(L)*comb(j,i)//comb(d,i))
        C=np.moveaxis(new,0,ax)
    C=np.vectorize(int,otypes=[object])(C)
    return C,degs
def split(C,ax):
    C=np.moveaxis(C,ax,0); d=C.shape[0]-1
    left=[None]*(d+1); right=[None]*(d+1)
    b=[C[i]*(2**d) for i in range(d+1)]   # keep integers: level r divides by 2^r
    left[0]=b[0]; right[d]=b[d]
    for r in range(1,d+1):
        b=[(b[i]+b[i+1])//2 for i in range(d+1-r)]   # exact: entries divisible
        left[r]=b[0]; right[d-r]=b[-1]
    Lf=np.moveaxis(np.array(left,dtype=object).reshape(C.shape),0,ax)
    Rt=np.moveaxis(np.array(right,dtype=object).reshape(C.shape),0,ax)
    return Lf,Rt
if os.path.exists(ck):
    st=pickle.load(open(ck,'rb'))
else:
    C,degs=build()
    st={'stack':[(C,0)],'done':0,'maxdepth':0,'degs':degs,'fail':None}
    print("degrees",degs,"coefficients",C.size,"min Bernstein coefficient sign at depth 0:",min(C.flat)>0)
t0=time.time()
stack=st['stack']
while stack and time.time()-t0<TL and st['fail'] is None:
    C,dep=stack.pop()
    if min(C.flat)>0:
        st['done']+=1; st['maxdepth']=max(st['maxdepth'],dep); continue
    # corners are exact values of Q (times a positive constant)
    corners=C[tuple(np.ix_(*[[0,s-1] for s in C.shape]))]
    if min(corners.flat)<=0:
        st['fail']=dep; break
    # choose axis: largest total variation of coefficients along the axis (float heuristic)
    Fz=C.astype(float); best=None
    for ax in range(C.ndim):
        if C.shape[ax]<2: continue
        tv=np.abs(np.diff(Fz,axis=ax)).max()
        if best is None or tv>best[0]: best=(tv,ax)
    L,R=split(C,best[1])
    stack.append((L,dep+1)); stack.append((R,dep+1))
pickle.dump(st,open(ck,'wb'))
print("n=%d boxes certified %d, boxes pending %d, max depth %d, fail %s"%(n,st['done'],len(stack),st['maxdepth'],st['fail']))
