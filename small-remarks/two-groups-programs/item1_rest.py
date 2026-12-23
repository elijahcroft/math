import numpy as np, math, random
from fractions import Fraction as F
from item1_exact import fix_full, W
# (a) isothermal exact
for s,n,p,q in [(3,2,F(1,3),F(0)),(2,3,F(0),F(1,3)),(2,2,F(3,7),F(3,7)),(1,3,F(0),F(2,3)),(2,3,F(1,4),F(1,2))]:
    assert s*(1-p)==n*(1-q)
    for r in (F(1,3),F(5,4),F(6)):
        f=fix_full(W(s,n,p,q),r); N=s+n
        for S in range(1<<N): assert f(S)==(1-r**-bin(S).count('1'))/(1-r**-N)
print('isothermal -> Moran exactly: ok')
# (b) recursion D=CD+b with C>=0,b>0 ; spectral radius
from fix_scan import fix
random.seed(4); mb=9; me=0; mr=0; iso=0
for _ in range(1500):
    s=random.randint(1,7); n=random.randint(1,7); 
    if s+n<3: continue
    al=random.random()/n if s>1 else 1/n; be=min(al,1/s)*random.random() if n>1 else 1/s
    if al<=be: continue
    P=(1-n*al)/(s-1) if s>1 else 0; Q=(1-s*be)/(n-1) if n>1 else 0
    r=10**random.uniform(-.7,.7); f=fix(s,n,P*(s-1) if s>1 else 0.,Q*(n-1) if n>1 else 0.,r)
    g=lambda i,j:f[i,j] if 0<=i<=s and 0<=j<=n else 0.
    def rt(i,j): return (s-i)*(P*i+be*j), i*(P*(s-i)+be*(n-j)), (n-j)*(Q*j+al*i), j*(Q*(n-j)+al*(s-i))
    Cm=np.zeros((s*n,s*n)); D=np.zeros(s*n); b=np.zeros(s*n); ix=lambda i,j:i*n+j
    for i in range(s):
        for j in range(n):
            a1,a2,a3,a4=rt(i+1,j); b1,b2,b3,b4=rt(i,j+1); UA,DA,UB,DB=a1+a3,a2+a4,b1+b3,b2+b4
            tA=r*UA/(r*UA+DA); tB=r*UB/(r*UB+DB); D[ix(i,j)]=f[i+1,j]-f[i,j+1]
            FuA=(a1*g(i+2,j)+a3*g(i+1,j+1))/UA; FdA=(a2*g(i,j)+a4*g(i+1,j-1))/DA
            b[ix(i,j)]=(tA-tB)*(FuA-FdA)
            for w,(x,y) in ((tB*a1/UA,(i+1,j)),(tB*b3/UB,(i,j+1)),((1-tB)*a4/DA,(i,j-1)),((1-tB)*b2/DB,(i-1,j))):
                if w>1e-15: Cm[ix(i,j),ix(x,y)]+=w
    me=max(me,abs(Cm@D+b-D).max()); mb=min(mb,b.min()); mr=max(mr,max(abs(np.linalg.eigvals(Cm))))
print('recursion residual',me,'min b',mb,'max spectral radius of C',mr)
# (c) conjecture 6.3
def expm(M):
    X=np.eye(len(M)); T=np.eye(len(M))
    for k in range(1,60): T=T@M/k; X=X+T
    return X
e=math.e; w1=w2=w3=0
for s in range(2,6):
    for n in range(2,6):
        for p in (0,.3,.7,1):
            for q in (0,.45,.9):
                V=expm(np.array([[float(x) for x in row] for row in W(s,n,F(p).limit_denominator(100),F(q).limit_denominator(100))]))
                E=math.exp(p+q-2); c=e/(2-p-q)
                pr=[s*c*(1-q+(1-p)*E), s*(1-p)*c*(1-E), n*(1-q)*c*(1-E), n*c*(1-p+(1-q)*E)]
                blk=[V[:s,:s].sum(),V[:s,s:].sum(),V[s:,:s].sum(),V[s:,s:].sum()]
                w1=max(w1,max(abs(a-b) for a,b in zip(pr,blk)))
                diag=(pr[0]/s+(s-1)*math.exp(-p/(s-1)))/s; w2=max(w2,abs(diag-V[0,0]), abs(V[0,s]-pr[1]/(s*n)))
                w3=max(w3,abs(np.trace(V)-e*(1+E+(n-1)*math.exp(-(n-1+q)/(n-1))+(s-1)*math.exp(-(s-1+p)/(s-1)))))
print('6.11 as block sums err',w1,' true single entries formula err',w2,' trace err',w3)
V=expm(np.array([[float(x) for x in row] for row in W(2,2,F(0),F(0))])); print('(2,2),p=q=0: true diagonal entry',V[0,0],'(1+cosh1)/2=',(1+math.cosh(1))/2,'printed',2*math.cosh(1))
# which reading matches the authors' line of equality q=1.0923827p-0.3800648 for (3,4)?
def blockeq(p,diag):
    lo,hi=0,1
    def h(q):
        E=math.exp(p+q-2); c=e/(2-p-q); a=c*(1-q+(1-p)*E); b=c*(1-p+(1-q)*E)
        return (3*a-4*b) if not diag else ((a+2*math.exp(-p/2))/3-(b+3*math.exp(-q/3))/4)
    qs=np.linspace(0,.999,4000); v=[h(x) for x in qs]
    return [round(float(qs[k]),4) for k in range(len(qs)-1) if v[k]*v[k+1]<0]
for p in (.4,.6,.8,.95): print(p,'author line',round(1.0923827*p-.3800648,4),'block sums',blockeq(p,0),'diagonals',blockeq(p,1))
