# expansions in y (surplus) with coefficients polynomials in w = tr/(1-tr), tr = Cayley tree function of x=yz ; theta = w(1+w)^2 d/dw
from fractions import Fraction as F
from math import comb, factorial
def pa(a,b,c=1):
    n=max(len(a),len(b)); r=[F(0)]*n
    for i,x in enumerate(a): r[i]+=x
    for i,x in enumerate(b): r[i]+=c*x
    while r and r[-1]==0: r.pop()
    return r
def pm(a,b):
    if not a or not b: return []
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
def dth(a): # theta
    d=[i*x for i,x in enumerate(a)][1:]
    return pm(d,[F(0),F(1),F(2),F(1)])
def pint_div(a): # solve theta g = a, g(0)=0 : g' = a/(w(1+w)^2)
    # synthetic: need a divisible
    a=list(a); assert not a or a[0]==0; a=a[1:]
    for _ in range(2):
        # divide by (1+w)
        q=[F(0)]*(len(a)-1); r=F(0)
        # polynomial division from top
        c=a[:]; 
        for i in range(len(a)-1,0,-1):
            q[i-1]=c[i]; c[i-1]-=c[i]
        assert c[0]==0, c[0]
        a=q
    return [F(0)]+[x/(i+1) for i,x in enumerate(a)]
def divw1(a): # a/(1+w) exact
    if not a: return []
    q=[F(0)]*(len(a)-1); c=a[:]
    for i in range(len(a)-1,0,-1): q[i-1]=c[i]; c[i-1]-=c[i]
    assert c[0]==0, ('not divisible',c[0]); return q
# series in y: list of polys
def sm(A,B,S):
    r=[[] for _ in range(S+1)]
    for i,a in enumerate(A):
        if a:
            for j,b in enumerate(B):
                if b and i+j<=S: r[i+j]=pa(r[i+j],pm(a,b))
    return r
def sexp(A,S): # exp of series with A[0]=0 : n E_n = sum k A_k E_{n-k}
    E=[[F(1)]]
    for n in range(1,S+1):
        t=[]
        for k in range(1,n+1):
            if k<len(A) and A[k]: t=pa(t,pm(A[k],E[n-k]),F(k))
        E.append([x/n for x in t])
    return E
def binth(a,j,shift=0): # C(theta-shift, j) a
    for i in range(j): a=pa(dth(a),a,F(-i-shift))
    return [x/factorial(j) for x in a]
def build(S):
    w=[F(0),F(1)]
    V=[w]; L=[[]]
    # cache binth of V_s : BV[s][j] = (1/j) C(theta-1,j-1) V_s
    BV=[[None]+[[x/F(j) for x in binth(w,j-1,1)] for j in range(1,S+2)]]
    for s in range(1,S+1):
        # E/y up to order s with V_s unknown (set 0): E = log(1+y)+ sum_j y^j BV_j
        E=[[]]
        for n in range(1,s+2):
            t=[F((-1)**(n-1),n)]
            for j in range(1,n+1):
                if n-j<s: t=pa(t,BV[n-j][j])
            E.append(t)
        eE=sexp(E,s+1); R=eE[1:s+2]            # R[i], i=0..s ; R[s] lacks V_s
        eL=sexp(L+[[]],s)                       # lacks L_s
        k=[]
        for i in range(s+1): k=pa(k,pm(eL[i],R[s-i]))
        h=divw1(k); l=[F(0)]
        for i in range(len(h)+1):
            hi=h[i] if i<len(h) else F(0)
            l.append((hi-(i-1)*l[i])/(i+1))
        while l and l[-1]==0: l.pop()
        assert len(l)<=len(h)+1, (len(l),len(h))
        L.append(l); vs=dth(l); V.append(vs)
        BV.append([None]+[[x/F(j) for x in binth(vs,j-1,1)] for j in range(1,S+2-s)])
    return V,L
def shift(A,S): # A(x(1+y))
    r=[[] for _ in range(S+1)]
    for s,a in enumerate(A):
        for j in range(S+1-s): r[s+j]=pa(r[s+j],binth(a,j))
    return r
if __name__=='__main__':
    import sys,time
    S=int(sys.argv[1]); t0=time.time()
    V,L=build(S)
    print('L1',L[1],'V1',V[1]); print('V2',[str(x) for x in V[2]])
    print('min coef V:',[min(v) for v in V], 'L:',[min(l) if l else 0 for l in L], time.time()-t0)
    V1=shift(V,S); X=[pa(a,b,F(-1)) for a,b in zip(V1,V)]
    print('min coef X:',[min(v) if v else 0 for v in X])
    one=[[F(1)]]; P=[pa([F(1)],V[0])]+V[1:]
    VP2=sm(V,sm(P,P,S),S)
    eL=sexp(L,S); f=[ [F(0)]+e for e in eL]  # w*e^L ; F = that/(1+w)
    X2=sm(X,X,S); # F_1 X^2 / y,  F_1 = F + y V
    XX=X2[1:]+[[]]    # X^2/y
    A=sm(f,XX,S); A=[divw1(a) for a in A]
    Bp=sm(V,X2,S)
    U=[pa(pa(a,b,F(-1,2)),c,F(-1,2)) for a,b,c in zip(VP2,A,Bp)]
    for s in range(S):
        neg=[i for i,x in enumerate(U[s]) if x<0]
        print('U_%d deg %d min %s neg at %s'%(s,len(U[s])-1,float(min(U[s])),neg[:10]),flush=True)
    if S<=4:
        for s in range(S): print(s,[str(x) for x in U[s]])
