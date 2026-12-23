# Exact client equilibrium and best replies for Kohlberg's model.
# System: g(L_{i+1}-L_i) = |b_i-x_i| - |b_i-x_{i+1}|, b_i=L_1+..+L_i, b_n=1  (x sorted)
from fractions import Fraction as F

def _fwd(x, g, t):
    """shoot from L_1=t. return (b_n, A, B) where along the regimes met b_n = A + B*t."""
    n = len(x)
    L = t; b = t
    aL, bL = F(0), F(1)     # L = aL + bL*t
    ab, bb = F(0), F(1)
    for i in range(n-1):
        xi, xj = x[i], x[i+1]
        if b <= xi:
            L = L - (xj-xi)/g; aL = aL - (xj-xi)/g
        elif b >= xj:
            L = L + (xj-xi)/g; aL = aL + (xj-xi)/g
        else:
            L = L + (2*b-xi-xj)/g
            aL, bL = aL + (2*ab-xi-xj)/g, bL + 2*bb/g
        b = b + L; ab += aL; bb += bL
    return b, ab, bb

def solve(x, g):
    """x sorted list of Fractions in [0,1]; returns exact loads."""
    n = len(x)
    lo, hi = F(0), F(1)
    t = F(1, n)
    for it in range(10000):
        b, A, B = _fwd(x, g, t)
        if b == 1: break
        if b < 1: lo = max(lo, t)
        else: hi = min(hi, t)
        t2 = (1-A)/B
        if not (lo < t2 < hi): t2 = (lo+hi)/2
        t = t2
    else:
        raise RuntimeError('no convergence')
    # rebuild loads
    L = [t]; b = t
    for i in range(n-1):
        xi, xj = x[i], x[i+1]
        L.append(L[-1] + (abs(b-xi)-abs(b-xj))/g)
        b += L[-1]
    assert b == 1
    return L

def check(x, g, L):
    n=len(x); b=F(0)
    assert sum(L)==1 and all(l>0 for l in L)
    for i in range(n-1):
        b+=L[i]
        assert g*(L[i+1]-L[i]) == abs(b-x[i])-abs(b-x[i+1])

def share_at(rest, y, g):
    """share of a firm placed at y among sorted others 'rest' (co-located firms have equal shares)."""
    ys = sorted(rest+[y]); L = solve(ys, g)
    return L[ys.index(y)]

# ---- exact piecewise-linear walk of y -> share of mover --------------------
def _piece(rest, g, y1):
    """affine solution valid around y1: returns (c0,c1,lo,hi): share = c0+c1*y on [lo,hi] (contains y1)."""
    n = len(rest)+1
    ys = sorted(rest+[y1]); j = ys.index(y1)
    # rank: mover is index j (first among equals) ; validity lo/hi from neighbours
    lo = rest[j-1] if j>0 else F(0)
    hi = rest[j] if j<n-1 else F(1)
    L = solve(ys, g)
    # regimes at y1
    reg=[]; b=F(0)
    for i in range(n-1):
        b+=L[i]
        reg.append(-1 if b<=ys[i] else (1 if b>=ys[i+1] else 0))
    # symbolic: quantities as (const, coef_y, coef_t)
    def X(i):
        return (F(0),F(1),F(0)) if i==j else (ys[i],F(0),F(0))
    add=lambda u,v:(u[0]+v[0],u[1]+v[1],u[2]+v[2])
    sub=lambda u,v:(u[0]-v[0],u[1]-v[1],u[2]-v[2])
    mul=lambda c,u:(c*u[0],c*u[1],c*u[2])
    Ls=[(F(0),F(0),F(1))]; bs=[Ls[0]]
    for i in range(n-1):
        xi,xj=X(i),X(i+1)
        if reg[i]==-1: nl=sub(Ls[-1],mul(1/g,sub(xj,xi)))
        elif reg[i]==1: nl=add(Ls[-1],mul(1/g,sub(xj,xi)))
        else: nl=add(Ls[-1],mul(1/g,sub(sub(mul(2,bs[-1]),xi),xj)))
        Ls.append(nl); bs.append(add(bs[-1],nl))
    A0,A1,B=bs[-1]            # A0+A1*y+B*t = 1
    t0,t1=(1-A0)/B,-A1/B
    ev=lambda u:(u[0]+u[2]*t0,u[1]+u[2]*t1)
    def need_le(u,v):         # u(y)<=v(y)
        nonlocal lo,hi
        a0,a1=ev(sub(v,u))    # a0+a1*y>=0
        if a1>0: lo=max(lo,-a0/a1)
        elif a1<0: hi=min(hi,-a0/a1)
        else: assert a0>=0
    for i in range(n-1):
        if reg[i]==-1: need_le(bs[i],X(i))
        elif reg[i]==1: need_le(X(i+1),bs[i])
        else: need_le(X(i),bs[i]); need_le(bs[i],X(i+1))
    c=ev(Ls[j])
    assert lo<=y1<=hi and c[0]+c[1]*y1==L[j]
    return c[0],c[1],lo,hi

def best_reply(rest, g):
    """max over y in [0,1] of the share of a firm added to 'rest'. returns (max, argmax, list of breakpoints)."""
    y0=F(0); best=(share_at(rest,F(0),g),F(0)); bps=[F(0)]
    while y0<1:
        eps=F(1,10**6)
        while True:
            y1=min(F(1),y0+eps)
            c0,c1,lo,hi=_piece(rest,g,y1)
            if lo<=y0 and hi>y0: break
            eps/=1000
            if eps<F(1,10**60): raise RuntimeError('stuck at %s'%y0)
        hi=min(hi,F(1))
        v=c0+c1*hi
        if v>best[0]: best=(v,hi)
        bps.append(hi); y0=hi
    return best[0],best[1],bps

def cand(n,g):
    m=n//2; r=g/(1+g); L1=(1-r)/(2*(1-r**m))
    xs=[]; b=F(0)
    for i in range(m): b+=L1*r**i; xs.append(b)
    return xs+[1-v for v in reversed(xs)]

def deviations(x,g):
    """list of (gain, firm index, y) best deviation per firm"""
    L=solve(x,g); out=[]
    for k in range(len(x)):
        rest=x[:k]+x[k+1:]
        v,y,_=best_reply(rest,g)
        out.append((v-L[k],k,y))
    return out
