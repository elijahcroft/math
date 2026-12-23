# Own check: for household sizes up to n+1 the second difference Delta_n of n*mu_n is (1-x_1)*Q_n(x) with Q_n > 0 on [0,1]^n.
# x_k = chance that the k-th person infected fails to infect a given housemate, phi(k) = x_1...x_k.
# No sympy. Q_n is built from the recursion for the outbreak size with dictionaries of integer exponents.
# Q_n is linear in x_n, so x_n = 0 and x_n = 1 are enough. Then: normalised Bernstein coefficients (exact fractions, rounded once),
# halving by averages in floating point. Averages of numbers bounded by M have rounding error <= 2^-53*M each, so after s halvings of an axis
# of degree d every coefficient is within (1 + s*(d+1))*2^-52*M of the exact one. A box counts only if min > that bound.
import sys, time
from fractions import Fraction as F
from math import comb
import numpy as np
n = int(sys.argv[1]); LIMIT = float(sys.argv[2]) if len(sys.argv) > 2 else 500
def add(a, b, c=1):
    for k, v in b.items():
        s = a.get(k, 0)+c*v
        if s: a[k] = s
        else: a.pop(k, None)
def shift(a, k, e):                       # multiply by phi(k)^e = (x_1...x_k)^e
    return {tuple(x+e if i < k else x for i, x in enumerate(m)): v for m, v in a.items()} if e else a
# Q(size s): P(final size of a household of m with one initial case = k) = C(m-1,k-1) g_k phi(k)^(m-k), total 1
one = {(0,)*n: 1}; g = {}
for m in range(1, n+2):
    r = dict(one)
    for k in range(1, m): add(r, shift(g[k], k, m-k), -comb(m-1, k-1))
    g[m] = r
def total(m):                             # m * mean final size
    r = {}
    for k in range(1, m+1): add(r, shift(g[k], min(k, n), m-k), m*k*comb(m-1, k-1))
    return r
D = total(n+1); add(D, total(n), -2)
if n > 1: add(D, total(n-1))
deg = [max(m[i] for m in D) for i in range(n)]
C = np.zeros([d+1 for d in deg], dtype=object)
for m, v in D.items(): C[m] = v
C = np.cumsum(C, axis=0); assert not np.any(C[-1]), 'not divisible by 1-x_1'
C = C[:-1]                                # division by (1 - x_1)
print('n', n, 'degrees', [s-1 for s in C.shape], 'monomials of Delta', len(D), flush=True)
def bern(C):
    for ax in range(C.ndim):
        C = np.moveaxis(C, ax, 0); d = C.shape[0]-1; L = 1
        for i in range(d+1): L = L*comb(d, i)//__import__('math').gcd(L, comb(d, i))
        new = [sum(C[i]*(L*comb(j, i)//comb(d, i)) for i in range(j+1)) for j in range(d+1)]
        scale.append(L); C = np.moveaxis(np.array(new, dtype=object).reshape(C.shape), 0, ax)
    return C
def halve(B, ax):
    b = np.moveaxis(B, ax, 0).copy(); d = b.shape[0]-1; L = np.empty_like(b); R = np.empty_like(b)
    L[0] = b[0]; R[d] = b[d]
    for r in range(1, d+1):
        b = (b[:-1]+b[1:])*0.5; L[r] = b[0]; R[d-r] = b[-1]
    return np.moveaxis(L, 0, ax), np.moveaxis(R, 0, ax)
t0 = time.time()
for end in ((0, 1) if n > 1 else (0,)):
    A = C[..., 0] if end == 0 else C.sum(axis=-1)
    if n == 1: A = C
    scale = []; B = bern(A); s = 1
    for q in scale: s *= q
    B = np.array([float(F(int(v), s)) for v in B.ravel()]).reshape(B.shape); M = abs(B).max()
    stack = [(B, 0)]; boxes = 0; depth = 0; low = 1e9
    while stack:
        X, w = stack.pop(); err = (1+w)*2.0**-52*M; m = X.min()
        if m > err: boxes += 1; low = min(low, m); continue
        corner = min(X[ix] for ix in np.ndindex(*[2]*X.ndim) for ix in [tuple(-i for i in ix)])
        assert corner > err, 'a corner is not positive'
        ax = max((k for k in range(X.ndim) if X.shape[k] > 1), key=lambda k: abs(np.diff(X, axis=k)).max())
        depth = max(depth, w); l, r = halve(X, ax); stack += [(l, w+X.shape[ax]), (r, w+X.shape[ax])]
        if time.time()-t0 > LIMIT: print('time is up,', len(stack), 'boxes open'); sys.exit(1)
    print('  x_n =', end, ': Q > 0 proved with', boxes, 'boxes; smallest coefficient', low, ', error bound', (1+depth)*2.0**-52*M, ', largest coefficient', M, ' %.0f s' % (time.time()-t0), flush=True)
