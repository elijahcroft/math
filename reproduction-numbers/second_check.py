# Second program: checks of the two proofs on this page, written separately from the first
from fractions import Fraction as F
from itertools import product
import random
random.seed(7)
# 1) n people; every ordered pair (i,j) is a contact with probability c. T takes two values -> x in {a,b}; exact comparison
#    of p + ... : E sum_{v} max over paths 0->v of prod_{i on path, i != v} x_i  against the same with Bernoulli(p) kept people
def best(n, edges, x):                       # largest product over paths from 0, by relaxation
    val = [F(0)]*n; val[0] = F(1)
    for _ in range(n):
        for i, j in edges: val[j] = max(val[j], val[i]*x[i])
    return sum(val[1:])
def compare(n, c, vals):
    p = sum(w*x for w, x in vals); pairs = [(i, j) for i in range(n) for j in range(1, n) if i != j]
    L = V = F(0)
    for bits in product((0, 1), repeat=len(pairs)):
        w = F(1)
        for b in bits: w *= c if b else 1-c
        E = [e for e, b in zip(pairs, bits) if b]
        for xs in product(vals, repeat=n):
            q = w
            for ww, _ in xs: q *= ww
            L += q*best(n, E, [x for _, x in xs])
        for ks in product((0, 1), repeat=n):
            q = w
            for k in ks: q *= p if k else 1-p
            V += q*best(n, E, [F(k) for k in ks])
    return L, V
for n in (3, 4):
    for c, vals in ((F(1, 2), [(F(1, 3), F(1, 4)), (F(2, 3), F(4, 5))]), (F(1, 5), [(F(1, 2), F(0)), (F(1, 2), F(1, 2))])):
        L, V = compare(n, c, vals); print('households of', n, 'L(r) =', float(L), 'after vaccination L^V(0) =', float(V), 'equal' if L == V else ('larger' if V > L else 'VIOLATION'))
# 2) tracing model: K -> K+1 at b K, K-1 at g K, stop at d K. Mean total infections and members from the chain itself
def Rind(beta, g, d, p, N=400):
    b = beta*p; tot = b+g+d                  # a_K = expected integral of K dt from K; a_K = 1/tot + (b a_{K+1} + g a_{K-1})/tot, a_0 = 0; solve by sweeps from the top
    A = [0.0]*(N+2); c = [0.0]*(N+2); e = [0.0]*(N+2)       # a_K = c_K + e_K * a_{K-1}
    c[N+1] = 1/d; e[N+1] = 0.0
    for K in range(N, 0, -1):
        den = tot-b*e[K+1]; c[K] = (1+b*c[K+1])/den; e[K] = g/den
    a = c[1]; return beta*a/(1+b*a)
bad = 0; m = 0
for _ in range(400):
    beta, g, d = [random.choice((.1, .3, .7, 1.3, 2, 5)) for _ in range(3)]
    ps = [i/10 for i in range(11)]; v = [Rind(beta, g, d, p) for p in ps]
    bad += any(v[i+1] >= v[i]-1e-13 for i in range(10)); m += 10
    w = [Rind(beta, g, dd, .5) for dd in (.1, .3, .7, 1.3, 2, 5)]; bad += any(w[i+1] >= w[i] for i in range(5)); m += 5
    s = g+d; u = [Rind(beta, s*(1-q), s*q, .5) for q in (.1, .3, .5, .7, .9)]; bad += any(u[i+1] >= u[i] for i in range(4)); m += 4
print('tracing: comparisons', m, 'violations', bad)
