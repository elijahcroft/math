# Own check of the species-tree theorem. h(S, n) counted straight from the grammar, with integers, for ALL ordered shapes up to k = 9, n <= 12:
# a gene history at a node of S is: a duplication (ordered pair of histories at the same node), or at an inner node a speciation into both children, or into one child (loss in the other); at a leaf: one gene.
from functools import lru_cache
N = 12
def mul(a, b):
    c = [0]*(N+1)
    for i, x in enumerate(a):
        if x:
            for j in range(N+1-i): c[i+j] += x*b[j]
    return c
def close(w):                                  # H = w + H^2
    H = [0]*(N+1)
    for n in range(1, N+1): H[n] = w[n]+sum(H[i]*H[n-i] for i in range(1, n))
    return tuple(H)
@lru_cache(None)
def shapes(k):
    if k == 1: return ('x',)
    return tuple((l, r) for i in range(1, k//2+1) for l in shapes(i) for r in shapes(k-i) if i < k-i or repr(l) <= repr(r))
@lru_cache(None)
def H(S):
    if S == 'x': return close([0, 1]+[0]*(N-1))
    a, b = H(S[0]), H(S[1]); return close([x+y+z for x, y, z in zip(a, b, mul(a, b))])
cat = lambda k: 'x' if k == 1 else ('x', cat(k-1))
def bal(k): return 'x' if k == 1 else (bal(k//2), bal(k-k//2))
for k in range(2, 11):
    hc, hb = H(cat(k)), H(bal(k)); ties = []; bad = 0
    for S in shapes(k):
        h = H(S); bad += any(not hb[n] <= h[n] <= hc[n] for n in range(1, N+1)); ties += [n for n in range(2, N+1) if h[n] == hc[n] or h[n] == hb[n]]
    print('k =', k, 'shapes', len(shapes(k)), '| violations', bad, '| caterpillar', hc[1:6], 'balanced', hb[1:6], '| shapes with a tie at some n >= 2:', len(ties)/(N-1))
