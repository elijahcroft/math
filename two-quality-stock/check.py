# Own check: two qualities of stock. V = thesis rule (high quality first, then low quality), W = any use of low quality allowed. Exact fractions, integers.
import random
from fractions import Fraction as F
from functools import lru_cache
def run(seed, mode):
    r = random.Random(seed); D = [(d, w) for d, w in enumerate([r.randint(0, 4) for _ in range(3)]+[r.randint(1, 4)]) if w]; S = sum(w for d, w in D); D = [(d, F(w, S)) for d, w in D]
    Ks = (0, r.randint(1, 3)); q = F(r.randint(1, 3), 4); a = F(r.randint(6, 10), 10); T = 3
    hs = r.randint(0, 4); hr = hs+(0 if mode == 'equal' else r.randint(1, 4)); pi = r.randint(0, 6); cr, cs = r.randint(0, 6), r.randint(0, 6)
    need = pi-hs+(hr-hs)*sum(a**i for i in range(1, T))
    b = max(pi, need) if mode != 'free' else F(pi+r.randint(0, 2)); b += r.randint(0, 3) if mode != 'free' else 0
    def solver(free):
        @lru_cache(None)
        def V(n, K, y, x):
            if n == 0: return F(0)
            best = None
            for w in range(x, x+K+1):
                for z in range(0, max(0, 3*n-y)+1):
                    c = F(cs*(w-x)+cr*z)
                    for s, p in D:
                        top = min(w, max(s-y, 0)); opts = range(w+1) if free else (top,); m = None
                        for l in opts:
                            u = y-s+l; e = (hr*u if u > 0 else -b*u)+hs*(w-l)+pi*l
                            if n > 1: e += a*sum(pr*V(n-1, K2, u+z, w-l) for K2, pr in ((Ks[0], q), (Ks[1], 1-q)))
                            if m is None or e < m: m = e
                        c += p*m
                    if best is None or c < best: best = c
            return best
        return V
    V, W = solver(False), solver(True); G = [(K, y, x) for K in Ks for y in range(-2, 5) for x in range(0, 4)]
    conj = sum(V(T, K, y+1, x) > V(T, K, y, x+1) for K, y, x in G); same = sum(V(T, *g) != W(T, *g) for g in G)
    return conj, same, len(G)
for mode in ('equal', 'condition', 'free'):
    R = [run(s, mode) for s in range(40)]
    print(mode, '| conjecture violated in', sum(c for c, s, g in R), 'of', sum(g for c, s, g in R), '| rule not optimal (V != W) in', sum(s for c, s, g in R))
