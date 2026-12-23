# Own check of the pipeline-order examples (M. Jaksic, PhD thesis, TU Eindhoven 2016, chapter 3). It follows every delivery; no reduced state, no formula from the thesis.
# Period: (1) order z; (2) the real size min(z, Q) of the order placed m periods ago becomes known; (3) the order placed L periods ago arrives; (4) demand; (5) cost h*stock or b*backlog.
# n decisions are still to come; costs are counted in the periods that a decision can influence (L periods later on), as in the thesis.
from fractions import Fraction as F
from functools import lru_cache
def levels(L, m, h, b, dem, cap, zmax, n, net, pipe, scale=1):
    @lru_cache(None)
    def cost(t, net, pipe, z):                       # t = 0 now; pipe = ((size, known), ...) oldest first, L entries
        full = pipe+((z, False),); i = L-m; out = F(0)
        for q, p in ([(None, F(1))] if full[i][1] else cap):
            s = full[i][0] if q is None else min(full[i][0], q)
            now = full[:i]+((s, True),)+full[i+1:]
            for d, r in dem:
                y = net+now[0][0]-d; c = F(0) if t < L else F(h*y if y > 0 else -b*y)
                if t+1 < n+L: c += best(t+1, y, now[1:])
                out += p*r*c
        return out
    @lru_cache(None)
    def best(t, net, pipe): return min(cost(t, net, pipe, z) for z in (range(zmax+1) if t < n else (0,)))
    c = [cost(0, net, pipe, z) for z in range(zmax+1)]; x = net+sum(s for s, k in pipe); mn = min(c)
    return x, [str(v*scale) for v in c], [x+z for z in range(zmax+1) if c[z] == mn]
U = lambda *a: tuple((s, False) for s in a)
if __name__ == '__main__':
    T = F(1, 3)
    print('Conjecture 3.1(1): L=m=2, demand 1, capacity 0 or 2 (1/3, 2/3), h=1, b=3, two decisions to go; position x = 3')
    for o in ((2, 0), (0, 2)):
        for x in range(0, 7): print('  orders', o, 'x, costs*81, order up to:', *levels(2, 2, 1, 3, ((1, F(1)),), ((0, T), (2, 2*T)), 5, 2, x-2, U(*o), 81))
    print('Hand version: demand 0, capacity 0 or 1, one unit short')
    for o in ((1, 0), (0, 1)): print('  orders', o, *levels(2, 2, 1, 3, ((0, F(1)),), ((0, T), (1, 2*T)), 3, 2, -1, U(*o)))
    print('Theorem 3.1: L=m=1, demand 0 or 1 (1/3, 2/3), capacity 0 or 2 (1/2 each), h=b=1, two decisions to go, nothing on order')
    for x in range(-3, 5): print('  x, costs*54, order up to:', *levels(1, 1, 1, 1, ((0, T), (1, 2*T)), ((0, F(1, 2)), (2, F(1, 2))), 6, 2, x, U(0), 54))
    print('Theorem 3.2(3): L=m=2, demand 0 or 2 (1/4, 3/4), capacity 0 or 2 (1/2 each), h=b=1, x = 4')
    for o in ((0, 0), (0, 1)): print('  orders', o, *levels(2, 2, 1, 1, ((0, F(1, 4)), (2, F(3, 4))), ((0, F(1, 2)), (2, F(1, 2))), 5, 2, 4-sum(o), U(*o), 4096))
    print("Thesis style: L=3, m=2, demand 5, capacity uniform on 2..10, h=1, b=20, two decisions to go, x = 21")
    for o in ((5, 0), (0, 5)): print('  orders', o, *levels(3, 2, 1, 20, ((5, F(1)),), tuple((q, F(1, 9)) for q in range(2, 11)), 9, 2, 16, ((0, True),)+U(*o), 6561))
