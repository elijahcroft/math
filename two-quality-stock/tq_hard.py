# Is some condition needed? Search for V != W (and for non-convex V) when the condition of the theorem fails.
import sys, random
from fractions import Fraction as F
from tq_check import make
rng = random.Random(int(sys.argv[1])); cases = int(sys.argv[2])
nd = 0; nconv = 0; tot = 0; first = None; firstc = None
for _ in range(cases):
    hs = F(rng.randint(0, 1)); hr = hs+rng.randint(5, 40)
    pi = F(rng.randint(0, 10)); b = pi+rng.randint(0, 2)
    cr = F(rng.randint(0, 3)); cs = F(rng.randint(0, 6)); a = F(1)
    D = rng.randint(1, 3); ws = [rng.randint(0, 3) for _ in range(D+1)]
    if sum(ws) == 0: continue
    dem = tuple((s, F(ws[s], sum(ws))) for s in range(D+1) if ws[s])
    cap = ((0, F(1, 2)), (1, F(1, 2)))
    n = 3
    P = (hr, hs, pi, b, cr, cs, a, dem, cap, 2)
    if b-pi+hs >= (hr-hs)*(n-1): continue
    V = make(P, False); W = make(P, True)
    for y in range(-2, 4):
        for x in range(0, 3):
            for K in (0, 1):
                tot += 1
                v = V(n, K, y, x)
                if v != W(n, K, y, x):
                    nd += 1
                    if first is None: first = (P, n, K, y, x, v, W(n, K, y, x))
                for dy, dx in ((1, 0), (0, 1), (1, 1), (1, -1)):
                    if x-dx < 0 or x+dx < 0: continue
                    if V(n, K, y+dy, x+dx)+V(n, K, y-dy, x-dx) < 2*v:
                        nconv += 1
                        if firstc is None: firstc = (P, n, K, y, x, dy, dx)
print("states", tot, "V != W:", nd, " midpoint-convexity failures of V:", nconv)
print("first V!=W:", first); print("first non-convex:", firstc)
