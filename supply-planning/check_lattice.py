# One part, batches of q at rate mu, holding cost h, products (need, lost-sale cost, demand rate): best average-cost policy by exact policy iteration.
# Then: for which lattice steps r is "sell to product j at stock x" a threshold rule on every class x mod r?
from fractions import Fraction as F
from check_stock_and_orders import solve
def best(N, q, mu, h, prod):
    make = [int(x == 0) for x in range(N+1)]; sell = [[int(x >= a) for x in range(N+1)] for a, c, l in prod]
    while True:
        A, rhs = [], []
        for x in range(N+1):                                            # unknowns g, H(1..N); H(0) = 0
            row = [F(0)]*(N+1); row[0] = F(1); r = F(h*x)
            def add(y, w):
                if y: row[y] -= w
                if x: row[x] += w
            if make[x]: add(x+q, mu)
            for (a, c, l), s in zip(prod, sell):
                if s[x]: add(x-a, l)
                else: r += l*c
            A.append(row); rhs.append(r)
        v = solve(A, rhs); g, H = v[0], [F(0)]+v[1:]
        gm = [H[x]-H[x+q] if x+q <= N else None for x in range(N+1)]    # gain of making a batch
        gs = [[c+H[x]-H[x-a] if x >= a else None for x in range(N+1)] for a, c, l in prod]
        nm = [m if d is None or d == 0 else int(d > 0) for m, d in zip(make, gm)]
        ns = [[m if d is None or d == 0 else int(d > 0) for m, d in zip(s, e)] for s, e in zip(sell, gs)]
        if (nm, ns) == (make, sell): return g, make, sell, gs
        make, sell = nm, ns
for name, args in (('example of the page', (2, F(1, 2), 10, [(1, 5, F(1, 10)), (2, 80, F(1, 5)), (1, 100, F(1, 10))])),
                   ('stronger example', (2, F(1), 5, [(2, 80, F(1)), (1, 5, F(2)), (3, 60, F(1))]))):
    for N in (12, 24, 32):
        g, make, sell, gs = best(N, *args)
        print(name, '| stock at most', N, '| cost', g if len(str(g)) < 40 else '', float(g), '| make at', [x for x in range(N+1) if make[x]])
        for j, s in enumerate(sell):
            a = args[3][j][0]; ok = [r for r in range(1, 16) if all(not (s[x] and not s[x+r]) for x in range(a, N+1-r))]
            print('   product', j+1, 'needs', a, '| refused at', [x for x in range(a, N+1) if not s[x]], '| lattice steps that work (1 to 15):', ok, '| smallest |gain|', float(min(abs(e) for e in gs[j] if e is not None)))
