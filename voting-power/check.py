# Exact check. Shapley-Shubik power from its definition (count of orders in which a voter turns a losing group into a winning one), by dynamic programming over voter classes.
from fractions import Fraction as F
from math import comb, factorial, sqrt, pi
from itertools import permutations, product
def ssi(quota, classes):                                   # classes: list of (weight, number of voters); returns the power of one voter of each class
    n = sum(m for _, m in classes); out = []
    for c, (w, m) in enumerate(classes):
        rest = [(v, k - (d == c)) for d, (v, k) in enumerate(classes)]; tot = F(0)
        for cnt in product(*[range(k + 1) for _, k in rest]):
            W = sum(a * v for a, (v, _) in zip(cnt, rest))
            if W < quota <= W + w:
                ways = 1
                for a, (_, k) in zip(cnt, rest): ways *= comb(k, a)
                s = sum(cnt); tot += F(ways * factorial(s) * factorial(n - 1 - s), factorial(n))
        out.append(tot)
    return out
def ratio(quota, classes):                                 # L1 distance between power and weight, times min(q,1-q), divided by the largest weight
    W = sum(w * m for w, m in classes); p = ssi(quota, classes); assert sum(x * m for x, (_, m) in zip(p, classes)) == 1
    q = F(quota, W); d = sum(m * abs(x - F(w, W)) for x, (w, m) in zip(p, classes)); return d, d * min(q, 1 - q) / F(max(w for w, _ in classes), W)
# definition by brute force on small games
for quota, ws in ((5, (4, 2, 1, 1)), (9, (5, 5, 3, 2, 1)), (7, (6, 6, 6, 1))):
    cl = [(w, ws.count(w)) for w in sorted(set(ws), reverse=True)]; piv = dict.fromkeys(range(len(ws)), 0); N = 0
    for o in permutations(range(len(ws))):
        N += 1; t = 0
        for i in o:
            t += ws[i]
            if t >= quota: piv[i] += 1; break
    assert [F(piv[ws.index(w)], N) for w, _ in cl] == ssi(quota, cl)
for s in (5, 25, 49, 50, 100, 200, 400):
    L = 4 * s - 2; d, r = ratio(s * L + s, [(L, 2 * s + 1), (1, 2 * s - 1)]); P = F(comb(2 * s - 1, s) * comb(2 * s, s + 1), comb(4 * s, 2 * s + 1))
    assert d == 2 * (P - F(1, 4 * s + 3)) and P >= F(s, s + 1) * F(sqrt(2 * pi / s) / 8 * .999999)
    print('voters', 4 * s, '| distance %.6f' % d, '| distance * min(q,1-q) / largest weight = %.4f' % r)
print('12 voters, [18; 9,9,9,1 x 9]: ratio', ratio(18, [(9, 3), (1, 9)])[1], 'above 10/12')
