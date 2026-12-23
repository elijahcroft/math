# Exact check by listing everything (households of 2 and 3; 4 with constant infectious period): person 0's possible infectors, given that 0 escapes the epidemic, against random vaccination of the same share.
from fractions import Fraction as F
from itertools import product
import random
random.seed(2)
def ancestors(n, E, keep):
    a = {0}
    while True:
        b = a | {i for i in keep for j in a if (i, j) in E}
        if b == a: return a
        a = b
def run(n, law, pi):                                    # law: list of (contact probability, weight)
    arcs = {i: [(i, j) for j in range(n) if j != i] for i in range(n)}; rows = []
    for i in range(n):
        d = {}
        for ch in product((0, 1), repeat=n - 1):
            k = sum(ch); d[tuple(a for a, c in zip(arcs[i], ch) if c)] = sum(w * p**k * (1 - p)**(n - 1 - k) for p, w in law)
        rows.append([(e, q) for e, q in d.items() if q])
    G = []
    for ch in product(*rows):
        q = F(1); E = set()
        for e, w in ch: q *= w; E |= set(e)
        G.append((E, q))
    C = [F(0)] * (n + 1)
    for E, q in G: c = len(ancestors(n, E, range(n))); C[c] += q * pi**c               # 0 escapes iff none of its ancestors is infected from outside
    s = sum(C); C = [x / s for x in C]; U = [F(0)] * (n + 1)
    for keep in product((0, 1), repeat=n - 1):
        K = [0] + [i + 1 for i, c in enumerate(keep) if c]; w = s**(len(K) - 1) * (1 - s)**(n - len(K))
        for E, q in G: U[len(ancestors(n, E, K))] += w * q
    return all(sum(C[k:]) >= sum(U[k:]) for k in range(n + 1)), sum(k * x for k, x in enumerate(C)) > sum(k * x for k, x in enumerate(U))
bad = tot = 0
for t in range(130):
    n = 2 if t < 40 else 3 if t < 124 else 4; m = 1 if n == 4 else random.randint(1, 3); w = [random.randint(1, 9) for _ in range(m)]
    law = [(F(random.randint(0 if m > 1 else 1, 19), 20), F(x, sum(w))) for x in w]
    if all(p == 0 for p, _ in law): continue
    ok = run(n, law, F(random.randint(1, 19), 20)); tot += 1; bad += ok != (True, True)
print('cases', tot, '| failures of "longer list at every level" or of the strict mean inequality:', bad)
