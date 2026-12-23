# Independent check of the definitions, without Lean: lists all contact patterns and all sets of outside infections.
# 1. the numbers of Herd/Examples.lean, in exact fractions;
# 2. the core inequality at equal fractions infected, and the two levels, for n = 2 and 3, in ordinary decimals.
# Usage: python check_numbers.py
from fractions import Fraction as F
from itertools import product
from math import exp, log

def patterns(n, law):
    """All contact patterns with their chance. law = [(prob, r)], r = chance of NO contact with a given member."""
    rows = []
    for i in range(n):
        others = [j for j in range(n) if j != i]
        rows.append([(frozenset(j for j, b in zip(others, bits) if b),
                      sum(p * (1 - r) ** sum(bits) * r ** (n - 1 - sum(bits)) for p, r in law))
                     for bits in product((0, 1), repeat=n - 1)])
    for choice in product(*rows):
        w = 1
        for _, q in choice:
            w = w * q
        yield [s for s, _ in choice], w

def infected(G, A):
    seen, todo = set(A), list(A)
    while todo:
        for j in G[todo.pop()]:
            if j not in seen:
                seen.add(j); todo.append(j)
    return len(seen)

def mu(n, law):
    return 0 if n == 0 else sum(w * sum(infected(G, {i}) for i in range(n)) for G, w in patterns(n, law)) / n

def table(n, law):
    """t[v][a]: total chance of patterns, summed over the sets A of size a, with v infected."""
    t = [[0] * (n + 1) for _ in range(n + 1)]
    for G, w in patterns(n, law):
        for bits in product((0, 1), repeat=n):
            A = {i for i in range(n) if bits[i]}
            t[infected(G, A)][len(A)] += w
    return t

def PD(t, esc):
    n = len(t) - 1
    return [sum(t[v][a] * (1 - esc) ** a * esc ** (n - a) for a in range(n + 1)) for v in range(n + 1)]

def frac(t, esc):
    n = len(t) - 1
    return sum(v * p for v, p in enumerate(PD(t, esc))) / n

def second(t, esc, m):
    n = len(t) - 1
    return sum((n - v) * p * m[n - v] for v, p in enumerate(PD(t, esc))) / n

# 1. the example: T = 1, local rates log 2 and log 4
half, quarter = [(F(1), F(1, 2))], [(F(1), F(1, 4))]
m = [mu(k, half) for k in range(3)]
t1, t2 = table(2, half), table(2, quarter)
assert m == [0, 1, F(3, 2)]
assert frac(t1, F(1, 5)) == frac(t2, F(4, 15)) == F(22, 25)
assert (second(t1, F(1, 5), m), second(t2, F(4, 15), m)) == (F(7, 50), F(7, 45))
assert frac(t1, F(1, 2)) == F(5, 8) and 2 * second(t1, F(1, 2), m) == 1
print("examples: mu =", [str(x) for x in m], " fraction 22/25 in both, sums 7/50 < 7/45, h~_D = 5/8: all confirmed")

# 2. decimals
def bisect(f, lo, hi):
    """f is negative at lo and positive at hi."""
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
    return (lo + hi) / 2

def law_at(T, rate):
    return [(p, exp(-rate * t)) for p, t in T]

def level(n, T, lamL, lamG, shifted):
    ET = sum(p * t for p, t in T); Lam = lamG * ET
    m = [mu(k, law_at(T, lamL)) for k in range(n + 1)]
    assert Lam * m[n] > 1
    def run(kappa):
        loc = lamL * (1 + lamG * (1 - kappa) / (lamL * (n - 1))) if shifted else lamL
        t = table(n, law_at(T, loc)); z = 1.0
        for _ in range(4000):
            z = frac(t, exp(-kappa * Lam * z))
        return z, Lam * second(t, exp(-kappa * Lam * z), m)
    kappa = bisect(lambda k: 1 - run(k)[1], 0.0, 1.0)
    return kappa, run(kappa)[0]

laws = {"T = 1": [(1.0, 1.0)], "T = 0 or 3": [(2 / 3, 0.0), (1 / 3, 3.0)], "T = 0.2, 1 or 6": [(0.5, 0.2), (0.4, 1.0), (0.1, 6.0)]}
for name, T in laws.items():
    for n in (2, 3):
        for lam, g1, g2 in ((0.7, 0.7, 1.1), (0.3, 0.9, 2.0)):
            m = [mu(k, law_at(T, lam)) for k in range(n + 1)]
            t1, t2 = table(n, law_at(T, g1)), table(n, law_at(T, g2))
            for e1 in (0.1, 0.5, 0.9):
                e2 = bisect(lambda e: frac(t1, e1) - frac(t2, e), 0.0, 1.0)
                assert second(t1, e1, m) < second(t2, e2, m)
        a, b = level(n, T, log(2), 2.0, False), level(n, T, log(2), 2.0, True)
        assert a[1] < b[1]
        print(f"{name}, n = {n}: core inequality holds; h~_D = {a[1]:.6f} (kappa {a[0]:.4f}) < h^_D = {b[1]:.6f} (kappa {b[0]:.4f})")
