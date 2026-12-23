# Independent check of the numbers in Herd/Examples.lean and of the core inequality for small n:
# lists all contact patterns and all sets of outside infections, straight from the definitions, in exact fractions.
# Usage: python check_numbers.py
from fractions import Fraction as F
from itertools import product
from math import comb, sqrt

def patterns(n, law):
    """All contact patterns with their chance. law = [(prob, r)], r = chance of NO contact with a given member."""
    rows = []
    for i in range(n):
        others = [j for j in range(n) if j != i]
        row = []
        for bits in product((0, 1), repeat=n - 1):
            k = sum(bits)
            row.append((frozenset(j for j, b in zip(others, bits) if b),
                        sum(p * (1 - r) ** k * r ** (n - 1 - k) for p, r in law)))
        rows.append(row)
    for choice in product(*rows):
        w = F(1)
        for _, q in choice:
            w *= q
        yield [s for s, _ in choice], w

def infected(G, A):
    seen, todo = set(A), list(A)
    while todo:
        for j in G[todo.pop()]:
            if j not in seen:
                seen.add(j); todo.append(j)
    return len(seen)

def mu(n, law):
    return F(0) if n == 0 else sum(w * sum(infected(G, {i}) for i in range(n)) for G, w in patterns(n, law)) / n

def PD(n, law, esc):
    out = [F(0)] * (n + 1)
    for G, w in patterns(n, law):
        for bits in product((0, 1), repeat=n):
            A = {i for i in range(n) if bits[i]}
            out[infected(G, A)] += w * (1 - esc) ** len(A) * esc ** (n - len(A))
    return out

def core(n, law, esc):
    m = [mu(k, law) for k in range(n + 1)]
    pd = PD(n, law, esc)
    z = sum(F(v, n) * pd[v] for v in range(n + 1))
    pu = [comb(n, v) * z ** v * (1 - z) ** (n - v) for v in range(n + 1)]
    return pd, z, m, sum((1 - F(v, n)) * (pd[v] - pu[v]) * m[n - v] for v in range(n + 1))

half = [(F(1), F(1, 2))]
pd, z, m, d = core(2, half, F(1, 2))
assert (pd, z, m[1], m[2], d) == ([F(1, 4), F(1, 4), F(1, 2)], F(5, 8), 1, F(3, 2), F(7, 128))
print("n=2 example: P^D =", [str(x) for x in pd], " z =", z, " mu =", [str(x) for x in m], " core sum =", d)
c = 2 - sqrt(2)
print("R_U(2 - sqrt 2) =", 2 * sum((1 - v / 2) * comb(2, v) * c ** v * (1 - c) ** (2 - v) * float(m[2 - v]) for v in range(3)),
      "  R_DI =", 2 * sum((1 - F(v, 2)) * pd[v] * m[2 - v] for v in range(3)), "  h_C =", c, " h_D = 0.625")
# equation (2.5) of the paper and the core inequality, n = 3, two-valued period
law = [(F(1, 3), F(1)), (F(1, 3), F(1, 4)), (F(1, 3), F(3, 5))]
for n in (2, 3):
    for esc in (F(1, 100), F(1, 3), F(9, 10)):
        pd, z, m, d = core(n, law, esc)
        phi = [sum(p * r ** k for p, r in law) for k in range(n + 1)]
        for v in range(n + 1):
            assert sum(comb(n - i, v - i) * pd[i] / (phi[n - v] ** i * esc ** (n - v)) for i in range(v + 1)) == comb(n, v)
        assert d > 0
        print("n =", n, " esc =", esc, " core sum =", float(d), "> 0, equation (2.5) holds")
