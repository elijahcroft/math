# Exact check. We choose the equilibrium x and compute the K_i that belong to it, so no equation has to be solved.
from fractions import Fraction as F
import random
random.seed(3); rnd = lambda: F(random.randint(1, 40), random.randint(1, 40))
def capacities(x, a, g, b):
    n = len(x); K = [x[i] - b * sum(g[i][j] * x[j] - g[j][i] * x[i] for j in range(n) if j != i) / (a[i] * x[i]) for i in range(n)]
    if min(K) <= 0: return None
    for i in range(n): assert a[i] * x[i] * (K[i] - x[i]) + b * sum(g[i][j] * x[j] - g[j][i] * x[i] for j in range(n) if j != i) == 0
    return K
bal = low = unbal_below = unbal = 0
while bal < 3000:
    n = random.randint(3, 6); a = [rnd() for _ in range(n)]; f = [[F(0)] * n for _ in range(n)]
    for _ in range(4):                                  # a balanced flow is a sum of cycles; the first one visits every patch
        c = random.sample(range(n), n if _ == 0 else random.randint(2, n)); w = rnd()
        for p, q in zip(c, c[1:] + c[:1]): f[q][p] += w
    g = [[f[i][j] * a[j] for j in range(n)] for i in range(n)]           # F_ij = g_ij / a_j
    assert all(sum(g[i][j] / a[j] for j in range(n)) == sum(g[j][i] for j in range(n)) / a[i] for i in range(n))
    x = [rnd() for _ in range(n)]; b = F(1, random.randint(1, 200)); K = capacities(x, a, g, b)
    if K: bal += 1; low += sum(x) < sum(K)
while unbal < 3000:
    n = random.randint(3, 6); a = [rnd() for _ in range(n)]; g = [[rnd() if i != j else F(0) for j in range(n)] for i in range(n)]
    x = [rnd() for _ in range(n)]; K = capacities(x, a, g, F(1, random.randint(100, 2000)))
    if K: unbal += 1; unbal_below += sum(x) < sum(K)
print('balanced movement:', bal, 'cases, total below the capacity in', low)
print('arbitrary movement:', unbal, 'cases, total below the capacity in', unbal_below)
