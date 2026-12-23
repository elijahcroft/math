# Compares the closed formulas for h in five-moments.md with a direct computation, in exact fractions, at random three-point laws D.
from fractions import Fraction as F
from math import comb
import random
random.seed(5)
def solve(A, b):
    n = len(b); M = [r[:] + [y] for r, y in zip(A, b)]
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i] != 0); M[i], M[p] = M[p], M[i]; M[i] = [z / M[i][i] for z in M[i]]
        for r in range(n):
            if r != i: M[r] = [a - M[r][i] * c for a, c in zip(M[r], M[i])]
    return [r[-1] for r in M]
def f_and_slope(X, k, x):                       # f'' = k g^(k-1), f(0) = f'(0) = 0, g linear between the values
    pts = [F(0)] + [a for a, _ in X]; val = sl = F(0)
    for i, l in enumerate(pts):
        if x <= l: break
        r = min(x, pts[i + 1]) if i + 1 < len(pts) else x
        B = sum(w for a, w in X if a > l); g0 = sum(w * (a - l) for a, w in X if a > l); d = r - l
        if B: g1 = g0 - B * d; val += sl * d + (g1**(k + 1) - g0**(k + 1)) / ((k + 1) * B * B) + g0**k * d / B; sl += (g0**k - g1**k) / B
        else: val += sl * d
    return val, sl
bad = tests = neg = 0
for _ in range(400):
    k = random.randint(2, 12); xs = sorted(random.sample(range(1, 60), 3)); w = [random.randint(1, 30) for _ in range(3)]
    X = [(F(a), F(b, sum(w))) for a, b in zip(xs, w)]; x1, x2, x3 = [a for a, _ in X]; p1, p2, p3 = [b for _, b in X]
    A, y = [], []
    for a in (x1, x2, x3):
        v, sl = f_and_slope(X, k, a); A += [[a**i for i in range(6)], [F(0)] + [i * a**(i - 1) for i in range(1, 6)]]; y += [v, sl]
    p = solve(A, y); l = x3 - x2; c = p3**(k - 1) * l**(k + 1) / (k + 1); s = (p2 + p3) / p3
    n = {j - 2: comb(k + 1, j) * s**(j - 2) for j in range(3, k + 2)}; n[1] = n.get(1, 0) - (k - 1)**2; n[2] = n.get(2, 0) - F((k - 1) * (k - 2), 2)
    N = lambda v: sum(q * v**i for i, q in n.items()); dN = lambda v: sum(q * i * v**(i - 1) for i, q in n.items())
    R = lambda v: N(v) / (1 + v)**2; v1 = (x2 - x1) / l; a = R(v1); b = dN(v1) / (1 + v1)**2 - 2 * N(v1) / (1 + v1)**3; q = b * v1 - a
    T = lambda u: 1 + (k - 1) * (u - 1) + F((k - 1) * (k - 2), 2) * (u - 1)**2
    for z in range(1, 13):
        x = F(z, 10) * x3; h = f_and_slope(X, k, x)[0] - sum(e * x**i for i, e in enumerate(p)); v = (x2 - x) / l; u = 1 + v; t = 1 - u
        if x < x1: ok = h >= c * v**2 * u**2 * (R(v) - a - b * (v - v1))
        elif x <= x2: ok = h == c * v**2 * u**2 * (R(v) - a - b * (v - v1))
        elif x <= x3: ok = h == c * u**2 * (u**(k - 1) - T(u) + q * t**2 + b * t**3)
        else: ok = h == c * u**2 * (-T(u) + q * t**2 + b * t**3)
        tests += 1; bad += not ok; neg += (k >= 6 and h < 0)
print('points compared', tests, '| formula wrong at', bad, '| h negative with 6 or more servers at', neg)
