# Exact check of Lemma 2 in four-moments.md, and a floating point search for a better law than D* (numpy needed for the search only).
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
bad = tests = notneg = 0
for _ in range(300):
    k = random.randint(3, 9); m = random.randint(3, 5); xs = sorted(random.sample(range(1, 60), m)); w = [random.randint(1, 30) for _ in range(m)]; w0 = random.choice([0, random.randint(1, 30)])
    X = [(F(a), F(b, sum(w) + w0)) for a, b in zip(xs, w)]; (y1, w1), (y2, w2), (y3, w3) = X[-3:]
    A, y = [], []
    for a, slope in ((y1, 0), (y2, 1), (y3, 1)):            # p of degree 4: agrees with f at y1, touches it at y2 and y3
        v, sl = f_and_slope(X, k, a); A.append([a**i for i in range(5)]); y.append(v)
        if slope: A.append([F(0)] + [i * a**(i - 1) for i in range(1, 5)]); y.append(sl)
    p = solve(A, y); l = y3 - y2; c = w3**(k - 1) * l**(k + 1) / (k + 1); s = (w2 + w3) / w3
    n = {j - 2: comb(k + 1, j) * s**(j - 2) for j in range(3, k + 2)}; n[1] = n.get(1, 0) - (k - 1)**2; n[2] = n.get(2, 0) - F((k - 1) * (k - 2), 2)
    R = lambda v: sum(q * v**i for i, q in n.items()) / (1 + v)**2
    H = lambda x: sum(e * x**i for i, e in enumerate(p)) - f_and_slope(X, k, x)[0]
    q = R((y2 - y1) / l)
    for z in range(0, 6):
        x = y1 + (y2 - y1) * F(z, 5); v = (y2 - x) / l; tests += 1; bad += H(x) != c * v**2 * (1 + v)**2 * (q - R(v))
    x = y1 - F(1, 1000); notneg += H(x) >= 0
print('points compared', tests, '| formula wrong at', bad, '| H not negative just below y1:', notneg)

import numpy as np
rng = np.random.default_rng(7)
def J(x, w, k):
    pts = np.concatenate([[0.], np.sort(x)]); g = np.array([np.sum(w * np.maximum(x - t, 0)) for t in pts]); d = np.diff(pts)
    return sum(l * sum(a**i * b**(k - i) for i in range(k + 1)) / (k + 1) for l, a, b in zip(d, g, g[1:]))      # g is linear between the values
best = {k: -1. for k in (2, 3, 4, 6)}; used = 0
for _ in range(60000):
    x1 = rng.uniform(.05, .95); xs = np.array([0, x1, 1.]); pD = rng.dirichlet([1, 1, 1]) if rng.random() < .5 else rng.dirichlet([.3, .3, .3])
    if pD.min() < 1e-3: continue
    z = np.sort(rng.uniform(0, 1.6, 5)); V = np.vander(z, 5, increasing=True).T; r = np.array([np.sum(pD * xs**i) for i in range(5)])
    if np.linalg.cond(V) > 1e6: continue
    u = np.linalg.solve(V, r)
    if u.min() < 0: continue
    used += 1
    for k in best: a, b = J(z, u, k), J(xs, pD, k); best[k] = max(best[k], a / b - 1)
print('random five-value laws with the same four moments:', used, '| largest J_k / J_k(D*) - 1:', {k: float('%.2g' % v) for k, v in best.items()})
