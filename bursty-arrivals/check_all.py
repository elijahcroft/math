# Exact and numerical checks for README.md. Python 3 with numpy (numpy only for the last two checks).
from fractions import Fraction as F
from math import exp, ceil
import random
def ring(n, s, d, t):
    """Ring of n phases, phase i -> i+1 at rate s, arrivals at rate d[i] in phase i.
    P(no arrival up to t | start law v) = v exp(Ct) 1, C = Q - D. With q >= s + max d and P = I + C/q (entries >= 0, row sums <= 1)
    this is e^{-qt} * sum over m of (qt)^m/m! * v P^m 1. Returns both sums as exact fractions, and a bound for what is left out."""
    q = s + max(d); x = F(q) * F(t); tot = sum(d); u = [F(1)] * n
    N = int(3 * x) + 60; term = F(1); A = B = F(0)
    for m in range(N + 1):
        A += term * sum(u) / n; B += term * sum(a * b for a, b in zip(d, u)) / tot
        u = [u[i] * (1 - F(s + d[i]) / q) + u[(i + 1) % n] * F(s) / q for i in range(n)]
        u = [F(round(z * 10**40), 10**40) for z in u]          # rounding error at most 10^-40 per entry and step, counted below
        term = term * x / (m + 1)
    tail = term / (1 - x / (N + 2)) + (N + 1) * F(1, 10**40) * F(ceil(exp(float(x)) + 1))
    return A, B, tail, exp(-float(x))
print('24 phases, one step per hour on average, calls only in the first 8 phases')
for r, t in ((F(1, 7), 17), (F(1, 5), 17), (F(1, 4), 17), (F(1, 6), 17), (F(1, 6), 16)):
    A, B, tail, e = ring(24, F(1), [r] * 8 + [F(0)] * 16, F(t))
    print('call rate %s, t = %s: random start %.6f, after a call %.6f, conjecture violated for certain: %s' % (r, t, float(A) * e, float(B) * e, A + tail < B - tail))
import numpy as np
def pq(Q, d):
    n = len(d); M = np.vstack([Q.T, np.ones(n)]); p = np.linalg.lstsq(M, np.r_[np.zeros(n), 1], rcond=None)[0]; return p, p * d / (p @ d)
random.seed(1); g = np.random.default_rng(1); w = 9
for _ in range(20000):
    n = int(g.integers(2, 9)); Q = g.random((n, n)) ** 6 * (g.random((n, n)) < .6); Q += np.roll(np.eye(n), 1, axis=1) * .01; np.fill_diagonal(Q, 0); Q -= np.diag(Q.sum(1))
    d = g.random(n) ** 4 * (g.random(n) < .7); d[0] += .01; p, a = pq(Q, d); w = min(w, 2 * (p @ d) * (p @ np.linalg.solve(np.diag(d) - Q, np.ones(n))) - 1)
print('smallest c^2 in 20000 random MMPPs of order 2 to 8 (floating point): %.6f' % w)
def big(m, L, a, t):
    n = m * (1 + L); d = np.array([a] * m + [0.] * (n - m)); h = t / 2**14; C = m * (np.roll(np.eye(n), 1, axis=1) - np.eye(n)) - np.diag(d)
    E = np.eye(n) + C * h + C @ C * h * h / 2 + C @ C @ C * h**3 / 6
    for _ in range(14): E = E @ E
    u = E @ np.ones(n); return u.mean(), d @ u / d.sum()
for m in (5, 20, 60): print('burst 1, gap 5, a = 1, t = 5, %d phases:' % (6 * m), '%.4f %.4f' % big(m, 5, 1., 5.))
print('limit:', '%.4f %.4f' % ((2 * (1 - exp(-1)) + 4 * exp(-1)) / 6, 1 - exp(-1)))
