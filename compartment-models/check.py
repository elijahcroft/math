# Directed cycle 1 -> 2 -> ... -> n -> 1, input 1, output p, one leak, in p. Rank of the coefficient Jacobian at rational points on the hyperplanes.
from fractions import Fraction as F
import random
random.seed(5)
def mul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i + j] += a * b
    return r
def coefficients(k, leak, p):                  # k[i] is the rate out of compartment i+1 to the next one; polynomials in s, lowest degree first
    n = len(k); left = [F(1)]; right = [F(1)]; prod = F(1)
    for i in range(n): left = mul(left, [k[i] + (leak if i == p - 1 else 0), F(1)]); prod *= k[i]
    left[0] -= prod
    for i in range(p - 1): right = [k[i] * c for c in right]
    for i in range(p, n): right = mul(right, [k[i], F(1)])
    return left[:-1] + right
def rank(M):
    M = [r[:] for r in M]; r = 0
    for c in range(len(M[0])):
        q = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if q is None: continue
        M[r], M[q] = M[q], M[r]
        for i in range(r + 1, len(M)):
            f = M[i][c] / M[r][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r
def jacobian(k, leak, p):                      # every coefficient has degree 1 in each single rate, so a difference of step 1 is the exact derivative
    base = coefficients(k, leak, p); out = []
    for i in range(len(k)): kk = k[:]; kk[i] += 1; out.append([a - b for a, b in zip(coefficients(kk, leak, p), base)])
    return out + [[a - b for a, b in zip(coefficients(k, leak + 1, p), base)]]
print('n=3, p=2 at (22, 3, 5, 19): rank', rank(jacobian([F(22), F(3), F(5)], F(19), 2)), 'of 4')
for n in range(3, 8):
    res = []
    for p in range(2, n + 1):
        for a in range(1, p):
            k = [F(random.randint(2, 99)) for _ in range(n)]; k[a - 1] = F(random.randint(150, 300))
            res.append(rank(jacobian(k, k[a - 1] - k[p - 1], p)) == n + 1)
    print('n = %d: %d hyperplanes, full rank on %d of them' % (n, len(res), sum(res)))
