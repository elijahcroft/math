# Own check: m arms, one special (win chance p), others q; weights = prior chances. Exact.
# best = largest chance of at least k wins in n games over ALL strategies (whole decision tree); rule = always the arm most likely to be the better kind.
from fractions import Fraction as F
from functools import lru_cache
import random
def solve(p, q, w, n, k):
    m = len(w)
    def step(w, i, win):
        a, b = (p, q) if win else (1-p, 1-q); return tuple(x*(a if j == i else b) for j, x in enumerate(w))
    @lru_cache(None)
    def best(w, n, k):
        if k <= 0: return sum(w)
        if n < k: return F(0)
        return max(best(step(w, i, 1), n-1, k-1)+best(step(w, i, 0), n-1, k) for i in range(m))
    def worst_rule(w, n, k):                       # ties: every heaviest arm is tried, the smallest value counts
        if k <= 0: return sum(w)
        if n < k: return F(0)
        t = max(w) if p > q else min(w)
        return min(worst_rule(step(w, i, 1), n-1, k-1)+worst_rule(step(w, i, 0), n-1, k) for i in range(m) if w[i] == t)
    return best(w, n, k), worst_rule(w, n, k)
random.seed(8); n = bad = 0
for t in range(1500):
    m = random.choice([2, 3, 3, 4]); N = random.randint(2, 6 if m < 4 else 5); p, q = [F(random.randint(0, 12), 12) for _ in 'ab']
    if p == q: continue
    w = [F(random.randint(1, 9)) for _ in range(m)]; s = sum(w); w = tuple(x/s for x in w)
    for k in range(1, N+1):
        b, r = solve(p, q, w, N, k); n += 1; bad += b != r
print('cases', n, 'where the rule is not best:', bad)
b, r = solve(F(3,4), F(1,4), (F(1,2), F(3,10), F(1,5)), 5, 3); print('example', b, r)
