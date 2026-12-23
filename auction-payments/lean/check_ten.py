# Exact check of the ten-winner example for the minimum-revenue variant, from the definitions.
# The argument k adds k uncontested winners, each with an own item and the bid 1 + index.
from fractions import Fraction as F
A = [{0, 1, 2, 3, 4}, {0, 3, 4, 5, 6}, {0, 1, 2, 5, 6}]
C = [set(range(10)) - a for a in A]
def run(k):
    S = [{j} for j in range(10)] + A + C + [{10 + i} for i in range(k)]
    def feas(i=0, used=frozenset(), T=()):
        if i == len(S): yield T; return
        yield from feas(i + 1, used, T)
        if not (S[i] & used): yield from feas(i + 1, used | S[i], T + (i,))
    FEAS = list(feas()); W = tuple(range(10)) + tuple(range(16, 16 + k))
    for s in range(5):
        t = 3 + F(s, 4); b = [t] + [F(4)] * 9 + [F(16)] * 6 + [F(1 + i) for i in range(k)]
        val = lambda T: sum((b[i] for i in T), F(0))
        assert all(val(T) < val(W) for T in FEAS if T != W)
        v = {j: max(val(T) for T in FEAS if j not in T) - (val(W) - b[j]) for j in W}
        assert all(v[j] == (4 - t if 1 <= j <= 6 else 0) for j in W)
        p = {j: F(0) for j in W}
        p[0] = (36 * t - 32) / 35
        for j in range(1, 7): p[j] = (148 - 9 * t) / 35
        for j in (7, 8, 9): p[j] = (6 * t + 88) / 35
        for c in FEAS:
            assert sum((p[i] for i in W if i not in c), F(0)) >= sum((b[i] for i in c if i not in W), F(0))
        assert all(0 <= p[i] <= b[i] for i in W)
        # least revenue: A_1 and C_1 split the first ten winners, so every core point has total >= 32
        assert sum(p.values()) == 32 and all(sum(p[i] for i in R) == 16 for R in A + C)
        # nearest: p - v is a combination of the sets A_i, C_i, on which all least-revenue points agree
        th, ph = p[0], p[7]
        assert all(p[i] - v[i] == th / 3 * sum(i in R for R in A) + ph / 3 * sum(i in R for R in C) for i in W)
        if k == 0: print('bid', t, 'payment', p[0])
    print(10 + k, 'winners,', len(FEAS), 'feasible coalitions: all exact checks passed')
for k in range(3): run(k)
