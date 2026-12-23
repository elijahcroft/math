# Exact check of the six-winner example from the definitions (all feasible coalitions enumerated).
# The argument k adds k uncontested winners, each with an own item and the bid 1 + index.
from fractions import Fraction as F
import sys
def run(k):
    S = [{j} for j in range(6)] + [{0, 1, 2, 3}, {0, 4, 5}, {0, 4}, {0, 5}] + [{6 + i} for i in range(k)]
    def feas(i=0, used=frozenset(), T=()):
        if i == len(S): yield T; return
        yield from feas(i + 1, used, T)
        if not (S[i] & used): yield from feas(i + 1, used | S[i], T + (i,))
    FEAS = list(feas()); W = tuple(range(6)) + tuple(range(10, 10 + k))
    for s in range(9):
        t = 9 + F(s, 8); b = [t] + [F(10)] * 5 + [F(30), F(13), F(10), F(10)] + [F(1 + i) for i in range(k)]
        val = lambda T: sum((b[i] for i in T), F(0))
        assert all(val(T) < val(W) for T in FEAS if T != W)
        v = {j: max(val(T) for T in FEAS if j not in T) - (val(W) - b[j]) for j in W}
        assert all(v[j] == (10 - t if 1 <= j <= 5 else 0) for j in W)
        p = {j: 0 for j in W}
        p[0] = (12 * t - 21) / 11
        for j in (1, 2, 3): p[j] = (117 - 4 * t) / 11
        for j in (4, 5): p[j] = (82 - 6 * t) / 11
        for C in FEAS:
            assert sum((p[i] for i in W if i not in C), F(0)) >= sum((b[i] for i in C if i not in W), F(0))
        assert all(0 <= p[i] <= b[i] for i in W)
        lam = {6: (7 * t + 7) / 11, 7: (5 * t - 28) / 11}
        assert all(l >= 0 for l in lam.values())
        assert all(sum(p[i] for i in S[c]) == b[c] for c in lam)
        assert all(p[i] - v[i] == sum(l for c, l in lam.items() if i in S[c]) for i in W)
        if k == 0: print('bid', t, 'payment', p[0])
    print(6 + k, 'winners,', len(FEAS), 'feasible coalitions: all exact checks passed')
for k in range(4): run(k)
