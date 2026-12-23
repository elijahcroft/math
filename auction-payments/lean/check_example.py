# Exact check of the example from the definitions (all feasible coalitions enumerated).
from fractions import Fraction as F
S = [{j} for j in range(7)] + [{0, j} for j in range(1, 7)] + [{0, 1, 2, 3}, {0, 4, 5, 6}]
def feas(i=0, used=frozenset(), T=()):
    if i == len(S): yield T; return
    yield from feas(i + 1, used, T)
    if not (S[i] & used): yield from feas(i + 1, used | S[i], T + (i,))
FEAS = list(feas()); W = tuple(range(7)); print(len(S), 'buyers,', len(FEAS), 'feasible coalitions')
for k in range(9):
    t = 3 + F(k, 8); b = [t] + [F(4)] * 12 + [F(8)] * 2; val = lambda T: sum((b[i] for i in T), F(0))
    assert all(val(T) < val(W) for T in FEAS if T != W)
    v = [max(val(T) for T in FEAS if j not in T) - (val(W) - b[j]) for j in W]
    assert v == [0] + [4 - t] * 6
    p = [(6 * t - 8) / 5] + [(16 - 2 * t) / 5] * 6
    for C in FEAS:
        assert sum((p[i] for i in W if i not in C), F(0)) >= sum((b[i] for i in C if i not in W), F(0))
    assert all(0 <= p[i] <= b[i] for i in W)
    lam = (3 * t - 4) / 5; assert lam >= 0
    for R in (S[13], S[14]): assert sum(p[i] for i in R) == 8
    assert all(p[i] - v[i] == lam * sum(i in R for R in (S[13], S[14])) for i in W)
    print('bid', t, 'payment', p[0], 'others', p[1])
print('all exact checks passed')
