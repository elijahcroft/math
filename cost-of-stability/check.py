# Exact checks, no LP solver: primal points and dual weights are verified directly
from fractions import Fraction as F
from itertools import combinations
def subsets(n): return [frozenset(s) for k in range(1, n+1) for s in combinations(range(1, n+1), k)]
S = lambda q, c: sum(q[i-1] for i in c)
v = {c: F(0) for c in subsets(4)}
for t in ('4','23','123','14','24','34','234'): v[frozenset(map(int, t))] = F(1)
for t in ('124','134','1234'): v[frozenset(map(int, t))] = F(2)
N = frozenset((1,2,3,4))
print('monotone', all(v[a] <= v[b] for a in v for b in v if a < b))
sup = [(sorted(a), sorted(b)) for a in v for b in v if not a & b and min(a) < min(b) and v[a]+v[b] > v[a|b]]; print('superadditive fails at', sup)
def primal(q): return all(S(q, c) >= v[c] for c in v)
def dual(w, extra=(0,0,0,0)):   # sum of weights over coalitions containing i plus extra_i equals 1 -> lower bound for q(N)
    return all(sum(x for c, x in w.items() if i in c)+extra[i-1] == 1 for i in N)
q = [F(1,2)]*3+[F(1)]; w = {frozenset((1,2,4)): F(1,2), frozenset((1,3,4)): F(1,2), frozenset((2,3)): F(1,2)}
print('cheapest stable total', S(q, N), 'stable', primal(q), 'lower bound', sum(x*v[c] for c, x in w.items()), 'dual ok', dual(w))
p = [F(2,3), F(1,3), F(1,3), F(2,3)]
print('p total', S(p, N), 'largest shortfall', max(v[c]-S(p, c) for c in v if c != N), 'coalitions with it', [''.join(map(str, sorted(c))) for c in v if c != N and v[c]-S(p, c) == F(1,3)])
# least core value: 2 e >= p(23) from 124,134 and p(N)=2; p(23) >= 1-e  => e >= 1/3
w2 = {frozenset((4,)): F(1), frozenset((2,3)): F(1)}; e = (F(1), 0, 0, 0)
print('raised p: lower bound', sum(x*v[c] for c, x in w2.items())+p[0], 'dual ok', dual(w2, e), 'attained by', primal([F(2,3), F(1,2), F(1,2), F(1)]))
# weighted voting: stable p and weights on winning coalitions with equal totals
def wvg(w, q, p, d):
    n = len(w); W = [c for c in subsets(n) if S(w, c) >= q]
    ok = all(S(p, c) >= 1 for c in W) and all(c in W for c in map(frozenset, d)) and all(sum(x for c, x in d.items() if i in c) <= 1 for i in range(1, n+1))
    print(w, q, 'superadditive', 2*q > sum(w), 'certificates ok', ok, 'cost', sum(p), '=', sum(d.values()), 'claimed maximum', 2-F(2, n+1))
wvg([2,1,1,1], 3, [F(2,3)]+[F(1,3)]*3, {(1,2): F(1,3), (1,3): F(1,3), (1,4): F(1,3), (2,3,4): F(2,3)})
wvg([2,2,1,1,1], 4, [F(1,2)]*2+[F(1,4)]*3, {(1,2): F(1,4), (1,3,4): F(1,4), (1,3,5): F(1,4), (1,4,5): F(1,4), (2,3,4): F(1,4), (2,3,5): F(1,4), (2,4,5): F(1,4)})
