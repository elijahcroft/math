from fractions import Fraction as F
from itertools import combinations
r = (2, 1, 1, 1, 1); sets = [frozenset(c) for k in range(1, 6) for c in combinations(range(5), k)]; traps = [frozenset(c) for c in combinations(range(5), 2)]
S = {frozenset([0]): F(1, 4)}; S.update({frozenset(c): F(1, 8) for c in combinations(range(1, 5), 2)}); H = {t: F(5, 32) if 0 in t else F(1, 16) for t in traps}
R = lambda s: sum(r[i] for i in s); assert sum(S.values()) == sum(H.values()) == 1
print('searcher gets at least', min(sum(q * R(s) for s, q in S.items() if not s & t) for t in traps))
earn = {s: R(s) * sum(q for t, q in H.items() if not s & t) for s in sets}; tight = [s for s in sets if earn[s] == max(earn.values())]
print('hider allows at most', max(earn.values()), '| sets that reach it:', [sorted(s) for s in tight])
best = 0
for m in range(1, 1 << len(tight)):                       # every strategy of the conjectured form on these sets
    fam = [s for i, s in enumerate(tight) if m >> i & 1]; w = sum(F(1, R(s)) for s in fam); best = max(best, min(F(sum(1 for s in fam if not s & t)) / w for t in traps))
print('best strategy of the conjectured form on those sets guarantees', best)
