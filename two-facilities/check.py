# Own exact check of the key lemma. A = 2/(2-s^2), B = (2-s)^2/(2-s^2), s in [0.586, 1] (all values with rational square root).
# Claim: for points s1, s2 at distance 1 and o with a = d(o,s1), b = d(o,s2) there is lam in [0,1] with
#   lam p + (1-lam) q <= A r + B min(p,q)   for every point x, p = d(x,s1), q = d(x,s2), r = d(x,o).
# For fixed (a,b) the possible (p,q,r) form a polyhedron (triangle inequalities). The claim is linear in lam and, for p<=q and for q<=p, linear in (p,q,r):
# so it is enough to look at all corners and all infinite directions. Everything in exact fractions.
from fractions import Fraction as F
from itertools import combinations
def solve3(M, v):
    d = lambda m: m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])
    D = d(M)
    if D == 0: return None
    return tuple(F(d([[v[i] if j == k else M[i][j] for j in range(3)] for i in range(3)]))/D for k in range(3))
def interval(a, b, A, B):
    G = [((1,1,0),1),((1,-1,0),-1),((-1,1,0),-1),((1,0,1),a),((1,0,-1),-a),((-1,0,1),-a),((0,1,1),b),((0,1,-1),-b),((0,-1,1),-b)]   # g.x >= h
    lo, hi = F(0), F(1)
    for side in ((-1,1,0),(1,-1,0)):                                 # p <= q, then q <= p
        H = G+[(side, 0)]
        P = [x for T in combinations(H, 3) for x in [solve3([t[0] for t in T], [t[1] for t in T])] if x and all(sum(g[i]*x[i] for i in range(3)) >= h for g, h in H)]
        P = [(x, 1) for x in set(P)]+[((1,1,1), 0)]                  # the only infinite direction: all differences are bounded
        for (p, q, r), _ in P:                                       # lam (p-q) <= A r + B min - q
            c, d = F(p-q), A*r+B*min(p, q)-q
            if c > 0: hi = min(hi, d/c)
            elif c < 0: lo = max(lo, d/c)
            elif d < 0: return F(1), F(0)
    return lo, hi
if __name__ == '__main__':
    n = tight = 0; worst = None
    for s in [F(3,5), F(29,49), F(13,22), F(2,3), F(3,4), F(5,6), F(9,10), F(1)]:
        A, B = 2/(2-s*s), (2-s)**2/(2-s*s); assert 1 <= B <= A
        for i in range(0, 37):
            for j in range(0, 37):
                a, b = F(i, 24), F(j, 24)
                if a+b < 1 or abs(a-b) > 1: continue
                lo, hi = interval(a, b, A, B); n += 1; assert lo <= hi, (s, a, b); tight += lo == hi
                if worst is None or hi-lo < worst: worst = hi-lo
    print(n, 'positions of o checked, a common lam exists in all; intervals of length 0:', tight, '| shortest', worst)
    # smaller B must fail (control)
    s = F(2,3); A, B = 2/(2-s*s), (2-s)**2/(2-s*s)-F(1,50)
    print('control with B smaller by 1/50: failures', sum(lo > hi for i in range(25) for j in range(25) for a, b in [(F(i,24), F(j,24))] if a+b >= 1 and abs(a-b) <= 1 for lo, hi in [interval(a, b, A, B)]))
    # end to end, random line instances: weights 1..30, places 0..12, exact 2-median, all answers within the factor alpha
    import random
    r = random.Random(5); top = {}
    for _ in range(6000):
        m = r.randint(3, 5); X = [(r.randint(0, 12), r.choice('12B'), r.choice((1, 1, 2, 3, 30))) for _ in range(m)]; S = range(13)
        med = {(u, v): sum(w*min(abs(x-u), abs(x-v)) for x, k, w in X) for u in S for v in S if u <= v}; best = min(med.values())
        cost = lambda f, g: sum(w*(abs(x-f) if k == '1' else abs(x-g) if k == '2' else min(abs(x-f), abs(x-g))) for x, k, w in X)
        opt = min(cost(f, g) for f in S for g in S)
        if not opt: continue
        for (u, v), c in med.items():
            al = max(F(1), F(c, best)) if best else None
            if al is None: continue
            t = F(min(cost(f, g) for f in (u, v) for g in (u, v)), opt)
            assert t*t <= (1+al)*t+al or t <= 1, (X, u, v)            # t <= R(al) with R^2 = (1+al)R + al
            top[al == 1] = max(top.get(al == 1, 0), float(t))
    print('end to end: never above R(alpha); largest ratio with an exact 2-median', top.get(True))
