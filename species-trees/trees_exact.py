# Referee check, item 1 (Chauve-Ponty-Wallner Conj 4.5). Exact (integers / Fractions). Written independently.
from fractions import Fraction as F
from functools import lru_cache
import math, sys
N = 14            # series order in z
KMAX = 12
def mul(a, b):
    r = [F(0)] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(N + 1 - i):
                if b[j]: r[i + j] += x * b[j]
    return r
def add(a, b): return [x + y for x, y in zip(a, b)]
def sub(a, b): return [x - y for x, y in zip(a, b)]
def le(a, b): return all(x <= y for x, y in zip(a, b))
def comp(f, s):
    assert s[0] == 0
    r = [F(0)] * (N + 1)
    for c in reversed(f):
        r = mul(r, s); r[0] += c
    return r
# ---- (A) direct integer recursion (15): H = H^2 + Hl Hr + Hl + Hr ; leaf H = H^2 + z
def H_leaf():
    h = [0] * (N + 1); h[1] = 1
    for n in range(2, N + 1): h[n] = sum(h[m] * h[n - m] for m in range(1, n))
    return h
def H_node(hl, hr):
    h = [0] * (N + 1)
    for n in range(1, N + 1):
        h[n] = sum(hl[m] * hr[n - m] for m in range(1, n)) + hl[n] + hr[n] + sum(h[m] * h[n - m] for m in range(1, n))
    return h
# tree shapes: canonical nested tuples; leaf = ()
@lru_cache(None)
def shapes(k):
    if k == 1: return ((),)
    out = []
    for i in range(1, k // 2 + 1):
        j = k - i
        for a in shapes(i):
            for b in shapes(j):
                if i < j or a <= b: out.append((a, b))
    return tuple(out)
@lru_cache(None)
def Hint(t):
    return tuple(H_leaf()) if t == () else tuple(H_node(Hint(t[0]), Hint(t[1])))
@lru_cache(None)
def cat(k): return () if k == 1 else (cat(k - 1), ())
@lru_cache(None)
def bal(k): return () if k == 1 else (bal(k // 2), bal(k - k // 2))
def canon(t):
    if t == (): return t
    a, b = canon(t[0]), canon(t[1])
    return (a, b) if (leaves(a), a) <= (leaves(b), b) else (b, a)
@lru_cache(None)
def leaves(t): return 1 if t == () else leaves(t[0]) + leaves(t[1])
print('paper Table 3 check, caterpillar k=2..5:')
for k in range(2, 6): print(k, list(Hint(cat(k))[1:9]))
print('paper Table 4 check, complete binary k=4,8:', list(Hint(bal(4))[1:8]), list(Hint(bal(8))[1:6]))
# ---- (B) log-coordinates
catalan = [F(0)] + [F(math.comb(2 * n - 2, n - 1), n) for n in range(1, N + 1)]   # B(u)
log1p = [F(0)] + [F((-1) ** (j + 1), j) for j in range(1, N + 1)]
expm1 = [F(0)] + [F(1, math.factorial(j)) for j in range(1, N + 1)]
L = comp(log1p, catalan)
phi = comp(L, expm1)
print('L coeffs', [str(x) for x in L[:6]], 'all >0 from order 1:', all(x > 0 for x in L[1:]))
print('phi coeffs', [str(x) for x in phi[:6]], 'all >0 from order 1:', all(x > 0 for x in phi[1:]))
# identity L' = 1/(1-B-2B^2): check (1-B-2B^2) * L' == 1 up to order N-1
Lp = [L[i + 1] * (i + 1) for i in range(N)] + [F(0)]
one = [F(1)] + [F(0)] * N
den = sub(sub(one, catalan), [2 * x for x in mul(catalan, catalan)])
prod = mul(den, Lp)
print("identity (1-B-2B^2) L' = 1 to order", N - 1, ':', prod[:N] == one[:N])
zc = [F(0)] * (N + 1); zc[1] = F(1)
c = comp(L, zc)
@lru_cache(None)
def a_of(t):
    return tuple(c) if t == () else tuple(comp(phi, add(a_of(t[0]), a_of(t[1]))))
# consistency: exp(a) - 1 == H (integer recursion)
ok = True
for k in range(1, 8):
    for t in shapes(k):
        E = comp(expm1, list(a_of(t)))
        ok &= [int(x) for x in E] == list(Hint(t)) and all(x.denominator == 1 for x in E)
print('exp(a_S)-1 equals recursion (15) counts for all shapes k<=7:', ok)
# main inequalities, coefficientwise on a (stronger than on H), all shapes
tot = 0; bad = 0; strict_bad = 0; z2bad = 0
def inner_sq(t): return 0 if t == () else leaves(t) ** 2 + inner_sq(t[0]) + inner_sq(t[1])
for k in range(2, KMAX + 1):
    M = list(a_of(cat(k))); m = list(a_of(bal(k)))
    HM = Hint(cat(k)); Hm = Hint(bal(k))
    cc, bb = canon(cat(k)), canon(bal(k))
    for t in shapes(k):
        tot += 1
        a = list(a_of(t)); h = Hint(t)
        if not (le(m, a) and le(a, M)): bad += 1
        if a[2] != F(k, 2) + inner_sq(t): z2bad += 1
        tc = canon(t)
        if tc != cc and not all(h[n] < HM[n] for n in range(2, N + 1)): strict_bad += 1
        if tc != bb and not all(h[n] > Hm[n] for n in range(2, N + 1)): strict_bad += 1
        if tc == cc and list(h) != list(HM): strict_bad += 1
print('shapes tested k=2..%d: %d ; coefficientwise m_k<=a_S<=M_k violations: %d ; z^2 formula violations: %d ; strictness violations (n=2..%d): %d' % (KMAX, tot, bad, z2bad, N, strict_bad))
# increments
K = 40
Ms = {1: c}; ms = {1: c}
for k in range(2, K + 1):
    Ms[k] = comp(phi, add(Ms[k - 1], c)); ms[k] = comp(phi, add(ms[k // 2], ms[k - k // 2]))
for nm, A in (('caterpillar', Ms), ('balanced', ms)):
    d = {k: sub(A[k + 1], A[k]) for k in range(1, K)}
    print(nm, 'increments >=0 and nondecreasing coefficientwise k<=%d:' % K, all(le([F(0)] * (N + 1), d[1]) for _ in [0]) and all(le(d[k], d[k + 1]) for k in range(1, K - 1)))
# (*) test on random nonneg series
import random
random.seed(1); okstar = True
for _ in range(200):
    def rs(): return [F(0)] + [F(random.randint(0, 5), random.randint(1, 4)) for _ in range(N)]
    x, x2, d, d2 = rs(), rs(), rs(), rs()
    base = sub(comp(phi, add(x, d)), comp(phi, x))
    okstar &= le(d, base) and le(base, sub(comp(phi, add(add(x, x2), d)), comp(phi, add(x, x2)))) and le(base, sub(comp(phi, add(x, add(d, d2))), comp(phi, x)))
print('(*) monotone in x, in d, and >= d on 200 random series:', okstar)
