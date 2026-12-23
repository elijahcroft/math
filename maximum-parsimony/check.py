"""Checks for README.md. Python 3 with numpy.
Trees are nested pairs with leaf 0 at the root: tree = (0, subtree). Score = least number of changes (Fitch), for all 2^n two-state characters at once."""
import numpy as np, random, sys
def score(t, n):
    f = np.arange(1 << n, dtype=np.int32); c = np.zeros(1 << n, dtype=np.int8)
    def go(s):
        if isinstance(s, int): return (1 + ((f >> s) & 1)).astype(np.int8)       # state set as bits 1, 2
        a, b = go(s[0]), go(s[1]); i = a & b; e = i == 0
        np.add(c, e, out=c, casting='unsafe'); return np.where(e, a | b, i).astype(np.int8)
    go(t); return c
def subs(s, path=()):
    yield path, s
    if not isinstance(s, int): yield from subs(s[0], path + (0,)); yield from subs(s[1], path + (1,))
def put(s, path, new):
    if not path: return new
    return (put(s[0], path[1:], new), s[1]) if path[0] == 0 else (s[0], put(s[1], path[1:], new))
def attach(s, path, x):
    g = s
    for i in path: g = g[i]
    return put(s, path, (g, x))
def rand_tree(n, lop=0.):
    t = 1; L = list(range(2, n))
    for x in L:
        P = [p for p, _ in subs(t)]; p = max(P, key=len) if random.random() < lop else random.choice(P); t = attach(t, p, x)
    return (0, t)
def spr(tr):                                    # cut a random subtree and put it somewhere else
    t = tr[1]
    while True:
        p, x = random.choice([q for q in subs(t) if q[0]]); up = p[:-1]; g = t
        for i in up: g = g[i]
        r = put(t, up, g[1 - p[-1]]); q = random.choice([a for a, _ in subs(r)]); new = attach(r, q, x)
        if splits((0, new)) != splits(tr): return (0, new)
def splits(tr):
    out = set()
    def go(s):
        m = frozenset([s]) if isinstance(s, int) else go(s[0]) | go(s[1]); out.add(m); return m
    go(tr[1]); return out
random.seed(3)
worst = {}; bad = 0
for n in range(2, 13):                          # Lemma 1
    idx = np.arange(1 << n)
    for _ in range(40 if n > 5 else 15):
        X = score(rand_tree(n, random.choice([0, .5, 1])), n).astype(int); S = np.zeros(1 << n, int); low = np.zeros(1 << n, int); rai = low.copy()
        for v in range(n):
            D = X[idx ^ (1 << v)] - X; S += 1 - D; low += D < 0; rai += D > 0
        bad += int((S > 4 * X).sum() + ((X > 0) & (S == 4 * X) & (rai > 0)).sum() + ((X > 0) & (n > 4 * X) & (low > 2 * X - 1)).sum())
print('Lemma 1: violations', bad)
for n, k, R in ((10, 2, 150), (11, 2, 150), (13, 3, 60), (14, 3, 60), (15, 3, 60), (16, 3, 60), (17, 3, 30)):     # totals over all characters with exactly k changes
    m = None; neg = 0
    for _ in range(R):
        T = rand_tree(n, random.choice([0, .5, 1])); X = score(T, n); A = X == k
        for U in (spr(T), spr(spr(T)), rand_tree(n)):
            if splits(U) == splits(T): continue
            d = int(score(U, n)[A].astype(int).sum()) - k * int(A.sum()); neg += d <= 0; m = d if m is None else min(m, d)
    print('n = %d, k = %d (6k-2 = %d): smallest total(T\') - total(T) = %d, cases <= 0: %d' % (n, k, 6 * k - 2, m, neg), flush=True)
def cat(L):                                     # caterpillar on the leaves L
    t = L[0]
    for x in L[1:]: t = (t, x)
    return t
for n in range(6, 16):                          # Theorem 3: swap two of the four subtrees around an edge; leaf 0 sits in the first one
    k = n // 3; sz = (1, 1, 2, 2) if n == 6 else (2, 2, 2, n - 6); L = list(range(n)); P = []; i = 0
    for z in sz: P.append(L[i:i + z]); i += z
    A, B, C, D = P; a = A[1:]
    tree = lambda p, q, r: (0, ((a[0], (p, (q, r))) if a else (p, (q, r))))
    b, c, d = cat(B), cat(C), cat(D); X = score(tree(b, c, d), n); Y = score(tree(c, b, d), n)
    out = []
    for j in ((n - 3) // 3, k):
        if j >= 1: s = X == j; out.append((j, int(Y[s].astype(int).sum()) - j * int(s.sum())))
    print('n = %d, one swap, sizes %s: (k, total(T\') - total(T)) =' % (n, sz), out)
