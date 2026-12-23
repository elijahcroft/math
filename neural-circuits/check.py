# Two separate checks of the counterexamples (needs numpy).
# 1. The linear system of Lemma 11 of arXiv:2603.18497, rank modulo a prime at a random W, against the formula of Conjecture 9 (all sets A are tried).
# 2. The definition itself, floating point: how many directions (dW, dD) leave all recorded moments unchanged at a random stable circuit?
import numpy as np
from itertools import combinations
P = 2147483629; rng = np.random.default_rng(4)
def rank_mod(M):
    A = [[int(v) % P for v in r] for r in M]; r = 0; A = np.array(A, dtype=object)
    for c in range(A.shape[1]):
        piv = next((i for i in range(r, len(A)) if A[i, c]), None)
        if piv is None: continue
        if piv != r: A[[r, piv]] = A[[piv, r]]
        A[r] = A[r] * pow(A[r, c], P - 2, P) % P
        rows = [i for i in range(r + 1, len(A)) if A[i, c]]
        if rows: A[rows] = (A[rows] - np.outer(A[rows, c], A[r])) % P
        r += 1
    return r
def formula(n, pairs, loops):
    nb = [0] * n
    for c, d in pairs: nb[c] |= 1 << d; nb[d] |= 1 << c
    deg = np.array([bin(x).count('1') for x in nb]); N = 1 << n; edges = np.zeros(N, dtype=np.int32); size = np.zeros(N, dtype=np.int32); inner = np.zeros(N, dtype=np.int32)
    pop = lambda a: np.array([bin(int(x)).count('1') for x in a]) if len(a) < 5000 else sum(((a >> i) & 1) for i in range(n))
    for i in range(n):                                       # subsets whose highest member is i
        lo = np.arange(1 << i); size[(1 << i) + lo] = size[lo] + 1; edges[(1 << i) + lo] = edges[lo] + deg[i]; inner[(1 << i) + lo] = inner[lo] + pop(lo & nb[i])
    m = len(pairs); val = 3 * (edges - inner) - 2 * size * (n - size) - (0 if loops else n); ok = (size >= 1) & (2 * size <= n)
    return max(0, 3 * m - n * (n - 1) // 2 - (0 if loops else n), int(val[ok].max()))
def deficiency_mod(n, pairs):                                # model with self-connections: equations (N) only
    W = [[int(x) for x in r] for r in rng.integers(1, P, (n, n))]; off = {p: i for i, p in enumerate(combinations(range(n), 2))}; cols = []
    def col(M): v = [0] * len(off); [v.__setitem__(i, M(a, b) % P) for (a, b), i in off.items()]; return v
    for c, d in pairs:
        cols.append(col(lambda a, b: ((a, b) == (c, d)) + W[a][c] * W[b][d] + W[a][d] * W[b][c]))      # S = e_c e_d' + e_d e_c'
        for u, v in ((c, d), (d, c)): cols.append(col(lambda a, b: -(a == u) * W[b][v] - (b == u) * W[a][v]))      # T = e_u e_v'
    return 3 * len(pairs) - rank_mod(cols)
def deficiency_float(n, pairs, loops):
    W = rng.normal(size=(n, n)); W *= 1 if loops else 1 - np.eye(n); W *= .8 / max(abs(np.linalg.eigvals(W))); D = rng.uniform(.5, 1.5, n)
    L = np.linalg.inv(np.eye(n * n) - np.kron(W, W)); sol = lambda Q: (L @ Q.reshape(-1)).reshape(n, n); S0 = sol(np.diag(D)); miss = np.zeros((n, n), bool)
    for c, d in pairs: miss[c, d] = miss[d, c] = True
    J = []
    for a in range(n):
        for b in range(n):
            if a == b and not loops: continue
            E = np.zeros((n, n)); E[a, b] = 1; X = E @ S0 @ W.T; d0 = sol(X + X.T); J.append(np.concatenate([d0[~miss], (E @ S0 + W @ d0)[~miss]]))
        E = np.zeros((n, n)); E[a, a] = 1; d0 = sol(E); J.append(np.concatenate([d0[~miss], (W @ d0)[~miss]]))
    J = np.array(J); s = np.linalg.svd(J / np.linalg.norm(J, axis=1)[:, None], compute_uv=False); return int((s < 1e-10 * s[0]).sum()), ['%.1e' % v for v in s[-9:]]
clique = lambda V: list(combinations(sorted(V), 2))
A14 = clique(range(6)) + clique(range(6, 12))
hub = [(i, 14) if i < 14 else (14, i) for i in range(18) if i != 14]; B59 = clique(range(7)) + clique(range(7, 14)) + hub; B57 = [p for p in B59 if p not in ((0, 1), (2, 3))]
print('14 neurons, self-connections: missing', len(A14), 'formula', formula(14, A14, True), '| mod p:', deficiency_mod(14, A14), '| moments:', *deficiency_float(14, A14, True))
print('   control, one pair less missing:', formula(14, A14[1:], True), deficiency_mod(14, A14[1:]), deficiency_float(14, A14[1:], True)[0])
for name, Q in (('59', B59), ('57', B57)): print('18 neurons, no self-connections: missing', len(Q), 'formula', formula(18, Q, False), '| moments:', *deficiency_float(18, Q, False))
two = lambda p, q: [(i, p + j) for i in range(p) for j in range(q)]
def formula_two(p, q, i, loops):                              # two sessions sharing i neurons: only the numbers of chosen neurons matter
    n = p + q + i; m = p * q; e = n * (n - 1) // 2 + (0 if loops else n)
    return max([0, 3 * m - e] + [3 * (x * q + y * p - x * y) - 2 * a * (n - a) - (0 if loops else n) for x in range(p + 1) for y in range(q + 1) for a in range(max(1, x + y), min(n // 2, x + y + i) + 1)])
for p, q, i in ((9, 10, 5), (10, 10, 5)): print('two sessions sharing %d neurons, %d neurons in all: formula' % (i, p + q + i), formula_two(p, q, i, True), '| moments:', *deficiency_float(p + q + i, two(p, q), True))
