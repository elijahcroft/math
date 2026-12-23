# Floating point test of Theorem A: a vertex v joined to trees and one-cycle graphs, random covers with 2 or 3 sheets. Is F_H negative somewhere before the first zero of F_G?
import numpy as np
rng = np.random.default_rng(11)
def F(n, edges, lam, ts):
    s = 1 - 2 * ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1).astype(np.int8)
    e = sum(J * s[:, a] * s[:, b] for a, b, J in edges); w = np.exp(e - e.max()); y = s @ lam
    val, idx = np.unique(np.round(np.abs(y), 12), return_inverse=True); c = np.bincount(idx, w)
    return np.cos(np.outer(ts, val)) @ c / c.sum()
ok = bad = unclear = 0
while ok + bad + unclear < 150:
    pieces = [int(rng.integers(1, 5)) for _ in range(rng.integers(1, 3))]; n = 1; E = []
    for p in pieces:
        V = list(range(n, n + p)); n += p
        E += [(V[i], V[rng.integers(0, i)]) for i in range(1, p)]                       # a random tree
        if p >= 2 and rng.random() < .8: a, b = rng.choice(V, 2, replace=False); E.append((int(a), int(b)))      # one more edge: one cycle, maybe a double edge
        for u in set(rng.choice(V, rng.integers(1, p + 1)).tolist()): E.append((0, u))
    m = int(rng.integers(2, 4))
    if n > 6 or n * m > 15: continue
    E = [(a, b, float(rng.uniform(.1, 1.2))) for a, b in E]; lam = rng.uniform(.2, 1.5, n); H = []
    for a, b, J in E:
        q = rng.permutation(m); H += [(a + n * i, b + n * int(q[i]), J) for i in range(m)]
    comp = list(range(n * m))
    for _ in range(n * m):
        for a, b, _J in H: comp[a] = comp[b] = min(comp[a], comp[b])
    if len(set(comp)) > 1: continue                                                       # connected covers only
    ts = np.linspace(0, np.pi / lam.min(), 6001); g = F(n, E, lam, ts); i = int(np.argmax(g < 0))
    lo, hi = ts[i - 1], ts[i]
    for _ in range(3): t = np.linspace(lo, hi, 101); j = int(np.argmax(F(n, E, lam, t) < 0)); lo, hi = t[j - 1], t[j]
    f = F(n * m, H, np.tile(lam, m), np.linspace(0, lo, 1500)).min()
    if f < -1e-12: ok += 1
    elif f > 1e-12: bad += 1
    else: unclear += 1
print('connected covers tested:', ok + bad + unclear, '| zero of H strictly earlier:', ok, '| against the theorem:', bad, '| undecided:', unclear)
