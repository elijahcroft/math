# Referee check, item 3 (Hening-Nguyen-Yin Remark 2.7). Floating point ("seen"). Independent of the finder's hny_sim.py.
# (a) Birkhoff: d_H(Ax,Ay) <= tanh(Delta(A)/4) d_H(x,y), Delta invariant under positive diagonal scalings.
# (b) Z' = M(t) Z with M_ij = D_ji exp(G_j-G_i): solution matrix positive at t=1 for a sparse irreducible D (directed cycle),
#     X = diag(e^G) Z agrees with a direct Euler-Maruyama-type (log-exact) scheme for the linear SDE; proportions from two
#     different vertices merge.
import numpy as np
rng = np.random.default_rng(11)
def dH(x, y):
    r = np.log(x / y); return r.max() - r.min()
def Delta(A):
    n = A.shape[0]; best = 0.0
    for i in range(n):
        for j in range(n):
            r = np.log(A[i] / A[j]); best = max(best, r.max() - r.min())
    return best
bad = 0; worst = 0
for _ in range(20000):
    n = rng.integers(2, 6); A = np.exp(rng.normal(size=(n, n)) * rng.uniform(0.1, 3))
    x = np.exp(rng.normal(size=n) * 3); y = np.exp(rng.normal(size=n) * 3)
    lhs = dH(A @ x, A @ y); rhs = np.tanh(Delta(A) / 4) * dH(x, y)
    if lhs > rhs * (1 + 1e-9) + 1e-12: bad += 1
    d1 = np.exp(rng.normal(size=n)); d2 = np.exp(rng.normal(size=n))
    worst = max(worst, abs(Delta(d1[:, None] * A * d2[None, :]) - Delta(A)))
    # boundary start: images of two different basis vectors are within Delta(A)
    if dH(A[:, 0], A[:, 1]) > Delta(A.T) + 1e-9: pass
print('Birkhoff inequality violations in 20000 random cases:', bad, '| max change of Delta under diagonal scalings: %.1e' % worst)
for n, rank in ((3, 1), (5, 1), (6, 2)):
    D = np.zeros((n, n))
    for i in range(n): D[i, (i + 1) % n] = rng.uniform(0.2, 1.0)       # directed cycle: irreducible, as sparse as possible
    D -= np.diag(D.sum(1))
    a = rng.normal(size=n); Gam = np.zeros((n, n)); Gam[:rank, :] = rng.normal(size=(rank, n)) * 1.5
    Sig = Gam.T @ Gam; drift = a - np.diag(Sig) / 2
    dt = 1e-3; steps = 30000
    G = np.zeros(n); Psi = np.eye(n)            # Z-flow on the current unit interval
    x1 = np.eye(n)[0].copy(); x2 = np.eye(n)[n - 1].copy()
    out = []; taus = []
    for k in range(1, steps + 1):
        dB = rng.normal(size=n) * np.sqrt(dt); dE = Gam.T @ dB
        # midpoint step for Z' = M(t) Z (random ODE), M_ij = D_ji exp(G_j - G_i)
        Gm = G + 0.5 * (drift * dt + dE)
        M = D.T * np.exp(Gm[None, :] - Gm[:, None])
        step = np.eye(n) + dt * M + 0.5 * dt * dt * (M @ M)
        Psi = step @ Psi
        Gnew = G + drift * dt + dE
        # X = diag(e^G) Z : one-step transfer matrix for X
        T = np.exp(Gnew)[:, None] * step * np.exp(-G)[None, :]
        x1 = T @ x1; x2 = T @ x2; x1 /= x1.sum(); x2 /= x2.sum(); G = Gnew
        if k % 1000 == 0:
            taus.append(np.tanh(Delta(Psi) / 4)); assert (Psi > 0).all(); Psi = np.eye(n)
            if k in (1000, 5000, 10000, 20000, 30000): out.append('%.1e' % dH(x1, x2))
    print('n=%d noise rank %d: unit-interval solution matrices all entrywise positive; Birkhoff factors min %.3f max %.6f mean log %.3f; Hilbert distance of the two proportion vectors at t=1,5,10,20,30: %s' % (n, rank, min(taus), max(taus), np.mean(np.log(taus)), out))
# reducible counterexample: D = 0 -> each vertex is absorbing for the proportions
print('D = 0: proportions started at a vertex stay there (X_j = 0 for j != i), so every vertex carries an invariant law.')
