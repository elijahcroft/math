# Independent checks of the key inequalities of the proof in README.md (written without reading the finder's programs)
import numpy as np, math, itertools, time, sys
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 5)

def rand_net(n):
    kind = rng.integers(0, 4)
    W = np.zeros((n, n))
    while True:
        W[:] = 0
        for i in range(n):
            for j in range(i + 1, n):
                if kind == 0: w = float(rng.random() < 0.5)
                elif kind == 1: w = math.exp(rng.uniform(-6, 6)) * (rng.random() < 0.7)
                elif kind == 2: w = 1.0 if j == i + 1 else float(rng.random() < 0.15)
                else: w = math.exp(rng.uniform(-3, 3))
                W[i, j] = W[j, i] = w
        # connected?
        seen = {0}; st = [0]
        while st:
            a = st.pop()
            for b in range(n):
                if W[a, b] > 0 and b not in seen: seen.add(b); st.append(b)
        if len(seen) == n: return W

def hitprob_all(P, lam):
    """q[S,x] = P_x(hit S before Exp(lam) killing), rate-1 jumps; for every nonempty S (bitmask)"""
    n = P.shape[0]; K = P / (1 + lam)
    q = np.zeros((1 << n, n))
    for S in range(1, 1 << n):
        ins = [(S >> i) & 1 for i in range(n)]
        A = [i for i in range(n) if ins[i]]; B = [i for i in range(n) if not ins[i]]
        q[S, A] = 1
        if B:
            q[S, B] = np.linalg.solve(np.eye(len(B)) - K[np.ix_(B, B)], K[np.ix_(B, A)].sum(1))
    return q

def popc(n):
    return np.array([bin(S).count("1") for S in range(1 << n)])

stats = dict(nets=0, dom_viol=0, dom_max=0.0, s4_viol=0, s4_max=0.0, star_err=0.0, zhai_min=9e9,
             s1_viol=0, s5_max=-9e9, phi_max=0.0, cov_max=0.0, eta_max=0.0, kappa_max=0, a_cnt=0)
T0 = time.time(); budget = float(sys.argv[2]) if len(sys.argv) > 2 else 50
while time.time() - T0 < budget:
    n = int(rng.integers(2, 8))
    W = rand_net(n); d = W.sum(1); pi = d / d.sum(); P = W / d[:, None]
    lam = math.exp(rng.uniform(-7, 1.5)); t = 1 / lam
    L = np.eye(n) - P
    g = np.linalg.inv(lam * np.eye(n) + L) / pi[None, :]          # g(x,y)
    assert np.allclose(g, g.T, rtol=1e-6, atol=1e-9 * abs(g).max())
    q = hitprob_all(P, lam); pc = popc(n)
    stats['nets'] += 1
    # (*) sum_y q_x(y) tau(y) = 1
    tau = pi * np.diag(g) / t
    qs = np.array([q[1 << y] for y in range(n)]).T               # qs[x,y]
    stats['star_err'] = max(stats['star_err'], abs(qs @ tau - 1).max())
    # Step 2 consequence: for S subset A_x: P_x(hit S) <= 2 P_pi(hit S)
    qpi = q @ pi
    for x in range(n):
        Amask = sum(1 << v for v in range(n) if g[x, v] <= 2 * t * (1 + 1e-12))
        for S in range(1, 1 << n):
            if S & ~Amask: continue
            r = q[S, x] / qpi[S]
            stats['dom_max'] = max(stats['dom_max'], r)
            if r > 2 + 1e-9: stats['dom_viol'] += 1
    # Step 4: E_pi T_y <= t (sum_x pi(x)/q_x(y) - 1)
    Z = np.linalg.inv(L + np.outer(np.ones(n), pi)) - np.outer(np.ones(n), pi)
    EpiT = np.diag(Z) / pi
    rhs = t * ((pi[:, None] / qs).sum(0) - 1)
    r = (EpiT / rhs).max(); stats['s4_max'] = max(stats['s4_max'], r)
    if r > 1 + 1e-9: stats['s4_viol'] += 1
    # Zhai consequence used in Step 3: P(Poisson(lam s) stationary killed walkers miss a vertex) >= P(min eta <= -sqrt(2s))
    if stats['nets'] % 4 == 0:
        Zs = rng.multivariate_normal(np.zeros(n), (g + g.T) / 2, size=100000, method='eigh'); mn = -Zs.min(1)
        for p in (0.5, 0.1):
            s = np.quantile(mn, 1 - p) ** 2 / 2
            cov = sum((-1) ** pc[S] * math.exp(-lam * s * qpi[S]) for S in range(1, 1 << n)) + 1
            stats['zhai_min'] = min(stats['zhai_min'], (1 - cov) / p)
    # End-to-end with kappa := least number of killed walkers covering w.p. >= 15/16 from every start
    def fail(kap):
        m = 0
        for x in range(n):
            cov = 1 + sum((-1) ** pc[S] * (1 - q[S, x]) ** kap for S in range(1, 1 << n)); m = max(m, 1 - cov)
        return m
    kap = 1
    while fail(kap) > 1 / 16 and kap < 10 ** 7: kap *= 2
    lo = kap // 2
    while kap - lo > 1:
        mid = (lo + kap) // 2
        if fail(mid) > 1 / 16: lo = mid
        else: kap = mid
    if kap >= 10 ** 7: continue
    stats['kappa_max'] = max(stats['kappa_max'], kap)
    if (qs < 1 / (2 * kap) - 1e-12).any(): stats['s1_viol'] += 1
    # Step 5: tau(W_a) <= e^a, i.e. for each threshold; report max of log tau(W_a) - a
    a_y = 200 * kap * t / EpiT
    for a in a_y:
        stats['s5_max'] = max(stats['s5_max'], math.log(tau[a_y <= a].sum()) - a); stats['a_cnt'] += 1
    # fields
    Gk = Z / pi[None, :]; Gk = (Gk + Gk.T) / 2
    ph = rng.multivariate_normal(np.zeros(n), Gk, size=20000, method='eigh').max(1).mean()
    et = rng.multivariate_normal(np.zeros(n), (g + g.T) / 2, size=20000, method='eigh').max(1).mean()
    stats['phi_max'] = max(stats['phi_max'], ph / math.sqrt(kap * t)); stats['eta_max'] = max(stats['eta_max'], et / math.sqrt(kap * t))
    # single-walk cover time (continuous = discrete expectation): C_x = sum_S (-1)^{|S|+1} E_x T_S
    Cmax = 0
    ET = np.zeros((1 << n, n))
    for S in range(1, 1 << n):
        B = [i for i in range(n) if not (S >> i) & 1]
        if B: ET[S, B] = np.linalg.solve(np.eye(len(B)) - P[np.ix_(B, B)], np.ones(len(B)))
    for x in range(n):
        # E max_v T_v = sum_{S nonempty} (-1)^{|S|+1} E min_{v in S} T_v
        Cmax = max(Cmax, sum((-1) ** (pc[S] + 1) * ET[S, x] for S in range(1, 1 << n)))
    stats['cov_max'] = max(stats['cov_max'], Cmax / (kap * t))
print(stats)
