# Numerical test of the key identity (proof.md, Lemma 5) for mixtures of Erlang(k,nu) sizes.
#   E[e^{th T} M(x)] / E[e^{th T} M(u)] = 1 + (lam/th) * sum_k p_k d_k(u),
#   d_k = sum_{a=1}^k [w~_a w_{k-a} - w~_a w_{k+1-a}] + w_k - 1,
#   w_j = E exp(th * xi_j^{x-u}),  w~_a = E exp(th * xi_a^{u}).
# Left side: forward chain on residual-stage counts only (no time reversal used).
# Right side: uses time reversal + branching + size-biasing, i.e. the proof.
import numpy as np, itertools, sys
def expm(A):
    nrm = np.abs(A).sum(axis=1).max()
    s = max(0, int(np.ceil(np.log2(max(nrm, 1e-16)))) + 4)
    B = A / 2.0**s
    E = np.eye(A.shape[0]); term = np.eye(A.shape[0])
    for i in range(1, 25):
        term = term @ B / i
        E = E + term
    for _ in range(s): E = E @ E
    return E
def build(p, lam, nu, Nmax):
    K = len(p)                      # p[k-1] = P(size has k stages)
    states = [s for s in itertools.product(range(Nmax+1), repeat=K) if sum(s) <= Nmax]
    idx = {s: i for i, s in enumerate(states)}
    n = len(states)
    Q = np.zeros((n, n)); M = np.zeros(n)
    for s, i in idx.items():
        tot = sum(s); M[i] = tot + 1
        for k in range(1, K+1):     # birth of an individual with k stages remaining
            if p[k-1] > 0 and tot < Nmax:
                t = list(s); t[k-1] += 1
                Q[i, idx[tuple(t)]] += lam * (tot+1) * p[k-1]
        for j in range(1, K+1):     # stage completion j -> j-1
            if s[j-1] > 0:
                t = list(s); t[j-1] -= 1
                if j >= 2: t[j-2] += 1
                Q[i, idx[tuple(t)]] += nu * s[j-1]
    Q -= np.diag(Q.sum(axis=1))
    return states, idx, Q, M
def stat(p, lam, nu, states):
    K = len(p); pbar = sum((k+1)*p[k] for k in range(K)); rho = lam*pbar/nu
    # residual-stage marginal: an individual has j remaining stages w.p. sum_{k>=j} p_k / pbar
    th = [sum(p[j-1:])/pbar for j in range(1, K+1)]
    from math import factorial, prod
    pi = np.array([float(factorial(sum(s)) // prod(factorial(a) for a in s)) *
                   prod((rho*th[j])**s[j] for j in range(K)) for s in states])
    return pi/pi.sum(), rho
def run(p, lam, nu, x, u, theta, Nmax):
    K = len(p)
    states, idx, Q, M = build(p, lam, nu, Nmax)
    pi, rho = stat(p, lam, nu, states)
    print("  stationarity defect |pi Q| =", np.abs(pi @ Q).max(), " rho =", rho)
    A = Q + theta*np.diag(M)
    Eu, Exu, Ex = expm(u*A), expm((x-u)*A), expm(x*A)
    one = np.ones(len(states))
    lhs_u = pi @ Eu @ (M * (Exu @ one))      # E[e^{th T} M(u)]
    lhs_x = pi @ Ex @ M                      # E[e^{th T} M(x)]
    def w(h):
        g = expm(h*A) @ one
        z = idx[tuple([0]*K)]
        out = [1.0]
        for j in range(1, K+1):
            e = [0]*K; e[j-1] = 1
            out.append(g[idx[tuple(e)]]/g[z])
            # branching check: ratio should not depend on the base state
            b = [1]*K; b2 = list(b); b2[j-1] += 1
            r2 = g[idx[tuple(b2)]]/g[idx[tuple(b)]]
            assert abs(r2/out[-1]-1) < 1e-6, (r2, out[-1])
        return out
    wf, wb = w(x-u), w(u)
    tot = 0.0
    for k in range(1, K+1):
        d = sum(wb[a]*wf[k-a] - wb[a]*wf[k+1-a] for a in range(1, k+1)) + wf[k] - 1
        tot += p[k-1]*d
    rhs = 1 + lam/theta*tot
    print("  x=%g u=%g theta=%g : E[e^{thT}M(x)]/E[e^{thT}M(u)] = %.10f   formula = %.10f   sum p_k d_k = %.3e"
          % (x, u, theta, lhs_x/lhs_u, rhs, tot))
if __name__ == "__main__":
    print("exponential sizes"); 
    for th in (0.15, -0.7):
        run([1.0], 0.5, 1.0, 1.3, 0.4, th, 60)
    print("Erlang-2");
    for th in (0.1, -0.5):
        run([0.0, 1.0], 0.5, 2.0, 1.3, 0.4, th, 34)
    print("mixture 0.6 Erl1 + 0.4 Erl2")
    for th in (0.1, -0.5):
        run([0.6, 0.4], 0.45, 1.5, 2.0, 1.5, th, 34)
    print("mixture of Erlang 1,2,3")
    run([0.5, 0.2, 0.3], 0.3, 2.0, 1.0, 0.5, 0.1, 16)
