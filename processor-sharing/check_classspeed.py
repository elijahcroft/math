# Two classes, exponential(mu) sizes.  Class a: rate lam_a.  Class b: rate s*lam_b, sizes exp(s*mu).
# Checks (i) stationarity of the product form for every s, (ii) E e^{theta T} monotone in s for both signs of theta,
# (iii) derivative formula of proof.md (Lemma 5 with class b only), (iv) s=0 equals the thesis's permanent-customer
# model: LST = p v/(1-q v), v = Coffman-Muntz-Trotter LST with load rho_a, p=(1-rho)/(1-rho_a), q=1-p.
import numpy as np
from math import factorial
from check_identity import expm
def build(lam_a, lam_b, mu, s, Nmax):
    states = [(a, b) for a in range(Nmax+1) for b in range(Nmax+1-a)]
    idx = {st: i for i, st in enumerate(states)}
    n = len(states); Q = np.zeros((n, n)); Qb = np.zeros((n, n)); M = np.zeros(n)
    for (a, b), i in idx.items():
        M[i] = a+b+1
        if a+b < Nmax:
            Q[i, idx[(a+1, b)]] += lam_a*(a+b+1)
            Qb[i, idx[(a, b+1)]] += lam_b*(a+b+1)
        if a > 0: Q[i, idx[(a-1, b)]] += mu*a
        if b > 0: Qb[i, idx[(a, b-1)]] += mu*b
    Q -= np.diag(Q.sum(axis=1)); Qb -= np.diag(Qb.sum(axis=1))
    ra, rb = lam_a/mu, lam_b/mu
    pi = np.array([factorial(a+b)/(factorial(a)*factorial(b))*ra**a*rb**b for (a, b) in states]); pi /= pi.sum()
    return states, idx, Q + s*Qb, Qb, M, pi
def val(lam_a, lam_b, mu, s, x, theta, Nmax):
    states, idx, Q, Qb, M, pi = build(lam_a, lam_b, mu, s, Nmax)
    return pi @ expm(x*(Q + theta*np.diag(M))) @ np.ones(len(states)), np.abs(pi @ Q).max()
def deriv_formula(lam_a, lam_b, mu, s, x, theta, Nmax, nq=40):
    states, idx, Q, Qb, M, pi = build(lam_a, lam_b, mu, s, Nmax)
    A = Q + theta*np.diag(M); one = np.ones(len(states))
    h = x/nq; step = expm(h*A)
    G = [one]
    for i in range(nq): G.append(step @ G[-1])          # G[i] = e^{ihA} 1
    L = [pi.copy()]
    for i in range(nq): L.append(L[-1] @ step)            # L[i] = pi e^{ihA}
    z, eb = idx[(0, 0)], idx[(0, 1)]
    w = [G[i][eb]/G[i][z] for i in range(nq+1)]          # w^{ih} for a class-b individual
    vals = []
    for i in range(nq+1):
        EM = L[i] @ (M*G[nq-i])                           # E[e^{theta T} M(u)], u = ih
        vals.append(-lam_b*EM*(w[i]-1)*(w[nq-i]-1))
    S = vals[0] + vals[-1] + 4*sum(vals[1:-1:2]) + 2*sum(vals[2:-1:2])
    return S*h/3
if __name__ == "__main__":
    lam_a, lam_b, mu, x, Nmax = 0.3, 0.4, 1.0, 1.7, 44
    for theta in (0.08, -0.6):
        print("theta", theta)
        prev = None
        for s in (0.0, 0.01, 0.1, 0.3, 0.6, 1.0, 1.5, 2.5, 5.0):
            v, d = val(lam_a, lam_b, mu, s, x, theta, Nmax)
            print("  s=%4.2f  E e^{theta T} = %.10f  stationarity defect %.1e %s" % (s, v, d, '' if prev is None or v <= prev else 'NOT DECREASING'))
            prev = v
        for s in (0.5, 1.0):
            e = 1e-4
            num = (val(lam_a, lam_b, mu, s+e, x, theta, Nmax)[0] - val(lam_a, lam_b, mu, s-e, x, theta, Nmax)[0])/(2*e)
            print("  s=%g  numerical d/ds = %.8e   formula = %.8e" % (s, num, deriv_formula(lam_a, lam_b, mu, s, x, theta, Nmax)))
    # (iv) s = 0 against the thesis's model
    from mpmath import mpf
    from check_cx import cmt
    rho_a, rho = lam_a/mu, (lam_a+lam_b)/mu
    p = (1-rho)/(1-rho_a); q = 1-p
    for sL in (0.6, 2.0):
        v = cmt(mpf(sL), mpf(x), mpf(lam_a), mpf(mu))
        print("  s=0: chain %.10f   thesis p v/(1-q v) = %.10f" % (val(lam_a, lam_b, mu, 0.0, x, -sL, Nmax)[0], float(p*v/(1-q*v))))
