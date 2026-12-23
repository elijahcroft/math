# Household final-size machinery, generic number type (float or Fraction).
from math import comb
def final_law(n, phi, pi):
    """P_k, k=0..n: number infected in household of n, each escaping global infection w.p. pi,
    phi(k) = E exp(-k*lam*T). Ball (1986) triangular system."""
    P = []
    for j in range(n+1):
        f = phi(n-j)
        s = comb(n, j)
        for k in range(j):
            s = s - comb(n-k, j-k) * P[k] / (f**k * pi**(n-j))
        P.append(s * f**j * pi**(n-j))
    return P
def mu(m, phi):
    """mean outbreak size in household of m, one initial infective."""
    if m == 0: return 0
    P = []
    for j in range(m):
        f = phi(m-1-j)
        s = comb(m-1, j)
        for k in range(j):
            s = s - comb(m-1-k, j-k) * P[k] / f**(k+1)
        P.append(s * f**(j+1))
    return 1 + sum(k*P[k] for k in range(m))
def zF(n, phi1, pi, mus):
    P = final_law(n, phi1, pi)
    z = sum(v*P[v] for v in range(n+1)) / n
    F = sum((n-v)*P[v]*mus[n-v] for v in range(n+1)) / n
    return z, F, P
