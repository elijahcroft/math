"""Independent check: build the full generator restricted to transient states explicitly (dict of states),
mean extinction time from QSD = -1/(dominant eigenvalue), via dense eigen-solve. Small N only."""
import numpy as np, sys, itertools
def tau(beta, lam, m, N, gamma=1.0):
    n = N//2; k = 2
    states = [s for s in itertools.product(range(n+1), repeat=k*m)
              if all(sum(s[i*m:(i+1)*m]) <= n for i in range(k)) and sum(s) > 0]
    idx = {s: i for i, s in enumerate(states)}
    Q = np.zeros((len(states), len(states)))
    for s in states:
        i = idx[s]
        L = sum(lam[g]*sum(s[g*m:(g+1)*m]) for g in range(k))
        for g in range(k):
            y = sum(s[g*m:(g+1)*m])
            r = beta*L*(n-y)/N
            if r > 0:
                t = list(s); t[g*m] += 1; Q[i, idx[tuple(t)]] += r; Q[i, i] -= r
            for v in range(m):
                c = s[g*m+v]
                if c > 0:
                    r = m*gamma*c; t = list(s); t[g*m+v] -= 1
                    if v+1 < m: t[g*m+v+1] += 1
                    Q[i, i] -= r
                    if sum(t) > 0: Q[i, idx[tuple(t)]] += r
    w = np.linalg.eigvals(Q)
    return -1/w.real.max(), len(states)
if __name__ == '__main__':
    beta = float(sys.argv[1]); l1 = float(sys.argv[2]); m = int(sys.argv[3])
    for N in map(int, sys.argv[4:]):
        t, ns = tau(beta, (l1, 2-l1), m, N)
        print(f"beta={beta} l1={l1} m={m} N={N} states={ns} ln tau={np.log(t):.9f}")
