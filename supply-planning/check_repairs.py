# Check of the repair example, written separately from the programs in agent/: average cost, policy iteration, decimal arithmetic with 70 digits.
# A failed part goes into regular repair (two exponential stages, rates m1 and m2, no queue) or is expedited at cost ce.
# Failures: Poisson with rate lam[y]; y is a Markov chain with switching rates q. Cost rate p*E(orders + failures in the next le - S)^+.
from decimal import Decimal as D, getcontext
import sys
getcontext().prec = 70
def solve(M, b):
    n = len(M); M = [r[:]+[x] for r, x in zip(M, b)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(M[r][i])); M[i], M[p] = M[p], M[i]; d = M[i][i]
        for r in range(i+1, n):
            f = M[r][i]
            if f:
                f /= d; Mi = M[i]; Mr = M[r]
                for c in range(i, n+1):
                    if Mi[c]: Mr[c] -= f*Mi[c]
    x = [D(0)]*n
    for i in reversed(range(n)): x[i] = (M[i][n]-sum(M[i][c]*x[c] for c in range(i+1, n) if M[i][c]))/M[i][i]
    return x
def expm(A, t, s=40):
    n = len(A); mul = lambda X, Y: [[sum((X[i][k]*Y[k][j] for k in range(n) if X[i][k]), D(0)) for j in range(n)] for i in range(n)]
    B = [[a*t/2**s for a in r] for r in A]; E = [[D(i == j) for j in range(n)] for i in range(n)]; T = [r[:] for r in E]
    for k in range(1, 12): T = [[x/k for x in r] for r in mul(T, B)]; E = [[a+b for a, b in zip(r, u)] for r, u in zip(E, T)]
    for _ in range(s): E = mul(E, E)
    return E
def run(lam, q, m2, S, ce, le, M, p=D(1), m1=D(1)):
    Y = len(lam); out = [sum(q[y]) for y in range(Y)]
    # P(D(le) = j, j < S | y): chain on (j, y), absorbed when j reaches S;  E D(le) by an extra column
    n = S*Y+1; A = [[D(0)]*n for _ in range(n)]
    for j in range(S):
        for y in range(Y):
            i = j*Y+y; A[i][i] -= lam[y]+out[y]
            for z in range(Y): A[i][j*Y+z] += q[y][z]
            A[i][(j+1)*Y+y if j+1 < S else n-1] += lam[y]
    P = expm(A, le); pr = [[sum(P[y][j*Y+z] for z in range(Y)) for j in range(S)] for y in range(Y)]
    A = [[D(0)]*(Y+1) for _ in range(Y+1)]
    for y in range(Y):
        A[y][y] -= out[y]; A[y][Y] = lam[y]
        for z in range(Y): A[y][z] += q[y][z]
    ED = [r[Y] for r in expm(A, le)[:Y]]
    c = lambda k, y: p*(k+ED[y]-S+sum((S-k-j)*pr[y][j] for j in range(S) if j < S-k))
    st = [(a, b, y) for a in range(M+1) for b in range(M+1-a) for y in range(Y)]; ix = {s: i for i, s in enumerate(st)}
    pol = [int(a+b == M) for a, b, y in st]                                  # 1 = expedite
    for it in range(50):
        n = len(st); A = []; rhs = []
        for i, (a, b, y) in enumerate(st):                                   # g - (generator applied to V) = cost; V(first state) = 0
            r = [D(0)]*n
            def add(s, w):
                if ix[s]: r[ix[s]] -= w
                if i: r[i] += w
            if a: add((a-1, b+1, y), a*m1)
            if b: add((a, b-1, y), b*m2)
            for z in range(Y):
                if q[y][z]: add((a, b, z), q[y][z])
            k = c(a+b, y)
            if pol[i]: k += lam[y]*ce
            else: add((a+1, b, y), lam[y])
            r[0] = D(1); A.append(r); rhs.append(k)
        x = solve(A, rhs); g = x[0]; V = [D(0)]+x[1:]
        gain = {(a, b, y): ce+V[ix[a, b, y]]-V[ix[a+1, b, y]] for a, b, y in st if a+b < M}   # > 0: regular repair is better
        new = [pol[i] if s not in gain or gain[s] == 0 else int(gain[s] < 0) for i, s in enumerate(st)]
        if new == pol: break
        pol = new
    return g, gain, pol, st, it
d = lambda *a: [D(x) for x in a]
if __name__ == '__main__':
    lam = d('0.01', '100000', '0.01'); q = [d('0', '0.5', '0.05'), d('50', '0', '0'), d('0', '3', '0')]
    for M in (int(x) for x in (sys.argv[1:] or ['7'])):
        g, gain, pol, st, it = run(lam, q, D('0.6'), 4, D('1.45'), D('0.2'), M)
        print('M', M, 'average cost', str(g)[:20], 'policy rounds', it, 'smallest |gain|', '%.3e' % min(abs(v) for v in gain.values()))
        for y in range(3):
            print(' state', y, ' + means regular repair is better; rows b = parts in stage 2, columns a = parts in stage 1')
            for b in range(4): print('  b =', b, ' '.join('%+.7f' % gain[a, b, y] for a in range(5) if (a, b, y) in gain))
