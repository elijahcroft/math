# Own check of the reduction for constant infectious periods: n*D_n computed (i) from the final-size law, (ii) from the coefficients s_m of S = 2V(1+V)^2 - T1*X^2.
from fractions import Fraction as F
from math import comb, factorial
def run(p, M):
    q = 1-p; y = p/q; w = 1+y
    P = [None, F(1)]                                                  # P[k] = P(G(k,p) connected)
    for k in range(2, M+3): P.append(1-sum(comb(k-1, j-1)*P[j]*q**(j*(k-j)) for j in range(1, k)))
    mu = [F(0)]+[sum(k*comb(n-1, k-1)*P[k]*q**(k*(n-k)) for k in range(1, n+1)) for n in range(1, M+2)]   # n people, one of them infected from outside; mean number who end up ill
    D = [None]+[(n+1)*mu[n+1]-2*n*mu[n]+(n-1)*mu[n-1] for n in range(1, M+1)]
    t = [F(0)]+[P[k]*w**comb(k, 2)/factorial(k-1) for k in range(1, M+1)]  # connected graphs weighted by y^edges / (k-1)!
    T = lambda j: [t[k]*w**(j*k) for k in range(M+1)]
    mul = lambda a, b: [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(M+1)]
    T0, T1, T2 = T(0), T(1), T(2); V = [a-b for a, b in zip(T1, T0)]; X = [a-2*b+c for a, b, c in zip(T2, T1, T0)]
    V1 = [1+V[0]]+V[1:]; S = [2*a-b for a, b in zip(mul(V, mul(V1, V1)), mul(T1, mul(X, X)))]
    s = [S[m]*factorial(m)/w**comb(m+1, 2) for m in range(M+1)]
    ok = all(n*D[n] == sum(comb(n, m)*q**(m*(n-m))*s[m] for m in range(1, n+1)) for n in range(1, M+1))
    return ok, all(v > 0 for v in s[1:]), float(min(D[1:]))
for p in (F(1, 50), F(1, 10), F(1, 4), F(2, 3)): print('p =', p, '| formula exact for n <= 24, all s_m > 0, smallest D_n:', *run(p, 24))
