# Conjectures 2 and 3, exact. x = 2^-(k+1), R(m) = P(no k failures in a row among m), f(l) = R(l-k)/R(l), so R(l+1) = R(l)(1 - x f(l)) for l >= k
# and f(l) = 1/prod_{j=l-k}^{l-1} (1 - x f(j)) for l >= 2k. I(j+1) < I(j+2) iff f(M) > f(j), M = n-2-j. I(2k+1) < I(2k-1) iff R(M+2)/R(M) > R(2k)/R(2k-2), M = n-2k-1.
from fractions import Fraction as F
def Rs(k, L):
    x = F(1, 2**(k+1)); R = [F(1)]*k+[1-2*x]
    while len(R) <= L: R.append(R[-1]-x*R[len(R)-1-k])
    return x, R
# the three polynomial identities used in the hand proof of Conjecture 2, tested on a grid larger than their degrees (degree <= 4 in x and in k)
for k in range(3, 12):
    for x in [F(a, 7) for a in range(-4, 5)]:
        r2, r3, a3, a2, a0 = 1-x*(k-1), 1-(2*k-1)*x+x*x*k*(k-3)/2, 1-(2*k+2)*x+x*x*k*(k+3)/2, 1-2*k*x+x*x*(k-2)*(k+1)/2, 1-x*(k+2)
        assert a0*r3-r2*a3 == x**3*F(3*k*(k+1), 2)
        assert r2**2*a2-r3**2 == x**2*F((k-1)*(k+2), 2)-x**3*(k**3+k**2-2*k+2)+x**4*F(k**4-7*k**2+6*k-4, 4)
for k in range(3, 41):
    x, R = Rs(k, 9*k); f = lambda l: R[l-k]/R[l]
    assert R[3*k-3] == 1-(2*k-1)*x+x*x*F(k*(k-3), 2) and R[3*k] == 1-(2*k+2)*x+x*x*F(k*(k+3), 2) and R[2*k] == 1-x*(k+2) and R[2*k-3] == 1-x*(k-1)
    assert all(f(l+1) > f(l) for l in range(2*k, 3*k-1))
    m = f(3*k-3); assert f(3*k) > m and m*(1-x*m)**k < 1 and all(f(l) > m for l in range(3*k-1, 8*k))
    assert all(f(M) > f(j) for j in range(2*k, 3*k-2) for M in range(j+2, 8*k))
print('Conjecture 2: every step of the hand proof holds for k = 3..40')
for k in (4, 5, 6, 7, 8, 9, 10):
    x, R = Rs(k, 9*k); f = lambda l: R[l-k]/R[l]; target = R[2*k]/R[2*k-2]
    V = max(f(l) for l in range(2*k+1, 3*k+1)); ok = V*(1-x*V)**k >= 1 and (1-x*V)**2 > target   # window of k values <= V and phi(V) <= V: all later ones too
    print('k =', k, 'Conjecture 3 for every n:', ok, '| V =', float(V))
