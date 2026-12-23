# Referee check, item 2 (Colson et al. Conj. 3.17): the algebra of steps 1-2, exact rationals. Independent of the finder's tum_alg.py.
# Variables: q=-p/n, s=1-n.  q' = q^2 - c q + s(1-m),  n' = -q n,  m' = (kappa/c) m (1-m) n.
# r = sqrt(1-m)/c is chosen rational, so m = 1 - c^2 r^2 is rational; j = kappa m/(2 c^2).
from fractions import Fraction as F
import random
random.seed(7)
def rnd(lo, hi, den=997):
    return lo + (hi - lo) * F(random.randint(1, den - 1), den)
cnt = 0; id_fail = 0; sign_fail = 0; step1_fail = 0; inv_fail = 0; worst = None
for it in range(300000):
    c = rnd(F(1, 50), F(2))                      # 0 < c < 2
    r = rnd(F(1, 2), 1 / c)                      # 1/2 < r < 1/c  <=>  0 < m < m_c
    if random.random() < 0.05: r = F(1, 2)       # m = m_c
    m = 1 - c * c * r * r
    j = rnd(F(0), F(1, 3))
    if random.random() < 0.1: j = F(1, 3)        # extreme allowed value
    if m == 0: continue
    kappa = 2 * c * c * j / m
    n = rnd(F(0), F(1)); s = 1 - n
    n0 = (2 * r - 1) / (2 * r - j)
    # derivatives of r and j along the flow, from the definitions
    mp = kappa / c * m * (1 - m) * n
    rp = -mp / (2 * c * c * r)                   # d/dy sqrt(1-m)/c
    jp = kappa * mp / (2 * c * c)
    # claimed closed forms
    if rp != -c * j * r * n: id_fail += 1
    # (i) on G = 0, i.e. q = c r s
    q = c * r * s
    qp = q * q - c * q + s * (1 - m)
    Gp = qp / c - rp * s - r * (q * n)
    if Gp != -c * r * s * (2 * r - j) * (n - n0): id_fail += 1
    # (ii) on h = 0 (n = n0) with G >= 0, i.e. q = c r s (1+e), e >= 0
    if 0 < n0 < 1:
        nn = n0; ss = 1 - nn; e = rnd(F(0), F(3)) if random.random() < 0.7 else F(0)
        qq = c * r * ss * (1 + e)
        mp2 = kappa / c * m * (1 - m) * nn; rp2 = -mp2 / (2 * c * c * r); jp2 = kappa * mp2 / (2 * c * c)
        dn0_dr = 2 * (1 - j) / (2 * r - j) ** 2
        dn0_dj = (2 * r - 1) / (2 * r - j) ** 2
        hp = -qq * nn - dn0_dr * rp2 - dn0_dj * jp2
        bound = -c * nn * r * (1 - j) * (2 * r - 3 * j) / (2 * r - j) ** 2
        if hp > bound: id_fail += 1
        if not hp < 0:
            sign_fail += 1; worst = (c, r, j)
    # (iii) the finder's step 1: on q = (c/2) s, derivative of q-(c/2)s
    mm = rnd(F(0), F(1)); q1 = c / 2 * s
    d1 = q1 * q1 - c * q1 + s * (1 - mm) - c / 2 * q1 * n
    if d1 != s * ((1 - mm) - c * c / 4 - c * c / 2 * n): id_fail += 1
    if mm >= 1 - c * c / 4 and not d1 < 0: step1_fail += 1
    # (iv) forward invariance of U: at q = c/2, m > m_c, 0<n<1: q' < 0
    if mm > 1 - c * c / 4:
        if not (c * c / 4 - c * c / 2 + (1 - n) * (1 - mm) < 0): inv_fail += 1
    cnt += 1
print('cases', cnt, '| identity failures', id_fail, "| sign failures of h' at h=0,G>=0", sign_fail, '| step-1 sign failures', step1_fail, '| invariance failures', inv_fail, worst)
# corner r = 1/2, j = 1/3: n0 = 0 and the bracket vanishes
r, j = F(1, 2), F(1, 3)
print('corner: n0 =', (2 * r - 1) / (2 * r - j), ' bracket (1-j)(2r-3j)/(2r-j)^2 =', (1 - j) * (2 * r - 3 * j) / (2 * r - j) ** 2)
# j > 1/3 really breaks the sign (so 8/3 is what this argument gives): r=1/2+tiny, j slightly above 1/3
r, j = F(1, 2) + F(1, 1000), F(1, 3) + F(1, 100)
print('j>1/3 example bracket =', float((1 - j) * (2 * r - 3 * j) / (2 * r - j) ** 2))
# lambda_2 < 1 for all c>0:  (-c+sqrt(c^2+4))/2 < 1  <=>  c^2+4 < (c+2)^2  <=>  0 < 4c
