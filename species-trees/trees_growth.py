# Referee check, item 1, growth orders. Floating point ("seen"); explicit constants from result.md are tested.
import math
LAM = math.log(1.25)
B = lambda w: (1 - math.sqrt(max(0.0, 1 - 4 * w))) / 2
L = lambda z: math.log1p(B(z))
def phi(s):
    w = math.expm1(s)
    if w > 0.25: return None
    return math.log1p(B(w))
K = (math.log(1.5) - LAM) / LAM ** 2
print('K = (phi(Lam)-Lam)/Lam^2 =', K, ' 4 ln(3/2) =', 4 * math.log(1.5))
# check phi(s) <= s + K s^2 and phi(s) >= s + s^2 on [0,Lam], L(z) <= 4 ln(3/2) z, L(z) >= z on [0,1/4]
ok = True
for i in range(1, 20001):
    s = LAM * i / 20000; p = phi(min(s, LAM - 1e-15)); ok &= (p <= s + K * s * s + 1e-12) and (p >= s + s * s - 1e-12)
    z = 0.25 * i / 20000; ok &= (L(z) <= 4 * math.log(1.5) * z + 1e-12) and (L(z) >= z)
print('scalar bounds on grid:', ok)
def root_arg_cat(k, z):          # y_{k-1} = M_{k-1} + c, or None if a child is already singular
    c = L(z); M = c
    for _ in range(k - 2):
        M = phi(M + c)
        if M is None: return None
    return M + c
def root_arg_bal(k, z, memo):
    def m(j):
        if j == 1: return L(z)
        if j in memo: return memo[j]
        a, b = m(j // 2), m(j - j // 2)
        r = None if (a is None or b is None) else phi(a + b)
        memo[j] = r; return r
    a, b = m(k // 2), m(k - k // 2)
    return None if (a is None or b is None) else a + b
def rho(f):
    lo, hi = 0.0, 0.25
    for _ in range(200):
        mid = (lo + hi) / 2; v = f(mid)
        if v is None or v > LAM: hi = mid
        else: lo = mid
    return lo
print('paper Table 2: k=16 caterpillar 174.11, complete binary 87.56; k=8: 59.31, 43.02; k=2: 9.61')
for k in (2, 8, 16):
    print(k, round(1 / rho(lambda z: root_arg_cat(k, z)), 2), round(1 / rho(lambda z: root_arg_bal(k, z, {})), 2))
print(' k   E_cat   E_cat/k^2  lower (k-2)^2/22.1  upper 9.63k^2 |  E_bal   E_bal/k  lower k/ln(5/4)  upper 38.2k')
allok = True
for k in list(range(2, 40)) + [50, 64, 100, 127, 128, 129, 256, 500, 1000, 1024, 3000, 10000]:
    Ec = 1 / rho(lambda z: root_arg_cat(k, z)); Eb = 1 / rho(lambda z: root_arg_bal(k, z, {}))
    okk = ((k - 2) ** 2 / 22.1 <= Ec <= 9.63 * k * k) and (k / LAM <= Eb <= 38.2 * k) and Eb <= Ec + 1e-9 and Ec >= k / LAM
    allok &= okk
    if k in (2, 3, 4, 5, 8, 16, 32, 50, 64, 100, 127, 128, 129, 256, 1000, 1024, 3000, 10000):
        print('%6d %12.3f %8.5f %12.2f %14.1f | %10.3f %8.4f %10.2f %10.1f %s' % (k, Ec, Ec / k / k, (k - 2) ** 2 / 22.1, 9.63 * k * k, Eb, Eb / k, k / LAM, 38.2 * k, okk))
print('all explicit bounds hold on the tested k:', allok, '  4/pi^2 =', 4 / math.pi ** 2)
# arctan step inequality used for the caterpillar lower bound: arctan(u+d(1+u^2)) - arctan(u) >= d/(2(1+Lam)^2) when u*d<=Lam, d^2<=ln(3/2)
import random
random.seed(2); ok = True
for _ in range(200000):
    d = math.sqrt(random.uniform(1e-9, math.log(1.5))); u = random.uniform(0, LAM / d)
    ok &= math.atan(u + d * (1 + u * u)) - math.atan(u) >= d / (2 * (1 + LAM) ** 2) - 1e-15
print('arctan step inequality on 200000 random points:', ok)
