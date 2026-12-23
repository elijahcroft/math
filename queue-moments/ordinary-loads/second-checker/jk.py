"""exact J_k = int_0^inf g(x)^k dx, g(x) = E(S-x)^+ , for the n = 4 pairs (light-traffic constants)"""
from fractions import Fraction as Fr
from pairs import RAW
def J(d, k):
    pts = sorted(set([0] + list(d.keys())))
    tot = Fr(0)
    for a, b in zip(pts, pts[1:]):
        # g linear on [a,b]: g(x) = A - G x with G = P(S > a), A = sum_{s>a} p s
        G = sum(p for s, p in d.items() if s > a); A = sum(p * s for s, p in d.items() if s > a)
        # integral of (A - G x)^k over [a,b]
        f = lambda x: -(A - G * x) ** (k + 1) / ((k + 1) * G)
        tot += f(Fr(b)) - f(Fr(a))
    return tot
for name in ('4s', '4low', '4low2', '4mid'):
    n, a, b = RAW[name]
    print(name, ' '.join('J_%d(F)/J_%d(D*) - 1 = %+.5f' % (k, k, float(J(a, k) / J(b, k) - 1)) for k in (2, 3, 4)))
