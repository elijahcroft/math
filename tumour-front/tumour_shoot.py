# Referee check, item 2, numerics ("seen", floating point RK4). Independent shooting in (s,q,m), s=1-n, q=-p/n.
# For each (c,kappa): bisect alpha between "q blows up" (n reaches 0, T finite) and "enters U={m>m_c, q<c/2}" (T infinite),
# then report mu = m_infinity just above alpha_0, to be compared with m_c = 1-c^2/4.
import math, sys
def run(c, kappa, alpha, ymax=400.0, dy=0.01, eps=1e-7, track=False):
    lam2 = (-c + math.sqrt(c * c + 4)) / 2; lam3 = kappa / c; mc = 1 - c * c / 4
    s = eps; q = lam2 * eps; m = alpha * eps ** (lam3 / lam2)
    if m >= 1: return ('big', 1.0, None)
    def f(s, q, m):
        return (q * (1 - s), q * q - c * q + s * (1 - m), kappa / c * m * (1 - m) * (1 - s))
    y = 0.0; inU = False; minG = 1e9; minh = 1e9; y1seen = False
    while y < ymax:
        if track and m <= mc:
            r = math.sqrt(1 - m) / c; j = kappa * m / (2 * c * c)
            minG = min(minG, q / c - r * s); minh = min(minh, (1 - s) - (2 * r - 1) / (2 * r - j))
        k1 = f(s, q, m)
        k2 = f(s + dy / 2 * k1[0], q + dy / 2 * k1[1], m + dy / 2 * k1[2])
        k3 = f(s + dy / 2 * k2[0], q + dy / 2 * k2[1], m + dy / 2 * k2[2])
        k4 = f(s + dy * k3[0], q + dy * k3[1], m + dy * k3[2])
        s += dy / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]); q += dy / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1]); m += dy / 6 * (k1[2] + 2 * k2[2] + 2 * k3[2] + k4[2])
        y += dy
        if q > 40: return ('below', m, (minG, minh))
        if m > mc and q < c / 2: inU = True
        if (1 - s) < 1e-12:
            # n is below rounding level: m is frozen and q' = q^2 - c q + (1-m) decides exactly
            if m < mc: return ('below', m, (minG, minh))
            qplus = (c + math.sqrt(c * c - 4 * (1 - m))) / 2
            return ('above' if q <= qplus else 'below', m, (minG, minh))
    return ('undecided', m, (minG, minh))
def mu(c, kappa):
    lo, hi = 0.0, 1.0
    while run(c, kappa, hi)[0] == 'below': hi *= 4
    lo = hi / 4 if hi > 1 else 0.0
    for _ in range(34):
        mid = (lo + hi) / 2
        st = run(c, kappa, mid)[0]
        if st == 'below': lo = mid
        else: hi = mid
    st, m, _ = run(c, kappa, hi)
    return hi, m, st
if __name__ == '__main__':
    c = float(sys.argv[1]); mc = 1 - c * c / 4
    print('c = %g, m_c = %.6f, kappa*(m_c) = %.5f, (8/3)kappa* = %.5f' % (c, mc, (1 - mc) / mc, 8 / 3 * (1 - mc) / mc))
    prev = -1
    for kr in [float(x) for x in sys.argv[2:]]:
        kappa = kr * (1 - mc) / mc
        a0, m, st = mu(c, kappa)
        print('  kappa/kappa* = %-6g kappa = %-9.5f alpha0 ~ %-12.6g mu = %.6f  mu - m_c = %+.2e  [%s]  monotone in kappa: %s' % (kr, kappa, a0, m, m - mc, st, m >= prev - 2e-4))
        prev = m
