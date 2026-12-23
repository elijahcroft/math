# Independent check (mpmath, 150 digits) of the allocated service time t(n) of Heuristic I in
# Glazebrook & Punton, "Dynamic policies for uncertain time-critical tasking problems" (Punton PhD thesis 2008), eq. (20).
# Written separately from punton1.py: the bias function is obtained from the Poisson (relative value) equation of the
# birth-death chain by recursion, not from the closed form of Lemma 1; throughput from the stationary distribution.
# Exponential service (r=1): F(t)=1-exp(-nu t).
from mpmath import mp, mpf, exp, binomial, factorial, findroot, diff, nstr
mp.dps = 150
def stat_throughput(mu, lam, th, nu):
    # pi_n proportional to prod_{k=0}^{n-1} lam/(mu+th*k); reward rate mu*gamma in states n>=1
    gam = nu/(nu+th+mu)
    term = mpf(1); tot = mpf(1); n = 0
    while True:
        term *= lam/(mu+th*n); n += 1; tot += term
        if term < mpf(10)**(-140) and n > 5: break
    return mu*gam*(1 - 1/tot), gam
def mustar(lam, th, nu):
    f = lambda m: stat_throughput(m, lam, th, nu)[0]
    # coarse scan then root of derivative
    best = max((f(mpf(10)**(mpf(k)/20)), k) for k in range(-80, 81))
    m0 = mpf(10)**(mpf(best[1])/20)
    return findroot(lambda m: diff(f, m), m0)
def bias(mu, lam, th, nu, N):
    om, gam = stat_throughput(mu, lam, th, nu)
    # Poisson equation: n=0: om = lam*d1 ;  n>=1: om = mu*gam + lam*d_{n+1} - (mu+th*(n-1))*d_n ,  d_n = h(n)-h(n-1)
    d = [None, om/lam]
    for n in range(1, N):
        d.append((om - mu*gam + (mu+th*(n-1))*d[n])/lam)
    h = [mpf(0)]
    for n in range(1, N+1): h.append(h[-1] + d[n])
    return h, om
def make_g(n, lam, th, nu, N=45):
    mu = mustar(lam, th, nu)
    h, om = bias(mu, lam, th, nu, N)
    def g(t):
        q = exp(-th*t); m = lam*(1-q)/th
        s = mpf(0)
        for j in range(n):                       # X ~ Bin(n-1,q)
            pj = binomial(n-1, j)*q**j*(1-q)**(n-1-j)
            for y in range(N-n+1):               # Y ~ Poisson(m), truncated (mass beyond is < 1e-40 here)
                s += pj*exp(-m)*m**y/factorial(y)*h[j+y]
        gam_t = nu/(nu+th)*(1-exp(-(nu+th)*t))   # P(service done by t and task not lost in service)
        return gam_t + s - t*om
    return g, mu, om, h
def tstar(n, lam, th, nu, t0):
    g, mu, om, h = make_g(n, lam, th, nu)
    dg = lambda t: diff(g, t)
    t = findroot(dg, t0)
    # sign scan of g' on a grid: expect + before t, - after (single interior maximum); also compare with g(0)
    grid = [mpf(k)/40 for k in range(1, 401)]
    signs = ''.join('+' if dg(x) > 0 else '-' for x in grid)
    changes = sum(1 for i in range(1, len(signs)) if signs[i] != signs[i-1])
    return t, mu, om, changes, g(t) - g(0), dg
if __name__ == '__main__':
    th = mpf(1); nu = mpf(1)
    print('theta=1, nu=1, r=1.  (A) dependence on n at lambda=1/10')
    res = {}
    for n in (3, 4, 5, 6, 8, 10):
        t, mu, om, ch, gap, dg = tstar(n, mpf(1)/10, th, nu, mpf('0.7'))
        res[n] = (t, dg)
        print(' n=%d t=%s mu*=%s omega=%s sign-changes-of-g\'=%d g(t)-g(0)=%s' % (n, nstr(t, 15), nstr(mu, 12), nstr(om, 12), ch, nstr(gap, 8)))
    tau = mpf('0.686')
    print(' at tau=0.686: g4\'(tau)=%s  g5\'(tau)=%s' % (nstr(res[4][1](tau), 10), nstr(res[5][1](tau), 10)))
    print('(B) dependence on lambda at n=2')
    out = {}
    for lam in ('0.01', '0.02', '0.05', '0.1'):
        t, mu, om, ch, gap, dg = tstar(2, mpf(lam), th, nu, mpf('0.85'))
        out[lam] = dg
        print(' lam=%s t=%s mu*=%s omega=%s sign-changes-of-g\'=%d g(t)-g(0)=%s' % (lam, nstr(t, 15), nstr(mu, 12), nstr(om, 12), ch, nstr(gap, 8)))
    tau = mpf('0.86')
    print(' at tau=0.86: g\'_{lam=0.01}(tau)=%s  g\'_{lam=0.1}(tau)=%s' % (nstr(out['0.01'](tau), 10), nstr(out['0.1'](tau), 10)))
