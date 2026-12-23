# Interval-arithmetic proof that the monotonicity conjecture of Glazebrook and Punton (2008) fails.
# Exponential service (r = 1), nu = 1, theta = 1. All statements below are checked with guaranteed enclosures (mpmath.iv).
# With q = e^{-t}: g_n'(t) = q^2 + E[ lam*D(Z+1) - Z*D(Z) ] - omega,   Z = Bin(n-1, q) + Poisson(lam*(1-q)),
# D(m) = b(m) - b(m-1) = (mu/(2+mu) - omega) * S_m / lam,   S_m = sum_{r>=1} prod_{k<r} lam/(mu+m-1+k).
from mpmath import iv, mpf, mp
iv.dps = 40; mp.dps = 40
I = iv.mpf
def lo(x): return mpf(x.a)
def hi(x): return mpf(x.b)
def hull(a, b): return I([a, b])
def S(mu, lam, m=1, K=40):                      # S_m with a guaranteed tail (ratio of terms <= lam/(mu+m-1+K))
    t = I(1); s = I(0)
    for k in range(K): t = t*lam/(mu+m-1+k); s += t
    tail = t*lam/(mu+m-1+K)/(1-lam/(mu+m-1+K))
    return s + hull(0, hi(tail))
def dS(mu, lam, K=40):                          # derivative of S_1 in mu: -sum_r P_r * H_r,  H_r = sum_{k<r} 1/(mu+k)
    t = I(1); s = I(0); H = I(0)
    for k in range(K): t = t*lam/(mu+k); H += 1/(mu+k); s += t*H
    tail = t*(H+1)*lam                          # crude: later terms are below t*(H+j)*lam^j/K^j
    return -(s + hull(0, hi(tail)))
def omega(mu, lam):
    s = S(mu, lam); return mu/(2+mu)*(1-1/(1+s))
def argmax_mu(lam):
    c = max((lo(omega(I(mpf(k)/100), lam)), k) for k in range(5, 300, 5))[0]     # a value that is reached
    a = mpf(int(c*2*10**4))/10**4               # omega <= mu/2, so nothing left of a = 2c (rounded down) can be the maximum
    assert hi(I(a)/2) <= c
    b = mpf(30); assert hi(lam/(2+I(b))/(1-lam/I(b))) < c     # omega <= lam/(2+mu)/(1-lam/mu), decreasing in mu
    keep = [(a, b)]
    for depth in range(40):
        new = []
        for x, y in keep:
            m = (x+y)/2
            for u, v in ((x, m), (m, y)):
                X = hull(u, v)
                if hi(omega(X, lam)) < c: continue
                if v-u < mpf('0.05'):
                    s = S(X, lam); L = 2/(X*(2+X)) + dS(X, lam)/(s*(1+s))         # derivative of log(omega)
                    if lo(L) > 0 or hi(L) < 0: continue
                new.append((u, v))
        keep = new
        if max(v for u, v in keep)-min(u for u, v in keep) < mpf(10)**-8: break
    return hull(min(u for u, v in keep), max(v for u, v in keep))
def make(lam):
    mu = argmax_mu(lam); om = omega(mu, lam)
    D = [None]+[(mu/(2+mu)-om)*S(mu, lam, m)/lam for m in range(1, 45)]
    return mu, om, D
def dg(n, lam, om, D, q, K=20):
    p = [I(1)]
    for _ in range(n-1):                         # binomial law
        p = [(p[j]*(1-q) if j < len(p) else I(0)) + (p[j-1]*q if j else I(0)) for j in range(len(p)+1)]
    m = lam*(1-q); s = I(0); w = iv.exp(-m)
    f = [lam*D[z+1]-(z*D[z] if z else 0) for z in range(n+K)]
    for y in range(K):
        for j, pj in enumerate(p): s += pj*w*f[j+y]
        w = w*m/(y+1)
    # tail Y >= K: |f(z)| <= (lam + z)*D(1), and sum_{y>=K} (lam+n-1+y) m^y/y! <= (n+K)*2*m^K/K! for m <= 1/2
    tail = (n+K)*2*D[1]*I(1)*(hi(m)**K if hi(m) > 0 else 0)/iv.factorial(K)
    return q*q + s - om + hull(-hi(tail), hi(tail))
def sign_on(n, lam, om, D, qa, qb, want):        # proves that g_n' has the sign `want` for all q in [qa, qb]
    todo = [(qa, qb)]; pieces = 0
    while todo:
        a, b = todo.pop(); v = dg(n, lam, om, D, hull(a, b)); pieces += 1
        if (want > 0 and lo(v) > 0) or (want < 0 and hi(v) < 0): continue
        assert b-a > mpf(10)**-7, ('undecided', a, b, v)
        todo += [(a, (a+b)/2), ((a+b)/2, b)]
    return pieces
def below(n, lam, om, D, tau):                   # largest maximiser < tau:  g' < 0 on [tau, infinity)
    return sign_on(n, lam, om, D, mpf(0), hi(iv.exp(-I(tau))), -1)
def above(n, lam, om, D, tau):                   # every maximiser > tau:    g' > 0 on [0, tau]
    return sign_on(n, lam, om, D, lo(iv.exp(-I(tau))), mpf(1), +1)
if __name__ == '__main__':
    lam = I(1)/10; mu, om, D = make(lam)
    print('lambda=0.1  mu* in', mu, ' omega* in', om)
    print('(a) t(4) < 0.73 < t(10):', below(4, lam, om, D, '0.73'), above(10, lam, om, D, '0.73'), 'pieces, proved')
    print('    t(4) < 0.686 < t(5):', below(4, lam, om, D, '0.686'), above(5, lam, om, D, '0.686'), 'pieces, proved')
    print('    t(2) > 0.86 at lambda=0.1:', above(2, lam, om, D, '0.86'), 'pieces, proved')
    lam = I(1)/100; mu, om, D = make(lam)
    print('lambda=0.01 mu* in', mu, ' omega* in', om)
    print('(b) t(2) < 0.86 at lambda=0.01:', below(2, lam, om, D, '0.86'), 'pieces, proved')
