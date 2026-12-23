# Direct numerical check of S1 and S2 at the level of stop-loss transforms E(T/x - c)^+,
# independent of the proof: uses only the classical LST (thesis (2.1)-(2.3), (4.6)) and Laplace inversion.
from mpmath import mp, mpf, mpc, binomial, factorial, floor, invertlaplace, exp, sqrt
mp.dps = 30
def gammas_det(x, rho_i, rho, K):
    """gamma_n(x, rho_i)/n! for sizes D=1, n=0..K (thesis (4.6)); rho_i=rho gives alpha_n/n!."""
    x = mpf(x); out = [mpf(1), x/(1-rho)]
    fx = int(floor(x))
    for n in range(2, K+1):
        s = mpf(0)
        for m in range(0, 400):
            I = mpf(0)
            for j in range(0, min(m, fx)+1):
                I += (-1)**j*binomial(m, j)*(x-j)**(m+n)/factorial(m+n)
            term = binomial(m+n-2, m)*rho_i**m*I
            s += term
            if m > 5 and abs(term) < mpf(10)**(-40): break
        out.append(s/(1-rho))
    return out
def gammas_exp(x, rho_i, rho, K, mu=1):
    """same for exponential(mu) sizes: B_m = Erlang(m,mu); E((x-S_m)^+)^n/n! by series."""
    x = mpf(x); out = [mpf(1), x/(1-rho)]
    # E((x-S_m)^+)^n/n! = sum_{i>=0} (-mu)^i C(m+i-1,i) x^{m+n+i} mu^m/(m+n+i)!   (LT: (mu/(mu+s))^m / s^{n+1})
    for n in range(2, K+1):
        s = mpf(0)
        for m in range(0, 300):
            I = mpf(0)
            for i in range(0, 400):
                t = (-mu)**i*binomial(m+i-1, i)*x**(m+n+i)*mu**m/factorial(m+n+i) if m > 0 else (x**n/factorial(n) if i == 0 else 0)
                I += t
                if i > 3 and abs(t) < mpf(10)**(-45): break
            term = binomial(m+n-2, m)*rho_i**m*I
            s += term
            if m > 5 and abs(term) < mpf(10)**(-40): break
        out.append(s/(1-rho))
    return out
def stoploss(g, x, rho, c):
    """E (T - c)^+ where 1/LST(s) = sum g[n] s^n ; mean = x/(1-rho)"""
    m = mpf(x)/(1-rho)
    def F(s):
        d = sum(g[n]*s**n for n in range(len(g)))
        return (1/d - 1 + s*m)/s**2
    return invertlaplace(F, c, method='talbot', degree=40)
def cmt(s, x, lam, mu=1):
    rho = mpf(lam)/mu
    r = ((lam+mu+s) - sqrt((lam+mu+s)**2 - 4*lam*mu))/(2*lam)
    return (1-rho)*(1-rho*r**2)*exp(-(lam*(1-r)+s)*x)/((1-rho*r)**2 - rho*(1-r)**2*exp(-(1-rho*r**2)*x*mu/r))
if __name__ == "__main__":
    import sys
    K = 90
    which = sys.argv[1]
    cs = [mpf(k)/10 for k in (11, 13, 16, 20, 25, 32, 40, 55)]
    if which == 'S1':
        for name, G in (('D=1', gammas_det), ('exp(1)', gammas_exp)):
            for rho in (mpf('0.5'), mpf('0.8')):
                xs = [mpf(v) for v in ('0.5', '0.9', '1', '1.1', '1.5', '2', '2.3', '3')]
                tab = []
                for x in xs:
                    g = G(x, rho, rho, K)
                    tab.append([stoploss(g, x, rho, c*x)/x for c in cs])
                print(name, 'rho', rho, ' rows x=', [float(v) for v in xs], ' cols c=', [float(c) for c in cs])
                bad = 0
                for i, row in enumerate(tab):
                    print('  ', ' '.join('%.8f' % float(v) for v in row))
                    if i > 0:
                        bad += sum(1 for a, b in zip(tab[i-1], row) if b > a + mpf(10)**(-12))
                print('   violations of monotone decrease in x:', bad)
        # cross-check series against Coffman-Muntz-Trotter closed form for M/M/1
        x = mpf('1.5'); rho = mpf('0.5'); g = gammas_exp(x, rho, rho, K)
        for s in (mpf('0.7'), mpf(3)):
            print('M/M/1 LST check', s, 1/sum(g[n]*s**n for n in range(len(g))), cmt(s, x, rho))
    if which == 'S2':
        for name, G in (('D=1', gammas_det), ('exp(1)', gammas_exp)):
            for rho in (mpf('0.5'), mpf('0.8')):
                for x in (mpf('0.7'), mpf('2')):
                    ris = [rho*mpf(k)/4 for k in range(4, -1, -1)]   # rho_i from rho down to 0
                    tab = []
                    for ri in ris:
                        g = G(x, ri, rho, K)
                        tab.append([stoploss(g, x, rho, c*x)/x for c in cs])
                    print(name, 'rho', rho, 'x', x, ' rows rho_i=', [float(v) for v in ris])
                    bad = 0
                    for i, row in enumerate(tab):
                        print('  ', ' '.join('%.8f' % float(v) for v in row))
                        if i > 0:
                            bad += sum(1 for a, b in zip(tab[i-1], row) if b < a - mpf(10)**(-12))
                    # last row must be x(N+1): E (N+1-c)^+
                    ex = [sum((1-rho)*rho**n*max(n+1-c, 0) for n in range(0, 400)) for c in cs]
                    print('   exact x(N+1):', ' '.join('%.8f' % float(v) for v in ex))
                    print('   violations of monotone increase as rho_i decreases:', bad)
