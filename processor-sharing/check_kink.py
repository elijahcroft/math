# M/M/1, rho=0.8: stop-loss at c=1.1 with the atom at T=x removed analytically (atom mass (1-rho)e^{-lam x})
from mpmath import mp, mpf, invertlaplace, exp
from check_cx import cmt
mp.dps = 60
rho = mpf('0.8')
for x in (mpf('0.5'), mpf('0.9'), mpf('1.0'), mpf('1.1'), mpf('1.5')):
    m = x/(1-rho); a0 = (1-rho)*exp(-rho*x); c = mpf('1.1')*x
    # continuous part, shifted to start at 0: S = T - x on {T > x}
    F = lambda s: ((cmt(s, x, rho) - a0*exp(-s*x))*exp(s*x) - (1-a0) + s*(m - x))/s**2
    r = [invertlaplace(F, c - x, method='talbot', degree=d) for d in (60, 120)]
    print(x, [str(v/x)[:14] for v in r])
