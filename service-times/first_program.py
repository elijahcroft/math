# Glazebrook & Punton (NRL 2008; Punton PhD Edinburgh 2008): Heuristic I allocated service time
# t(n; lam, theta, r, nu) = largest argmax_t { gamma(t) + E b(X+Y, mu*) - t*omega(mu*) }.
# Conjecture: t decreasing in n, lam, theta, nu; increasing in r.   Float exploration.
import numpy as np, math
from math import exp, lgamma, log
KMAX = 600
def S_from(mu, lam, th, start=0.0):
    # sum_{r>=1} prod_{k=0}^{r-1} lam/(mu+start+th*k)
    k = np.arange(KMAX)
    return np.exp(np.cumsum(np.log(lam) - np.log(mu + start + th*k))).sum()
def gam_markov(mu, th, r, nu): return (nu/(nu+th+mu))**r
def omega(mu, lam, th, r, nu):
    S = S_from(mu, lam, th)
    return mu*gam_markov(mu, th, r, nu)*S/(1+S)
def mustar(lam, th, r, nu):
    # golden-section on log mu after coarse grid
    g = np.exp(np.linspace(log(1e-4), log(1e4), 400))
    v = [omega(m, lam, th, r, nu) for m in g]
    j = int(np.argmax(v)); lo = g[max(j-1,0)]; hi = g[min(j+1,len(g)-1)]
    for _ in range(80):
        a = lo + (hi-lo)*0.382; b = lo + (hi-lo)*0.618
        if omega(a, lam, th, r, nu) > omega(b, lam, th, r, nu): hi = b
        else: lo = a
    return 0.5*(lo+hi), j in (0, len(g)-1)
def gamma_t(t, th, r, nu):
    # integer r: (nu/(nu+th))^r * P(r,(nu+th)t)
    x = (nu+th)*t
    s = sum(x**j/math.factorial(j) for j in range(r))
    return (nu/(nu+th))**r * (1 - np.exp(-x)*s)
def tn(n, lam, th, r, nu, NB=120, tmax=None, grid=4000):
    mu, edge = mustar(lam, th, r, nu)
    om = omega(mu, lam, th, r, nu)
    D = np.array([S_from(mu, lam, th, start=th*(m-1))/lam for m in range(1, NB+1)])
    b = np.concatenate([[0.0], (mu*gam_markov(mu, th, r, nu) - om)*np.cumsum(D)])   # b[0..NB]
    if tmax is None: tmax = 40*(r/nu + 1/th + 1/lam)
    ts = np.concatenate([[0.0], np.exp(np.linspace(log(1e-5), log(tmax), grid))])
    def g(tt):
        tt = np.atleast_1d(tt)
        q = np.exp(-th*tt)                      # survival prob of a waiting task
        mY = lam*(1-q)/th
        # pmf of X ~ Bin(n-1,q), Y ~ Poisson(mY), convolve, dot with b
        out = np.empty(len(tt))
        ks = np.arange(NB+1)
        lf = np.array([lgamma(k+1) for k in ks])
        for a,(qq,mm) in enumerate(zip(q,mY)):
            pY = np.exp(-mm + ks*np.log(mm) - lf) if mm>0 else (ks==0).astype(float)
            pX = np.array([math.comb(n-1,j)*qq**j*(1-qq)**(n-1-j) for j in range(n)])
            pZ = np.convolve(pX, pY)[:NB+1]
            out[a] = pZ @ b
        return gamma_t(tt, th, r, nu) + out - tt*om
    v = g(ts)
    j = len(v)-1-int(np.argmax(v[::-1]))        # largest maximiser on grid
    lo, hi = ts[max(j-1,0)], ts[min(j+1,len(ts)-1)]
    for _ in range(60):
        a = lo + (hi-lo)*0.382; c = lo + (hi-lo)*0.618
        if g(a)[0] > g(c)[0]: hi = c
        else: lo = a
    return 0.5*(lo+hi), mu, om, v.max()
if __name__ == '__main__':
    # reproduce part of Table 1: r=1 row n=1: (lam,nu)=(0.25,0.3), theta=.1,.2,.3 -> 4.73 3.85 3.32 ?
    for r in (1,2):
        for (lam,nu) in ((0.25,0.3),(0.9,0.3),(0.9,0.8)):
            for th in (0.1,0.2,0.3):
                print(r, lam, nu, th, [round(tn(n, lam, th, r, nu)[0],2) for n in (1,2,3,10)])
