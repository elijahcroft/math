# M/D/1-PS (D=1): scaled moments E (T(x)/x)^k via beta_n(x) series; check monotone in x
from mpmath import mp, mpf, binomial, factorial, floor
mp.dps = 40
def betas(x, rho, K, MM=None):
    x = mpf(x); rho = mpf(rho)
    b = [mpf(1), x/(1-rho)]
    for n in range(2, K+1):
        s = mpf(0); m = 0
        while True:
            I = mpf(0)
            for j in range(0, min(m, int(floor(x)))+1):
                I += (-1)**j * binomial(m, j) * (x-j)**(m+n) / factorial(m+n)
            term = binomial(m+n-2, m) * rho**m * I
            s += term
            m += 1
            if m > 20 and abs(term) < mpf(10)**(-35) * abs(s): break
            if m > 400: break
        b.append(s/(1-rho))
    return b
def moments(x, rho, K):
    b = betas(x, rho, K)
    c = [mpf(1)]
    for k in range(1, K+1):
        c.append(-sum(b[n]*c[k-n] for n in range(1, k+1)))
    # v_k = k! (-1)^k c_k ; scaled
    return [factorial(k)*(-1)**k*c[k]/mpf(x)**k for k in range(K+1)]
if __name__ == "__main__":
    K = 8
    for rho in ['0.3', '0.6', '0.9']:
        prev = None
        print("rho", rho)
        xs = [mpf(i)/8 for i in range(1, 33)]
        for x in xs:
            mo = moments(x, rho, K)
            sc = [mo[k]*(1-mpf(rho))**k for k in range(K+1)]
            flag = ''
            if prev is not None:
                for k in range(2, K+1):
                    if sc[k] > prev[k]*(1+mpf(10)**(-25)): flag += ' UP%d' % k
            print(float(x), ' '.join('%.6f' % float(sc[k]) for k in range(2, K+1)), flag)
            prev = sc
