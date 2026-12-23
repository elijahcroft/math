"""WKB / large-deviation action for multi-group SIS with Erlang-m infectious periods.
State z = (x[i,s], p[i,s]) flattened (i group, s stage). Heteroclinic BVP by Hermite-Simpson collocation + Newton."""
import numpy as np, sys

class Model:
    def __init__(s, beta, gamma, f, lam, m):
        s.beta, s.gamma, s.f, s.lam, s.m = beta, gamma, np.array(f, float), np.array(lam, float), m
        s.k = len(f); s.n = s.k*m
    def split(s, z):
        k, m = s.k, s.m
        x = z[..., :s.n].reshape(z.shape[:-1]+(k, m)); p = z[..., s.n:].reshape(z.shape[:-1]+(k, m))
        return x, p
    def H(s, z):
        x, p = s.split(z); b, g, m = s.beta, s.gamma, s.m
        y = x.sum(-1); sus = s.f-y; L = (s.lam*y).sum(-1)
        q = np.exp(p); qn = np.concatenate([q[..., 1:], np.ones_like(q[..., :1])], -1)
        return b*L*(sus*(q[..., 0]-1)).sum(-1) + m*g*(x*(qn/q-1)).sum((-1, -2))
    def F(s, z):
        x, p = s.split(z); b, g, m = s.beta, s.gamma, s.m
        y = x.sum(-1); sus = s.f-y; L = (s.lam*y).sum(-1)[..., None]
        q = np.exp(p); qn = np.concatenate([q[..., 1:], np.ones_like(q[..., :1])], -1)
        out = m*g*x*qn/q                      # flow out of stage s
        inn = np.concatenate([(b*L*sus*q[..., 0])[..., None], out[..., :-1]], -1)
        dx = inn-out
        G = (sus*(q[..., 0]-1)).sum(-1)[..., None, None]
        dp = -(b*s.lam[:, None]*G - b*L[..., None]*(q[..., :1]-1) + m*g*(qn/q-1))
        return np.concatenate([dx.reshape(z.shape[:-1]+(s.n,)), dp.reshape(z.shape[:-1]+(s.n,))], -1)
    def gradH(s, z, e=1e-6):
        out = np.zeros_like(z)
        for j in range(2*s.n):
            d = np.zeros(2*s.n); d[j] = e
            out[..., j] = (s.H(z+d)-s.H(z-d))/(2*e)
        return out
    def Fx(s, z, mu):
        return s.F(z) + (mu*s.gradH(z) if mu != 0 else 0)
    def DF(s, z, mu, e=1e-6):
        J = np.zeros(z.shape+(2*s.n,))
        for j in range(2*s.n):
            d = np.zeros(2*s.n); d[j] = e
            J[..., j] = (s.Fx(z+d, mu)-s.Fx(z-d, mu))/(2*e)
        return J
    def endemic(s):
        b, g = s.beta, s.gamma
        L = 0.5
        for _ in range(200):
            fn = (s.lam*s.f*b*L/(b*L+g)).sum()-L
            d = (s.lam*s.f*b*g/(b*L+g)**2).sum()-1
            L -= fn/d
        y = s.f*b*L/(b*L+g)
        return np.repeat(y/s.m, s.m)
    def Dm(s):
        b, g, m = s.beta, s.gamma, s.m
        D = 10.0*b
        for _ in range(500):
            fn = (s.f*(1-(1+s.lam*D/m)**(-m))).sum()-g*D/b
            d = (s.f*s.lam*(1+s.lam*D/m)**(-m-1)).sum()-g/b
            D -= fn/d
        return D
    def pstar(s):
        D = s.Dm(); m = s.m
        return np.array([[-(m-st)*np.log(1+l*D/m) for st in range(m)] for l in s.lam]).ravel()
    def A_clancy(s):
        b, g = s.beta, s.gamma
        lo, hi = 0.0, 1e6
        for _ in range(300):
            D = 0.5*(lo+hi)
            if (s.f*s.lam/(1+s.lam*D)).sum() > g/b: lo = D
            else: hi = D
        return (s.f*np.log(1+s.lam*D)).sum()-g*D/b, D
    def guess(s, t):
        """initial guess from the exact m=1 extinction path (invariant manifold p_i=-ln(1+lam_i*theta))"""
        b, g = s.beta, s.gamma
        m1 = Model(b, g, s.f, s.lam, 1)
        y = m1.endemic().copy(); th = 1e-9
        A1, D1 = s.A_clancy()
        dt = 1e-3; ts = [0.0]; ys = [y.copy()]; ths = [th]
        def rhs(u):
            y, th = u[:-1], u[-1]
            L = (s.lam*y).sum()
            return np.append(b*L*(s.f-y)/(1+s.lam*th)-g*y*(1+s.lam*th), b*L*th)
        u = np.append(y, th); tt = 0.0
        while u[:-1].sum() > 1e-10 and tt < 500:
            k1 = rhs(u); k2 = rhs(u+dt/2*k1); k3 = rhs(u+dt/2*k2); k4 = rhs(u+dt*k3)
            u = u+dt/6*(k1+2*k2+2*k3+k4); tt += dt
            ts.append(tt); ys.append(u[:-1].copy()); ths.append(u[-1])
        ts = np.array(ts); ys = np.array(ys); ths = np.array(ths)
        ytot = ys.sum(1); i0 = np.argmin(abs(ytot-0.5*ytot[0])); ts -= ts[i0]
        Dm = s.Dm(); m = s.m
        z = np.zeros((len(t), 2*s.n))
        for i in range(s.k):
            yi = np.interp(t, ts, ys[:, i]); thi = np.interp(t, ts, ths)*Dm/D1
            for st in range(m):
                z[:, i*m+st] = yi/m
                z[:, s.n+i*m+st] = -(m-st)*np.log(1+s.lam[i]*thi/m)
        return z, (ts, ys, ths)

def complement(V):
    """orthonormal basis of orthogonal complement of span(V columns)"""
    U, sv, _ = np.linalg.svd(V, full_matrices=True)
    return U[:, V.shape[1]:]

def inv_subspace(J, sign):
    w, v = np.linalg.eig(J)
    idx = [i for i in range(len(w)) if sign*w[i].real > 0]
    B = []
    for i in idx:
        B.append(v[:, i].real)
        if abs(w[i].imag) > 1e-12: B.append(v[:, i].imag)
    B = np.array(B).T
    U, sv, _ = np.linalg.svd(B, full_matrices=False)
    r = (sv > 1e-9*sv[0]).sum()
    return U[:, :r], w

def solve(mod, T=20.0, M=300, z0=None, t0=None, verbose=True, rate=None, tol=1e-11, shift=0.0):
    n2 = 2*mod.n
    xs = mod.endemic(); ps = mod.pstar()
    zL = np.concatenate([xs, np.zeros(mod.n)]); zR = np.concatenate([np.zeros(mod.n), ps])
    EuL, wL = inv_subspace(mod.DF(zL, 0.0), +1)
    EsR, wR = inv_subspace(mod.DF(zR, 0.0), -1)
    assert EuL.shape[1] == mod.n and EsR.shape[1] == mod.n, (wL, wR)
    NL = complement(EuL).T; NR = complement(EsR).T
    t = np.linspace(-T, T, M+1); h = t[1]-t[0]
    if z0 is None:
        z = mod.guess(t)[0]
    else:
        z = np.array([np.interp(t, t0, z0[:, j]) for j in range(n2)]).T
    mu = 0.0
    xtot0 = 0.5*xs.sum(); kmid = M//2
    def resid(z, mu):
        f = mod.Fx(z, mu)
        zm = 0.5*(z[:-1]+z[1:]) + h/8*(f[:-1]-f[1:])
        fm = mod.Fx(zm, mu)
        R = z[1:]-z[:-1]-h/6*(f[:-1]+4*fm+f[1:])
        return np.concatenate([NL@(z[0]-zL), R.ravel(), NR@(z[-1]-zR), [z[kmid, :mod.n].sum()-xtot0]]), zm
    nun = n2*(M+1)+1
    for it in range(60):
        R, zm = resid(z, mu)
        nrm = np.abs(R).max()
        if verbose: print('it', it, 'res', nrm, 'mu', mu, flush=True)
        if nrm < tol: break
        A = mod.DF(z, mu); Am = mod.DF(zm, mu)
        Jm = np.zeros((nun, nun))
        I = np.eye(n2)
        Jm[:mod.n, :n2] = NL
        for k in range(M):
            r0 = mod.n+k*n2
            dzm_k = 0.5*I + h/8*A[k]; dzm_k1 = 0.5*I - h/8*A[k+1]
            Jm[r0:r0+n2, k*n2:(k+1)*n2] = -I - h/6*(A[k]+4*Am[k]@dzm_k)
            Jm[r0:r0+n2, (k+1)*n2:(k+2)*n2] = I - h/6*(A[k+1]+4*Am[k]@dzm_k1)
        r0 = mod.n+M*n2
        Jm[r0:r0+mod.n, M*n2:(M+1)*n2] = NR
        Jm[-1, kmid*n2:kmid*n2+mod.n] = 1
        e = 1e-6
        Jm[:, -1] = (resid(z, mu+e)[0]-resid(z, mu-e)[0])/(2*e)
        d = np.linalg.solve(Jm, -R)
        dz = d[:-1].reshape(M+1, n2); dmu = d[-1]
        a = 1.0
        while a > 1e-4:
            zn = z+a*dz
            if np.all(np.isfinite(zn)) and np.abs(zn[:, mod.n:]).max() < 50:
                Rn = resid(zn, mu+a*dmu)[0]
                if np.all(np.isfinite(Rn)) and np.abs(Rn).max() < (1-0.1*a)*nrm+1e-13: break
            a /= 2
        z = z+a*dz; mu += a*dmu
    # action
    f = mod.F(z); zm = 0.5*(z[:-1]+z[1:]) + h/8*(f[:-1]-f[1:]); fm = mod.F(zm)
    n = mod.n
    g1 = lambda zz, ff: (zz[:, n:]*ff[:, :n]).sum(1)
    g2 = lambda zz, ff: -(zz[:, :n]*ff[:, n:]).sum(1)
    S1 = (h/6*(g1(z, f)[:-1]+4*g1(zm, fm)+g1(z, f)[1:])).sum()
    S2 = (h/6*(g2(z, f)[:-1]+4*g2(zm, fm)+g2(z, f)[1:])).sum()
    Hmax = np.abs(mod.H(z)).max()
    return dict(t=t, z=z, mu=mu, S1=S1, S2=S2, res=nrm, Hmax=Hmax, endL=np.abs(z[0]-zL).max(), endR=np.abs(z[-1]-zR).max(), wL=wL, wR=wR)

if __name__ == '__main__':
    beta = float(sys.argv[1]); l1 = float(sys.argv[2]); m = int(sys.argv[3])
    T = float(sys.argv[4]) if len(sys.argv) > 4 else 20; M = int(sys.argv[5]) if len(sys.argv) > 5 else 300
    mod = Model(beta, 1.0, [0.5, 0.5], [l1, 2-l1], m)
    A, D = mod.A_clancy()
    print('Clancy A =', repr(A), 'D =', D, ' Dm =', mod.Dm())
    r = solve(mod, T=T, M=M)
    print('S1', repr(r['S1']), 'S2', repr(r['S2']), 'mu', r['mu'], 'res', r['res'], 'Hmax', r['Hmax'], 'ends', r['endL'], r['endR'])
    print('S - A =', r['S1']-A)
    print('eig L', np.sort(r['wL'].real), 'eig R', np.sort(r['wR'].real))
    np.save(f'path_b{beta}_l{l1}_m{m}.npy', np.column_stack([r['t'], r['z']]))
