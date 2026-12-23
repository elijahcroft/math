"""Finite-N chain: 2 groups (sizes n,n; N=2n), Erlang-m infectious periods.
QSD by power iteration (forward Euler of the conditioned forward equation); tau = 1/(extinction flux).
usage: python qsd.py beta lam1 m N [seconds] ; checkpoint in qsd_<tag>.npz"""
import numpy as np, sys, time, os, itertools

def group_states(n, m):
    st = [s for s in itertools.product(range(n+1), repeat=m) if sum(s) <= n]
    idx = {s: i for i, s in enumerate(st)}
    return st, idx

def build(n, m):
    st, idx = group_states(n, m)
    G = len(st)
    tot = np.array([sum(s) for s in st])
    inf_src = np.array([i for i, s in enumerate(st) if sum(s) < n])
    inf_dst = np.array([idx[(s[0]+1,)+s[1:]] for s in st if sum(s) < n])
    adv = []  # (src, dst, count) for stage v -> v+1 ; last: recovery
    for v in range(m):
        src = np.array([i for i, s in enumerate(st) if s[v] > 0])
        def tgt(s):
            s = list(s); s[v] -= 1
            if v+1 < m: s[v+1] += 1
            return idx[tuple(s)]
        dst = np.array([tgt(s) for s in st if s[v] > 0])
        cnt = np.array([s[v] for s in st if s[v] > 0], float)
        adv.append((src, dst, cnt))
    return st, idx, G, tot, inf_src, inf_dst, adv

def run(beta, lam, m, N, seconds=50, gamma=1.0, tag=None, tol=1e-12):
    n = N//2
    st, idx, G, tot, isrc, idst, adv = build(n, m)
    lamA, lamB = lam
    Lam = lamA*tot[:, None] + lamB*tot[None, :]            # G x G
    sus = (n-tot).astype(float)
    exitrate = beta/N*Lam*(sus[:, None]+sus[None, :]) + m*gamma*(tot[:, None]+tot[None, :])
    dt = 0.95/exitrate.max()
    tag = tag or f"qsd_b{beta}_l{lamA}_m{m}_N{N}"
    if os.path.exists(tag+'.npz'):
        d = np.load(tag+'.npz'); u = d['u']; tsim = float(d['t']); hist = list(d['hist'])
    else:
        # initial guess: product of multinomials at endemic level
        from math import lgamma
        b = beta; L = 0.5
        for _ in range(500):
            L = 0.5*(lamA*b*L/(b*L+gamma) + lamB*b*L/(b*L+gamma))
        pinf = b*L/(b*L+gamma)
        lw = np.array([lgamma(n+1)-lgamma(n-t+1)-sum(lgamma(x+1) for x in s)+t*np.log(pinf/m)+(n-t)*np.log(1-pinf) for s, t in zip(st, tot)])
        w = np.exp(lw)
        u = w[:, None]*w[None, :]; tsim = 0.0; hist = []
    z = idx[(0,)*m]
    last = tuple([0]*(m-1)+[1]); e1 = idx[last]
    infA = beta/N*Lam[isrc, :]*sus[isrc, None]            # rate for A infection, rows isrc
    infB = beta/N*Lam[:, isrc]*sus[None, isrc]
    t0 = time.time(); it = 0; rho_prev = None
    u[z, z] = 0; u /= u.sum()
    while True:
        d = -exitrate*u
        fl = infA*u[isrc, :]; np.add.at(d, (idst,), fl) if False else None
        d[idst, :] += fl                                   # idst unique -> safe
        fl = infB*u[:, isrc]; d[:, idst] += fl
        for (src, dst, cnt) in adv:
            # dst not unique within a stage map? each src maps to distinct dst (bijection onto image) -> safe
            d[dst, :] += (m*gamma*cnt)[:, None]*u[src, :]
            d[:, dst] += (m*gamma*cnt)[None, :]*u[:, src]
        u += dt*d
        u[z, z] = 0
        it += 1; tsim += dt
        if it % 50 == 0:
            u /= u.sum()
            rho = m*gamma*(u[e1, z]+u[z, e1])
            if it % 500 == 0:
                hist.append((tsim, rho))
            if time.time()-t0 > seconds: break
    u /= u.sum(); rho = m*gamma*(u[e1, z]+u[z, e1])
    hist.append((tsim, rho))
    np.savez(tag+'.npz', u=u, t=tsim, hist=np.array(hist))
    return rho, tsim, hist

if __name__ == '__main__':
    beta = float(sys.argv[1]); l1 = float(sys.argv[2]); m = int(sys.argv[3]); N = int(sys.argv[4])
    sec = float(sys.argv[5]) if len(sys.argv) > 5 else 50
    rho, tsim, hist = run(beta, (l1, 2-l1), m, N, sec)
    h = np.array(hist)
    print(f"beta={beta} l1={l1} m={m} N={N} t={tsim:.2f} rho={rho:.12e} ln tau={-np.log(rho):.9f}  recent ln tau: {[round(-np.log(x),7) for x in h[-4:,1]]}")
