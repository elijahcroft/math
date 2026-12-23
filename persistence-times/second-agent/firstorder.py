"""First-order test at infectivities (eps, 2-eps), equal groups, gamma=1.
At eps=0 group b is a homogeneous Erlang-m SIS (explicit extinction path = stage-reversed time reversal of the
deterministic growth curve), group a is slaved with p_a=0.  dS/deps|0 = -y_b*/2 + (1/2) int y_a d(-ln y_b).
Clancy's formula gives dA/deps|0 = D/2 - D/(2(1+2D)), D=(beta-1)/2, i.e. it needs  int y_a d(-ln y_b) = (beta-1)/2."""
import numpy as np, sys
def J(beta, m, dt=5e-4, T=None):
    # reversed-time integration: go along the deterministic growth curve of group b FORWARD (u = -t),
    # group b in reversed stage order is just the deterministic Erlang SIS;   y_a must be integrated along the
    # extinction direction, so first store y_b(u) on the growth curve, then integrate y_a in t = -u.
    f = 0.5
    def rb(x):
        y = x.sum(); d = np.empty(m)
        d[0] = 2*beta*y*(f-y) - m*x[0]
        d[1:] = m*(x[:-1]-x[1:])
        return d
    x = np.full(m, 1e-18/m); us = []; ys = []; u = 0.0
    ystar = f*(1-1/beta)
    while True:
        k1 = rb(x); k2 = rb(x+dt/2*k1); k3 = rb(x+dt/2*k2); k4 = rb(x+dt*k3)
        x = x+dt/6*(k1+2*k2+2*k3+k4); u += dt
        ys.append(x.sum())
        if abs(x.sum()-ystar) < 1e-13 and abs(rb(x)).max() < 1e-13 or u > 400: break
    yb = np.array(ys)[::-1]            # y_b along extinction path, from ~y* down to ~0
    n = len(yb)
    # group a: Erlang-m forced by Lambda = 2*y_b ; start at equilibrium (same y*)
    xa = np.full(m, ystar/m)
    def ra(x, ybv):
        d = np.empty(m)
        d[0] = 2*beta*ybv*(f-x.sum()) - m*x[0]
        d[1:] = m*(x[:-1]-x[1:])
        return d
    lnb = -np.log(yb); integ = 0.0
    ya_prev = xa.sum()
    for i in range(n-1):
        ymid = 0.5*(yb[i]+yb[i+1])
        k1 = ra(xa, yb[i]); k2 = ra(xa+dt/2*k1, ymid); k3 = ra(xa+dt/2*k2, ymid); k4 = ra(xa+dt*k3, yb[i+1])
        xa = xa+dt/6*(k1+2*k2+2*k3+k4)
        ya = xa.sum()
        integ += 0.5*(ya+ya_prev)*(lnb[i+1]-lnb[i]); ya_prev = ya
    # tail: y_b is below 1e-12 from here on; y_a decays freely while -ln y_b keeps growing at rate r
    lo, hi = 1e-9, beta          # exact Malthusian rate: r = beta*(1-(1+r/m)^-m)
    for _ in range(200):
        r = 0.5*(lo+hi)
        if beta*(1-(1+r/m)**(-m)) > r: lo = r
        else: hi = r
    for i in range(int(60/dt)):
        k1 = ra(xa, 0.0); k2 = ra(xa+dt/2*k1, 0.0); k3 = ra(xa+dt/2*k2, 0.0); k4 = ra(xa+dt*k3, 0.0)
        xa = xa+dt/6*(k1+2*k2+2*k3+k4); ya = xa.sum()
        integ += 0.5*(ya+ya_prev)*r*dt; ya_prev = ya
        if ya < 1e-14: break
    return integ
for beta in (3.0, 10.0):
    for m in (1, 2, 3):
        v = J(beta, m)
        print(f"beta={beta} m={m}: int y_a d(-ln y_b) = {v:.6f}   needed by conjecture (beta-1)/2 = {(beta-1)/2:.6f}   dS/deps - dA/deps = {0.5*(v-(beta-1)/2):+.6f}")
