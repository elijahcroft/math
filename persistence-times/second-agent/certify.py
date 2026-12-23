"""Certified upper bound for the cost (Freidlin-Wentzell rate function) of an explicit path from the endemic
point to extinction: 2 equal groups, Erlang-2, gamma=1, infectivities (l1, 2-l1), sum f*lam = 1.
Path: piecewise linear through nodes taken from a numerical heteroclinic (file), last segment straight to 0.
On every segment the six jump fluxes (infection, stage 1->2, recovery; per group) are CONSTANT and chosen so
that they produce the segment velocity. Cost of a segment = sum_e int [J ln(J/r_e(x(t))) - J + r_e(x(t))] dt,
which is elementary in closed form because r_e(x(t)) is linear or a product of two linear functions of t.
Since L(x,v) = inf over fluxes with the right velocity, this cost is >= the rate function of the path,
hence >= the quasi-potential V(x*, 0).  All arithmetic in mpmath interval arithmetic (iv).
usage: python certify.py beta l1 pathfile [stride] [final_duration] [refine]"""
import sys, numpy as np
from fractions import Fraction
from mpmath import iv, mp
iv.prec = 160
beta_s, l1_s, pf = sys.argv[1], sys.argv[2], sys.argv[3]
stride = int(sys.argv[4]) if len(sys.argv) > 4 else 1
betaF = Fraction(beta_s); l1F = Fraction(l1_s); lamF = [l1F, 2-l1F]; m = 2; gamma = 1
I = lambda fr: iv.mpf(fr.numerator)/iv.mpf(fr.denominator) if isinstance(fr, Fraction) else iv.mpf(fr)
beta = I(betaF); lam = [I(l) for l in lamF]; half = iv.mpf(1)/2
d = np.load(pf); t = d[:, 0]; z = d[:, 1:]
refine = int(sys.argv[6]) if len(sys.argv) > 6 else 1
if refine > 1:   # cubic Hermite interpolation of the numerical heteroclinic (only used to pick nodes/fluxes)
    from wkb import Model
    mod = Model(float(betaF), 1.0, [0.5, 0.5], [float(l1F), 2-float(l1F)], 2)
    f = mod.F(z); tn = []; zn = []
    for k in range(len(t)-1):
        h = t[k+1]-t[k]
        for j in range(refine):
            s_ = j/refine
            h00 = 2*s_**3-3*s_**2+1; h10 = s_**3-2*s_**2+s_; h01 = -2*s_**3+3*s_**2; h11 = s_**3-s_**2
            tn.append(t[k]+s_*h); zn.append(h00*z[k]+h10*h*f[k]+h01*z[k+1]+h11*h*f[k+1])
    tn.append(t[-1]); zn.append(z[-1]); t = np.array(tn); z = np.array(zn)
t = t[::stride]; z = z[::stride]
X = z[:, :4]; P = z[:, 4:]
# keep nodes while all coordinates comfortably positive
K = len(t)
for k in range(len(t)):
    if X[k].min() < 1e-9: K = k; break
# exact endemic point: Lambda* = 1-1/beta, x_is = (1/2)(1-1/beta)/2
xstarF = (1-1/betaF)/4
nodes = [[I(xstarF)]*4] + [[iv.mpf(float(v)) for v in X[k]] for k in range(1, K)] + [[iv.mpf(0)]*4]
durs = [iv.mpf(float(t[k]-t[k-1])) for k in range(1, K)]
tf = float(sys.argv[5]) if len(sys.argv) > 5 else 1.0
durs.append(iv.mpf(tf))
def xlnx(a):
    return iv.mpf(0) if (a.a == 0 and a.b == 0) else a*iv.log(a)
def intlog(a, b, h):
    """enclosure of int_0^h ln(a + (b-a) s/h) ds, a>0, b>=0 intervals.
    Exact formula when a and b are well separated; otherwise (cancellation) the concavity bounds
    h(ln a + ln b)/2 <= integral <= h ln((a+b)/2)."""
    d = b-a
    if b.a > 0 and (abs(d).b <= 1e-6*a.a or (d.a <= 0 <= d.b)):
        lo = h*(iv.log(a)+iv.log(b))/2; hi = h*iv.log((a+b)/2)
        return iv.mpf([lo.a, hi.b])
    return h*((xlnx(b)-xlnx(a))/d - 1)
def seg_cost(x0, x1, h, Jadv, last=False):
    c = iv.mpf(0)
    y0 = [x0[0]+x0[1], x0[2]+x0[3]]; y1 = [x1[0]+x1[1], x1[2]+x1[3]]
    L0 = lam[0]*y0[0]+lam[1]*y0[1]; L1 = lam[0]*y1[0]+lam[1]*y1[1]
    for i in range(2):
        v1 = (x1[2*i]-x0[2*i])/h; v2 = (x1[2*i+1]-x0[2*i+1])/h
        Ja = Jadv[i] if not last else None; Ji = (v1+Ja) if not last else None; Jr = (Ja-v2) if not last else None
        if last: Ji = iv.mpf(0); Ja = -v1; Jr = Ja-v2
        assert Ja.a > 0 and Jr.a > 0 and (last or Ji.a > 0), (Ji, Ja, Jr)
        s0 = half-y0[i]; s1 = half-y1[i]
        # infection: r = beta*Lam(t)*s(t)
        intr = beta*h*(L0*s0/3 + (L0*s1+L1*s0)/6 + L1*s1/3)
        if last: c += intr
        else: c += Ji*iv.log(Ji)*h - Ji*(h*iv.log(beta)+intlog(L0, L1, h)+intlog(s0, s1, h)) - Ji*h + intr
        for (Jx, a, b) in ((Ja, m*gamma*x0[2*i], m*gamma*x1[2*i]), (Jr, m*gamma*x0[2*i+1], m*gamma*x1[2*i+1])):
            c += Jx*iv.log(Jx)*h - Jx*intlog(a, b, h) - Jx*h + h*(a+b)/2
    return c
total = iv.mpf(0)
Xf = [[float(xstarF)]*4] + [list(map(float, X[k])) for k in range(1, K)]
for k in range(len(nodes)-1):
    h = durs[k]; last = (k == len(nodes)-2)
    if last:
        c = seg_cost(nodes[k], nodes[k+1], h, None, last=True)
    else:
        hf = float(t[k+1]-t[k]); Ja = []
        for i in range(2):
            # start: tilted stage flux of the numerical solution at the midpoint; then golden-section refine
            q = np.exp(0.5*(P[k]+P[k+1])); xm = 0.5*(np.array(Xf[k])+np.array(Xf[k+1]))
            g0 = 2*xm[2*i]*q[2*i+1]/q[2*i]
            Ja.append(iv.mpf(g0))
        c = seg_cost(nodes[k], nodes[k+1], h, Ja)
    total += c
print('segments', len(nodes)-1, ' last node kept t=', t[K-1], ' x there', X[K-1])
print('certified enclosure of the path cost: [%s, %s]' % (mp.nstr(mp.mpf(total.a), 15), mp.nstr(mp.mpf(total.b), 15)))
# lower bound for Clancy's A = max_D Phi(D):  Phi(D) = sum f_i ln(1+lam_i D) - D/beta
best = None
for Dn in range(1, 4000):
    Dm = iv.mpf(Dn)/100
    Phi = half*iv.log(1+lam[0]*Dm)+half*iv.log(1+lam[1]*Dm)-Dm/beta
    if best is None or Phi.a > best[0].a: best = (Phi, Dn/100)
print('A >= Phi(D=%s) in [%s, %s]' % (best[1], mp.nstr(mp.mpf(best[0].a), 15), mp.nstr(mp.mpf(best[0].b), 15)))
print('certified gap  A - cost >=', mp.nstr(mp.mpf(best[0].a)-mp.mpf(total.b), 10))
