"""Control of check.py itself: R~ computed straight from the definition (Fractions, Lagrange
evaluation, tail formula written out again) must equal the value of the Bernstein form."""
import json, sys, random, math
from fractions import Fraction as Fr
import check

def lagv(P, x):
    out = []
    for a in range(P + 1):
        w = Fr(1)
        for m in range(P + 1):
            if m != a: w *= (x - Fr(m, P)) / Fr(a - m, P)
        out.append(w)
    return out
def dlagv(P, x):
    h = Fr(1, 10**6)  # exact derivative via polynomial coefficients instead
    L = check.lagrange_monomials(P)
    return [sum(p * c * x ** (p - 1) for p, c in enumerate(co) if p >= 1) for co in L]

def run(fn, ntest=40, seed=0):
    c = json.load(open(fn)); ce = check.Cert(c)
    P, M, K, e = ce.P, ce.M, ce.K, ce.e
    rnd = random.Random(seed)
    m1 = Fr(ce.M1, ce.Wd)
    def coef(v, t):  # value of a t-polynomial with coefficients int/2^K
        return sum(Fr(x, 2 ** K) * t ** m for m, x in enumerate(v))
    def h(v, d, t, dv=False, dd=False):
        kap = Fr(ce.k0n, 2 ** e) + Fr(ce.dn, 2 ** e) * t
        j = min(int(math.floor(d)), ce.B - 1); eta = d - j
        lb = dlagv(P, eta) if dd else lagv(P, eta)
        if v >= M:
            g = sum(lb[b] * coef(c['U'][M * P][j * P + b], t) for b in range(P + 1))
            z = eta * (1 - eta)
            be = sum(coef(c['beta'][q], t) * z ** q for q in range(ce.nq))
            assert not dd
            if dv:
                return 2 * kap * v + kap * d + be
            return g + kap * (v * v - M * M) + (kap * d + be) * (v - M)
        i = int(math.floor(v)); xi = v - i
        la = dlagv(P, xi) if dv else lagv(P, xi)
        return sum(la[a] * lb[b] * coef(c['U'][i * P + a][j * P + b], t) for a in range(P + 1) for b in range(P + 1))
    def R(v, d, t, mode):
        kap = Fr(ce.k0n, 2 ** e) + Fr(ce.dn, 2 ** e) * t
        C = coef(c['C'], t)
        if mode == 'in': dr = h(v, d, t, dv=True)
        elif mode == 'line': dr = h(v, d, t, dd=True)
        else: dr = 0
        r = -kap * dr - h(v, d, t) + kap * (2 * kap - m1) * v - kap * C
        for s, w in zip(ce.sizes, ce.W):
            r += Fr(w, ce.Wd) * (h(v + s, d - s, t) if s <= d else h(v + d, s - d, t))
        return r
    S = ce.scale(); n = 2 * P
    def bern_eval(Bc, x, y, t):
        tot = Fr(0); idx = 0
        for a in range(n + 1):
            for b in range(n + 1 - a):
                cf = sum(Fr(int(Bc[idx, m])) * t ** m for m in range(Bc.shape[1]))
                tot += cf * math.comb(n, a) * math.comb(n - a, b) * x ** a * y ** b * (1 - x - y) ** (n - a - b)
                idx += 1
        return tot / S
    bad = 0
    for it in range(ntest):
        i = rnd.choice([0, 0, 1, 2, M - 3, M - 1, M, M + 1, rnd.randrange(0, M)]); j = rnd.randrange(ce.B)
        xi = Fr(rnd.randrange(1, 97), 97); eta = Fr(rnd.randrange(1, 89), 89); t = Fr(rnd.randrange(-50, 51), 50)
        BL, BU, B0 = ce.residual_cell(i, j)
        if xi + eta <= 1: val = bern_eval(BL, xi, eta, t)
        else: val = bern_eval(BU, 1 - xi, 1 - eta, t)
        ref = R(i + xi, j + eta, t, 'in')
        if val != ref: bad += 1; print('MISMATCH interior', i, j, float(val), float(ref))
        if i == 0:
            # line: univariate Bernstein
            tot = Fr(0)
            for b in range(n + 1):
                cf = sum(Fr(int(B0[b, m])) * t ** m for m in range(B0.shape[1]))
                tot += cf * math.comb(n, b) * eta ** b * (1 - eta) ** (n - b)
            ref = R(Fr(0), j + eta, t, 'line')
            if tot / S != ref: bad += 1; print('MISMATCH line', j, float(tot / S), float(ref))
    t = Fr(1, 3)
    at = ce.atom()
    val = sum(Fr(int(at[0, m])) * t ** m for m in range(at.shape[1])) / S
    if val != R(Fr(0), Fr(0), t, 'atom'): bad += 1; print('MISMATCH atom')
    print(fn, 'tests', ntest, 'mismatches', bad)
if __name__ == '__main__':
    for fn in sys.argv[1:]: run(fn)
