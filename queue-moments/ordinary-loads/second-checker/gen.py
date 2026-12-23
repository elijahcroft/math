"""Builds a candidate certificate for an interval of kappa (floating point; nothing here is
trusted by check.py).  Solves at Chebyshev points of the interval and interpolates every
nodal value by a polynomial of degree deg in t, rounded to multiples of 2^-K."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np, json, math
from fractions import Fraction as Fr
from solve import Solver

def make(sizes, wnum, wden, P, M, klo, khi, deg=4, K=44, e=20):
    """klo, khi: Fractions; the certificate interval contains [klo, khi]"""
    k0n = int(round((klo + khi) / 2 * 2 ** e))
    dn = max(k0n - math.floor(klo * 2 ** e), math.ceil(khi * 2 ** e) - k0n)
    k0 = k0n / 2 ** e; dl = dn / 2 ** e
    nn = deg + 1
    ts = np.cos((2 * np.arange(nn) + 1) * np.pi / (2 * nn))
    probs = [w / wden for w in wnum]
    sols = []
    for t in ts:
        S = Solver(sizes, probs, P, M)
        S.solve(k0 + dl * t)
        sols.append((S.U.copy(), S.beta.copy(), S.C))
    Vm = np.vander(ts, nn, increasing=True)
    Vi = np.linalg.inv(Vm)                      # coefficients = Vi @ values
    def fit(vals):                              # vals: (nn, ...) -> (..., nn) ints
        co = np.tensordot(Vi, vals, axes=(1, 0))        # (nn, ...)
        co = np.moveaxis(co, 0, -1)
        return np.rint(co * 2.0 ** K)
    U = fit(np.array([s[0] for s in sols]))
    be = fit(np.array([s[1] for s in sols]))
    C = fit(np.array([s[2] for s in sols]))
    toint = lambda a: [int(x) for x in a]
    cert = dict(sizes=list(sizes), wnum=list(wnum), wden=wden, P=P, M=M, K=K, e=e, k0n=k0n, dn=dn, deg=deg,
                U=[[toint(c) for c in row] for row in U], beta=[toint(b) for b in be], C=toint(C))
    return cert

PAIRS = {
 '4s': (([3, 5, 9], [6, 9, 1], 16), ([0, 4, 8], [1, 54, 9], 64)),
}

if __name__ == '__main__':
    import sys
    name = sys.argv[1]; P = int(sys.argv[2]); M = int(sys.argv[3]); l0 = Fr(sys.argv[4]); l1 = Fr(sys.argv[5])
    deg = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    for tag, (sz, wn, wd) in zip('FD', PAIRS[name]):
        m1 = Fr(sum(s * w for s, w in zip(sz, wn)), wd)
        c = make(sz, wn, wd, P, M, m1 / (2 * l1), m1 / (2 * l0), deg)
        json.dump(c, open('c_%s_%s.json' % (name, tag), 'w'))
        print(tag, 'done', flush=True)
