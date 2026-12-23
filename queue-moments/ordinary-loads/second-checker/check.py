"""Exact checker (referee C).  Integer arithmetic only: no floats enter any decision.

Input: two certificates (json), one for each job-size distribution, valid for the same
interval of kappa = 1/lambda:  kappa = (k0n + dn*t)/2^e,  -1 <= t <= 1.
A certificate holds nodal values of h~ = (2 kappa - m1) h on unit cells (degree P in v and
in d, equispaced nodes), the periodic even function beta of the tail, and the number C,
each a polynomial in t with coefficients (integer)/2^K.

For each certificate the program computes, on every cell and both of its triangles, the
residual  R~ = kappa(2kappa-m1) (Lh + v - c)  as an exact polynomial in (xi, eta, t), and
bounds it: Bernstein coefficients on the triangle in (xi,eta) (own conversion from the
monomial form), each coefficient being a polynomial in t that is expanded in Chebyshev
polynomials T_m(t) and bounded by a0 -+ sum|a_m|.   Then, for all t in [-1,1],
   (2kappa-m1) E[W] = C(t) + E[R~]/kappa(t),   inf R~ <= E[R~] <= sup R~ .
"""
import sys, json, math
from fractions import Fraction as Fr
import numpy as np

# ---------------------------------------------------------------- small polynomial algebra
def padd(p, q, c=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + c * v
    return r

def pmul(p, q):
    r = {}
    for (a, b), v in p.items():
        for (c, d), w in q.items():
            r[(a + c, b + d)] = r.get((a + c, b + d), 0) + v * w
    return r

def ppow(p, n):
    r = {(0, 0): Fr(1)}
    for _ in range(n):
        r = pmul(r, p)
    return r

def compose(p, X, Y):
    """p(X(x,y), Y(x,y))"""
    r = {}
    cx = {}; cy = {}
    for (a, b), v in p.items():
        if v == 0:
            continue
        if a not in cx: cx[a] = ppow(X, a)
        if b not in cy: cy[b] = ppow(Y, b)
        r = padd(r, pmul(cx[a], cy[b]), v)
    return r

def lagrange_monomials(P):
    """L[a] = list of monomial coefficients of the a-th Lagrange polynomial on nodes m/P"""
    L = []
    for a in range(P + 1):
        co = [Fr(1)]
        for m in range(P + 1):
            if m == a:
                continue
            den = Fr(a - m, P)
            new = [Fr(0)] * (len(co) + 1)
            for i, c in enumerate(co):
                new[i + 1] += c / den
                new[i] += c * Fr(-m, P) / den
            co = new
        L.append(co)
    return L

def falling(i, a):
    r = 1
    for q in range(a):
        r *= (i - q)
    return r

def bern_tri(p, n):
    """Bernstein coefficients (degree n) on the triangle x,y>=0, x+y<=1 of the polynomial p,
    listed for (i,j), i+j<=n, i outer.   x^a y^b = sum_{i>=a,j>=b} (i)_a (j)_b (n-a-b)!/n! B_ij"""
    out = []
    nf = math.factorial(n)
    for i in range(n + 1):
        for j in range(n + 1 - i):
            s = Fr(0)
            for (a, b), v in p.items():
                if v != 0 and a <= i and b <= j:
                    assert a + b <= n
                    s += v * falling(i, a) * falling(j, b) * math.factorial(n - a - b)
            out.append(s / nf)
    return out

def bern_line(p, n):
    """p is a polynomial in y only (keys (0,b)); Bernstein coefficients of degree n on [0,1]"""
    out = []
    nf = math.factorial(n)
    for j in range(n + 1):
        s = Fr(0)
        for (a, b), v in p.items():
            assert a == 0
            if v != 0 and b <= j:
                s += v * falling(j, b) * math.factorial(n - b)
        out.append(s / nf)
    return out

def build_maps(P):
    n = 2 * P
    L = lagrange_monomials(P)
    x = {(1, 0): Fr(1)}; y = {(0, 1): Fr(1)}; one = {(0, 0): Fr(1)}
    cols = {k: [] for k in ('EL', 'DL', 'GL', 'EU', 'DU', 'GU', 'E0', 'D0', 'G0')}
    for a in range(P + 1):
        for b in range(P + 1):
            h = {}
            dh = {}     # d/dxi
            dhe = {}    # d/deta
            for p_, ca in enumerate(L[a]):
                for q_, cb in enumerate(L[b]):
                    if ca * cb != 0:
                        h[(p_, q_)] = ca * cb
                        if p_ >= 1: dh[(p_ - 1, q_)] = p_ * ca * cb
                        if q_ >= 1: dhe[(p_, q_ - 1)] = q_ * ca * cb
            # lower triangle: coordinates (xi, eta) themselves
            cols['EL'].append(bern_tri(h, n))
            cols['DL'].append(bern_tri(dh, n))
            cols['GL'].append(bern_tri(compose(h, padd(x, y), padd(one, y, -1)), n))
            # upper triangle: xi = 1-x, eta = 1-y
            X = padd(one, x, -1); Y = padd(one, y, -1)
            cols['EU'].append(bern_tri(compose(h, X, Y), n))
            cols['DU'].append(bern_tri(compose(dh, X, Y), n))
            # h(xi+eta-1, 1-eta) = h(1-x-y, y)
            cols['GU'].append(bern_tri(compose(h, padd(padd(one, x, -1), y, -1), y), n))
            # line v = 0 (xi = 0), variable eta = y
            zero = {}
            cols['E0'].append(bern_line(compose(h, zero, y), n))
            cols['D0'].append(bern_line(compose(dhe, zero, y), n))
            cols['G0'].append(bern_line(compose(h, y, padd(one, y, -1)), n))
    den = n
    for k in cols:
        for c in cols[k]:
            for v in c:
                den = den * v.denominator // math.gcd(den, v.denominator)
    maps = {}
    for k in cols:
        m = np.empty((len(cols[k][0]), len(cols[k])), dtype=object)
        for ci, c in enumerate(cols[k]):
            for ri, v in enumerate(c):
                m[ri, ci] = int(v * den)
        maps[k] = m
    return maps, den

_MAPS = {}
def get_maps(P):
    if P not in _MAPS:
        _MAPS[P] = build_maps(P)
    return _MAPS[P]

# ---------------------------------------------------------------- the certificate
class Cert:
    def __init__(self, c):
        self.sizes = [int(s) for s in c['sizes']]
        self.W = [int(x) for x in c['wnum']]; self.Wd = int(c['wden'])
        assert all(w > 0 for w in self.W) and sum(self.W) == self.Wd
        assert all(s >= 0 for s in self.sizes) and len(set(self.sizes)) == len(self.sizes)
        self.P = int(c['P']); self.M = int(c['M']); self.K = int(c['K']); self.e = int(c['e'])
        self.k0n = int(c['k0n']); self.dn = int(c['dn']); self.deg = int(c['deg'])
        assert self.dn >= 0 and self.k0n - self.dn > 0
        self.B = max(self.sizes); self.nd = self.B * self.P + 1
        self.M1 = sum(w * s for w, s in zip(self.W, self.sizes))        # m1 = M1/Wd
        # stability for every kappa of the interval: 2 kappa_min > m1
        assert 2 * (self.k0n - self.dn) * self.Wd > self.M1 * 2 ** self.e, 'load >= 1'
        self.nq = len(c['beta'])
        assert 2 * (self.nq - 1) <= self.P and self.P % 2 == 0
        assert self.M >= 1
        U = c['U']
        assert len(U) == self.M * self.P + 1 and all(len(r) == self.nd for r in U)
        self.nt = self.deg + 2                     # t-degree of R~ is deg+1
        self.Pp = self.P ** (2 * self.nq)          # clears the denominators of the tail formula
        sc = 2 ** self.e * self.Pp
        self.U = [[[int(x) * sc for x in cell] + [0] * (self.nt - self.deg - 1) for cell in row] for row in U]
        for row in U:
            for cell in row:
                assert len(cell) == self.deg + 1
        self.beta = [[int(x) for x in b] for b in c['beta']]
        self.C = [int(x) for x in c['C']]
        assert len(self.C) == self.deg + 1 and all(len(b) == self.deg + 1 for b in self.beta)
        self._cells = {}

    # nodal value (integer vector in t, scale 2^K 2^e Pp) at v = i + a/P, d = (jP+b)/P
    def node(self, n, bb):
        P = self.P; M = self.M
        if n <= M * P:
            return self.U[n][bb]
        # tail: g + kappa (v^2-M^2) + kappa d (v-M) + beta(eta)(v-M)
        out = list(self.U[M * P][bb])
        # kappa*(v^2 - M^2 + d (v-M)), v = n/P, d = bb/P  -> numerator over P^2
        num = n * n - (M * P) ** 2 + bb * (n - M * P)
        f = 2 ** self.K * (self.Pp // P ** 2) * num          # times kap(t) = k0n + dn t
        out[0] += f * self.k0n
        out[1] += f * self.dn
        b = bb % P
        z = b * (P - b)                                      # eta(1-eta) = z/P^2 ; periodic, even
        for q in range(self.nq):
            # beta_q z^q/P^(2q) (n - MP)/P * 2^e * Pp
            g = 2 ** self.e * (self.Pp // P ** (2 * q + 1)) * z ** q * (n - M * P)
            for m in range(self.deg + 1):
                out[m] += g * self.beta[q][m]
        return out

    def cell(self, i, j):
        key = (i, j)
        if key not in self._cells:
            P = self.P
            assert 0 <= j < self.B and i >= 0
            arr = np.empty(((P + 1) * (P + 1), self.nt), dtype=object)
            for a in range(P + 1):
                for b in range(P + 1):
                    arr[a * (P + 1) + b, :] = self.node(i * P + a, j * P + b)
            self._cells[key] = arr
        return self._cells[key]

    def mulkap(self, arr):
        """multiply (.. , nt) t-polynomials by kap(t) = k0n + dn t (top coefficient must be 0)"""
        assert all(x == 0 for x in arr[..., -1].ravel())
        out = arr * self.k0n
        out[..., 1:] = out[..., 1:] + arr[..., :-1] * self.dn
        return out

    def residual_cell(self, i, j):
        """Bernstein coefficient arrays (ncoef, nt) of  S * R~  on the lower and upper triangle
        of the cell [i,i+1]x[j,j+1], and (if i == 0) on the edge v = 0.
        S = 2^K 2^(2e) Pp Dm Wd."""
        P = self.P; maps, Dm = get_maps(P)
        e2 = 2 ** self.e
        N = self.cell(i, j)
        vecE = -self.Wd * N
        vecGL = np.zeros_like(N) * 0
        vecGU = np.zeros_like(N) * 0
        vecG0 = np.zeros_like(N) * 0
        for s, w in zip(self.sizes, self.W):
            if s <= j:
                vecE = vecE + w * self.cell(i + s, j - s)
            else:
                vecGL = vecGL + w * self.cell(i + j, s - j - 1)
                vecGU = vecGU + w * self.cell(i + j + 1, s - j - 1)
        vecE = vecE * e2; vecGL = vecGL * e2; vecGU = vecGU * e2
        vecD = self.mulkap(N) * (-self.Wd)
        BL = maps['EL'].dot(vecE) + maps['DL'].dot(vecD) + maps['GL'].dot(vecGL)
        BU = maps['EU'].dot(vecE) + maps['DU'].dot(vecD) + maps['GU'].dot(vecGU)
        # kappa(2kappa - m1) v - kappa C
        n = 2 * P
        kap = [self.k0n, self.dn]
        q2 = [2 * self.Wd * self.k0n - e2 * self.M1, 2 * self.Wd * self.dn]     # 2 Wd kap - 2^e M1
        kq = [kap[0] * q2[0], kap[0] * q2[1] + kap[1] * q2[0], kap[1] * q2[1]]   # kap * q2
        f1 = 2 ** self.K * self.Pp * (Dm // n)
        cterm = np.zeros(self.nt, dtype=object) * 0
        f2 = e2 * self.Pp * Dm * self.Wd
        for m in range(self.deg + 1):
            cterm[m] -= f2 * self.k0n * self.C[m]
            cterm[m + 1] -= f2 * self.dn * self.C[m]
        idx = 0
        for a in range(n + 1):
            for b in range(n + 1 - a):
                # lower: xi = a/n at the control point; upper: xi = 1 - a/n
                vl = i * n + a; vu = i * n + n - a
                for m in range(3):
                    BL[idx, m] += f1 * kq[m] * vl
                    BU[idx, m] += f1 * kq[m] * vu
                idx += 1
        BL = BL + cterm; BU = BU + cterm
        B0 = None
        if i == 0:
            vecE0 = -self.Wd * N
            for s, w in zip(self.sizes, self.W):
                if s <= j:
                    vecE0 = vecE0 + w * self.cell(s, j - s)
                else:
                    vecG0 = vecG0 + w * self.cell(j, s - j - 1)
            B0 = maps['E0'].dot(vecE0 * e2) + maps['D0'].dot(vecD) + maps['G0'].dot(vecG0 * e2) + cterm
        return BL, BU, B0

    def atom(self):
        """S * R~ at the empty state: sum w_s h~(0,s) - h~(0,0) - kappa C"""
        P = self.P; maps, Dm = get_maps(P)
        e2 = 2 ** self.e
        v = np.array([-self.Wd * x for x in self.node(0, 0)], dtype=object)
        for s, w in zip(self.sizes, self.W):
            v = v + w * np.array(self.node(0, s * P), dtype=object)
        v = v * (e2 * Dm)
        f2 = e2 * self.Pp * Dm * self.Wd
        for m in range(self.deg + 1):
            v[m] -= f2 * self.k0n * self.C[m]
            v[m + 1] -= f2 * self.dn * self.C[m]
        return v.reshape(1, -1)

    def scale(self):
        maps, Dm = get_maps(self.P)
        return 2 ** self.K * 2 ** (2 * self.e) * self.Pp * Dm * self.Wd

# Chebyshev expansion of monomials t^m (times 2^m, m >= 1, to stay in integers)
def cheb_table(nt):
    # T polynomials in monomials
    T = [[1], [0, 1]]
    for m in range(2, nt):
        a = [0] + [2 * x for x in T[-1]]
        b = T[-2] + [0] * (len(a) - len(T[-2]))
        T.append([x - y for x, y in zip(a, b)])
    # invert: t^m = sum_k M[m][k] T_k
    M = []
    for m in range(nt):
        co = [Fr(0)] * nt
        rem = [Fr(0)] * nt; rem[m] = Fr(1)
        for k in range(m, -1, -1):
            c = rem[k] / T[k][k]
            co[k] = c
            for q, x in enumerate(T[k]):
                rem[q] -= c * x
        assert all(x == 0 for x in rem)
        M.append(co)
    D = 1
    for r in M:
        for x in r:
            D = D * x.denominator // math.gcd(D, x.denominator)
    return [[int(x * D) for x in r] for r in M], D

def t_bounds(Bc):
    """Bc: (ncoef, nt) integer t-polynomials.  Returns integers (lo, hi), D with
    D * p(t) in [lo, hi] for every coefficient polynomial p and every t in [-1,1]."""
    nt = Bc.shape[1]
    M, D = cheb_table(nt)
    Mm = np.array(M, dtype=object)          # (nt monomials, nt cheb)
    A = Bc.dot(Mm)
    rad = np.abs(A[:, 1:]).sum(axis=1)
    return (A[:, 0] - rad).min(), (A[:, 0] + rad).max(), D

def analyse(c, verbose=True, cells_extra=1):
    """returns dict with exact rational bounds lo[i] <= R~ <= hi[i] on the slab i <= v <= i+1
    (i = M stands for all v >= M), for all t in [-1,1]."""
    ce = Cert(c)
    S = ce.scale()
    lo = []; hi = []
    for i in range(ce.M + 1 + cells_extra):
        l = None; h = None
        for j in range(ce.B):
            BL, BU, B0 = ce.residual_cell(i, j)
            parts = [BL, BU] + ([B0] if B0 is not None else [])
            if i == 0 and j == 0:
                parts.append(ce.atom())
            for Bc in parts:
                a, b, D = t_bounds(Bc)
                l = a if l is None else min(l, a)
                h = b if h is None else max(h, b)
            if i > ce.M:
                # the residual must not depend on v for v >= M: identical polynomials
                BLp, BUp, _ = ce.residual_cell(i - 1, j)
                assert (BL == BLp).all() and (BU == BUp).all(), 'tail residual depends on v'
        lo.append(Fr(l, S * D)); hi.append(Fr(h, S * D))
        # free cells no longer needed
        for key in [k for k in ce._cells if k[0] < i - 1 and k[0] > ce.B + 1]:
            del ce._cells[key]
    lo = lo[:ce.M + 1]; hi = hi[:ce.M + 1]
    return ce, lo, hi

def poly_lower_bound_positive(co, depth=0):
    """True if sum co[m] t^m > 0 for all t in [-1,1] (exact, by bisection + crude bound)."""
    def shift(co, mid, half):
        # q(u) = p(mid + half u)
        n = len(co); out = [Fr(0)] * n
        for m, c in enumerate(co):
            for r in range(m + 1):
                out[r] += c * math.comb(m, r) * mid ** (m - r) * half ** r
        return out
    stack = [(Fr(0), Fr(1), 0)]
    while stack:
        mid, half, dp = stack.pop()
        q = shift(co, mid, half)
        if q[0] - sum(abs(x) for x in q[1:]) > 0:
            continue
        if q[0] <= 0 or dp > 40:
            return False
        stack.append((mid - half / 2, half / 2, dp + 1))
        stack.append((mid + half / 2, half / 2, dp + 1))
    return True

def lundberg_q(ce, rn, rd):
    """checks lambda_max (E r^S - 1) <= 2(r-1)/(r+1) with r = rn/rd > 1 and m1 lambda_max < 1.
    Then P(v >= x) <= r^(-2x) for every kappa of the interval."""
    r = Fr(rn, rd)
    assert r > 1
    kmin = Fr(ce.k0n - ce.dn, 2 ** ce.e)
    assert Fr(ce.M1, ce.Wd) < kmin, 'needs lambda m1 < 1'
    lhs = (sum(Fr(w, ce.Wd) * r ** s for w, s in zip(ce.W, ce.sizes)) - 1) / kmin
    assert lhs <= 2 * (r - 1) / (r + 1), 'r does not satisfy the Lundberg condition'
    return r

def expect_bounds(ce, lo, hi, r=None):
    """rigorous L <= E[R~] <= U for all t.  Without r: plain inf / sup.  With r (P(v>=x) <= r^(-2x)):
    E[R~] >= a_0 + sum_i min(0, a_i - a_{i-1}) r^(-2i), where a_i = inf over the slab i."""
    if r is None:
        return min(lo), max(hi)
    L = lo[0]; U = hi[0]
    for i in range(1, len(lo)):
        q = r ** (-2 * i)
        L += min(Fr(0), lo[i] - lo[i - 1]) * q
        U += max(Fr(0), hi[i] - hi[i - 1]) * q
    return L, U

def compare(cF, cD, rF=None, rD=None, verbose=True):
    """tries to prove E[W_F] > E[W_D] for every kappa of the common interval.  Returns True/False."""
    ceF, loF, hiF = analyse(cF)
    ceD, loD, hiD = analyse(cD)
    assert (ceF.k0n, ceF.dn, ceF.e) == (ceD.k0n, ceD.dn, ceD.e), 'different intervals'
    assert Fr(ceF.M1, ceF.Wd) == Fr(ceD.M1, ceD.Wd), 'different means'
    rF_ = lundberg_q(ceF, *rF) if rF else None
    rD_ = lundberg_q(ceD, *rD) if rD else None
    LF, UF = expect_bounds(ceF, loF, hiF, rF_)
    LD, UD = expect_bounds(ceD, loD, hiD, rD_)
    kmin = Fr(ceF.k0n - ceF.dn, 2 ** ceF.e); kmax = Fr(ceF.k0n + ceF.dn, 2 ** ceF.e)
    # (2k-m1)(EW_F - EW_D) >= C_F(t) - C_D(t) + (LF - UD)/kappa
    gapR = LF - UD
    worst = gapR / kmin if gapR < 0 else gapR / kmax
    assert ceF.deg == ceD.deg
    co = [Fr(a, 2 ** ceF.K) - Fr(b, 2 ** ceD.K) for a, b in zip(ceF.C, ceD.C)]
    co[0] += worst
    ok = poly_lower_bound_positive(co)
    m1 = Fr(ceF.M1, ceF.Wd)
    info = dict(load_lo=float(m1 / (2 * kmax)), load_hi=float(m1 / (2 * kmin)),
                kmin=str(kmin), kmax=str(kmax),
                RF=(float(LF), float(UF)), RD=(float(LD), float(UD)),
                dC_mid=float(co[0] - worst), slack_mid=float(co[0]))
    # enclosures of E[W] at the middle of the interval (t = 0), for the record
    k0 = Fr(ceF.k0n, 2 ** ceF.e)
    for nm, ce, L, U in (('F', ceF, LF, UF), ('D', ceD, LD, UD)):
        c0 = Fr(ce.C[0], 2 ** ce.K)
        info['EW_' + nm + '_mid'] = (float((c0 + L / k0) / (2 * k0 - m1)), float((c0 + U / k0) / (2 * k0 - m1)))
    if verbose:
        print(('PROVED' if ok else 'NOT PROVED') + ': E[W_first] > E[W_second] for all loads in [%.6f, %.6f]' % (info['load_lo'], info['load_hi']), info, flush=True)
    return ok, info

if __name__ == '__main__':
    cF = json.load(open(sys.argv[1])); cD = json.load(open(sys.argv[2]))
    rF = rD = None
    if len(sys.argv) > 3:
        a, b = sys.argv[3].split('/'); rF = (int(a), int(b))
        a, b = sys.argv[4].split('/'); rD = (int(a), int(b))
    compare(cF, cD, rF, rD)
