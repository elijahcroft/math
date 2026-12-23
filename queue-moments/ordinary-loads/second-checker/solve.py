"""Floating-point search for an approximate solution h~ of the Poisson equation of the
M/G/2 workload process (v = smaller workload, d = difference).  NOT part of any proof:
it only produces a candidate, which check.py then tests in exact integer arithmetic.

Own method (referee C).  h~ = (2k - m1) h, k = 1/lambda.
 * unit cells, tensor polynomials of degree P on equispaced nodes a/P;
 * for v >= M the closed form  h~(M,d) + k(v^2-M^2) + (k d + beta(d))(v-M);
 * collocation along the flow: on every d-node line, P Gauss points per unit of v
   (and on the line v=0, P Gauss points per unit of d, plus h~(0,0)=0);
 * the block system (layer i refers to layers i-1 .. i+B+1) is solved by block
   elimination from the top layer down (stable), as an affine function of (C, beta);
 * (C, beta) by least squares on the residual at v >= M and at the empty state.
"""
import numpy as np, math

def lag(P, x):
    t = np.arange(P + 1) / P
    w = np.ones(P + 1)
    for a in range(P + 1):
        for m in range(P + 1):
            if m != a:
                w[a] *= (x - t[m]) / (t[a] - t[m])
    return w

def dlag(P, x):
    t = np.arange(P + 1) / P
    out = np.zeros(P + 1)
    for a in range(P + 1):
        den = 1.0
        for m in range(P + 1):
            if m != a:
                den *= (t[a] - t[m])
        s = 0.0
        for q in range(P + 1):
            if q == a:
                continue
            pr = 1.0
            for m in range(P + 1):
                if m != a and m != q:
                    pr *= (x - t[m])
            s += pr
        out[a] = s / den
    return out

class Solver:
    def __init__(self, sizes, probs, P, M, nq=None):
        self.sizes = [int(s) for s in sizes]
        self.w = [float(p) for p in probs]
        self.P = P; self.M = M
        self.B = max(self.sizes)
        self.nd = self.B * P + 1
        self.nq = (P // 2 + 1) if nq is None else nq
        self.m1 = sum(s * p for s, p in zip(self.sizes, self.w))
        self.npar = 2 + self.nq          # columns: const, C, beta_q
        gx, _ = np.polynomial.legendre.leggauss(P)
        self.col = (gx + 1) / 2
        self._lc = {}

    def lg(self, x):
        key = round(x, 13)
        if key not in self._lc:
            self._lc[key] = lag(self.P, x)
        return self._lc[key]

    # node n (v = n/P), d-node b  ->  (block, column)
    def loc(self, n, b):
        if n == 0:
            return 0, b
        return 1 + (n - 1) // self.P, ((n - 1) % self.P) * self.nd + b

    def add_ref(self, acc, E, row, coef, v, b):
        """add coef * h~(v, d_b) to equation `row`; acc: dict block -> list of (row,col,val)"""
        P = self.P; M = self.M; k = self.k
        if v >= M - 1e-12:
            d = b / P; eta = d - math.floor(d)
            if b == self.nd - 1: eta = 1.0
            blk, colm = self.loc(M * P, b)
            acc.setdefault(blk, []).append((row, colm, coef))
            E[row, 0] += coef * (k * (v * v - M * M) + k * d * (v - M))
            z = eta * (1 - eta)
            for q in range(self.nq):
                E[row, 2 + q] += coef * (v - M) * z ** q
            return
        i = int(math.floor(v + 1e-12)); l = self.lg(v - i)
        for a in range(P + 1):
            if l[a] != 0.0:
                blk, colm = self.loc(i * P + a, b)
                acc.setdefault(blk, []).append((row, colm, coef * l[a]))

    def solve(self, kappa, extra_tail=3):
        P = self.P; M = self.M; nd = self.nd; k = kappa; m1 = self.m1
        self.k = k; npar = self.npar
        n = P * nd
        sizes = [nd] + [n] * M
        rows = [None] * (M + 1)      # dict block -> dense
        rhs = [None] * (M + 1)
        class Lazy:
            """sparse block (triplets), turned into a dense array only when the elimination needs it"""
            def __init__(self, nrow, ncol, lst):
                self.shape = (nrow, ncol)
                self.r = np.array([t[0] for t in lst]); self.c = np.array([t[1] for t in lst]); self.v = np.array([t[2] for t in lst])
            def dense(self):
                A = np.zeros(self.shape)
                np.add.at(A, (self.r, self.c), self.v)
                return A
        def densify(acc, nrow):
            return {blk: Lazy(nrow, sizes[blk], lst) for blk, lst in acc.items()}
        def D(x):
            return x.dense() if isinstance(x, Lazy) else x
        # block 0 : the line v = 0
        acc = {}; E = np.zeros((nd, npar))
        acc.setdefault(0, []).append((0, 0, 1.0))       # h~(0,0) = 0
        row = 1
        for j in range(self.B):
            for x in self.col:
                d = j + x
                dl = dlag(P, x); l = self.lg(x)
                for bb in range(P + 1):
                    acc[0].append((row, j * P + bb, -k * dl[bb] - l[bb]))
                E[row, 1] += -k
                for s, ws in zip(self.sizes, self.w):
                    if s <= j:
                        for bb in range(P + 1):
                            self.add_ref(acc, E, row, ws * l[bb], float(s), (j - s) * P + bb)
                    else:
                        l2 = self.lg(1 - x)
                        for bb in range(P + 1):
                            self.add_ref(acc, E, row, ws * l2[bb], d, (s - j - 1) * P + bb)
                row += 1
        rows[0] = densify(acc, nd); rhs[0] = E
        # layers
        cache = None
        for i in range(M):
            interior = (i + self.B + 2 <= M - 1) and i >= 1
            if interior and cache is not None:
                acc0, E0, i0 = cache
                rows[1 + i] = {blk + (i - i0): A for blk, A in acc0.items()}
                E = E0.copy()
                for c in range(P):
                    E[c * nd:(c + 1) * nd, 0] += k * (2 * k - m1) * (i - i0)
                rhs[1 + i] = E
                continue
            acc = {}; E = np.zeros((n, npar))
            for c in range(P):
                xi = self.col[c]; dl = dlag(P, xi)
                for b in range(nd):
                    row = c * nd + b
                    for a in range(P + 1):
                        blk, colm = self.loc(i * P + a, b)
                        acc.setdefault(blk, []).append((row, colm, -k * dl[a]))
                    self.add_ref(acc, E, row, -1.0, i + xi, b)
                    for s, ws in zip(self.sizes, self.w):
                        if s * P <= b:
                            self.add_ref(acc, E, row, ws, i + xi + s, b - s * P)
                        else:
                            self.add_ref(acc, E, row, ws, i + xi + b / P, s * P - b)
                    E[row, 0] += k * (2 * k - m1) * (i + xi)
                    E[row, 1] += -k
            rows[1 + i] = densify(acc, n); rhs[1 + i] = E
            if interior:
                cache = (rows[1 + i], E, i)
        # make private copies where rows are shared (they get modified)
        for q in range(M + 1):
            rows[q] = dict(rows[q])
        users = {}
        for q in range(M + 1):
            for blk in rows[q]:
                if blk != q:
                    users.setdefault(blk, []).append(q)
        # elimination from the top block down
        T = [None] * (M + 1); Tr = [None] * (M + 1)
        for j in range(M, 0, -1):
            rj = rows[j]
            extra = [b for b in rj if b > j]
            assert not extra, (j, extra)
            low = [b for b in rj if b < j]
            assert all(b == j - 1 for b in low), (j, low)
            Sinv = np.linalg.inv(D(rj[j]))
            Lj = D(rj.get(j - 1))
            T[j] = Sinv @ Lj; Tr[j] = Sinv @ rhs[j]
            rows[j] = None
            for q in users.get(j, []):
                if q >= j:
                    continue
                Bq = D(rows[q].pop(j))
                upd = Bq @ T[j]
                if j - 1 in rows[q]:
                    rows[q][j - 1] = D(rows[q][j - 1]) - upd
                else:
                    rows[q][j - 1] = -upd
                    if q != j - 1:
                        users.setdefault(j - 1, []).append(q)
                rhs[q] = rhs[q] - Bq @ Tr[j]
        assert list(rows[0].keys()) == [0]
        X = [None] * (M + 1)
        X[0] = -np.linalg.solve(D(rows[0][0]), rhs[0])           # nd x npar
        for j in range(1, M + 1):
            X[j] = -(T[j] @ X[j - 1] + Tr[j])
        V = np.zeros((M * P + 1, nd, npar))
        V[0] = X[0]
        for j in range(1, M + 1):
            V[(j - 1) * P + 1:(j - 1) * P + P + 1] = X[j].reshape(P, nd, npar)
        self.V = V
        # closure: residual at v >= M and at the empty state, unknown p = (C, beta)
        cl = []
        def gline(d):
            j = min(int(math.floor(d + 1e-12)), self.B - 1); eta = d - j
            return lag(P, eta) @ V[M * P, j * P:j * P + P + 1], eta
        dpts = [b / P for b in range(nd)]
        for b in range(nd - 1):
            for e in range(1, extra_tail + 1):
                dpts.append((b + e / (extra_tail + 1)) / P)
        for d in dpts:
            g, eta = gline(d)
            z = eta * (1 - eta)
            r = -g.copy()
            for q in range(self.nq):
                r[2 + q] += -k * z ** q
            r[0] += -k * (2 * k * M + k * d) + k * (2 * k - m1) * M
            r[1] -= k
            for s, ws in zip(self.sizes, self.w):
                mu = min(s, d); dd = abs(d - s)
                g2, _ = gline(dd)
                r += ws * g2
                for q in range(self.nq):
                    r[2 + q] += ws * mu * z ** q
                r[0] += ws * (k * ((M + mu) ** 2 - M * M) + k * dd * mu)
            cl.append(r)
        r = -V[0, 0].copy(); r[1] -= k
        for s, ws in zip(self.sizes, self.w):
            r = r + ws * V[0, s * P]
        # the empty state has positive probability: its equation is imposed exactly (it gives C in
        # terms of beta); beta by least squares on the residual at v >= M
        ra = r
        Rm = np.array(cl)
        # C = -(ra0 + ra_beta . beta)/ra1
        sub0 = Rm[:, 0] - Rm[:, 1] * ra[0] / ra[1]
        subb = Rm[:, 2:] - np.outer(Rm[:, 1], ra[2:]) / ra[1]
        be, *_ = np.linalg.lstsq(subb, -sub0, rcond=None)
        Cc = -(ra[0] + ra[2:] @ be) / ra[1]
        p = np.concatenate(([Cc], be))
        self.res_closure = np.abs(Rm[:, 1:] @ p + Rm[:, 0]).max()
        pv = np.concatenate(([1.0], p))
        self.U = V @ pv
        self.C = p[0]; self.beta = p[1:]
        return self

    # ---- float diagnostic of the residual ------------------------------------------
    def hval(self, v, d):
        P = self.P; M = self.M; k = self.k
        j = min(int(math.floor(d + 1e-12)), self.B - 1); eta = d - j
        lb = lag(P, eta)
        if v >= M:
            z = eta * (1 - eta)
            be = sum(self.beta[q] * z ** q for q in range(self.nq))
            return lb @ self.U[M * P, j * P:j * P + P + 1] + k * (v * v - M * M) + (k * d + be) * (v - M)
        i = int(math.floor(v)); xi = v - i
        return lag(P, xi) @ self.U[i * P:i * P + P + 1, j * P:j * P + P + 1] @ lb

    def resid(self, v, d, eps=1e-6):
        k = self.k
        if v > 0:
            dh = (self.hval(v + eps, d) - self.hval(v - eps, d)) / (2 * eps) if v > eps else (self.hval(v + eps, d) - self.hval(v, d)) / eps
        elif d > 0:
            dh = (self.hval(0, d + eps) - self.hval(0, d - eps)) / (2 * eps)
        else:
            dh = 0.0
        r = -k * dh - self.hval(v, d) + k * (2 * k - self.m1) * v - k * self.C
        for s, ws in zip(self.sizes, self.w):
            if s <= d:
                r += ws * self.hval(v + s, d - s)
            else:
                r += ws * self.hval(v + d, s - d)
        return r
