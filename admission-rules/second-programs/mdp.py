"""General small solver.
A model is: states (list of hashable), cost(s) = cost rate, events(s) = list of (rate, [ (lump_cost, next_state), ... ]).
Each event picks the alternative with the smallest lump_cost + V(next).  Events are controlled independently.
Everything is a MINIMISATION; for rewards use negative costs.
solve_float : policy iteration, dense numpy (discount alpha>0, or alpha=0 average cost with V(ref)=0)
solve_exact : take the float policy, solve exactly in Fractions, and certify the optimality equation exactly.
"""
import numpy as np
from fractions import Fraction as Fr

def compile_model(states, cost, events):
    idx = {s: i for i, s in enumerate(states)}
    C = []; E = []
    for s in states:
        C.append(cost(s))
        ev = []
        for rate, alts in events(s):
            if rate == 0: continue
            ev.append((rate, [(c, idx[t]) for c, t in alts]))
        E.append(ev)
    return idx, C, E

def solve_float(states, C, E, alpha, ref=0, maxit=200, tol=1e-11):
    n = len(states)
    pol = [[0]*len(ev) for ev in E]
    alpha = float(alpha)
    Cf = np.array([float(c) for c in C])
    for it in range(maxit):
        A = np.zeros((n, n)); b = Cf.copy()
        for i, ev in enumerate(E):
            A[i, i] += alpha
            for k, (r, alts) in enumerate(ev):
                c, j = alts[pol[i][k]]
                r = float(r)
                A[i, i] += r; A[i, j] -= r; b[i] += r*float(c)
        g = 0.0
        if alpha == 0:
            A[:, ref] = 1.0     # V(ref)=0, this column now carries g
            x = np.linalg.solve(A, b); g = x[ref]; V = x.copy(); V[ref] = 0.0
        else:
            V = np.linalg.solve(A, b)
        changed = False
        scale = 1 + np.abs(V).max()
        for i, ev in enumerate(E):
            for k, (r, alts) in enumerate(ev):
                vals = [float(c) + V[j] for c, j in alts]
                m = min(range(len(alts)), key=lambda a: vals[a])
                if vals[m] < vals[pol[i][k]] - tol*scale:
                    pol[i][k] = m; changed = True
        if not changed:
            return V, g, pol
    raise RuntimeError("policy iteration did not converge")

def exact_linsolve(A, b):
    """sparse rows: list of dict col->Fraction."""
    n = len(A)
    A = [dict(r) for r in A]; b = list(b)
    cols = [set() for _ in range(n)]
    for i, r in enumerate(A):
        for j in r: cols[j].add(i)
    done = set(); order = []
    remaining = set(range(n))
    colsleft = set(range(n))
    while remaining:
        # Markowitz-like choice
        best = None
        for i in remaining:
            r = A[i]
            for j in r:
                if j in colsleft:
                    sc = (len(r)-1)*(len(cols[j] & remaining)-1)
                    if best is None or sc < best[0]: best = (sc, i, j)
            if best and best[0] == 0: break
        _, p, q = best
        piv = A[p][q]
        A[p] = {j: v/piv for j, v in A[p].items()}; b[p] = b[p]/piv
        for i in list(cols[q]):
            if i == p or i not in remaining: continue
            f = A[i].get(q)
            if not f: continue
            for j, v in A[p].items():
                nv = A[i].get(j, 0) - f*v
                if nv == 0:
                    if j in A[i]: del A[i][j]; cols[j].discard(i)
                else:
                    A[i][j] = nv; cols[j].add(i)
            b[i] -= f*b[p]
        remaining.discard(p); colsleft.discard(q); order.append((p, q))
    x = [Fr(0)]*n
    for p, q in reversed(order):
        x[q] = b[p] - sum(v*x[j] for j, v in A[p].items() if j != q)
    return x

def solve_exact(states, C, E, alpha, pol, ref=0):
    n = len(states); alpha = Fr(alpha)
    A = []; b = []
    for i, ev in enumerate(E):
        row = {}
        def add(j, v):
            row[j] = row.get(j, Fr(0)) + v
        add(i, alpha); bb = Fr(C[i])
        for k, (r, alts) in enumerate(ev):
            c, j = alts[pol[i][k]]; r = Fr(r)
            add(i, r); add(j, -r); bb += r*Fr(c)
        if alpha == 0:
            row.pop(ref, None); row[ref] = Fr(1)
        A.append({j: v for j, v in row.items() if v != 0}); b.append(bb)
    x = exact_linsolve(A, b)
    g = Fr(0)
    if alpha == 0:
        g = x[ref]; x[ref] = Fr(0)
    # certify
    ties = 0; mingap = None
    for i, ev in enumerate(E):
        lhs = alpha*x[i] + g; rhs = Fr(C[i])
        for k, (r, alts) in enumerate(ev):
            vals = [Fr(c) + x[j] for c, j in alts]
            v0 = vals[pol[i][k]]
            for a, v in enumerate(vals):
                if a != pol[i][k]:
                    if v < v0: raise AssertionError(("not optimal", states[i], k, a))
                    if v == v0: ties += 1
                    else:
                        mingap = v-v0 if mingap is None else min(mingap, v-v0)
            rhs += Fr(r)*(v0 - x[i])
        assert lhs == rhs
    return x, g, ties, mingap
