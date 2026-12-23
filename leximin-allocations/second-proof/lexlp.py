# Leximin for classroom allocation with agent TYPES (demand, accept-set, multiplicity).
# Float simplex for search; exact check is in a separate program.
import numpy as np, itertools

def simplex(c, A, b, tol=1e-9, maxit=20000):
    """max c x  s.t. A x = b, x>=0, b>=0.  Two-phase, Bland. returns (val, x) or None"""
    m, n = A.shape
    T = np.zeros((m+1, n+m+1))
    T[:m,:n] = A; T[:m,n:n+m] = np.eye(m); T[:m,-1] = b
    basis = list(range(n, n+m))
    # phase 1: minimise sum artificials -> maximise -sum
    cost = np.zeros(n+m); cost[n:] = -1
    def run(cost, allowed):
        T[m,:] = 0
        T[m,:-1] = -cost
        for r,bv in enumerate(basis):
            if cost[bv] != 0:
                T[m,:] += cost[bv]*T[r,:]
        for it in range(maxit):
            row = T[m,:allowed]
            js = np.nonzero(row < -tol)[0]
            if len(js)==0: return True
            j = js[0]
            col = T[:m,j]
            rs = np.nonzero(col > tol)[0]
            if len(rs)==0: return False
            ratios = T[rs,-1]/col[rs]
            mn = ratios.min()
            cand = rs[ratios <= mn+1e-12]
            r = min(cand, key=lambda r: basis[r])
            T[r,:] /= T[r,j]
            for rr in range(m+1):
                if rr!=r and T[rr,j]!=0:
                    T[rr,:] -= T[rr,j]*T[r,:]
            basis[r] = j
        raise RuntimeError('maxit')
    run(cost, n+m)
    if T[m,-1] < -1e-7: return None
    # drive artificials out
    for r in range(m):
        if basis[r] >= n:
            js = np.nonzero(np.abs(T[r,:n])>1e-7)[0]
            if len(js):
                j=js[0]
                T[r,:] /= T[r,j]
                for rr in range(m+1):
                    if rr!=r and T[rr,j]!=0: T[rr,:] -= T[rr,j]*T[r,:]
                basis[r]=j
    cost2 = np.zeros(n+m); cost2[:n] = c
    ok = run(cost2, n)
    if not ok: return None
    x = np.zeros(n+m)
    for r,bv in enumerate(basis): x[bv] = T[r,-1]
    return T[m,-1], x[:n]

def feasible_vectors(types, caps):
    """types: list of (d, acceptset, mult). returns boolean array over count vectors."""
    Tn = len(types)
    shape = tuple(t[2]+1 for t in types)
    reach = np.zeros(shape, bool); reach[(0,)*Tn] = True
    for f,c in enumerate(caps):
        acc = [i for i,t in enumerate(types) if f in t[1]]
        # local vectors
        locs = []
        def rec(k, cur, left):
            if k==len(acc):
                locs.append(tuple(cur)); return
            i = acc[k]; d = types[i][0]
            for q in range(0, min(types[i][2], left//d)+1):
                cur[i]=q; rec(k+1, cur, left-q*d)
            cur[i]=0
        rec(0, [0]*Tn, c)
        new = np.zeros(shape, bool)
        for v in locs:
            src = tuple(slice(0, shape[i]-v[i]) for i in range(Tn))
            dst = tuple(slice(v[i], shape[i]) for i in range(Tn))
            new[dst] |= reach[src]
        reach = new
    return reach

def maximal(reach):
    Tn = reach.ndim
    mx = reach.copy()
    for i in range(Tn):
        sh = np.zeros_like(reach)
        src = tuple(slice(1,None) if k==i else slice(None) for k in range(Tn))
        dst = tuple(slice(0,-1) if k==i else slice(None) for k in range(Tn))
        sh[dst] = reach[src]
        mx &= ~sh
    return np.argwhere(mx)

def leximin(types, caps, tol=1e-7):
    reach = feasible_vectors(types, caps)
    V = maximal(reach).astype(float)   # columns
    Tn = len(types); K = len(V)
    mult = np.array([t[2] for t in types], float)
    dem = np.array([t[0] for t in types], float)
    allv = np.argwhere(reach)
    D = (allv @ dem).max()
    U = (V / mult).T       # Tn x K : utility of type i under column k
    fixed = {}
    while len(fixed) < Tn:
        free = [i for i in range(Tn) if i not in fixed]
        # vars: p (K), t, slacks (Tn)
        n = K+1+Tn
        A = np.zeros((Tn+1, n)); b = np.zeros(Tn+1)
        for i in range(Tn):
            A[i,:K] = U[i]; A[i,K+1+i] = -1
            if i in fixed: b[i] = fixed[i]
            else: A[i,K] = -1
        A[Tn,:K] = 1; b[Tn] = 1
        c = np.zeros(n); c[K] = 1
        res = simplex(c, A, b)
        if res is None: raise RuntimeError('infeasible')
        t = res[0]
        newfix = []
        if len(free)==1: newfix = free
        else:
            for i in free:
                A2 = np.zeros((Tn+1, K+Tn)); b2 = np.zeros(Tn+1)
                for j in range(Tn):
                    A2[j,:K] = U[j]; A2[j,K+j] = -1
                    b2[j] = fixed[j] if j in fixed else t - 1e-10
                A2[Tn,:K] = 1; b2[Tn] = 1
                c2 = np.zeros(K+Tn); c2[:K] = U[i]
                r2 = simplex(c2, A2, b2)
                if r2 is None or r2[0] <= t + tol: newfix.append(i)
        if not newfix: raise RuntimeError('nofix')
        for i in newfix: fixed[i] = t
    u = np.array([fixed[i] for i in range(Tn)])
    E = float((u*mult*dem).sum())
    return u, E, D

if __name__ == '__main__':
    # Example 3.2 of the thesis: caps a=1,b=2 ; agents (1,{a}),(1,{b}),(2,{b}),(1,{a,b})
    print(leximin([(1,{0},1),(1,{1},1),(2,{1},1),(1,{0,1},1)], [1,2]))
    k=5
    print(leximin([(2*k,{0},1),(k+1,{0},k)], [2*k]))
