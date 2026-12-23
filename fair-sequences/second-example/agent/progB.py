# PROGRAM B (written separately from progA.js; Python, integers only).
# usage: python progB.py d1,d2,... tight loose K [certificate prefix]
#
# Model.  A state is the vector of "slack" r_k = number of steps within which symbol k must be played
# (1 <= r_k <= d_k; r_k = d_k right after k was played).  One step: play one symbol s, allowed only if no
# other symbol has slack 1; then every other slack drops by one and r_s = d_s.  Every circular word with all
# gaps of symbol k at most d_k, read from any place, is an infinite walk from the state "all slacks = d_k",
# and it is periodic, so it ends in a closed walk.  Symbols with the same limit are not told apart: inside
# such a block the slacks are kept sorted (ascending).
#
# Discarded at once (sound: such a state has no infinite continuation): states in which, for some L <= LMAX,
# the symbols need more than L plays in the next L steps (symbol k needs one play by step r_k, r_k+d_k, ...).
#
# Then: delete repeatedly every state with no move left (no infinite continuation), then repeatedly every
# state with no move into it (not on any closed walk).  What remains is checked to be a disjoint union of
# simple cycles, and the copies are counted on each cycle.
# Also checked, if a certificate is given: phi(v) <= phi(u) + K*w - 1 on every move.
import sys, json
import numpy as np

d = sorted(int(x) for x in sys.argv[1].split(','))
tight, loose, K = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
pre = sys.argv[5] if len(sys.argv) > 5 else None
n = len(d); LMAX = 196
D = np.array(d, dtype=np.int64)
blocks = []                       # (first index, last index+1) of every block of equal limits
i = 0
while i < n:
    j = i
    while j < n and d[j] == d[i]: j += 1
    blocks.append((i, j)); i = j
blk_of = [b for b, (lo, hi) in enumerate(blocks) for _ in range(lo, hi)]
radix = np.ones(n, dtype=np.int64)
for k in range(1, n): radix[k] = radix[k - 1] * d[k - 1]
assert int(radix[-1]) * d[-1] < 2 ** 62

def key_of(R):                    # same numbering as the certificate: ages a_k = d_k - r_k, block ages descending
    return ((D[None, :] - R) * radix[None, :]).sum(axis=1)

def feasible(R):                  # counting condition, vectorised
    m = R.shape[0]
    rows = np.arange(m, dtype=np.int64) * (LMAX + 1)
    parts = []
    for k in range(n):
        t = R[:, k]
        j = 0
        while True:
            tt = t + j * d[k]
            ok = tt <= LMAX
            if not ok.any(): break
            parts.append(rows[ok] + tt[ok]); j += 1
    need = np.bincount(np.concatenate(parts), minlength=m * (LMAX + 1)).reshape(m, LMAX + 1)
    cum = np.cumsum(need, axis=1)
    return (cum <= np.arange(LMAX + 1)[None, :]).all(axis=1)

index = {}                        # key -> state number
start = np.array([d], dtype=np.int64)
index[int(key_of(start)[0])] = 0
frontier = start; frontier_id = np.array([0], dtype=np.int64)
src, dst, lab = [], [], []
nstates = 1
CH = 60000
while frontier.shape[0]:
    new_states = []; new_ids = []
    for c0 in range(0, frontier.shape[0], CH):
        F = frontier[c0:c0 + CH]; Fid = frontier_id[c0:c0 + CH]
        ones = (F == 1)
        nones = ones.sum(axis=1)
        for s in range(n):
            lo, hi = blocks[blk_of[s]]
            can = (nones - ones[:, s]) == 0          # no OTHER symbol is due now
            if s > lo: can &= F[:, s] != F[:, s - 1]  # equal slacks in a block: one representative
            if not can.any(): continue
            R = F[can] - 1
            # symbol s leaves its place; the block stays sorted ascending, the fresh slack d goes last
            if s < hi - 1: R[:, s:hi - 1] = R[:, s + 1:hi]
            R[:, hi - 1] = d[s]
            ids = Fid[can]
            good = feasible(R)
            R = R[good]; ids = ids[good]
            keys = key_of(R).tolist(); idl = ids.tolist()
            b = blk_of[s]
            for t, kk in enumerate(keys):
                v = index.get(kk)
                if v is None:
                    v = nstates; index[kk] = v; nstates += 1
                    new_states.append(R[t]); new_ids.append(v)
                src.append(idl[t]); dst.append(v); lab.append(b)
    if new_states:
        frontier = np.array(new_states, dtype=np.int64); frontier_id = np.array(new_ids, dtype=np.int64)
    else:
        frontier = np.zeros((0, n), dtype=np.int64)
src = np.array(src, dtype=np.int64); dst = np.array(dst, dtype=np.int64); lab = np.array(lab, dtype=np.int64)
E = len(src)
print('limits', d, ' explored states', nstates, ' moves', E)

bt = [b for b, (lo, hi) in enumerate(blocks) if d[lo] == tight][0]
bl = [b for b, (lo, hi) in enumerate(blocks) if d[lo] == loose][0]
st, sl = blocks[bt][1] - blocks[bt][0], blocks[bl][1] - blocks[bl][0]
w = np.where(lab == bl, st, 0) - np.where(lab == bt, sl, 0)

if pre:
    ck = np.fromfile(pre + '_keys.f64', dtype=np.float64).astype(np.int64)
    cp = np.fromfile(pre + '_phi.i32', dtype=np.int32).astype(np.int64)
    print('certificate: states', len(ck), ' same set of states as explored here:', len(ck) == nstates and all(int(k) in index for k in ck.tolist()))
    phi = np.zeros(nstates, dtype=np.int64); seen = np.zeros(nstates, dtype=bool)
    for kk, p in zip(ck.tolist(), cp.tolist()):
        v = index.get(kk)
        if v is not None: phi[v] = p; seen[v] = True
    bad = int((phi[dst] > phi[src] + K * w - 1).sum())
    print('certificate: states without a value', int((~seen).sum()), ' moves violating phi(v) <= phi(u) + %d*w - 1:' % K, bad)
    print('CERTIFICATE', 'ACCEPTED' if bad == 0 and seen.all() else 'REJECTED')

# trimming
alive = np.ones(nstates, dtype=bool)
while True:                        # states with no move left
    outdeg = np.bincount(src[alive[src] & alive[dst]], minlength=nstates)
    kill = alive & (outdeg == 0)
    if not kill.any(): break
    alive[kill] = False
print('states with an infinite continuation', int(alive.sum()))
core = alive.copy()
while True:                        # states nothing leads into (and again states with no move left)
    em = core[src] & core[dst]
    indeg = np.bincount(dst[em], minlength=nstates); outdeg = np.bincount(src[em], minlength=nstates)
    kill = core & ((indeg == 0) | (outdeg == 0))
    if not kill.any(): break
    core[kill] = False
em = core[src] & core[dst]
indeg = np.bincount(dst[em], minlength=nstates); outdeg = np.bincount(src[em], minlength=nstates)
cs = np.nonzero(core)[0]
print('states left after trimming', len(cs), ' moves', int(em.sum()), ' every state has exactly one move in and one out:', bool((indeg[cs] == 1).all() and (outdeg[cs] == 1).all()))
if (indeg[cs] == 1).all() and (outdeg[cs] == 1).all():
    nxt = {}; lb = {}
    for u, v, b in zip(src[em].tolist(), dst[em].tolist(), lab[em].tolist()): nxt[u] = v; lb[u] = b
    todo = set(cs.tolist()); allok = True
    while todo:
        u0 = min(todo); u = u0; cnt = [0] * len(blocks); L = 0
        while True:
            todo.discard(u); cnt[lb[u]] += 1; L += 1; u = nxt[u]
            if u == u0: break
        W = st * cnt[bl] - sl * cnt[bt]
        allok &= W > 0
        print(' cycle of length', L, ' copies per limit:', ' '.join('%d:%d' % (d[blocks[b][0]], cnt[b]) for b in range(len(blocks))), ' %d*[%d] - %d*[%d] = %d' % (st, loose, sl, tight, W))
    print('RESULT:', 'on every closed walk  copies(%d)/%d > copies(%d)/%d' % (loose, sl, tight, st) if allok else 'NOT forced')
else:
    print('RESULT: remaining part is not a union of simple cycles; use the certificate line only')
