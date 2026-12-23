"""Independent check of the statements by brute force (not part of the proof).

Random binary trees as graphs, all characters. The score is computed from the definition
(minimum over all states of the inner vertices), not with Fitch's algorithm.
  python check_numbers.py
"""
import itertools, random

def random_tree(n, rng):
    """Edge list; leaves are 0..n-1, inner vertices n..2n-3."""
    edges = [(0, n), (1, n), (2, n)]
    for leaf in range(3, n):
        a, b = edges.pop(rng.randrange(len(edges)))
        w = n + leaf - 2
        edges += [(a, w), (b, w), (leaf, w)]
    return edges

def scores(n, edges):
    best = [10**9] * (1 << n)
    for s in range(1 << (2 * n - 2)):
        c = sum(((s >> a) ^ (s >> b)) & 1 for a, b in edges)
        f = s & ((1 << n) - 1)
        if c < best[f]:
            best[f] = c
    return best

def splits(n, edges):
    adj = {}
    for a, b in edges:
        adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
    out = set()
    for a, b in edges:
        seen, stack = {a, b}, [b]
        while stack:
            for w in adj[stack.pop()]:
                if w not in seen: seen.add(w); stack.append(w)
        side = frozenset(v for v in seen - {a} if v < n)
        out.add(side if 0 not in side else frozenset(range(n)) - side)
    return out

rng = random.Random(1)
few = tight = total = 0
for n in (5, 6, 7, 8, 9):
    data = [(splits(n, e), scores(n, e)) for e in (random_tree(n, rng) for _ in range(4))]
    for _, X in data:
        assert sorted(X) == sorted(data[0][1])                       # Steel
        for f in range(1 << n):
            low = sum(X[f ^ (1 << v)] == X[f] - 1 for v in range(n))
            S = sum(1 - (X[f ^ (1 << v)] - X[f]) for v in range(n))
            assert S <= 4 * X[f]                                      # Lemma 1(a)
            if X[f] >= 1 and n >= 4 * X[f] + 1: assert S <= 4 * X[f] - 1  # Lemma 1(c)
            ones = bin(f).count('1')
            if X[f] >= 1 and low >= 2 * X[f] - 1:                     # the new lemma
                assert min(ones, n - ones) <= X[f]; few += 1
    for (s, X), (s2, Y) in itertools.permutations(data, 2):
        if s == s2: continue
        for k in range(1, n):
            A = [f for f in range(1 << n) if X[f] == k]
            B = [f for f in range(1 << n) if X[f] <= k]
            if n >= 4 * k + 1: assert sum(X[f] for f in B) < sum(Y[f] for f in B); total += 1
            if n >= 6 * k - 2: assert sum(X[f] for f in A) < sum(Y[f] for f in A); total += 1
            for f in A:
                if Y[f] > k:
                    tight = max(tight, sum(X[f ^ (1 << v)] == k - 1 for v in range(n)) - (2 * k - 2))
print('ok;', few, 'characters with at least 2k-1 lowering leaves;', total,
      'comparisons of totals; largest (lowering leaves - (2k-2)) when Y > k:', tight)
