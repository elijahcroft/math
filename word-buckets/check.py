# Own check of the 16-word set. Edit distance by the usual table; all pairs of words of length 8 over {A, C}.
from itertools import product
B = 'AAACAACC AACAAAAC AACACACC AACCACCC AACCCCAC ACAAAACC ACCCAAAC ACCCCACC CAAAACAA CAAACCCA CACCCCAA CCAAACAA CCAACAAA CCACACAA CCACCCCA CCCACCAA'.split()
def ed(s, t):
    row = list(range(len(t)+1))
    for i, a in enumerate(s, 1):
        prev, row[0] = row[0], i
        for j, b in enumerate(t, 1): prev, row[j] = row[j], min(row[j]+1, row[j-1]+1, prev+(a != b))
    return row[-1]
W = [''.join(w) for w in product('AC', repeat=8)]; assert len(set(B)) == 16
dB = {w: [ed(w, b) for b in B] for w in W}
def bad(r):
    n = 0; out = []
    for i, s in enumerate(W):
        for t in W[i:]:
            if ed(s, t) <= r:
                n += 1
                if not any(x <= r and y <= r for x, y in zip(dB[s], dB[t])): out.append((s, t, ed(s, t)))
    return n, out
for r in (3, 4, 5): print('r =', r, '| pairs within r, and pairs without a common word of B within r:', *bad(r))
