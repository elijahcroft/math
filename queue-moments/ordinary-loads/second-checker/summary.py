"""reads results.jsonl; for every pair merges the PROVED pieces (exact end points) into maximal intervals of load"""
import json
from fractions import Fraction as Fr
from pairs import RAW
res = {}
for line in open('results.jsonl'):
    r = json.loads(line)
    if not r['proved'] or r['swap']: continue
    n, a, b = RAW[r['pair']]
    m1 = sum(Fr(p) * s for s, p in a.items())
    lo = m1 / (2 * Fr(r['kmax'])); hi = m1 / (2 * Fr(r['kmin']))
    res.setdefault(r['pair'], []).append((lo, hi, r['P'], r['M']))
for k, v in res.items():
    v.sort()
    merged = []
    for lo, hi, P, M in v:
        if merged and lo <= merged[-1][1]:
            merged[-1][1] = max(merged[-1][1], hi); merged[-1][2] += 1
        else:
            merged.append([lo, hi, 1])
    n, a, b = RAW[k]
    print(k, 'n=%d' % n, 'first', {s: str(p) for s, p in a.items()}, '> second', {s: str(p) for s, p in b.items()})
    for lo, hi, cnt in merged:
        print('    proved for all loads in [%s, %s] = [%.6f, %.6f]  (%d pieces)' % (lo, hi, lo, hi, cnt))
