"""rigorous enclosures of E[W] at single loads (pair '4s'), to compare with the table of Theorem E of the note.
python table.py load M   -> prints exact-arithmetic enclosures (rounded outwards) for F and D*"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import sys, json, math
from fractions import Fraction as Fr
import gen, check
from pairs import PAIRS
load = Fr(sys.argv[1]); M = int(sys.argv[2]); name = sys.argv[3] if len(sys.argv) > 3 else '4s'
out = {}
for tag, d in zip(('first', 'second'), PAIRS[name]):
    m1 = Fr(sum(s * w for s, w in zip(d[0], d[1])), d[2])
    kap = m1 / (2 * load)
    c = gen.make(*d, 6, M, kap, kap)
    ce, lo, hi = check.analyse(c)
    L, U = check.expect_bounds(ce, lo, hi)
    k0 = Fr(ce.k0n, 2 ** ce.e); dl = Fr(ce.dn, 2 ** ce.e)
    t = (kap - k0) / dl if dl else Fr(0)
    assert -1 <= t <= 1
    C = sum(Fr(x, 2 ** ce.K) * t ** m for m, x in enumerate(ce.C))
    a = (C + L / kap) / (2 * kap - m1); b = (C + U / kap) / (2 * kap - m1)
    fl = math.floor(a * 10 ** 6) / 10 ** 6; cu = math.ceil(b * 10 ** 6) / 10 ** 6
    out[tag] = (fl, cu)
    print(name, 'load', load, tag, d[0], 'E[W] in [%.6f, %.6f]' % (fl, cu), flush=True)
print('separated:', out['first'][0] > out['second'][1])
open('table.txt', 'a').write(json.dumps(dict(pair=name, load=str(load), M=M, **out)) + '\n')
