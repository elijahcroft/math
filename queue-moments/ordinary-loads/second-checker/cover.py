"""driver: python cover.py PAIR P M load_lo load_hi [deg] [w]   (w = use the weights r^(-2x), needs load < 1/2)
writes certificates to certs/ and appends the verdict to results.jsonl"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import sys, json, time
from fractions import Fraction as Fr
import gen, check
from pairs import PAIRS

def best_r(sizes, wnum, wden, kmin):
    """largest r = p/2000 > 1 with (E r^S - 1)/kmin <= 2(r-1)/(r+1) (exact test; check.py repeats it)"""
    best = None
    for p in range(2001, 6000):
        r = Fr(p, 2000)
        if (sum(Fr(w, wden) * r ** s for w, s in zip(wnum, sizes)) - 1) / kmin <= 2 * (r - 1) / (r + 1):
            best = (p, 2000)
        elif best: break
    return best

def run(name, P, M, l0, l1, deg=4, weights=False, swap=False, save=True):
    t0 = time.time()
    first, second = PAIRS[name]
    certs = []
    for tag, (sz, wn, wd) in zip('AB', (first, second)):
        m1 = Fr(sum(s * w for s, w in zip(sz, wn)), wd)
        c = gen.make(sz, wn, wd, P, M, m1 / (2 * l1), m1 / (2 * l0), deg)
        certs.append(c)
        if save:
            json.dump(c, open('certs/' + ('%s_%s_%s_%s.json' % (name, tag, l0, l1)).replace('/', 'o'), 'w'))
    rs = [None, None]
    if weights:
        ce = check.Cert(certs[0]); kmin = Fr(ce.k0n - ce.dn, 2 ** ce.e)
        rs = [best_r(sz, wn, wd, kmin) for (sz, wn, wd) in (first, second)]
    if swap: certs = certs[::-1]; rs = rs[::-1]
    ok, info = check.compare(certs[0], certs[1], rs[0], rs[1])
    info.update(pair=name, P=P, M=M, deg=deg, r=rs, proved=ok, swap=swap, req=[str(l0), str(l1)], secs=round(time.time() - t0))
    open('results.jsonl', 'a').write(json.dumps(info) + '\n')
    return ok

if __name__ == '__main__':
    a = sys.argv
    run(a[1], int(a[2]), int(a[3]), Fr(a[4]), Fr(a[5]), int(a[6]) if len(a) > 6 else 4, 'w' in a[7:], 'swap' in a[7:])
