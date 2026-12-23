"""adaptive cover: python auto.py PAIR P load_a load_b ratio0 [deg]
proves E[W_first] > E[W_second] piece by piece from load_a upwards; progress in cov_PAIR.jsonl (one line per proved piece)"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import sys, json, time
from fractions import Fraction as Fr
import cover
from pairs import PAIRS

def choose_M(B, hi):
    if hi <= Fr(15, 100): return B + 14
    if hi <= Fr(30, 100): return B + 26
    if hi <= Fr(42, 100): return max(50, B + 30)
    if hi <= Fr(56, 100): return 90
    return 70

def main(name, P, a, b, ratio, deg=4, Mforce=None):
    B = max(PAIRS[name][0][0] + PAIRS[name][1][0])
    x = a; out = 'cov_%s.jsonl' % name
    while x < b:
        y = min(b, (x * ratio).limit_denominator(100000))
        if Fr(1, 2) > x and y >= Fr(1, 2): y = Fr(499, 1000) if x < Fr(499, 1000) else y
        w = y < Fr(1, 2)
        M = Mforce or choose_M(B, y)
        t = time.time()
        ok = cover.run(name, P, M, x, y, deg, weights=w, save=False)
        open(out, 'a').write(json.dumps(dict(pair=name, lo=str(x), hi=str(y), proved=ok, P=P, M=M, deg=deg, weights=w, secs=round(time.time() - t))) + '\n')
        if ok:
            x = y
        else:
            ratio = 1 + (ratio - 1) / 2
            if ratio < Fr(1001, 1000):
                print('STOP at', float(x)); return
    print('COVERED', name, float(a), float(b))

if __name__ == '__main__':
    s = sys.argv
    main(s[1], int(s[2]), Fr(s[3]), Fr(s[4]), Fr(s[5]), int(s[6]) if len(s) > 6 else 4, int(s[7]) if len(s) > 7 else None)
