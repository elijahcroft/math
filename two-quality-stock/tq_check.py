# Referee's own exact test of twoquality.md (integer stocks and demand, exact fractions).
# Model of the thesis, eqs (4.1)-(4.3): state (y, x) before ordering, capacity K known.
import sys, random
from fractions import Fraction as F
from functools import lru_cache
sys.setrecursionlimit(100000)

def make(P, relaxed):
    hr, hs, pi, b, cr, cs, a, dem, cap, Q = P
    @lru_cache(maxsize=None)
    def EV(j, y, x):            # expectation over next capacity
        if j == 0: return F(0)
        return sum(p*V(j, K, y, x) for K, p in cap)
    @lru_cache(maxsize=None)
    def V(j, K, y, x):
        best = None
        for qr in range(Q+1):
            for qs in range(K+1):
                w = x+qs
                tot = cr*qr+cs*qs
                for s, p in dem:
                    l0 = min(w, max(s-y, 0))
                    ls = range(w+1) if relaxed else (l0,)
                    bl = None
                    for l in ls:
                        yy = y-s+l
                        c = hr*max(yy, 0)+b*max(-yy, 0)+hs*(w-l)+pi*l+a*EV(j-1, yy+qr, w-l)
                        if bl is None or c < bl: bl = c
                    tot += p*bl
                if best is None or tot < best: best = tot
        return best
    return V

def L_thesis(P, y, x):
    # single period cost exactly as printed in (4.1), for integer demand
    hr, hs, pi, b, cr, cs, a, dem, cap, Q = P
    t = F(0)
    for s, p in dem:
        if s <= y: t += p*(hr*(y-s)+hs*x)
        elif s <= y+x: t += p*(hs*(x+y-s)+pi*(s-y))
        else: t += p*(b*(s-y-x)+pi*x)
    return t

def rand_params(rng, equal, cond):
    while True:
        hs = F(rng.randint(0, 6)); hr = hs if equal else hs+rng.randint(1, 8)
        pi = F(rng.randint(0, 12)); b = pi+rng.randint(0, 12)
        cr = F(rng.randint(0, 6)); cs = F(rng.randint(0, 6))
        a = F(rng.choice([1, 1, 9, 19, 1]), rng.choice([1, 2, 10, 20, 1])); a = min(a, F(1))
        D = rng.randint(1, 3); ws = [rng.randint(0, 3) for _ in range(D+1)]
        if sum(ws) == 0: continue
        dem = tuple((s, F(ws[s], sum(ws))) for s in range(D+1) if ws[s])
        KM = rng.randint(0, 2); wk = [rng.randint(0, 2) for _ in range(KM+1)]
        if sum(wk) == 0: continue
        cap = tuple((k, F(wk[k], sum(wk))) for k in range(KM+1) if wk[k])
        n = rng.randint(1, 3)
        ok = (b-pi+hs >= (hr-hs)*sum(a**i for i in range(1, n)))
        if cond is not None and ok != cond: continue
        return (hr, hs, pi, b, cr, cs, a, dem, cap, 2), n

def run(seed, cases, equal, cond):
    rng = random.Random(seed)
    st = dict(cmp=0, conj_viol=0, VW=0, VW_diff=0, s2=0, s2_bad=0, s3=0, s3_bad=0, conv=0, convV_bad=0, convW_bad=0, L_bad=0)
    ex = {}
    for _ in range(cases):
        P, n = rand_params(rng, equal, cond)
        hr, hs, pi, b, cr, cs, a, dem, cap, Q = P
        V = make(P, False); W = make(P, True)
        Ks = [k for k, _ in cap]
        for y in range(-3, 4):
            for x in range(0, 3):
                # one-period cost against the printed formula (K=0 forces w=x; with cr>=0, Q order is free so compare qr=0 only when cr>0 or n=1)
                for K in Ks:
                    for j in range(1, n+1):
                        v = V(j, K, y, x); w_ = W(j, K, y, x)
                        st['VW'] += 1
                        if v != w_:
                            st['VW_diff'] += 1; ex.setdefault('VW', (P, j, K, y, x, v, w_))
                        for e in (1, 2, 3):
                            st['cmp'] += 1
                            if V(j, K, y+e, x) > V(j, K, y, x+e):
                                st['conj_viol'] += 1; ex.setdefault('conj', (P, j, K, y, x, e))
                            # step 2 and step 3 for W
                            st['s2'] += 1
                            if W(j, K, y, x+e) > W(j, K, y+e, x)+pi*e:
                                st['s2_bad'] += 1; ex.setdefault('s2', (P, j, K, y, x, e))
                            st['s3'] += 1
                            if W(j, K, y+e, x)-W(j, K, y, x+e) > (hr-hs)*e*sum(a**i for i in range(j)):
                                st['s3_bad'] += 1; ex.setdefault('s3', (P, j, K, y, x, e))
                        # midpoint convexity on the lattice, directions (dy,dx)
                        for dy, dx in ((1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2), (2, -1), (1, -2)):
                            if x-dx < 0 or x+dx < 0: continue
                            st['conv'] += 1
                            if V(j, K, y+dy, x+dx)+V(j, K, y-dy, x-dx) < 2*v:
                                st['convV_bad'] += 1; ex.setdefault('convV', (P, j, K, y, x, dy, dx))
                            if W(j, K, y+dy, x+dx)+W(j, K, y-dy, x-dx) < 2*w_:
                                st['convW_bad'] += 1; ex.setdefault('convW', (P, j, K, y, x, dy, dx))
        # printed formula (4.1) against my per-unit accounting, one period, no orders possible
        P1 = (hr, hs, pi, b, F(0), F(0), a, dem, ((0, F(1)),), 0)
        V1 = make(P1, False)
        for y in range(-3, 5):
            for x in range(0, 4):
                if V1(1, 0, y, x) != L_thesis(P1, y, x): st['L_bad'] += 1
    return st, ex

if __name__ == '__main__':
    mode = sys.argv[1]; seed = int(sys.argv[2]); cases = int(sys.argv[3])
    equal, cond = {'equal': (True, None), 'cond': (False, True), 'nocond': (False, False)}[mode]
    st, ex = run(seed, cases, equal, cond)
    print(mode, seed, cases, st)
    for k, v in ex.items(): print("  first example", k, ":", v)
