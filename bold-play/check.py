# Own check, straight from the rules, exact fractions. Money f, goal 1. Stake s: with chance w you have f + r s, else f - s; then divide by 1 + a.
# Bold stake: everything, or just enough that the money AFTER inflation is 1. Bold's winning chance is enclosed: unresolved branches count 0 (low) or 1 (high).
from fractions import Fraction as F
import random
def bold(f, w, r, a, depth):
    if f >= 1: return F(1), F(1)
    if f <= 0: return F(0), F(0)
    if depth == 0: return F(0), F(1)
    s = min(f, (1+a-f)/r)
    u = bold((f+r*s)/(1+a), w, r, a, depth-1); d = bold((f-s)/(1+a), w, r, a, depth-1)
    return w*u[0]+(1-w)*d[0], w*u[1]+(1-w)*d[1]
def plan(f, s, w, r, a, depth):
    assert 0 < s <= f and f+r*s <= 1+a
    u = bold((f+r*s)/(1+a), w, r, a, depth); d = bold((f-s)/(1+a), w, r, a, depth); return w*u[0]+(1-w)*d[0]
if __name__ == '__main__':
    for r, a, w, f, s in [(F(4,5),F(1,50),F(5,9),F(139009,253125),F(294491,810000)), (F(4,5),F(1,50),F(111,200),F(139009,253125),F(294491,810000)),
                          (F(9,10),F(1,20),F(10,19),F(11285631,20851360),F(1897623,5212840)), (F(2),F(1,20),F(1,3),F(147,500),F(1323,8000)), (F(2),F(1,20),F(33,100),F(147,500),F(1323,8000))]:
        lo, hi = bold(f, w, r, a, 16); p = plan(f, s, w, r, a, 16)
        print(f'r={r} a={a} w={w} average change per unit staked {float(w*(1+r)-1):+.4f} | plan at least {float(p):.6f}, bold play between {float(lo):.6f} and {float(hi):.6f} |', 'plan better' if p > hi else 'no')
    random.seed(5); ok = n = 0                                       # the family of the theorem at the fair odds
    while n < 60:
        r = F(random.randint(63, 99), 100); a = F(random.randint(1, 400), 10000); p = (1+a)/(1+r)
        if p*(1+r*p+r*p*p) >= 1: continue
        n += 1; w = 1/(1+r); f = p*p*(1+r*p+r*p*p); s = p*p*(1+r*p-p*p); h = (1-r)/r**2
        lo, hi = bold(f, w, r, a, 13 if a > F(1,500) else 19); q = plan(f, s, w, r, a, 13 if a > F(1,500) else 19)
        ok += q == w*w*(2-w*w) and q > hi and w*(1-(1-w)**3*(1-h/(1+a))) >= lo and q-w*(1-(1-w)**3*(1-h/(1+a))) == w*w*(1-w)*(2*w-1)*a/(1+a)
    print('family: ', ok, 'of', n, 'random (r, a) agree with every formula')
