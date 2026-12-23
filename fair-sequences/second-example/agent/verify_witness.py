# Checks the timetables straight from the definition; no graph. Integers and Fractions only.
import json
from fractions import Fraction
from math import lcm
J = json.load(open('cert_words.json'))
d = J['d']; n = len(d)
L = 1
for x in d: L = lcm(L, x)
c = [L // x for x in d]
print('limits d =', d); print('weights c = L/d =', c, ' L =', L)
assert all(c[i] >= c[i + 1] for i in range(n - 1))
s = sum(Fraction(1, x - 1) for x in d)
print('sum 1/(d_i - 1) =', s, '=', float(s), '> 1:', s > 1)
for wd in J['words']:
    T = len(wd); pos = {k: [t for t, x in enumerate(wd) if x == k] for k in range(1, n + 1)}
    m = [len(pos[k]) for k in range(1, n + 1)]
    Dm = []
    for k in range(1, n + 1):
        p = pos[k]; assert p
        Dm.append(max((p[(a + 1) % len(p)] - p[a]) % T or T for a in range(len(p))))
    ok = all(Dm[k] <= d[k] for k in range(n))
    val = max(c[k] * Dm[k] for k in range(n))
    print('length', T, 'copies m =', m, 'largest gaps D =', Dm, 'all D_i <= d_i:', ok, ' value max c_i*D_i =', val,
          ' m non-increasing:', all(m[i] >= m[i + 1] for i in range(n - 1)))
