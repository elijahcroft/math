# Cost of the explicit path in the table of proof.md (beta = 10, two stages, infectivities 1/5 and 9/5), recomputed from the table alone.
# Every rate on a segment is linear or a product of two linear functions of time. Exact rational data; logarithms with decimal, 40 digits.
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
import re
getcontext().prec = 50
def run(text, beta, l, m2=F(2)):
    rows = [[F(x) for x in re.split(r'\s*\|\s*', r.strip().strip('|').strip())[1:]] for r in text.strip().split('\n')]
    f = F(1, 2); dec = lambda q: D(q.numerator)/D(q.denominator); ln = lambda q: dec(q).ln()
    def meanln(p, q):                            # mean of ln over the segment from p to q (values >= 0)
        if p == q: return ln(p)
        t = lambda z: dec(z)*ln(z) if z else D(0)
        return (t(q)-t(p))/dec(q-p)-1
    S = D(0); low = None
    assert rows[0][1:5] == [f*(1-1/F(beta))/2]*4
    for j, (h, y11, y12, y21, y22, a1, a2) in enumerate(rows):
        s = [y11, y12, y21, y22]; e = rows[j+1][1:5] if j+1 < len(rows) else [F(0)]*4
        Fo = lambda y: beta*(l[0]*(y[0]+y[1])+l[1]*(y[2]+y[3]))
        for g, a in ((0, a1), (1, a2)):
            b = a-(e[2*g]-s[2*g])/h; c = b-(e[2*g+1]-s[2*g+1])/h
            assert min(a, b, c) > 0
            F0, F1 = Fo(s), Fo(e); s0, s1 = f-s[2*g]-s[2*g+1], f-e[2*g]-e[2*g+1]
            intW = h*(2*F0*s0+F0*s1+F1*s0+2*F1*s1)/6                    # integral of a product of two linear functions
            S += dec(h*a)*(ln(a)-meanln(F0, F1)-meanln(s0, s1)-1)+dec(intW)
            for flux, y in ((b, 2*g), (c, 2*g+1)):
                p, q = m2*s[y], m2*e[y]
                S += dec(h*flux)*(ln(flux)-meanln(p, q)-1)+dec(h*(p+q)/2)
    # the formula: maximum over x > 0 of sum f ln(1 + l x) - x/beta (concave), so every x gives a lower bound
    A = lambda x: sum(dec(f)*ln(1+li*x) for li in l)-dec(x/beta)
    lo, hi = F(0), F(10*beta)
    for _ in range(120):
        u, v = lo+(hi-lo)/3, hi-(hi-lo)/3
        u, v = u.limit_denominator(10**18), v.limit_denominator(10**18)
        if A(u) < A(v): lo = u
        else: hi = v
        if hi-lo < F(1, 10**14): break
    return S, A(lo), len(rows)
t = open('proof.md', encoding='utf8').read(); i = t.index('| 1 | 0.434'); j = t.index('\n\n', i)
S, A, k = run(t[i:j], 10, (F(1, 5), F(9, 5)))
print(k, 'segments; cost of the path', str(S)[:26], '; value of the formula', str(A)[:26], '; path is cheaper:', S < A, 'by', str(A-S)[:10])
