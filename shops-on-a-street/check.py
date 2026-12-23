# Own check, from the model only. Customers spread evenly on [0,1]; cost of shop j for the customer at y: (1-a)|s_j - y| + a * (customers of j).
# The split is found by floating point, then solved exactly in fractions and VERIFIED: every customer uses a cheapest shop (tested at all break points).
from fractions import Fraction as F
def split(s, a, fl=False):
    s = sorted(s); n = len(s); S = [float(x) for x in s]; A = float(a)
    # total of convex functions: solve cost_j(b_j) = cost_{j+1}(b_j) by Newton steps on the pattern of signs
    b = [(S[j]+S[j+1])/2 for j in range(n-1)]
    def solve(sg, s, a, one):                    # sg[j] = (sign for |s_j-y|, sign for |s_{j+1}-y|) : |s-y| = e (s-y)
        # (1-a)(e1(s_j-b_j) - e2(s_{j+1}-b_j)) + a((b_j-b_{j-1}) - (b_{j+1}-b_j)) = 0
        d = []; r = []
        for j in range(n-1):
            e1, e2 = sg[j]; d.append((1-a)*(e2-e1)+2*a); r.append(-(1-a)*(e1*s[j]-e2*s[j+1])+(a*one if j == n-2 else 0))
        c = [None]*(n-1); g = [None]*(n-1)       # tridiagonal, off-diagonals -a
        for j in range(n-1):
            m = d[j]-(-a)*(c[j-1] if j else 0)*1 if j else d[j]
            c[j] = -a/m; g[j] = (r[j]+a*(g[j-1] if j else 0))/m
        x = [0]*(n-1); x[-1] = g[-1]
        for j in range(n-3, -1, -1): x[j] = g[j]-c[j]*x[j+1]
        return x
    for it in range(200):
        sg = [(1 if S[j] > b[j] else -1, 1 if S[j+1] > b[j] else -1) for j in range(n-1)]
        nb = solve(sg, S, A, 1.0)
        if max(abs(x-y) for x, y in zip(nb, b)) < 1e-13: break
        b = [0.5*x+0.5*y for x, y in zip(nb, b)] if it > 20 else nb
    if fl: return s, [0.0]+b+[1.0]
    x = solve(sg, s, a, F(1)); return s, [F(0)]+x+[F(1)]
def verify(s, b, a):
    n = len(s); L = [b[j+1]-b[j] for j in range(n)]; assert min(L) > 0
    cost = lambda j, y: (1-a)*abs(s[j]-y)+a*L[j]
    for j in range(n):
        for y in [b[j], b[j+1]]+[t for t in s if b[j] < t < b[j+1]]:
            assert cost(j, y) == min(cost(i, y) for i in range(n)), 'not an equilibrium'
    return L
def factor(s, i, x, a, fl=False):                 # facility i (from 0) moves to x: new load / old load
    t = s[:i]+s[i+1:]+[x]; st, b = split(t, a, fl); so, bo = split(s, a, fl)
    if not fl: L, Lo = verify(st, b, a), verify(so, bo, a)
    else: L = [b[j+1]-b[j] for j in range(len(s))]; Lo = [bo[j+1]-bo[j] for j in range(len(s))]
    return L[st.index(x if not fl else x)]/Lo[i]
def pairs(n):
    k = (n+1)//2
    if n % 2 == 0: return [F(2*(j//2)+1, n) for j in range(n)]
    full = [F(2*(j//2)+1, 2*k) for j in range(2*k)]; full.pop(k); return full
if __name__ == '__main__':
    s = pairs(11); print('n = 11 places in twelfths:', [int(12*x) for x in s])
    for a, x2, x10 in [(F(1,2), F(10447,47080), F(109519,141432)), (F(9,10), F(78727,413896), F(101578653,126471560))]:
        f2, f10 = factor(s, 1, x2, a), factor(s, 9, x10, a)
        fl = [float(x) for x in s]; G = 1200
        best = [max((factor(fl, i, (g+.5)/G, float(a), True), (g+.5)/G) for g in range(G)) for i in range(11)]
        print('a =', a, '| facility 2:', f2, float(f2), '| facility 10:', f10, float(f10)); print('   best factor on a grid of', G, 'targets, facilities 1..11:', ' '.join('%.5f' % v for v, _ in best))
