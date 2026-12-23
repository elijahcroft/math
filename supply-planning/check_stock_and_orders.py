# Exact check of the first two examples on this page (fractions only), written separately from the programs in agent/.
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
# ---- A: inventory with known future capacities. x = stock before ordering, order up to y with x<=y<=x+capacity, then demand; cost h*stock + b*backlog
def levels(h, b, demands, caps, ys):
    T = len(demands)
    def L(t, y): return sum(p*(h*max(y-d, 0)+b*max(d-y, 0)) for d, p in demands[t])
    @lru_cache(None)
    def V(t, x):                       # t >= 1: optimal cost from period t with stock x before ordering
        if t == T: return F(0)
        return min(J(t, y) for y in range(x, x+caps[t-1]+1))
    @lru_cache(None)
    def J(t, y): return L(t, y)+sum(p*V(t+1, y-d) for d, p in demands[t])
    v = {y: J(0, y) for y in ys}; m = min(v.values()); return [y for y in ys if v[y] == m], v
dem = [[(0, F(4, 5)), (10, F(1, 5))], [(0, F(1))], [(2, F(1))]]
for caps in [(0, 1), (1, 0), (1, 1)]:
    a, v = levels(1, 2, dem, caps, range(-5, 25)); print('A', caps, 'optimal level', a, [str(v[y]) for y in range(4)])
st = [(6, F(8, 13)), (0, F(1, 13)), (2, F(4, 13))]
for caps in [(2, 4), (4, 2), (4, 4)]: print('A stationary', caps, levels(1, 10, [st]*3, caps, range(-5, 30))[0])
# discount 99/100, demand uniform 0..4, capacity uniform 0..6, capacities of this period and the next two are known when ordering
def style(q, left, disc=F(99, 100), h=1, b=20, D=range(5), Q=range(7), ys=range(0, 18)):
    nd, nq = len(D), len(Q)
    @lru_cache(None)
    def J(k, y, q1, q2):               # k periods left including this one, stock y after ordering, next two capacities
        c = F(sum(h*max(y-d, 0)+b*max(d-y, 0) for d in D), nd)
        if k == 1: return c
        return c+disc*sum(min(J(k-1, z, q2, n) for z in range(y-d, y-d+q1+1)) for d in D for n in (Q if k > 3 else Q[:1]))/nd/(nq if k > 3 else 1)
    r = sorted((J(left, y, *q), y) for y in ys); return r[0][1], round(float(r[1][0]-r[0][0]), 4), r[1][1]
for left in (4, 5, 6): print('A style, periods', left, '(1,1):', style((1, 1), left), '(2,0):', style((2, 0), left))
# ---- B: one component, batches of q at rate mu, holding h, products need a_i, lost-sale c_i, rate l_i. Average cost.
def solve(M, rhs):
    n = len(M); M = [r[:]+[x] for r, x in zip(M, rhs)]
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i] != 0); M[i], M[p] = M[p], M[i]
        d = M[i][i]; M[i] = [x/d for x in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0:
                f = M[r][i]; M[r] = [x-f*z for x, z in zip(M[r], M[i])]
    return [r[-1] for r in M]
def cost(N, q, mu, h, prod, make, sell):   # make[x], sell[i][x] in {0,1}; cost of the recurrent class reached from 0 (unichain: checked by solvability)
    # unknowns g, H(1..N) with H(0)=0:  g = h x + sum lost + mu*make*(H(x+q)-H(x)) + sum l*sell*(H(x-a)-H(x))
    A, rhs = [], []
    for x in range(N+1):
        row = [F(0)]*(N+1); row[0] = F(1); r = F(h*x)
        def add(y, w):
            if y: row[y] -= w
        if make[x]: add(x+q, mu); add(x, -mu)
        for (a, c, l), s in zip(prod, sell):
            if s[x]: add(x-a, l); add(x, -l)
            else: r += l*c
        A.append(row); rhs.append(r)
    try: return solve(A, rhs)[0]
    except StopIteration: return None
def enumerate_policies(N):
    prod = [(1, 5, F(1, 10)), (2, 80, F(1, 5)), (1, 100, F(1, 10))]
    q, mu, h = 2, F(1, 2), 10
    best = {}
    for mk in product((0, 1), repeat=N+1-q):
        make = list(mk)+[0]*q
        for s1 in product((0, 1), repeat=N):
            for s2 in product((0, 1), repeat=N-1):
                for s3 in product((0, 1), repeat=N):
                    sell = [(0,)+s1, (0, 0)+s2, (0,)+s3]
                    g = cost(N, q, mu, h, prod, make, sell)
                    if g is None: continue
                    mono = all(list(z) == sorted(z) for z in sell)               # thresholds in stock for every product
                    mm = list(mk) == sorted(mk, reverse=True)
                    for key, ok in (('all', True), ('rule of thumb 1', all(list(z) == sorted(z) for z in sell[:2]) and all(list(sell[2][p::2]) == sorted(sell[2][p::2]) for p in (0, 1)) and all(mk[p::2] == tuple(sorted(mk[p::2], reverse=True)) for p in (0, 1))), ('thresholds for products 1 and 2, anything else free', all(list(z) == sorted(z) for z in sell[:2]))):
                        if ok and (key not in best or g < best[key][0]): best[key] = (g, make, sell)
    for k, v in best.items(): print('B', k, v[0], float(v[0]), v[1], v[2])
if __name__ == '__main__':
    import sys
    enumerate_policies(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
