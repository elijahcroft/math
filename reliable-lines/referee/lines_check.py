# Referee's own exact check for lines_proof.md. Integers / Fractions only.
import sys, itertools
from fractions import Fraction as F

def counts(k, N):
    # a[m] = number of 0/1 strings of length m with no k zeros in a row (0 = failed part)
    # computed by a state machine, NOT by the recurrence in the text
    a = []
    st = [0]*k; st[0] = 1      # st[j] = strings ending in exactly j zeros
    for m in range(N+1):
        a.append(sum(st))
        new = [0]*k
        new[0] = sum(st)
        for j in range(k-1): new[j+1] = st[j]
        st = new
    return a

def brute_I(k, n):
    # numerator of I^c(i) * 2^(n-1), by enumeration
    def works(s):
        run = 0
        for c in s:
            run = run+1 if c == 0 else 0
            if run >= k: return 0
        return 1
    res = []
    for i in range(1, n+1):
        tot = 0
        for rest in itertools.product((0,1), repeat=n-1):
            s1 = rest[:i-1]+(1,)+rest[i-1:]
            s0 = rest[:i-1]+(0,)+rest[i-1:]
            tot += works(s1)-works(s0)
        res.append(tot)
    return res

print("== A. formula I(i)=2[R(i-1)R(n-i)-R(n)] against enumeration")
ok = True
for k in range(2, 6):
    for n in range(1, 15):
        a = counts(k, n)
        br = brute_I(k, n)
        fo = [2*a[i-1]*a[n-i] - 2*a[n] for i in range(1, n+1)]   # times 2^(n-1)... check scale
        # I = 2[R(i-1)R(n-i)-R(n)], R(m)=a[m]/2^m  -> I*2^(n-1) = a[i-1]a[n-i] - a[n]/... compute exactly
        fo = [F(2*a[i-1]*a[n-i], 2**(n-1)) - F(2*a[n], 2**n) for i in range(1, n+1)]
        if [F(b, 2**(n-1)) for b in br] != fo: ok = False; print("MISMATCH", k, n)
print("ok" if ok else "FAIL")

print("== B. recurrence (1) and closed forms, R as exact fractions")
ok = True
for k in range(3, 40):
    a = counts(k, 4*k+5); x = F(1, 2**(k+1))
    R = [F(a[m], 2**m) for m in range(len(a))]
    if R[k] != 1-2*x: ok = False
    for m in range(k, 4*k+4):
        if R[m+1] != R[m]-x*R[m-k]: ok = False
    for s in range(0, k+1):
        if R[k+s] != 1-(2+s)*x: ok = False
        if R[2*k+s] != 1-(k+2+s)*x+F(s*(s+3), 2)*x*x: ok = False
    if R[2*k-3] != 1-(k-1)*x: ok = False
print("ok" if ok else "FAIL")

# polynomial arithmetic in an indeterminate X (lists of Fractions), k numeric
def padd(p, q):
    n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0)+(q[i] if i < len(q) else 0) for i in range(n)]
def pmul(p, q):
    r = [F(0)]*(len(p)+len(q)-1)
    for i, u in enumerate(p):
        for j, v in enumerate(q): r[i+j] += u*v
    return r
def pneg(p): return [-u for u in p]
def trim(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return p

print("== C. polynomial identities with x an indeterminate (R(m) from recurrence as polynomials), k=3..40")
ok = True
for k in range(3, 41):
    R = [[F(1)] for _ in range(k)]
    R.append([F(1), F(-2)])
    for m in range(k, 3*k+1):
        R.append(padd(R[m], pneg(pmul([F(0), F(1)], R[m-k]))))
    # Step 2
    d = trim(padd(pmul(R[2*k], R[3*k-3]), pneg(pmul(R[2*k-3], R[3*k]))))
    if d != [0, 0, 0, F(3*k*(k+1), 2)]: ok = False; print("step2 FAIL", k, d)
    # Step 4
    d = trim(padd(pmul(pmul(R[2*k-3], R[2*k-3]), R[3*k-2]), pneg(pmul(R[3*k-3], R[3*k-3]))))
    want = trim([0, 0, F((k-1)*(k+2), 2), -F(k**3+k*k-2*k+2), F(k**4-7*k*k+6*k-4, 4)])
    if d != want: ok = False; print("step4 FAIL", k, d, want)
    # closed forms as polynomials (so they hold identically, not only at x=2^-(k+1))
    for s in range(0, k+1):
        if trim(R[2*k+s]) != trim([F(1), -F(k+2+s), F(s*(s+3), 2)]): ok = False; print("R(2k+s) FAIL", k, s)
print("ok" if ok else "FAIL")
print("   note: as polynomials in X the recurrence does not know x=2^-(k+1); identities hold for the formal recurrence.")

print("== D. Steps 1-5 numerically exact, and bracket of Step 4")
ok = True
for k in range(3, 26):
    N = 12*k
    a = counts(k, N); x = F(1, 2**(k+1))
    R = [F(a[m], 2**m) for m in range(N+1)]
    f = {l: R[l-k]/R[l] for l in range(k, N+1)}
    m_ = f[3*k-3]
    if not all(f[l] < f[l+1] for l in range(2*k, 3*k-1)): ok = False; print("step1", k)
    if not f[3*k] > m_: ok = False; print("step2", k)
    if not all(f[l] > m_ for l in range(3*k-1, N+1)): ok = False; print("step5", k)
    if not m_*(1-x*m_)**k < 1: ok = False; print("step4", k)
    if not (1-x*m_)**3 < R[2*k]/R[2*k-3]: ok = False; print("step4a", k)
    if not m_ == max(f[l] for l in range(2*k, 3*k-2)): ok = False; print("m max", k)
print("ok" if ok else "FAIL")

print("== E. Conjecture 2 and 3 directly, all n up to NMAX, places up to ceil(n/2) (middle part included)")
def less(a, n, i, j):  # I(i) < I(j)
    return a[i-1]*a[n-i] < a[j-1]*a[n-j]
for k in range(3, 13):
    NMAX = 40*k
    a = counts(k, NMAX)
    bad2 = []; bad3 = []; eq = 0
    for n in range(1, NMAX+1):
        top = (n+1)//2
        for i in range(2*k+1, 3*k-1):
            if i+1 <= top and not less(a, n, i, i+1): bad2.append((n, i))
        if 2*k+1 <= top and not less(a, n, 2*k+1, 2*k-1): bad3.append(n)
    print("k=%d n<=%d  Conj2 failures: %s   Conj3 failures (n): %s" % (k, NMAX, bad2[:5], bad3[:5]))

print("== F. Conjecture 3, k=4,5,6: the text's finite check, and k>=7 inequalities")
for k in (3, 4, 5, 6):
    N = 30*k
    a = counts(k, N); x = F(1, 2**(k+1))
    R = [F(a[m], 2**m) for m in range(N+1)]
    f = {l: R[l-k]/R[l] for l in range(k, N+1)}
    V = max(f[l] for l in range(2*k+1, 3*k+1))
    c1 = V*(1-x*V)**k >= 1
    c2 = (1-x*V)**2 > R[2*k]/R[2*k-2]
    c3 = f[2*k] <= V
    print("k=%d  V(1-xV)^k>=1: %s  (1-xV)^2>R(2k)/R(2k-2): %s  f(2k)<=V: %s  max f(l), l>3k, <=V: %s"
          % (k, c1, c2, c3, max(f[l] for l in range(3*k+1, N+1)) <= V))
ok = True
for k in range(7, 200):
    x = F(1, 2**(k+1)); b = 1+2*(k+1)*x
    if not (k*x*b < 1 and k*b*b <= 2*(k+1) and (4*k*k+5*k)*x <= 1): ok = False; print("k>=7 FAIL", k)
    C = 1/(1-k*x*b)
    if not (1-x*C)**2 > 1-2*x/(1-k*x): ok = False; print("final FAIL", k)
    if not 1/(1-(k+1)*x) <= b: ok = False
print("k>=7 side conditions, k=7..199:", "ok" if ok else "FAIL")
for k in (4, 5, 6):
    x = F(1, 2**(k+1)); b = 1+2*(k+1)*x; C = 1/(1-k*x*b)
    print("   (general bound applied to k=%d would give: %s)" % (k, (1-x*C)**2 > 1-2*x/(1-k*x)))
