# Explicit failures of Conjecture 1: I(tk+1) < I(i) for all i > tk+1 (i <= n/2). Exact integers.
import sys
def counts(k, N):
    a = []; st = [0]*k; st[0] = 1
    for m in range(N+1):
        a.append(sum(st)); new = [0]*k; new[0] = sum(st)
        for j in range(k-1): new[j+1] = st[j]
        st = new
    return a
for k in range(2, 11):
    NMAX = 700 if k <= 6 else 1200
    a = counts(k, NMAX)
    first = None; bad_t = {}
    k3fail = []
    for n in range(1, NMAX+1):
        top = n//2          # strict reading i <= n/2
        t = 0
        while t*k+1 < top:
            j = t*k+1
            lhs = a[j-1]*a[n-j]
            for i in range(j+1, top+1):
                if not lhs < a[i-1]*a[n-i]:
                    if first is None: first = (n, t, i, lhs == a[i-1]*a[n-i])
                    if t not in bad_t: bad_t[t] = (n, i)
                    break
            t += 1
    print("k=%d n<=%d first failure (n,t,i,equal?): %s ; failing t -> first (n,i): %s" % (k, NMAX, first, dict(sorted(bad_t.items())[:8])))
# k=3 Conjecture 3 statement by n
a = counts(3, 300)
holds = [n for n in range(13, 301) if a[6]*a[n-7] < a[4]*a[n-5]]
print("k=3: I(7)<I(5) holds for n in", holds, "(n from 13 to 300, middle part counted)")
