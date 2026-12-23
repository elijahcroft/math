# Independent confirmation of explicit failures of Conjecture 1, straight from the definition:
# I^c(i) * 2^(n-1) = #(working states with part i working) - #(working states with part i failed).
from fractions import Fraction as F
def count_fixed(k, n, i, val):
    # strings s_1..s_n in {0,1}, s_i = val, no k zeros in a row
    st = {0: 1}  # current zero-run length -> count
    for p in range(1, n+1):
        new = {}
        for run, c in st.items():
            for b in ((val,) if p == i else (0, 1)):
                r = run+1 if b == 0 else 0
                if r >= k: continue
                new[r] = new.get(r, 0)+c
        st = new
    return sum(st.values())
def Inum(k, n, i): return count_fixed(k, n, i, 1)-count_fixed(k, n, i, 0)

def allfail(k, nlo, nhi, strict=True):
    out = []
    for n in range(nlo, nhi+1):
        top = n//2 if strict else (n+1)//2
        I = {i: Inum(k, n, i) for i in range(1, top+1)}
        t = 1
        while t*k+1 < top:
            j = t*k+1
            bad = [i for i in range(j+1, top+1) if not I[j] < I[i]]
            if bad: out.append((n, t, bad))
            t += 1
    return out
for k, hi in ((3, 110), (4, 100), (5, 110)):
    fl = allfail(k, k, hi)
    print("k=%d, all failures (n, t, list of i) for n<=%d, t>=1:" % (k, hi))
    for z in fl: print("   ", z)
k, n = 3, 72
a, b = Inum(k, n, 34), Inum(k, n, 36)
print("k=3 n=72: I(34)*2^71 =", a); print("          I(36)*2^71 =", b); print("   difference I(34)-I(36) =", a-b, "/ 2^71 ; relative", float(F(a-b, b)))
# the authors' grid: k=3..8, n<=50 and n=60,70,...,200
print("failures inside the authors' grid (k, n, t, i, relative size):")
for k in range(3, 9):
    for n in list(range(k, 51))+list(range(60, 201, 10)):
        top = n//2
        I = {i: Inum(k, n, i) for i in range(1, top+1)}
        t = 1
        while t*k+1 < top:
            j = t*k+1
            for i in range(j+1, top+1):
                if not I[j] < I[i]:
                    print("   ", k, n, t, i, "%.3e" % float(F(I[j]-I[i], I[i]))); break
            t += 1
