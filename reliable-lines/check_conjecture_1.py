# Consecutive-k-out-of-n:F line, every part works with probability 1/2. D(i) = number of states of the other n-1 parts in which part i decides.
# N(m) = strings of length m without k failures in a row. Part i working: N(i-1)N(n-i) good states; N(n) = that + good states with i failed.
# So D(i) = 2 N(i-1) N(n-i) - N(n).
from itertools import product
def counts(k, M):
    N = [2**m for m in range(k)]
    while len(N) <= M: N.append(sum(N[-k:]))
    return N
def D(k, n, N=None):
    N = N or counts(k, n); return [None]+[2*N[i-1]*N[n-i]-N[n] for i in range(1, n+1)]
def brute(k, n):
    ok = lambda s: '0'*k not in ''.join(s)
    return [None]+[sum(ok(s[:i]+('1',)+s[i:]) and not ok(s[:i]+('0',)+s[i:]) for s in product('01', repeat=n-1)) for i in range(n)]
if __name__ == '__main__':
    for k, n in ((2, 9), (3, 11), (4, 12)): assert D(k, n) == brute(k, n)
    d = D(3, 72); print('k=3 n=72: D(34) =', d[34], ' D(35) =', d[35], ' D(36) =', d[36], ' D(34)-D(36) =', d[34]-d[36])
    for k in range(3, 11):
        N = counts(k, 700); first = None; bad = []
        for n in range(2*k, 700):
            h = (n+1)//2; x = [N[i-1]*N[n-i] for i in range(1, h+1)]
            suf = [0]*(h+2); suf[h] = x[h-1]
            for i in range(h-1, 0, -1): suf[i] = min(x[i-1], suf[i+1])
            for t in range(1, (h-1)//k+1):
                if t*k+1 < h and suf[t*k+2] <= x[t*k]:
                    bad.append((n, t)); break
        n, t = bad[0]; dd = D(k, n, N); i = min(range(t*k+2, (n+1)//2+1), key=lambda j: dd[j])
        print('k =', k, '| first failure: n =', n, 't =', t, ': positions', t*k+1, 'and', i, 'D', dd[t*k+1], dd[i], '| number of n < 700 with a failure:', len(bad))
