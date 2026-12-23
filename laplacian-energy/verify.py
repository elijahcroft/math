"""Checks the 48-vertex counterexample to LE(G) >= 2(n - alpha(G)) in exact integer arithmetic.
Needs only Python 3. If numpy is installed it also prints the numerical value of LE.   Run: python verify.py"""
from itertools import combinations

pairs = list(combinations(range(1, 8), 2))                 # the 21 vertices of the Kneser graph K(7,2)
n = 21 + 27
A = [[0] * n for _ in range(n)]
def edge(i, j): A[i][j] = A[j][i] = 1
for i, j in combinations(range(21), 2):
    if not set(pairs[i]) & set(pairs[j]): edge(i, j)
for k in range(3):
    block = range(21 + 9 * k, 30 + 9 * k)
    for i, j in combinations(block, 2): edge(i, j)
    edge(k, block[0])                                      # the single joining edge

m = sum(map(sum, A)) // 2
assert (n, m) == (48, 216) and 2 * m == 9 * n
seen, todo = {0}, [0]
while todo:
    i = todo.pop()
    for j in range(n):
        if A[i][j] and j not in seen: seen.add(j); todo.append(j)
assert len(seen) == n
print("connected, n = 48, m = 216, average degree exactly 9")

N = [sum(1 << j for j in range(n) if A[i][j]) for i in range(n)]
def alpha(S):                                              # exact independence number by branching
    if not S: return 0
    i = max((k for k in range(n) if S >> k & 1), key=lambda k: bin(N[k] & S).count("1"))
    if not N[i] & S: return bin(S).count("1")
    return max(alpha(S & ~(1 << i)), 1 + alpha(S & ~N[i] & ~(1 << i)))
a = alpha((1 << n) - 1)
right = 2 * (n - a)
print("alpha =", a, "so 2(n - alpha) =", right)

# Spectrum of K(7,2): (K - I)(K + 4I) = 6J and degree 10, so off the all-ones vector the eigenvalues are 1 and -4.
K = [row[:21] for row in A[:21]]
assert all(sum(row) == 10 for row in K)
for i in range(21):
    for j in range(21):
        square = sum(K[i][k] * K[k][j] for k in range(21))
        assert square + 3 * K[i][j] - 4 * (i == j) == 6
# Multiplicities x of 1 and y of -4: x + y = 20 and trace 10 + x - 4y = 0.
x, y = 14, 6
assert x + y == 20 and 10 + x - 4 * y == 0
kneser = abs(0 - 9) + x * abs(9 - 9) + y * abs(14 - 9)
clique = abs(0 - 9) + 8 * abs(9 - 9)
left_bound = kneser + 3 * clique + 3 * 2                   # each joining edge adds at most 2
print("LE <=", kneser, "+ 3 *", clique, "+ 3 * 2 =", left_bound)
assert left_bound < right
print("so LE <=", left_bound, "<", right, "= 2(n - alpha): the conjecture is false")

try:
    import numpy as np
    B = np.array(A, float)
    print("numerically, LE = %.4f" % abs(np.linalg.eigvalsh(np.diag(B.sum(1)) - B) - 9).sum())
except ImportError:
    pass
