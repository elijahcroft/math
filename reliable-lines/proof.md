# Proofs

**Notation.** R(m) = probability that m parts in a line contain no k failures in a row; R(m) = 1 for m < k. Put x = 2^-(k+1). A first run of k failures that ends at place m+1 needs a working part before it, so

R(k) = 1 - 2x, and R(m+1) = R(m) - x R(m-k) for m ≥ k.  (1)

The importance is I(i) = 2[R(i-1)R(n-i) - R(n)], so only the product R(i-1)R(n-i) matters. All places are at most n/2, as in the paper; the proofs of Conjectures 2 and 3 also cover the middle place of an odd line.

For l ≥ k let f(l) = R(l-k)/R(l). Then R(l+1) = R(l)(1 - x f(l)), and for l ≥ 2k

f(l) = 1 / prod_{j=l-k}^{l-1} (1 - x f(j)), and f(l+1)/f(l) = (1 - x f(l-k)) / (1 - x f(l)).  (2)

So for l ≥ 2k: **f(l+1) > f(l) exactly when f(l) > f(l-k).**  (3)

## Conjecture 1 is false for every k ≥ 3 (for infinitely many t)
An example: k = 3, n = 72, t = 11, I(34) > I(36), see the README. In general:
1. The numbers a_m = 2^m R(m) have generating function (1-y^k)/(1-2y+y^(k+1)). With z = 1/y the poles are the solutions of z^k(2-z) = 1 other than z = 1. They are simple: a double one would be z = 2k/(k+1), where z^k(2-z) > 1.
2. One of them is real, mu in (1,2). All others are smaller in modulus, since z^k = z^(k-1)+...+1 gives |z|^k ≤ |z|^(k-1)+...+1, with equality only for positive real z.
3. Besides 1 and mu there is no real solution for odd k and exactly one, -r with r > 0, for even k. A non-real solution has |z| > r: we have |2-z| < 2+|z|, so |z| ≤ r would give 1 = |z|^k |2-z| < r^k (2+r) = 1. Two non-real solutions of equal modulus have equal |2-z|, so they are conjugate. Hence the second largest modulus belongs to exactly one conjugate pair (non-real solutions exist for k ≥ 3). Its coefficient is not 0, because 1-y^k and 1-2y+y^(k+1) have only y = 1 in common.
4. So R(m) = c (mu/2)^m (1+e_m) with e_m = 2 Re(B w^m) + o(|w|^m), where c > 0, z is a member of that pair, w = z/mu, |w| < 1, and B is a complex number other than 0.
5. Suppose Conjecture 1 holds for all large t. Then R(tk)R(n-tk-1) < R(i-1)R(n-i) for tk+1 < i ≤ n/2. Let n go to infinity: e_(tk) ≤ e_(i-1). Let i go to infinity: e_(tk) ≤ 0.
6. But e_(tk) = |w|^(tk) (2|B| cos(st+b) + o(1)) with s = arg(z^k) and b = arg B. If z^k were real, then 2-z = z^(-k) would be real, and z too. So s is not a multiple of pi, cos(st+b) has mean 0 and mean square 1/2 over t, and it is above a fixed positive number infinitely often. Contradiction. QED

## Conjecture 2 is true for every k ≥ 3
The statement I(j+1) < I(j+2) is R(j)R(n-1-j) < R(j+1)R(n-2-j). With M = n-2-j this is f(M) > f(j). For places up to n/2 we have M ≥ j+2 (M ≥ j+1 with the middle place; the extra case M = j+1 is Step 1). So the claim is

**f(M) > f(j) for 2k ≤ j ≤ 3k-3 and all M ≥ j+2.**

From (1), for 0 ≤ s ≤ k: R(k+s) = 1 - (2+s)x and R(2k+s) = 1 - (k+2+s)x + s(s+3)/2 x². Also f(k+s) = 1/(1-(2+s)x) for 0 ≤ s < k, and R(2k-3) = 1-(k-1)x.

**Step 1: f(2k) < f(2k+1) < ... < f(3k-1).** By (3) it is enough that f(2k+s) > f(k+s) for 0 ≤ s ≤ k-2. Here f(k+s) ≤ f(2k-2) = 1/(1-kx), and f(2k) = (1-2x)/(1-(k+2)x) is larger, because (1-2x)(1-kx) = 1-(k+2)x+2kx². If f(2k+s) > f(2k-2) ≥ f(k+s), then f(2k+s+1) > f(2k+s) > f(2k-2), and so on up to s = k-2.

Let m = f(3k-3). By Step 1, f(3k-1) > m, and m is the largest of f(2k), ..., f(3k-3).

**Step 2: f(3k) > m.** This is R(2k)R(3k-3) > R(2k-3)R(3k), that is

(1-(k+2)x)(1-(2k-1)x+k(k-3)/2 x²) - (1-(k-1)x)(1-(2k+2)x+k(k+3)/2 x²) = 3k(k+1)/2 · x³ > 0.

The terms in x and x² cancel exactly.

**Step 3: f(l) > m for 3k ≤ l ≤ 4k-2.** By (3), f(3k+s+1) > f(3k+s) if f(3k+s) > f(2k+s). For s ≤ k-3 this holds, since f(2k+s) ≤ m < f(3k+s). Go up in s.

**Step 4: m (1-xm)^k < 1.** By (2), 1/m is the product of 1 - x f(j) over j = 2k-3, ..., 3k-4. For j ≥ 2k the factors are at least 1-xm by Step 1. The first three are the ratios R(j+1)/R(j), and their product is R(2k)/R(2k-3) = (1-(k+2)x)/(1-(k-1)x) = 1 - 3x/(1-(k-1)x). So it is enough that (1-xm)³ < 1 - 3x/(1-(k-1)x). As (1-xm)³ < 1-3xm+3x²m², it is enough that m(1-xm) > 1/(1-(k-1)x). With m = R(2k-3)/R(3k-3) and 1-xm = R(3k-2)/R(3k-3) this says R(2k-3)² R(3k-2) > R(3k-3)². The difference of the two sides is

x² [ (k-1)(k+2)/2 - (k³+k²-2k+2) x + (k⁴-7k²+6k-4)/4 · x² ].

The last term is positive for k ≥ 3. Since (k-1)(k+2)/2 ≥ k²/2, k³+k²-2k+2 < k²(k+1) and (k+1)x = (k+1)/2^(k+1) ≤ 1/4, the bracket is positive.

**Step 5: f(l) > m for all l ≥ 3k-1.** It holds for the k values l = 3k-1, ..., 4k-2 (Steps 1 and 3). If it holds for k values in a row, then by (2) the next value is greater than 1/(1-xm)^k > m (Step 4). So it holds for all later l.

**End.** Let 2k ≤ j ≤ 3k-3 and M ≥ j+2. If M ≤ 3k-1, use Step 1. If M ≥ 3k, then f(M) > m ≥ f(j). QED

## Conjecture 3 is true for every k ≥ 4
I(2k+1) < I(2k-1) is R(M+2)/R(M) > R(2k)/R(2k-2) with M = n-2k-1 ≥ 2k+1. The right side is 1 - 2x/(1-kx).

**k ≥ 7.** Let b = 1+2(k+1)x and C = 1/(1-kxb). First, f(l) ≤ b for all l ≥ k: for l < 2k, f(l) ≤ 1/(1-(k+1)x) ≤ b; for l ≥ 2k, by (2) and induction f(l) ≤ (1-xb)^-k ≤ C (Bernoulli), and C ≤ b because k b² ≤ 2(k+1). So f(l) ≤ C for l ≥ 2k, and R(M+2)/R(M) ≥ (1-xC)². The inequality (1-xC)² > 1-2x/(1-kx) is the same as 2k(b-1) < C(1-kx), and it follows from (4k²+5k)x ≤ 1, which holds for k ≥ 7.

**k = 4, 5, 6.** Exact computation: let V be the largest of the k values f(2k+1), ..., f(3k). Then V(1-xV)^k ≥ 1, so by (2) all later values are at most V, and (1-xV)² > R(2k)/R(2k-2). The values are V = 1.1598, 1.0899, 1.0508 (exact fractions in `check_conjectures_2_and_3.py`). With the middle place, M = 2k also occurs; there R(2k+2)R(2k-2) - R(2k)² = x²(1-5kx) > 0. QED

For k = 3 the statement holds at n = 13 (Example 7 of the paper) and is false for all larger n that were tested (up to 300).
