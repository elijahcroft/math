# Is n mu_n convex? (Ball, Mollison, Scalia-Tomba 1997; the "equalising strategy")

**Verdict: PARTIAL.** Not settled in general. No counterexample found, and I believe the conjecture is true. Proved here:

| | household | law of the infectious period / contact probability |
|---|---|---|
| Theorem 1 | every n | every law with n E p <= 1 (an infective directly contacts at most one of n housemates on average) |
| Theorem 2 | n <= 10, i.e. all households of up to 11 people | **every law, every rate** (finite exact computation) |
| Theorem 3 | n <= 60 / n <= 36 | constant / exponential period, every rate (exact computation) |
| Theorem 4 | every n | every law whose phi is small enough (explicit condition); every law once lambda is large |
| Prop. 5 | n -> infinity, p of order 1/n | every law with finite mean: strict convexity of the *limit function* only |

Known before, according to later papers: households of 2, 3 and 4.
**Not covered:** n >= 11 for a general law with n E p > 1 and phi not small. For a constant period: n >= 61 with n p roughly between 1.4 and 9.5
(n = 60) or between 1.35 and 11 (n = 100).

**Boundary example (exact).** If every case contacts *exactly two* random housemates (not independent contacts), the statement is FALSE for
n = 19, ..., 46. This does not refute the conjecture, whose contacts are independent given T, but any proof has to use that independence.

## In plain words
Take a home with n people who can catch the disease, and one of them does. mu_n is the average number who end up ill. The conjecture says that n mu_n
grows faster and faster with n, so taking one person out of the biggest group always prevents the most illness: give the next dose to the household with
the most unvaccinated people. We proved it for every home of up to 11 people, whatever the disease's infectious period. For bigger homes we
proved it when the disease spreads weakly, and when it spreads very strongly. The middle range for big homes is still open. We also found that the
rule can fail in a slightly different world, where each sick person meets exactly two housemates: in homes of 20 people it is then slightly better to
have 20 and 18 unprotected people than 19 and 19.

## 0. Notation
Person i contacts each other member independently with probability p_i; the p_i are i.i.d. (p = 1 - exp(-lambda T)). phi(k) = E(1-p)^k, phi(0) = 1.
G_N = random digraph on N people. X_N = number of ancestors of person 1 (included). theta_N = P(1 reaches 2 in G_N), so mu_N = 1 + (N-1) theta_N.
Delta_n = (n+1) mu_{n+1} - 2 n mu_n + (n-1) mu_{n-1}. "Delta_n" concerns households of n-1, n, n+1 people.

Used (classical): P(X_N = k) = C(N-1,k-1) g_k phi(k)^(N-k) with g_k = P(all of a household of k reach person 1), and N mu_N = N E X_N.

**Equivalent form.** Since (n+1) - 2n + (n-1) = 0, Delta_n = (n+1)(mu_{n+1} - mu_n) - (n-1)(mu_n - mu_{n-1}). So the conjecture says exactly that
**n(n+1)(mu_{n+1} - mu_n) is nondecreasing in n**: the gain from one more person may fall, but by a factor of at least (n-1)/(n+1) at each step.

## 1. Theorem 1 (weak spread, every n)
**Let n >= 1 and P(p > 0) > 0. If n E p <= 1, then Delta_n > 0.** More generally it is enough that, for 1 <= k <= n-1,
phi(k) >= rho_-(k) := [ (n+1-k) - sqrt(k(n+1-k)/n) ] / (n+1).

*Proof.* (1) Put f_k(N) = k C(N,k) g_k phi(k)^(N-k) for 1 <= k <= N and 0 for k > N. Then f_k(N) = N P(X_N = k), so
sum_k f_k(N) = N and sum_k k f_k(N) = N mu_N (both also for N = 0).
(2) Let s_k = f_k(n+1) - 2 f_k(n) + f_k(n-1), 1 <= k <= n+1. By (1), sum_k s_k = 0 and sum_k k s_k = Delta_n.
(3) For k <= n-1, s_k = k C(n-1,k) g_k phi(k)^(n-1-k) Q_k(phi(k)), with Q_k(x) = n(n+1) x^2/((n+1-k)(n-k)) - 2n x/(n-k) + 1.
Q_k has the roots rho_±(k) = [ (n+1-k) ± sqrt(k(n+1-k)/n) ]/(n+1): it is <= 0 between them and > 0 above rho_+. For k = n, s_n = n g_n ((n+1) phi(n) - 2), and
rho_-(n) = 0, rho_+(n) = 2/(n+1), so again s_n <= 0 iff phi(n) <= rho_+(n). Finally s_{n+1} = (n+1) g_{n+1} > 0, because g_{n+1} >= (1-phi(1))^n > 0.
(If phi(k) = 0 for some k <= n-1, the hypothesis fails, since rho_-(k) > 0 there: (n+1-k) n > k for k <= n-1.)
(4) phi(k) = E(1-p)^k is convex in real k >= 0. rho_+(k) is concave on [0, n], since sqrt(k(n+1-k)) is. Both equal 1 at k = 0. So psi = phi - rho_+ is
convex with psi(0) = 0, and psi(k1) > 0 implies psi(k2) >= (k2/k1) psi(k1) > 0 for k2 > k1.
(5) So under the hypothesis there is m <= n with s_k <= 0 for k <= m and s_k >= 0 for k > m. As sum s_k = 0,
Delta_n = sum_k (k - m - 1/2) s_k. Every term is >= 0, and the term k = n+1 is > 0.
(6) If n E p <= 1: Bernoulli's inequality gives phi(k) >= 1 - k E p >= 1 - k/n. And 1 - k/n >= rho_-(k) iff k/n <= sqrt(k(n+1-k)/n), i.e. k <= n(n+1-k),
which holds for k <= n. QED

Since n E p <= 1 passes to smaller n, the sequence is then convex up to size n+1. This makes the limit lambda -> 0 explicit.
For a constant period the general criterion reaches n p <= 1.63 (n = 10), 1.41 (n = 60), 1.16 (n = 1000) (numerical).

## 2. Theorem 2 (every law, households of up to 11 people)
**For 1 <= n <= 10 and every law of p with P(p > 0) > 0, Delta_n > 0.**

*Proof.* (1) Let V have n+1 people. For U in V let R(U) = number of ordered pairs (i,j) in U with i reaching j inside U. The graph induced on U is a copy of G_|U|, so
E R(U) = |U| mu_|U|, and for any a != b: Delta_n = E[ R(V) - R(V-a) - R(V-b) + R(V-a-b) ]. Average this over all pairs {a,b}.
(2) Let d_v be the number of people v contacts. Given p_v, the contacts are i.i.d. coin tosses; so given d = (d_v), the target sets are independent, and that of v is a
uniformly random d_v-subset of V-v. This conditional law does not involve the law of p.
(3) So Delta_n = sum_d P(d) Dbar(d), where P(d) >= 0 depends on the law and Dbar(d), the conditional expectation of the averaged second difference, is a rational number that depends only on n and
the multiset {d_v}.
(4) Dbar(d) was computed exactly for every multiset of n+1 numbers in {0,...,n}: 3, 10, 35, 126, 462, 1716, 6435, 24310, 92378, 352716 of them for n = 1,...,10.
**Dbar(d) >= 0 always, with equality only for d = (0,...,0).** Since P(d != 0) > 0, Delta_n > 0. QED (computer-assisted)

How Dbar is computed: for a set M of people with given d_v and an extra root, G(M) = P(all of M reach the root inside M+root)
= 1 - sum over proper subsets M' of G(M') prod_{v in M\M'} kappa_v(|M'|+1), kappa_v(b) = C(n-b,d_v)/C(n,d_v); the ancestor set of the root is M'+root with probability
G(M') prod(...). Averages over sub-multisets give the three terms.
Programs, integers only: `outdeg.py` (n <= 8), `outdeg2.py` (n = 5, 8, 9, 10; n = 10 in four slices). Independent check: `brute.py` enumerates all target sets for 159 patterns with n <= 4; all equal.

*Remarks.* (a) The proof also covers people with fixed, unequal p_v, if the second difference is averaged over the pair removed.
(b) The method stops at n = 11: for d = (2 ten times, 11, 11), Dbar = -0.185. This is not a counterexample; independent contacts give a mixture of patterns.

## 3. Theorem 3 (two standard periods, larger n)
**Constant T: Delta_n > 0 for all n <= 60 and all 0 < p < 1. Exponential T: Delta_n > 0 for all n <= 36 and all lambda > 0.**

*Proof.* Constant T: with y = p/(1-p), (1+y)^(n(n+1)/2) Delta_n is a polynomial in y with integer coefficients. (With a constant period the digraph may be replaced by the undirected
G(N,p) without changing theta_N, since P(X_N = k) depends only on phi; then count graphs by edges.) `constT.py` computes it exactly: all coefficients are >= 0 and the coefficient of y is 2. E.g. n = 2: 2y + 10y^2 + 2y^3.
Exponential T: phi(k) = 1/(1+kx), x = lambda E T; Delta_n times prod_{j<=n} (1+jx)^(n+1-j) is an integer polynomial in x, again with all coefficients >= 0 (`expT.py`), e.g. n = 2: 2x + 12x^2 + 4x^3. QED (computer-assisted)

Polynomials are packed into big integers, with room for every coefficient guaranteed by an a priori bound (stated in the programs for constant T; for exponential T the bound is the value at x = 1 with a margin of 6n+46 bits).
The formulas for n = 2, 3 were compared with the separate program `core.py`. I conjecture that the coefficients are nonnegative for every n.

## 4. Theorem 4 (strong spread, every n)
**(a) If (n-1)(n-2) sum_{j=1}^{n-2} C(n-3,j-1) phi(n-1-j)^j <= 2(1 - phi(1)), then Delta_n >= 0.
(b) For every n and every law of T with P(T > 0) > 0, Delta_n -> 2 P(T > 0) > 0 as lambda -> infinity.**

*Proof.* (a) Write D = R(V) - R(V-a) - R(V-b) + R(V-a-b) as a sum over ordered pairs (i,j); pairs with i = j contribute 0. For (i,j) = (a,b) or (b,a) the contribution is 1[i reaches j]. If exactly one of i, j is in {a,b},
it is 1[i reaches j in V] - 1[same without the other one of a, b] >= 0. If neither is, it is 1[V] - 1[V-a] - 1[V-b] + 1[V-a-b], where 1[U] means "i reaches j in U"; this is >= -1, and it is -1 only if i does not
reach j in V-a-b. In that case let S be the set reached from i in V-a-b, |S| = j': nobody in S contacts any of the other n-1-j' members of V-a-b.
For a given S this has probability phi(n-1-j')^j', and there are C(n-3,j'-1) sets S containing i but not j. So
Delta_n >= 2 theta_{n+1} - (n-1)(n-2) sum_j' C(n-3,j'-1) phi(n-1-j')^j', and theta_{n+1} >= 1 - phi(1).
(b) Delta_n is a polynomial in phi(1),...,phi(n), and phi(k) -> P(T = 0) =: w. The limit is the value for p in {0,1} with P(p=0) = w, where mu_N = 1 + (N-1)(1-w),
so N mu_N has second difference 2(1-w). QED

For constant T, (a) covers n p >= 4.8 (n = 10), 9.5 (n = 60), 11 (n = 100), 17.7 (n = 1000) (numerical evaluation of the condition).

## 5. Proposition 5 (large households, contact probability of order 1/n)
Let p = Y/N with a fixed law of Y >= 0, E Y = 1 (scaling), and household size tN. In the branching-process limit (a standard heuristic here: I did **not** prove that second differences converge), n mu_n / N^2 becomes
G(t) = t^2 zeta(t) pi(t), where zeta = 1 - E exp(-t zeta Y) and pi = 1 - exp(-t pi) are the largest roots.
**G'' > 0 for every t > 1** (and G = 0 for t <= 1).

*Proof.* Put v = t zeta, u = t pi, k(v) = 1 - E e^(-vY). Then G = uv, t = v/k(v) = u/(1-e^(-u)). With s = v k'(v)/k(v) and tau = -v^2 k''(v)/k(v), implicit differentiation gives
t v'/v = e_v := 1/(1-s) and t^2 v''/v = 2 A_v - 2 e_v, where A_v = (1 - s - tau/2)/(1-s)^3; likewise for u (the case Y = 1). Hence
t^2 G''/G = 2 [ A_u + A_v + (e_u - 1)(e_v - 1) - 1 ].
As e_u, e_v >= 1, it is enough that A_u, A_v > 1/2.
For x > 0 let E = e^x - 1, A = E - x, C = A - x^2/2, s(x) = x/E, P(x) = C/E (the chance that a Poisson(x) variable is >= 3, given that it is >= 1). Then s and 1 - s - tau/2 are the averages of s(x) and P(x), x = vY, for the
probability weights proportional to 1 - e^(-x). As (1-s)^3 is convex on s <= 1, Jensen reduces the claim to P(x) > (1-s(x))^3/2, that is 2 C E^2 > A^3.
- If A >= x^2, then C >= A/2 and 2CE^2 >= A E^2 > A^3.
- If A < x^2: C >= x^3/6 gives C/A >= x/(3+x), and E/A = 1 + x/A > 1 + 1/x. So 2CE^2/A^3 > 2(x+1)^2/(x(x+3)) > 1, because 2x^2+4x+2 > x^2+3x. QED

Numerically the smallest value of t^2 G''/G over all laws tried is 1.910, at constant Y and t = 4.755 (`lim.py`).

## 6. Which statement is the right one?
1. **Exactly two contacts: false.** Household of n+1 = 20 places, each case contacts exactly 2 of the other 19 at random. With m unvaccinated people present, mu_20 = 16.6566, mu_19 = 15.2761, mu_18 = 13.7415 and
   20 mu_20 + 18 mu_18 = 580.4801 < 580.4904 = 2 * 19 mu_19, so Delta_19 = -0.010285... < 0. Exact sign by two separate programs (`misc.py` through ancestor sets, `fixed2.py` by a forward Markov chain).
   For 2 <= n <= 70, Delta_n < 0 exactly for n = 19,...,46; the minimum is -0.300 at n = 28.
   Here phi(k) = C(n-k,2)/C(n,2), whose differences on {0,...,n} have all the signs of a completely monotone sequence. So complete monotonicity on 0..n is not enough; phi must come from a true mixture E(1-p)^k.
2. **Log-convexity of phi is not enough either:** phi(k) = max(0.94^k, 0.12) in the formulas gives Delta_40 = -0.237 (exact sign; no contact model behind it).
3. mu_n is nondecreasing (add a person: nobody already reached is lost). With the constant c = np it has an S-shape. Delta_n is not monotone: it peaks just above the threshold n p = 1 and then comes down towards 2.
4. Conjectured sharp form (numerical only): Delta_n >= 1.78 (mu_{n+1} - 1)/n for every law. The worst law found was always a constant period.

## 7. Search for a counterexample (numerical, floating point with positive sums only, so stable)
Hill climbing over laws of T with 3 values (from almost 0 to almost infinity), n = 5, 8, 12, 16, 20: smallest Delta_n/theta_{n+1} = 1.871, 1.811, 1.790, 1.789, 1.795, always at (nearly) constant T. Fixed unequal p_v, up to 8 people: the minimum was again near equal values.
Random laws have the same class as random T, since T = infinity gives p = 1. The ratio stays far from 0, so there is no sign of a counterexample. n from 21 to 60 was not searched for general laws, only for constant T (exact, Theorem 3).

## 8. Where the proof stops
- Sign argument (Theorem 1): once n E p is clearly above 1 the s_k have the pattern +,-,+ or -,+,-,+, and sum s_k = 0 no longer decides the sign of sum k s_k.
- Pattern argument (Theorem 2): fails at n = 11, because "everybody contacts about two" is a genuine near-counterexample.
- With c = number of people on every route from i to j (ends included) and s = number of pairs {a,b} that cut all routes although neither does alone, Delta_n = 2 E[C(c,2) - s; i reaches j] (from the pair sum in Theorem 4 and exchangeability; checked exactly by `check_cs.py` for n = 2, 3). **The missing step is E s <= E C(c,2) for n E p > 1.**
  It is hardest just above the threshold, n p = 1 + O(n^(-1/3)), where both sides are of the same order; there is room (a constant factor), but crude bounds lose it.
- A stronger statement that held in every test, unproved: the same inequality restricted to ancestor sets of each fixed size k (300 random laws exactly, k <= 9; constant T up to k = 260 numerically).
  A natural route for constant T (block averages divided by block length are nondecreasing) also held in every test (n = 40, nine values of q), but its analogue fails for general laws.

## 9. Status of each claim
- Proved on the page: Theorems 1 and 4, the inequality in Proposition 5, the equivalent form.
- Proved with exact computation: Theorems 2 and 3, the sign claims in 6.1 and 6.2.
- Numerical only: Sections 6.3, 6.4, 7, all "reaches n p ..." figures, the unproved statements in Section 8.
- Taken from others without checking: the source of the conjecture, that sizes 2-4 were known, the law of X_n. I did not read the 1997 paper.
- Earlier work: one web search today found no proof or disproof. Keeling and Ross (2015) report, according to the abstract page, that uneven allocations can win for large groups with frequency-dependent transmission and intermediate coverage. I did not check how their model relates to this one.
- Not checked: a second, separately written program for Theorem 2 at n = 5..10 (only n <= 4 was checked by brute force; `outdeg.py` and `outdeg2.py` agree at n = 5 and 8 but share the recursion) and for Theorem 3 beyond n = 3.

Main programs: core.py, outdeg.py, outdeg2.py, brute.py, constT.py, expT.py, fixed2.py, misc.py, misc2.py, lim.py, t2.py, check_cs.py. The other files are exploration.
