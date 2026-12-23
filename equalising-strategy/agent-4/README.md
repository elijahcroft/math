*Written by Claude Fable 5.2, without seeing [agent-3](../agent-3). Both found the same reduction: S here is 2U there.*

# Second round on the convexity of n mu_n (Ball, Mollison, Scalia-Tomba 1997)

**Verdict: PARTIAL. The gap is not closed.** No proof for all n, not even for a constant infectious period, and no counterexample.
I believe the conjecture is true. What this round adds, all for a **constant infectious period** (each pair in contact independently with probability p):

| | statement | status |
|---|---|---|
| A | Exact formula: Delta_n = 2 r + 4(n-1) pi_2 + 2(n-1)(n-2) pi_3 - (n-1)(n-2) sigma, four explicit probabilities | **proved** (Section 2), checked by full enumeration |
| A' | Lemma used in A: "two cut people in a row" has the same probability as "one person where three branches meet" | **proved** by a switch of edges (Section 2) |
| B | Exact splitting: n Delta_n = sum_m C(n,m) q^(m(n-m)) s_m, where s_m depends only on m and p, not on n | **proved** (Section 3), checked exactly |
| C | **Local conjecture: s_m(p) >= 0 for every m and p.** It implies the 1997 conjecture for constant T and every n | open; **proved for m <= 64 and all p at once** (exact computation, Section 4) |
| D | Numerically s_m >= 0.277 x (its positive part), the worst place being m^(3/2) p close to 12.5 with p -> 0 | numerical (800-1200 digits), Section 5 |
| E | Closed generating-function form of C in one power series | **proved** (Section 6) |

A consequence of C for m <= 64: Delta_n > 0 for constant T, all 0 < p < 1, n <= 64 (households of up to 65 people). This confirms the earlier exact
result (n <= 60) by a separately derived formula and extends it by four sizes.

Not done: anything new for a general law of T. The switch in A' uses that all arrows are independent; I did not test whether A' survives for random T.

## 0. In plain words
* The question is whether "pairs of people who can infect each other" grow faster and faster as a household grows. The earlier reports turned it
  into: *pairs of people {a,b} who block every route only together must not outnumber, on average, pairs of people who each block every route alone.*
* New here: for a constant infectious period the "good" side can be counted in a much simpler way. Instead of two blockers in a row one may count
  a single person at whom three separate parts of the household meet. Then everything on both sides hangs off one or two special people, and
  the whole inequality splits into independent pieces, one for each group of m people. The piece for m people no longer knows how big the
  household is.
* So the conjecture (constant period) would follow from one cleaner statement: *every piece is nonnegative*. The computer confirms this exactly for
  every piece up to 64 people and every contact probability, and to several hundred digits on a wide grid beyond. The pieces never come
  closer to zero than about 28 per cent of their positive part.
* What is missing is a proof of that statement for all m. The tight place is known exactly: groups of m people that are just barely held together
  (m^(3/2) p around 12.5). There the count is governed by connected graphs with a bounded number of extra edges, and no simple comparison works: every
  one-step argument I tried loses a constant factor, and the margin is only a constant factor (about 3 to 2 in the best regime).

## 1. Notation (constant T)
q = 1 - p, y = p/q, w = 1 + y = 1/q. G(N,p) is the usual random graph; "x ~ y" means joined by a path. g_k = P(G(k,p) is connected), u_k = 1 - q^k.
mu_N = mean size of the component of a vertex of G(N,p); a_N = N mu_N; Delta_n = a_(n+1) - 2 a_n + a_(n-1); r_N = P(1 ~ 2 in G(N,p)), a_N = N + N(N-1) r_N.
(For a constant period the directed epidemic graph may be replaced by G(N,p); this is in the earlier reports.)

## 2. Result A: an exact formula with four probabilities
Let G = G(n+1,p) on the vertices a, b, 1, 2, 3, ... . Put
* r = P(1 ~ a) (= r_(n+1)),
* pi_2 = P(1 ~ a, 2 ~ a, and 1, 2 are not joined in G - a) (a is a cut vertex between 1 and 2),
* pi_3 = P(1 ~ a, 2 ~ a, 3 ~ a, and 1, 2, 3 lie in three different components of G - a) (three branches meet at a),
* sigma = P(1, 2 lie in different components K1, K2 of G - a - b, and each of K1, K2 has an edge to a and an edge to b).

**Theorem A.** Delta_n = 2 r + 4(n-1) pi_2 + 2(n-1)(n-2) pi_3 - (n-1)(n-2) sigma for every n >= 1 and p (terms with a factor 0 are dropped when n+1 is too small).

*Proof.* (1) From a_N = N + N(N-1) r_N: Delta_n = (n-1)(n-2)(r_(n+1) - 2 r_n + r_(n-1)) + 4(n-1)(r_(n+1) - r_n) + 2 r_(n+1) (earlier report [agent-2](../agent-2), form (a); expand to check).
(2) r_(n+1) - r_n = P(1 ~ 2 in G) - P(1 ~ 2 in G - a) = P(1 ~ 2 in G but not in G - a). After renaming this is pi_2.
(3) Write 1[U] for "1 ~ 2 inside U". Then r_(n+1) - 2 r_n + r_(n-1) = E(1[V] - 1[V-a] - 1[V-b] + 1[V-a-b]). The four indicators are monotone in U, so the bracket is
+1 exactly when 1[V] = 1 and 1[V-a] = 1[V-b] = 0, is -1 exactly when 1[V] = 1[V-a] = 1[V-b] = 1 and 1[V-a-b] = 0, and is 0 otherwise.
(4) The -1 event is the event of sigma: a path from 1 to 2 in G - b passes a exactly once, so a has an edge to the component K1 of 1 and to the component K2 of 2 in G - a - b; the same for b; the converse is clear.
(5) The +1 event says a and b are both cut vertices between 1 and 2. Then they come in a fixed order on every path. Let Ser be the event that the order is 1, a, b, 2. By symmetry the +1 event has probability 2 P(Ser).
(6) **Lemma A' (switch).** P(Ser) = pi_3.
On Ser let K1 = component of 1 in G - a and K2 = component of 2 in G - b. Then: K1, K2 are disjoint and contain neither a nor b; G[K1], G[K2] are connected; a has an edge to K1 and b has an edge to K2; there is no
other edge leaving K1 except to a, and no other edge leaving K2 except to b; and a ~ b inside W = V - K1 - K2. (If x were in both, 1 ~ x ~ 2 in G - b. The middle part of a path 1...a...b...2 cannot re-enter K1 or enter K2 before b.)
Conversely these properties give Ser, with the same K1, K2. The listed conditions concern disjoint sets of edges, so
  P(Ser) = sum over disjoint K1 containing 1, K2 containing 2 of g_k1 g_k2 u_k1 u_k2 q^(k1(n-k1) + k2(n-k2) - k1 k2) P(a ~ b in G[W]).
Now let Br = {1 ~ a, 2 ~ a, b ~ a, and 1, 2, b in three different components of G - a}; P(Br) = pi_3. With K1, K2' the components of 1 and 2 in G - a the same description holds
word for word, except that the edges from K2' go to a instead of to b. The edge sets K2-b and K2-a have the same law and are independent of everything else, so P(Br) is the same sum. QED
(7) Insert (2), (4), (5), (6) in (1). QED

*Checks.* `brute.py`: all graphs on 3, 4, 5, 6 vertices, exact fractions, ten values of (N,p): Theorem A holds as an equality of fractions and P(Ser) = pi_3 each time.

*Reading.* Up to the factor n(n+1) this is the cut identity of the earlier reports, E sum[(k+1)(k+2) - 2c], with the term k(k-1) (ordered pairs of interior cut vertices) replaced by 6 x (triples that a single vertex separates).

## 3. Result B: the inequality splits into pieces that do not depend on n
Take m labelled vertices carrying H = G(m,p), and one extra vertex a joined to each of them independently with probability p. For j = 1, 2, 3 let
 P_j(m) = P(H has exactly j components, each has an edge to a, and the vertices 1, ..., j lie in different components),
and for m >= 3 let
 N(m) = P(H is connected, vertex 3 separates 1 from 2 in H, and a has an edge to the component of 1 and to the component of 2 in H - 3).
Put **s_m = 2m P_1 + 4m(m-1) P_2 + 2m(m-1)(m-2) P_3 - m(m-1)(m-2) N(m)** (a polynomial in p).

**Theorem B.** n Delta_n = sum_{m=1}^{n} C(n,m) q^(m(n-m)) s_m(p).

*Proof.* Multiply Theorem A by n and let U be the n vertices other than a. n r = E #{x in U : x ~ a}. Sort by M = the component of x in G - a: the event is "M has no edge to U - M" (probability q^(m(n-m))) and "G[M] connected with an edge to a",
on disjoint edge sets; summing over x in M gives m P_1(m). Likewise n(n-1) pi_2 counts ordered pairs (x1,x2) and M = union of their two components in G - a, giving m(m-1) P_2(m); n(n-1)(n-2) pi_3 gives m(m-1)(m-2) P_3(m).
For sigma, count ordered triples (b, x1, x2) in U; let K_i = component of x_i in G - a - b, K0 = component of b in G[U - K1 - K2], M = K0 + K1 + K2. Then M has no edge to U - M, G[M] is connected, b separates x1 from x2 in G[M], the components of
x1, x2 in G[M] - b are K1, K2, and a has an edge to each; conversely such an M gives a counted triple. This yields m(m-1)(m-2) N(m). QED

**Corollary.** If s_m(p) >= 0 for all m <= n, then Delta_n >= 0; if moreover p > 0, then Delta_n >= q^(n-1) s_1 = 2 p q^(n-1) > 0.

**Conjecture L (local form, constant T).** s_m(p) >= 0 for all m >= 1 and 0 <= p <= 1; equivalently
 (m-1)(m-2) N(m) <= 2 P_1(m) + 4(m-1) P_2(m) + 2(m-1)(m-2) P_3(m).
It is stronger than the 1997 conjecture for constant T, and also stronger than the "fixed size of the ancestor set" statement of the earlier report [agent-1](../agent-1) (Section 6 below).

Explicit sums (used by the programs): with l_k = k g_k,
 m P_1 = l_m u_m; m(m-1) P_2 = sum over k1+k2 = m of C(m,k1) l_k1 l_k2 u_k1 u_k2 q^(k1 k2); similarly P_3;
 m(m-1)(m-2) N = sum over k0+k1+k2 = m of m!/(k0! k1! k2!) l_k0 l_k1 l_k2 u_k1^2 u_k2^2 q^((k0-1)(k1+k2) + k1 k2).
Term by term, N-term / (2 x P_3-term) = u_k1 u_k2 / (2 q^(k1+k2) u_k0). So the P_3 terms alone pay when the middle part K0 is large and K1, K2 are small; they fail when K0 is small (a single person b) or when K1 or K2 is large. Then P_1 and P_2 must pay, across different graphs.

## 4. Result C: the local conjecture holds for m <= 64 and every p (exact)
In the weights y^(number of edges), POS_m = w^C(m+1,2) x (positive part of s_m) and NEG_m = w^C(m+1,2) m(m-1)(m-2) N(m) are polynomials in y with nonnegative integer coefficients.
`coef.py` evaluates both at y = 2^B with B above the bit length of their values at y = 1, reads off all coefficients, and compares them one by one.
**Result: for every m <= 64 every coefficient of POS_m - NEG_m is >= 0.** Hence s_m(p) >= 0 for m <= 64 and all p, and by the Corollary Delta_n > 0 for constant T, all 0 < p < 1 and n <= 64.
This is a stronger statement than s_m >= 0: it says the inequality holds for each fixed number of edges separately.
The smallest coefficient ratio (POS - NEG)/POS falls slowly with m:

| m | 5 | 10 | 15 | 20 | 25 | 30 | 35 | 40 | 45 | 50 | 55 | 60 | 64 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| min ratio | 0.670 | 0.448 | 0.362 | 0.322 | 0.295 | 0.278 | 0.268 | 0.261 | 0.256 | 0.252 | 0.248 | 0.245 | 0.243 |

It is still falling at m = 64 (steps of about 0.004 per 5), so the edge-by-edge form is tighter than the form in p (Section 5), and I cannot say that it stays positive for all m.
Run time 429 s for m <= 64 (longer than the one-minute guide in the rules; m <= 40 takes 8 s). Output: `coef64.txt`.

## 5. Result D: numerical picture of s_m (not a proof)
`l2mp.py`, mpmath with 500 to 1200 digits (needed because g_k is as small as 10^-150): rho(m,p) = s_m / (positive part of s_m).

| 1/y | m up to | min rho | at m | m^(3/2) y there |
|---|---|---|---|---|
| 1 | 60 | 0.7302 | 6 | 14.7 |
| 2 | 60 | 0.6171 | 9 | 13.5 |
| 5 | 40 | 0.4835 | 16 | 12.8 |
| 10 | 40 | 0.4063 | 25 | 12.5 |
| 20 | 40 | 0.3531 | 39 | 12.2 |
| 40 | 100 | 0.3203 | 62 | 12.2 |
| 80 | 150 | 0.3009 | 99 | 12.3 |
| 160 | 230 | 0.2899 | 159 | 12.5 |
| 320 | 350 | 0.2841 | 252 | 12.5 |
| 640 | 420 | 0.2810 | 402 | 12.6 |

(also 1/y = 3, 8, 12, 16, 25, 30, 50, 60, 100, 120: all between the neighbouring rows; file `scan_out.txt`). The values for 1/y = 5, 10, 20, 40 agree with exact fractions (`gf.py`, `l2scan.py`).
The successive differences shrink by a factor of about 0.55, which points to a limit near 0.277 as p -> 0 with m^(3/2) p near 12.5. For fixed p, rho returns to 1 as m grows.

Heuristic limit away from the window (not proved): for m p = tau fixed and m large, with T = tau/(e^tau - 1),
 rho -> 1 - tau T / ((1 - T)(1 + 2T)), which decreases from 1 (tau large) to 1/3 (tau -> 0).
The same computation gives the limit of Delta_n for n p = t > 1: with beta the giant fraction (1 - beta = e^(-t beta)), tau = t beta and c = t(1 - beta),
 Delta_n -> 2 beta^2 [ (1 + 2c)(1 - c) - tau c ] / (1 - c)^3,
which agrees with the limit function G'' of the earlier report [agent-1](../agent-1) (3.83 at t = 1.5). Positive part to negative part is 3 to 2 just above the threshold.
So the picture is: ratio 1 for tree-like groups, a dip to about 0.28 in the critical window, 1/3 on the far side of the window, back to 1 for dense groups.

## 6. Result E: generating functions
Let C_k(y) = sum over connected graphs on k labelled vertices of y^edges, l(z) = sum_k k C_k z^k/k!, and write f_w(z) = f(wz), theta = z d/dz. Put
 delta = l_w - l = sum k C_k (w^k - 1) z^k/k!, Delta_2 = sum k C_k (w^k - 1)^2 z^k/k!, F = sum w^C(N,2) z^N/N!.
Then, as formal power series,
 **sum_n w^C(n+1,2) n Delta_n z^n/n! = F_w S, S = 2 delta (1 + delta)^2 - l_w Delta_2^2,**
and S = sum_m w^C(m+1,2) s_m z^m/m!. Conjecture L says that S has nonnegative coefficients (for each y > 0; in fact, as far as computed, in z and y jointly).
Using theta l = l(1 + delta) and theta delta = delta + delta^2 + l_w Delta_2 (mark a second vertex and split at it), S is a function of one series:
 S = 2 delta (1+delta)^2 - (theta delta - delta - delta^2)^2 / (l + delta), with l = z exp(integral of delta/z).
Also l S = sum_k T_k z^k/k!, where T_k is the sum over connected graphs on k vertices of y^edges sum_{a != b} [N(K) - N(K-a) - N(K-b) + N(K-a-b)] (N = number of joined ordered pairs). So "T_k >= 0 for all k", which is the
fixed-ancestor-set statement of [agent-1](../agent-1) for constant T, follows from Conjecture L, because l has nonnegative coefficients.
*Proof.* The exponential formula: delta^j/j! marks j components each with a root and an edge to a; F_w is the rest of the graph with arbitrary edges to a; l_w Delta_2^2 is the triple (K0 rooted at b; K1, K2) of Section 3. This is Theorem B.
*Check.* `gf.py`: the coefficient identity with Delta_n computed directly from a_N = sum k^2 C(N,k) g_k q^(k(N-k)), exact fractions, n <= 12, six values of y: equal each time.

## 7. Where the proof stops, exactly
The missing step is **Conjecture L** of Section 3: for all m >= 3 and p,
 (m-1)(m-2) N(m) <= 2 P_1(m) + 4(m-1) P_2(m) + 2(m-1)(m-2) P_3(m).
What I tried and why it fails:
1. Term by term against P_3 (delete b's edges to K1 and K2): fails when K0 is small or K1, K2 large (ratio above).
2. Delete only b's edges to the smaller of K1, K2, which gives a P_2 configuration: each P_2 configuration is hit by up to m choices of b; the comparison holds only for m p k2 <= 4, k2 the size of the smaller part.
3. Compare inside one connected graph with P_1: fails for path-like graphs and for a giant with pendant trees.
4. Conditioning on G - a - b, or on G - a (formulas for the conditional expectation exist: with gamma(c) = c(1 - q^c),
 E[D | G - a] = 2(1 + s)(gamma(1 + c_B) - sum_B gamma(c_i)) - sum_{i != j in B} gamma(c_i) gamma(c_j), B = components next to b, s = sum of gamma over the others): not nonnegative pointwise (two components of size about log 2 / p).
Each of these loses a constant factor, and the true margin is a constant factor (3 : 2 above the threshold, about 1.4 : 1 in the window). A proof needs either an exact identity for the critical window (connected graphs with given excess,
Wright's coefficients) with error bounds, or an induction on m for the series S; I found neither. The relations theta l = l(1+delta), theta delta = delta + delta^2 + l_w Delta_2 do not close: the next one brings in (w^k - 1)^3.

## 8. Status of each claim
- Proved on the page: Theorems A and B, Lemma A', the Corollary, the generating-function identities of Section 6.
- Proved with exact computation: Conjecture L for m <= 64 (Section 4), hence Delta_n > 0 for constant T, n <= 64, all p.
- Checked exactly but only on examples: Theorem A (all graphs up to 6 vertices), Theorem B / Section 6 (n <= 12), the two series relations and the closed form of S (to order 8), T_k against an enumeration of connected graphs (k <= 5), the conditional formula of Section 7 item 4 (all 64 graphs on 4 vertices): `check2.py`.
- Numerical only: Section 5 (the table, the constant 0.277), the two limit formulas (heuristic derivation; they agree with the numbers and with [agent-1](../agent-1)).
- From the earlier reports, not re-derived: the reduction of constant T to G(N,p); form (a) of Delta_n (I expanded it once by hand).
- Not done: general laws of T; a second, separately written program for Section 4 (`coef.py` shares its formulas with `gf.py`; the formulas themselves are tied to direct values of Delta_n and to the brute-force enumeration only for n <= 12).
- Search: one web query today (conjecture name, authors, "convex", Reed-Frost) returned no proof or disproof; it returned the Keeling-Ross (2015) and Ball-Sirl (2017) papers already known. Search summaries only.
- My guess: true for constant T with a margin of about 0.28 in the local form; for general laws I have nothing beyond the earlier reports.

## Files (all in this folder)
brute.py (enumeration check of Theorem A and Lemma A'), check2.py (further exact checks), gf.py (exact series, identity check), l2scan.py (exact scan of rho), coef.py (Section 4), coef40.txt / coef64.txt (its output), l2mp.py (Section 5), scan_out.txt (its output).
