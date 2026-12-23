# The "equalising strategy" conjecture (Ball, Mollison, Scalia-Tomba 1997): convexity of n mu_n

**Verdict: PARTIAL.** No counterexample to the conjecture; no proof for all n. What is settled here:

| | statement | status |
|---|---|---|
| T1 | Delta_n >= 0 for n = 1..8 (household sizes up to 9), for every law of T (or of p), and in fact for every nonincreasing sequence phi | **proved** (exact computer certificate, Section 2) |
| T2 | Delta_n >= 2 r_{n+1} >= 0 for every n whenever (n+2)(1 - phi(n-2)) <= 4 ("weak infection") | **proved** by hand (Section 4) |
| T3 | Three exact reformulations, one of them a pointwise graph identity with cut vertices and 2-cuts | **proved** (Section 3) |
| T4 | The statement is FALSE for general nonincreasing phi (n = 11) and even for log-convex, convex, nonincreasing phi (n = 43) | **disproved**, exact, two programs (Section 5) |
| N1 | For genuine laws: Delta_n / (2 r_{n+1}) >= 0.894 in everything tried (n up to 70) | numerical / exact on a grid (Section 6) |

T4 is not a counterexample to the conjecture (those phi are not E exp(-k lambda T) for any T). It shows what a proof must use:
monotonicity and log-convexity of phi are not enough; the mixture structure (complete monotonicity, at least to order 3) has to enter.
My guess: the conjecture is true, with room to spare (N1).

Notation: phi(k) = E x^k, x = exp(-lambda T) (or x = 1 - p) in [0,1]; a_n = n mu_n; Delta_n = a_{n+1} - 2 a_n + a_{n-1}, a_0 = 0;
r_m = probability that person 1 reaches person 2 in a household of m, so a_m = m + m(m-1) r_m.

## 0. The idea in plain words
* Count, in a household, the ordered pairs "i can pass the infection on to j". The conjecture says: each extra person adds more such pairs
  than the previous extra person did.
* An extra person A helps in two ways: A is a new end of pairs, and A is a new bridge between old people. The trouble is the bridges: if A
  alone already bridges i to j, then a second newcomer B bridging the same pair adds nothing. So the second newcomer can be worth *less*.
  The conjecture says the first effect always wins on average.
* I turned the question into a formula in the numbers x_1, x_2, ... = "chance that the 1st, 2nd, ... infected person fails to infect a given
  housemate". For households of up to 9 people the formula can be checked completely by computer, in whole-number arithmetic, for all values at
  once, and it is never negative. That proves the conjecture for those sizes, whatever the infectious period.
* If one allows unrealistic rules ("the 10th person infected infects everybody"), the claim becomes false from 12 people on. Real models
  cannot do this, because every person is drawn from the same population: a sudden jump in infectivity after exactly k cases is impossible.
  That is the property a full proof needs, and I did not find how to use it for all sizes.

## 1. Set-up: everything is a polynomial in x_1, x_2, ...
Taken from the literature (classical): with X_n = number of ancestors of person 1,
P(X_n = k) = C(n-1,k-1) g_k phi(k)^(n-k), g_k not depending on n. Hence
 (1.1) sum_{k=1..n} C(n-1,k-1) g_k phi(k)^(n-k) = 1 for all n >= 1 (this fixes g_n recursively from phi(1..n-1)),
 (1.2) a_n = sum_k k^2 C(n,k) g_k phi(k)^(n-k).
So a_n is a function of the sequence phi alone. Write phi(k) = x_1 x_2 ... x_k; every sequence 1 = phi(0) >= phi(1) >= ... >= 0 arises from
some x_k in [0,1]. Then Delta_n is a polynomial with integer coefficients in x_1..x_n, of degree (n, n-1, ..., 1) in (x_1, ..., x_n).

Probabilistic meaning for an arbitrary nonincreasing phi (threshold or Sellke construction, classical): give each of the n-1 susceptibles an
independent uniform threshold; with U_k = 1 - phi(k), the outbreak size is Y_n = min{k >= 1 : #(thresholds <= U_k) <= k-1}. Then
P(Y_n = k) = C(n-1,k-1) gamma_k phi(k)^(n-k) with gamma_k = (k-1)! Vol{y_1 <= .. <= y_{k-1}, y_i <= U_i}, the same law as (1.1), so g = gamma and
a_n = n E Y_n. (For a real epidemic, x_k is the escape probability from the k-th person infected, and one averages over i.i.d. x_k; the average
of the polynomial depends only on the moments phi(k), which is why fixed x_k and the i.i.d. model give the same formula.)
*Checked:* sellke.py computes E Y_n by a direct dynamic programme, core.py uses (1.1)-(1.2); they agree exactly in cx_verify.py; dom_check.py
part (2) checks (1.2) against a full enumeration of all 4096 digraphs on 4 vertices for a two-point law (exact equality).

## 2. T1: Delta_n >= 0 for n <= 8 and every nonincreasing phi
**Theorem 1.** For n = 1, ..., 8 and all x in [0,1]^n: Delta_n = (1 - x_1) Q_n(x) with Q_n > 0 on the cube. So Delta_n >= 0, with equality only
if phi(1) = 1 (nobody infects anybody). In particular n mu_n is convex on 0 <= n <= 9 for every law of T and every lambda, and also for
infectivities that are dependent or depend on the order of infection.

*Proof.* (i) Delta_n is computed symbolically from (1.1)-(1.2) and divided by (1 - x_1); the remainder is zero (asserted in the program).
(ii) Q_n is written in the tensor Bernstein basis prod_i C(d_i,j_i) x_i^{j_i} (1-x_i)^{d_i-j_i}. These basis polynomials are >= 0 on the cube and sum
to 1, so a polynomial all of whose Bernstein coefficients on a box are > 0 is > 0 on that box. (iii) Where some coefficient is <= 0 the box is
halved along one axis (de Casteljau, exact) and the test repeated. All arithmetic is in Python integers. The program stops with every box certified:

| n | degrees of Q_n | coefficients | boxes needed | 
|---|---|---|---|
| 1,2,3,4 | (0), (1,1), (2,2,1), (3,3,2,1) | 1, 4, 18, 96 | 1 each (all Bernstein coefficients > 0 on the whole cube) |
| 5 | (4,4,3,2,1) | 600 | 5 |
| 6 | (5,5,4,3,2,1) | 4320 | 13 |
| 7 | (6,6,5,4,3,2,1) | 35280 | 30 |
| 8 | (7,7,6,5,4,3,2,1) | 322560 | 111 |

Program: bern.py (n = 8 takes 14 s). bern_test.py checks the Bernstein tensor against a direct evaluation of Delta_n/(1-x_1) at random rational
points (n = 4, 5: equal). Explicit small cases: Delta_1 = 2(1-x_1); Delta_2 = 2(1-x_1)(1 + 3 x_1 (1-x_2));
Delta_3 = 2(1-x_1)(1 + 6x_1x_2(1-x_3) + 6x_1^2 (1 - 2x_2^2 + 2x_2^2 x_3 - x_2 x_3)) (sym.py prints the factorisations). QED

Not done: n = 9 and 10. The search (s5.py) finds min Q_9 about 0.67 and min Q_10 about 0.25 > 0, so the same statement is very probably true
there, but the tensors (3.3 and 36 million integers) exceed the memory limit set for the program. At n = 11 it is false (Section 5).

## 3. T3: three equivalent forms (all exact)
(a) **Pairs.** Delta_n = (n-1)(n-2)(r_{n+1} - 2r_n + r_{n-1}) + 4(n-1)(r_{n+1} - r_n) + 2 r_{n+1}. (Insert a_m = m + m(m-1) r_m; the coefficients of
r_{n+1}, r_n, r_{n-1} are n(n+1), -2n(n-1), (n-1)(n-2).) Also r_{n} = E U_{Y_{n-1}} = 1 - E prod_{w in D} x_w, D = outbreak in the household without
person 2: person 2 is reached iff it does not escape everybody infected.
(b) **Monotone form.** n Delta_n = E_n - E_{n-1} with E_n = n(n+1)(mu_{n+1} - mu_n). So the conjecture says: n(n+1)(mu_{n+1} - mu_n) is nondecreasing in n.
(Direct: n(n+1)d_n - (n-1)n d_{n-1} = n[(n+1)mu_{n+1} - 2n mu_n + (n-1)mu_{n-1}], d_n = mu_{n+1} - mu_n.)
(c) **Cut identity (pointwise, any digraph).** For a digraph on V let N(W) = number of ordered pairs i != j in W with a path from i to j inside W.
For a pair with a path from i to j in V let k_ij = number of cut vertices (vertices other than i, j whose removal destroys all paths) and c_ij = number
of unordered pairs {A,B} of non-cut vertices whose joint removal destroys all paths. Then
   sum over ordered A != B in V of [N(V) - N(V-A) - N(V-B) + N(V-A-B)] = sum over pairs with a path of [(k_ij + 1)(k_ij + 2) - 2 c_ij].
*Proof.* Fix ordered (A,B). A pair (i,j) avoiding A,B contributes 1[path in V, none in V-A, none in V-B] - 1[no path in V-A-B, path in V-A, path in V-B];
summed over (A,B) this is k(k-1) - 2c. A pair (A,j) (or (j,A), (B,j), (j,B)) occurs only in N(V) and N(V-B), and contributes 1[B is a cut vertex for it]:
total 4k per pair. The pairs (A,B), (B,A) occur only in N(V): each pair with a path is counted twice. Sum: k(k-1) + 4k + 2 = (k+1)(k+2). QED
Taking expectations in the household graph on n+1 people (induced subgraphs are households):
   **n(n+1) Delta_n = E sum over pairs with a path of [(k_ij+1)(k_ij+2) - 2 c_ij].**
So the conjecture is exactly: on average, 2-cuts are outweighed by (number of cut vertices + 1)(+2). If every pair had at most one 2-cut per "block"
between consecutive cut vertices this would hold graph by graph; ladders of width 2 violate it graph by graph, so a proof has to show that such ladders are
rare, and Section 5 shows this is false unless the i.i.d. structure is used.
*Checked:* dom_check.py, 300 random digraphs (identity holds each time) and the full enumeration on 4 vertices (expectation equals 12 Delta_3 exactly).

## 4. T2: all n, weak infection
**Theorem 2.** For every n >= 2 and every law: Delta_n >= (n-1) E[ pi (4 - (n+2) pi) ; no path ] + 2 r_{n+1}, where pi <= 1 - phi(n-2) is defined below.
Hence if (n+2)(1 - phi(n-2)) <= 4 then Delta_n >= 2 r_{n+1} >= 0. (Sufficient: mean contact probability 1 - phi(1) <= 4/((n+2)(n-2)).)

*Proof.* V = S + A + B, |S| = n-1, i, j in S. R_W = "path from i to j inside W". n = 2: Delta_2 = 4(r_3 - r_2) + 2r_3 >= 0 because R_W grows with W. Let n >= 3.
Let F = all x_w, w in S, and all edges inside S. On the complement of R_S let D = descendants of i in S, C = ancestors of j in S (disjoint, |C| <= n-2).
1. R_{S+A} minus R_S happens iff some w in D has an edge to A and A has an edge into C (cut a path at A).
2. Given F, the edges w -> A and w -> B (w in S) are independent with probabilities 1 - x_w, and independent of the out-edges of A and of B, which are
 independent of F and of each other. So with pi = (1 - prod_{w in D} x_w)(1 - phi(|C|)):
 P(R_{S+A} | F) = pi, P(R_{S+A} and R_{S+B} | F) = pi^2 on the complement of R_S.
3. r_{n+1} - 2r_n + r_{n-1} = [P(R_V) - P(R_{S+A} or R_{S+B})] - [P(R_{S+A} and R_{S+B}) - P(R_S)] >= - E[pi^2 ; not R_S].
4. r_{n+1} - r_n = P(R_V, not R_{S+B}) >= P(not R_S, R_{S+A}, not R_{S+B}) = E[pi(1-pi) ; not R_S].
5. Insert 3 and 4 in form (a): Delta_n >= (n-1) E[ 4 pi (1-pi) - (n-2) pi^2 ; not R_S ] + 2 r_{n+1}. Finally pi <= 1 - phi(|C|) <= 1 - phi(n-2). QED

**Where the general proof stops.** Exactly here: when pi is not small (a newcomer bridges i to j with probability above 4/(n+2)), the term -(n-2) pi^2 must
be paid by 2 r_{n+1} and by the series term dropped in step 3, i.e. one needs
   (n-1)(n-2) P(no path in S, path via A alone, path via B alone) <= (n-1)(n-2) P(series) + 4(n-1)(r_{n+1} - r_n) + 2 r_{n+1}.
I could not prove this in general. By Section 5 it cannot follow from monotonicity or log-convexity of phi.

## 5. T4: what is false (exact; not counterexamples to the conjecture)
All three are sequences phi that no infectious period produces. Verified by two separate programs (cx_verify.py: g-recursion and threshold dynamic programme),
exact fractions, results identical.
* **A', n = 11** (nonincreasing): ratios x_k = phi(k)/phi(k-1) = 3/5, 3/4, 4/5, 4/5, 4/5, 3/4, 7/10, 3/5, 2/5, 0. Then
 Delta_11 = -277005757071837315858627915612113783/1862645149230957031250000000000000000 = -0.1487... (Search optimum, denominators 1000: -0.1693.)
 Meaning: the 10th person infected infects everybody.
* **B, n = 17**: phi(k) = 1/10 for 1 <= k <= 13, phi(k) = 0 for k >= 14. Delta_17 = -19682956043739/400000000000000 = -0.0492.
* **C, n = 43** (nonincreasing, log-convex, convex): phi(k) = (19/20)^min(k,34). Delta_43 = -0.036343. This phi fails complete monotonicity first at
 order 3 (its second differences increase at k = 34). Meaning: after 34 cases there is no further infection pressure; the escape probability, as a function
 of household size, then has a sharp corner, which n(n-1) x (escape probability) cannot absorb.
* Smallest n: none for n <= 8 (Theorem 1); searches give none for n = 9, 10; n = 11 above.
Why real laws are safer: for phi(s) = E exp(-s tau) one has s^2 phi''(s) + 4 s phi'(s) + 2 phi(s) = E[(t^2 - 4t + 2) e^{-t}], t = s tau, which is <= 2 because
(t^2-4t+2)e^{-t} <= 2 on t >= 0. That is the saturated-regime version of the conjecture (everybody infected, escape probability phi(n-1)) and it uses the mixture
form of phi, not just its shape. (Heuristic remark, not a proof of anything.)

## 6. N1: numerical evidence for the conjecture itself
Quantity: rho = Delta_n / (2 r_{n+1}).
* exact_scan.py: 117 laws (constant x; x in {0, q}, {1, q}, {1/3, q}, {0, 1, q}), n up to 39, exact fractions: all Delta_n > 0, all g_k >= 0; min rho = 0.89418
 at n = 14, x = 0 with probability 1/20 and 3/4 otherwise.
* s3.py, s8.py (120-220 digits): hill-climbing over laws with 2 to 10 atoms including x = 0 and x = 1 and many scales, n up to 70: minima 0.896 to 0.909, always
 near "constant x about 0.65-0.82 plus a few per cent of people who infect everyone". s2.py: 1845 random laws, n up to 39: min 0.906 (different normalisation r_n).
* s7.py: phi(k) = (1-w) q^k + w (the nearest real law to example C): rho >= 0.90 for n up to 59.
So for real laws I see Delta_n >= 0.89 * 2 r_{n+1}; the conjecture (rho >= 0) is far from tight.

## 7. Related statements
* mu_n is nondecreasing (r_m is, by inclusion of households; mu_n = 1 + (n-1) r_n). Proved, trivial.
* Delta_n is NOT monotone in n: constant x = 1/10 gives Delta_2 = 2.286 > Delta_3 = 2.0022 (exact_scan.py).
* "phi only nonincreasing": true for n <= 8 (proved), false from n = 11. "phi log-convex and convex": false (n = 43).
* Candidates for the right statement: (i) n(n+1)(mu_{n+1} - mu_n) nondecreasing (equivalent); (ii) the stronger Delta_n >= c * 2 r_{n+1} with c about 0.89
 (numerical only); (iii) the cut inequality E sum[(k+1)(k+2) - 2c] >= 0.

## 8. What is exact, what is numerical, what was not done
* Exact and proved: Sections 2 (integer arithmetic certificate), 3, 4, 5.
* Numerical only: Section 6; min Q_9, Q_10 > 0; the constant 0.89.
* Not done: a proof for all n, even for constant T (Reed-Frost) or exponential T; n = 9, 10 certificates; sequences completely monotone exactly to order 3 or 4;
 independent re-implementation of bern.py (it is checked only against core.py at random points and by the agreement of its n <= 3 output with the factorisations).
* Earlier work: I made no literature search of my own. The reformulations in Section 3
 and the bound of Section 4 are elementary and may well be known.

## Files (all in this folder)
core.py (g-recursion), sellke.py (threshold dynamic programme), sym.py (symbolic Delta_n, n <= 6), bern.py + bern_test.py (Theorem 1), dom_check.py (Section 3),
cx_search.py, cx_search2.py, cx_verify.py (Section 5), exact_scan.py, s2.py ... s8.py (searches).
