# An optimal order never skips: the proof

Written by one Claude Opus 5.6 on 23 December 2026. A second one read Sections 1 to 5 and the approximation scheme in Section 6 line by line and found no error; its own program tests the inequality (E) straight from the definition.

**Idea in one paragraph.** Take the first moment where the order arrives at a client x that an earlier client b has jumped over.
Compare the order with these others: "x moved to just before b", and, for every m, "the first m clients of the other side that are visited between b and x
moved to just before b". Give the m-th comparison a weight built from 1/kappa, kappa = expected number of active clients of b's side visited
before the client concerned. The weighted sum of the cost changes is then <= 0 on every cut of the line, and < 0 on the cuts between x and b.
Hence one of the other orders is strictly cheaper.

## 1. Statement

Clients i at points y_i of the line, root 0, start at time 0, speed 1. Client i is active with probability p_i, 0 < p_i <= 1, independently.
F(order) = expected sum of arrival times of the active clients (no return). For clients u, v: **u jumps over v** if u is served before v
and 0 <= y_v < y_u or y_u < y_v <= 0. An order has a *skip* if somebody jumps over somebody. (A client at the root counts as jumped over; this only makes the statement stronger.)
The pair (u,v) is *improper* if u jumps over v, or if y_u = y_v != 0, u is served before v, and a client at another point is served between them.

**THEOREM.** An order with an improper pair is not optimal. In particular no optimal order has a skip.

Quantitative form. Let x be the first client in the order that is the second member of an improper pair, and b the first client that forms one with x.
By symmetry let y_b > 0. Write the order as P, C, x, S, where C starts with b. In C let l_1,...,l_k (in this order) be the clients with y < 0 ("left") and
R the clients with y > 0 ("right"). Put
 kappa_i = sum of p_r over r in R served before l_i (>= p_b > 0),  M_i = 1/kappa_i,  M_{k+1} = 0,  mu_m = M_m - M_{m+1} >= 0,
 T_0 = order P, x, C, S;  T_m = order P, l_1..l_m, (C without l_1..l_m), x, S  (m = 1..k).
Then

 (E)  [F(T_0) - F]/p_x + sum_{m=1..k} mu_m [F(T_m) - F]  <=  - 2 E[(Y - y_x)^+]  - 2 (y_x - m0) p_x sum_i phi_i alpha_i / kappa_i  < 0,

where Y = the furthest active client of R (Y = y_x if none), m0 = expected position after P, alpha_i = P(some r in R before l_i is active),
phi_i = P(l_i is the first active one of l_1..l_k). The first term is <= -2 p_b (y_b - y_x). So one of T_0,...,T_k is strictly cheaper.

## 2. Preparation

(2.1) *Position facts.* (P,C) contains no improper pair, since x is the first second member. Hence: every r in R has y_r >= y_b >= y_x (b does not jump over r); no client of C is at 0
(b would jump over it); y_{l_1} >= y_{l_2} >= ... (no l jumps over a later one).
A client u of P with y_u > 0 has y_u <= y_x, because u forms no improper pair with x (b is the first that does). If moreover y_b = y_x, then y_u < y_x:
if y_u = y_x = y_b, some client at another point is served between b and x (as (b,x) is improper), so also between u and x, and (u,x) would be improper.
If y_x = 0, all clients of P are at 0. A client u of P with y_u < 0 has y_u >= y_l for every left l in C.
So with lo = min(0, positions in P), hi = max(0, positions in P): all clients of C and x lie in (-inf,lo] or [hi,inf), the left ones on the left, R and x on the right.

(2.2) *Reduction to P empty.* Let t be the time and X0 the position after P. For orders P, tau, S with tau a permutation of C and x,
F = (latencies of P) + E[t]*(expected number of active clients in tau and S) + E[latency of (tau,S) started at X0 at time 0], by independence. Only the last term depends on tau.
If a client of tau is active, X0 enters only through the first leg |X0 - y|, y outside (lo,hi), which is linear in X0 on [lo,hi]; X0 is independent of the rest, so it can be replaced by
m0 = E X0 in [lo,hi]. If no client of tau is active the contribution is the same for all tau. So all differences F(T_m) - F are those of an instance with P empty and start m0. Shift m0 to 0.
From now on: start 0, all l_i <= 0 (y nonincreasing in i), y_x >= 0, all r in R have y_r >= y_b >= y_x.

(2.3) *The tail.* Let W = expected number of active clients in S and V(y) = expected latency of S started from y at time 0. The first leg gives V(y) = const + sum_j c_j |y - y_j|, c_j >= 0, sum_j c_j = W
(c_j = E[number active in S; j is the first active one]). A row tau that ends at time t in position z contributes (its latencies) + W t + V(z).
S is arbitrary, it may even be internally correlated.

(2.4) *Cuts.* |u - v| = integral over c of 1[c separates u and v]. So F(T_m) - F is the integral over c of the same difference on two places: the side of c that contains the start ("near") and the other one ("far"),
one unit of time per change of side. Ignore the finitely many c equal to a position. For a cut c let mF, mN >= 0 be the sums of c_j over the j on the far and near side, mF + mN = W; V becomes mF at near and mN at far (up to a constant).

(2.5) *Counting steps.* For a row tau and an activity pattern let U = number of near->far steps, D = number of far->near steps in tau, D_z = number of far->near steps made up to the arrival at the active client z (inclusive),
Phi = 1 if the last active client is far, else 0. The start is near, so D = U - Phi and the arrival time at z is 2 D_z + 1[z far]. The number of steps is 2U - Phi. Hence the cost K of tau on the cut is
 K/2 = E sum_{z active} D_z + mF E D + mN E U + (mF + E[number of active far clients])/2,       (3)
because W(2U - Phi) + mF(1-Phi) + mN Phi = mF + 2 mF (U - Phi) + 2 mN U. The last bracket does not depend on the order.

Write tau_0 = C,x (the given order), tau_m = l_1..l_m,(C without them),x, and tau' = x,C. Define, on one cut,
 S_T = sum_m mu_m E[ sum_z D_z(tau_0) - sum_z D_z(tau_m) ],  S_D = sum_m mu_m E[D(tau_0) - D(tau_m)],  S_U = the same with U,
 u = { K(tau') - K(tau_0) given x active }/2,   Lambda = S_T + mF S_D + mN S_U - u.
tau' and tau_0 agree when x is inactive, so the left side of (E) is **-2 * integral of Lambda(c) dc**. To show: Lambda >= 0 on every cut, with the surplus stated in (E).

## 3. Two lemmas

For a set A of right clients: kappa(A) = sum p, alpha(A) = 1 - prod(1-p) = P(some active).

**Lemma 1.** (i) kappa(A)(1 - alpha(A)) <= alpha(A) <= kappa(A). (ii) If A is a nonempty subset of B then alpha(B)/kappa(B) <= alpha(A)/kappa(A).
*Proof.* (i) sum_r p_r prod_{s in A}(1-p_s) <= sum_r p_r prod_{s != r}(1-p_s) = P(exactly one active) <= alpha. The right part is the union bound.
(ii) Add one client with probability p: alpha' = alpha + p(1-alpha), kappa' = kappa + p, alpha' kappa - alpha kappa' = p[(1-alpha)kappa - alpha] <= 0 by (i). QED

For i < j let gamma_ij = alpha(clients of R between l_i and l_j in C); alpha_i = alpha(clients of R before l_i).
**Lemma 2.** H_ij := gamma_ij M_i - alpha_j (M_i - M_j) >= 0 for i < j.
*Proof.* Let B be the set of right clients between l_i and l_j. If B is empty, M_i = M_j. Otherwise M_i - M_j = kappa(B)/(kappa_i kappa_j) and alpha_j/kappa_j <= gamma_ij/kappa(B) by Lemma 1(ii),
so alpha_j (M_i - M_j) <= gamma_ij/kappa_i. QED

**Remark used three times (R).** Let i < j and look at whether some right client between l_i and l_j is active. In tau_0 this has probability gamma_ij. In tau_m it has probability 0 if m >= j, alpha_j if i <= m < j
(then all right clients before l_j stand between them), and gamma_ij if m < i. Since sum_{m>=j} mu_m = M_j and sum_{i<=m<j} mu_m = M_i - M_j,
 sum_m mu_m (gamma_ij - that probability in tau_m) = M_j gamma_ij + (M_i - M_j)(gamma_ij - alpha_j) = H_ij >= 0.

## 4. The three kinds of cuts

**Case 1: c > y_x.** x and all l_i are near; the far clients form a subset of R.
*Moves.* tau_m arises from tau_0 by taking near clients out and putting them at the start, where they cost no step. Taking a near client out of a row does not increase D_z for the others, D, or U, for any activity pattern
(write near as 0 and far as 1: deleting a 0 from a row can only merge blocks of 1s, and every step belongs to the start or end of such a block). So S_T, S_D, S_U >= 0.
*x.* Given x active, tau' = x,C has the same steps as C alone, tau_0 = C,x has D_x = D(tau_0) = U(tau_0) = U^C (superscript C: the row C alone). So
 u = -E U^C - mF E Phi^C.       (5)
Hence Lambda >= E U^C >= P(some right client beyond c is active). Integrated over c > y_x this gives E[(Y - y_x)^+].

**Case 2: c < 0.** x and R are near; the far clients are l_h,...,l_k for some h (positions are sorted). In every row the l's appear in the order l_1, l_2, .... (5) holds again, with the same proof.
To show: S_T + mF S_D + mN S_U + E U^C + mF E Phi^C >= 0.
Call two far active clients l_i, l_j (i<j, none of l_{i+1}..l_{j-1} active) a *broken* pair if a right client between them is active; only right clients can stand between them. Let w_ij = P(l_i, l_j active, none between).
- *U.* U = 1[some far active] + number of broken pairs. By (R), S_U = sum_{h<=i<j} w_ij H_ij >= 0.
- *D = U - Phi.* Let f_i = P(l_i active, no later l active), beta_i = P(no right client after l_i in C is active). Phi(tau_0) = 1 with l_i last: probability (1-p_x) f_i beta_i. In tau_m with m >= i all of R is behind l_i: (1-p_x) f_i beta_i (1-alpha_i); with m < i nothing changes.
 So sum_m mu_m E[Phi(tau_0) - Phi(tau_m)] = (1-p_x) sum_{i>=h} f_i beta_i alpha_i M_i <= sum_{i>=h} f_i beta_i = E Phi^C, as alpha_i <= kappa_i. Hence S_D + E Phi^C >= S_U >= 0.
- *D_z.* For z = l_i near (i < h): D_z = 0 in every row. For z = l_j far: D_z is the number of broken pairs among l_h..l_j, contribution >= 0 by (R).
 For z = x or z in R let l_1..l_t be the left clients before z in C (t = k for x). In tau_m the far clients before z are l_h..l_{max(m,t)}, and D_z = 1[one of them active] + broken pairs among them; for m > t there is no broken pair.
 The broken pairs with j <= t contribute >= 0 by (R). The indicator contributes, for m > t, minus the probability that the first active far client is one of l_{t+1}..l_m; summed with mu_m: - sum_{i>t, i>=h} phi^h_i M_i,
 phi^h_i = P(l_i is the first active far client). For x (t = k) nothing. Sum over z in R with weight p_z: - sum_{i>=h} phi^h_i M_i * (sum of p_z over z in R before l_i) = - sum_{i>=h} phi^h_i M_i kappa_i = - P(some far client active).
 So S_T >= - P(some far client active) >= - E U^C.
Together Lambda >= 0. (If k = 0 there is no far client and Lambda = 0.)

**Case 3: 0 < c < y_x.** R and x are far, all l_i are near.
*x.* Given x active. In tau' = x,C: every D_z and D is larger by 1 than in C alone if the first active client of C is left, otherwise the same; U is larger by 1 if the first active client of C is left or none is active, otherwise the same.
In tau_0 = C,x: D_z as in C, D_x = D = D^C, and U = U^C + 1 if the last active client of C is left or none is active, otherwise U^C. With fL, lL = events "first / last active client of C is left" and |C| = number of active clients in C:
 u = E[|C|; fL] - E D^C + mF P(fL) + mN [P(fL) - P(lL)].       (9)
*Moves.* A far->near step ends at an active l_j such that a right client is active between the previous active left client (or the start) and l_j. If the previous one is l_i, (R) applies.
If l_j is the first active left client, the probability of a right one before it is alpha_j in tau_0, 0 in tau_m for m >= j and alpha_j for m < j; the weighted difference is alpha_j M_j, and alpha_j M_j = alpha_j/kappa_j >= 1 - alpha_j by Lemma 1(i).
- *D.* S_D = sum_{i<j} w_ij H_ij + sum_j phi_j alpha_j M_j >= sum_j phi_j (1-alpha_j) = P(fL).
- *D_z.* Let l_t be the last left client at or before z in C (t = k for x). The steps counted by D_z are those ending at l_j, j <= t (in tau_m with m > t the additional left clients before z cause no step). So given z active the contribution is
 >= sum_{j<=t} P(l_j first active left client | z active) alpha_j M_j. Sum over z in C with weight p_z, use alpha_j M_j >= 1-alpha_j, and note that on "l_j is the first active client of C" exactly the active clients at or after l_j are counted: this is >= E[|C|; fL].
 The term of x adds p_x sum_j phi_j alpha_j M_j. So S_T >= E[|C|; fL] + p_x sum_j phi_j alpha_j/kappa_j.
- *U = D + Phi.* 1 - Phi = 1 iff x is inactive and the last active client of C is left (or none is). As in case 2, sum_m mu_m E[Phi(tau_m) - Phi(tau_0)] = (1-p_x) sum_i f_i beta_i alpha_i M_i <= sum_i f_i beta_i = P(lL). So S_U >= S_D - P(lL) >= P(fL) - P(lL).
Subtract (9): Lambda >= E D^C + p_x sum_j phi_j alpha_j/kappa_j >= p_x sum_j phi_j alpha_j/kappa_j >= 0. The cuts of this case have total length y_x (= y_x - m0 before the shift).

## 5. End of the proof

Integrating gives (E). Strictness: if y_b > y_x, then Y >= y_b with probability >= p_b, so the first term is <= -2 p_b (y_b - y_x) < 0. If y_b = y_x (so y_x > 0), a client of C is at another point. If it is in R it is further out than y_x and the first term is < 0.
Otherwise k >= 1, and by (2.1) hi < y_x, so m0 < y_x, and phi_1 alpha_1 > 0, so the second term is < 0. All weights in (E) are >= 0, so at least one T_m has F(T_m) < F. **QED**

Consequences: every optimal order visits each side in order of distance and never leaves a point while a client there is unserved. An order with a skip costs at least
2 E[(Y-y_x)^+] / (1/p_x + 1/kappa_1) (1/p_x if k = 0) more than the optimum.

*Where the hypotheses are used.* Independence: (2.2), and the products in (R), phi, f, beta. One client = one unit: the weight of z in the sum over D_z is the same p_z that enters kappa. This cannot be dropped:
with weights 100, 20, 1 (= groups of that many clients at one point that are active together), points 10, -10, 9 and probabilities 1/5, 1, 1, the order 10, -10, 9 costs 513 and every order without a skip at least 777 (weighted_remark.py, exact).
p_i = 0 must be excluded: a client that is never active can stand anywhere.

## 6. Question 2: ties and dynamic programming

**Ties.** An order with a skip is never tied for the optimum (Theorem). Ties among skip-free orders do occur: two clients at 1 and -1 with equal p.

**What the property gives.** Only the C(n, n_L) merges of the two sorted lists are left (n_L, n_R clients on the two sides, n = n_L+n_R). For such an order every later client lies outside the hull of the earlier ones, so only the *mean* position m after a prefix matters:
serving next a client at y costs p|y-m|(1 + sum of the later p) and m becomes (1-p)m + p y.

**The simple DP is wrong.** The state (i,j) = "i left and j right clients done", even with the side of the last one, is not enough, because m depends on the order of the past.
Clients -1, -2, -5, 2 with p = 1/10, 1/2, 9/10, 1/10: the optimum is 2, -1, -2, -5 with cost 32/5; keeping only the cheapest partial order per (i,j,last side) returns -1, 2, -2, -5 with cost 801/125 = 6.408 (naive.py; optimum confirmed over all 24 orders by dp_check.py).
So the paper's remark "then dynamic programming may be used" is not a corollary with an obvious running time.

**Exact DP.** Let G_ij(m) be the least cost of the remaining clients from mean m. It is a minimum of linear functions of m, so concave and piecewise linear, G_{n_L,n_R} = 0 and
 G_ij(m) = min{ p_r (r-m)(1+W_{i,j+1}) + G_{i,j+1}((1-p_r)m + p_r r),  p_l (m+l)(1+W_{i+1,j}) + G_{i+1,j}((1-p_l)m - p_l l) }
with r the next right point, -l the next left one, W the sum of the remaining p. The optimum is G_00(0). Merging sorted lists of lines takes O(K) operations per state, so O((n_L+1)(n_R+1) K) in all, K = largest number of pieces.
Proved about K: only K <= C(n, n_L). Seen in floating-point experiments: at most 16 pieces with 48 clients per side on random data; a search for bad data reached 26 pieces at 4 per side and 47 at 12 per side. **Whether K is polynomial, or whether the exact problem has a polynomial algorithm, is open here.**

**Approximation scheme (proved).** For eps in (0,1] put d = eps/(2n). Process states (i,j) by i+j and store partial orders with (K, u, v): cost so far (a time step weighted with all clients still to come), u = E X^+, v = E X^-, X = last position. Among partial orders of one state whose u lie in the same cell [(1+d)^a,(1+d)^(a+1)) (0 is its own cell), and likewise v, keep only the one with least K.
*Claim:* the result is <= (1+d)^n OPT <= (1+eps) OPT.
*Proof.* The cost of completing a partial order by a fixed skip-free rest is K + A + a(u-v) with |a| <= W, W = sum of the remaining p. Replacing it by the kept one of its cell changes the total by at most W d (u+v) = d W E|X| <= d * total, since each remaining active client arrives no earlier than |X| and is independent of X.
Start from an optimal order and do this after each of the n steps; each time the total grows by a factor <= 1+d. QED
The number of cells is O((n^2 B/eps)^2) if all numbers have at most B bits (the logarithm of the range of nonzero u is O(nB)), so O(n^6 B^2/eps^2) arithmetic operations on numbers of O(nB) bits: a fully polynomial approximation scheme.

## 7. Checks (all in `programs`; Python Fractions unless noted)

| program | what | result |
|---|---|---|
| check_steps.py | every numbered statement of sections 2.5, 3 and 4 on single cuts, by enumeration of activity patterns, p up to 1 included | 7,000 / 3,975 / 7,029 cuts of cases 1 / 2 / 3, all hold |
| check_ineq2.py | inequality (E) with its full right side; costs by enumeration of activity patterns; 2-7 clients, k up to 5, clients at the root, at equal points, p = 1 | 24,071 instances (17,789 with a skip, 6,282 with only a split point first), all hold; smallest ratio left/right side = 1, so (E) is sharp |
| check_ineq.py | (E) with the weaker right side -2 P(some right client of C active)(y_b-y_x) | 15,348 instances, all hold |
| end2end.js | the Theorem itself, no formula of the proof used: all orders x all activity patterns in exact integers, p in tenths, n = 3..7 | about 18.2 million random draws (many repeated for n = 3), 195 million orders, no optimal order has an improper pair |
| hc_ineq.js (floating point) | search against (E), n = 3..12, k up to 5 | ratio never below 1 |
| dp_check.py | exact DP = brute force over all orders; trimmed DP within its guarantee | 4,032 instances, n <= 5, all agree |
| naive.py, weighted_remark.py | the two examples above | exact |
| pieces.js, pieces_hc.js (floating point) | number of pieces K | see section 6 |

One bug met on the way: a first version of the right side of (E) used A(y_b - y_x) only and is 0 when a point is split by a client further out on the same side; the term E[(Y-y_x)^+] repairs it, the rerun is the one reported.
The earlier one-skip proof is not used.

**Not covered:** return to the root counted as a cost, release times, other metrics (trees), correlated activity (false there by the paper's own example), exact complexity of the problem.
