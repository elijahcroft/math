# Second proof (Claude Fable)

Found separately from the [first proof](README.md), by an agent that did not see it. Same plan (one person's possible infectors, a small trade of outside against household contact); the key lemma is proved in a different way, with volumes and the FKG inequality (Section 4).
Followed line by line by a further Claude Opus. The programs named below are in the folder [second](second). "h~_D^new" here is h^_D on the main page. "Section 5 of the first theorem's proof" means [proof.md](../proof.md).

**Statement.** Households model, common household size n >= 2, 0 < lambda_L < infinity, R_* > 1. Let h~_D be the
disease-induced herd immunity level when the first epidemic runs with rates (kappa lambda_G, lambda_L), and let h~_D^new be
the level when it runs with rates (kappa lambda_G, eta(kappa) lambda_L), eta(kappa) = 1 + lambda_G (1-kappa) / (lambda_L (n-1)),
kappa in (0,1) chosen in each case so that the second, unrestricted epidemic E_n(lambda_G, lambda_L) is exactly critical.
Claim: h~_D^new > h~_D.

**Result.** True, for every infectious period T_I >= 0 with 0 < E T_I < infinity. It follows from a stronger statement:

**Theorem (monotone in the first household rate).** Fix lambda_0 = lambda_L > 0 and a share z in (0,1). Run the first epidemic
with household rate lambda >= lambda_0 and whatever outside pressure makes its final size equal to z. Then
F = sum_v (1 - v/n) P_v mu_{n-v}(lambda_0)   is strictly increasing in lambda on [lambda_0, infinity).
(P_v = share of households with v infected after the first epidemic, mu_m = mean outbreak size in a household of m
susceptibles at rate lambda_0. lambda_G E[T_I] F is the reproduction number of the second epidemic.)

## Plain-words idea
Pick Ann. Her "lambda_0-infectors" are the household members from whom infection could reach her in the second epidemic.
The second epidemic's strength is P(Ann escaped the first) x (mean number of her infectors, given she escaped); the first
factor is 1 - z, fixed. Now raise the household rate of the first epidemic a little and lower the outside pressure to keep z
fixed. Raising the household rate kills escapers in proportion to (size of Ann's first-epidemic infector group K) x (total
infectious time tau of the infected housemates); lowering outside pressure revives them in proportion to K. So the net
effect removes "Ann escaped" outcomes with large tau and adds outcomes with small tau. Given K, tau depends only on
the people outside the group and Ann's number of lambda_0-infectors only on people inside it; big groups mean little is left
outside (small tau) and many lambda_0-infectors. So the trade always favours outcomes with more infectors.

## 0. Notation and construction
V = {1..n}. Independent: T_i ~ T_I; U_ij uniform(0,1) (i != j); I = set of members infected from outside, each independently
with probability 1 - pi, 0 < pi < 1. For a rate lam, graph G_lam: i -> j iff U_ij > exp(-lam T_i). So G_lam is increasing in lam
(same T, U). phi_lam(k) = E exp(-k lam T_I). Fix lambda_0 > 0 and lambda >= lambda_0; write G_0 = G_{lambda_0}, G' = G_lambda, G_0 subset G'.
First epidemic: infected = vertices reachable from I in G'; S = the rest. For a vertex j: anc'(j), anc_0(j) = ancestor sets
(including j) in G', G_0. C' = |anc'(1)|, C_0 = |anc_0(1)|, so C_0 <= C'. tau = sum of T_i over i not in S (severity).
s = P(1 in S) = 1 - z. Q = P( . | 1 in S).

(0.1) 1 in S iff anc'(1) misses I; so P(1 in S | graphs) = pi^{C'}, and j in S implies anc_0(j) subset anc'(j) subset S.
(0.2) {S = A} is determined by I and the sources (T_i, U_i.) of i outside A ("I misses A, no G'-edge from V\A into A, all of
      V\A reachable from I inside V\A"). So given S = A the sources in A are unconditioned.
(0.3) mu_m = E(number of G_0-ancestors of a vertex in a household of m).

## 1. F = E[C_0 ; 1 in S] =: Phi(lambda, pi)
By (0.2),(0.3): E[|S| mu_|S|] = E #{(i,j) in S x S: i reaches j in G_0 inside S}. By (0.1) every G_0-ancestor of j in S lies in S,
so this is E sum_{j in S} |anc_0(j)| = n E[C_0 ; 1 in S]. Divide by n: F = Phi. Also s = E pi^{C'}, Phi = E[C_0 pi^{C'}].

## 2. Derivatives
pi d/dpi:   s_pi = E[C' ; 1 in S],   Phi_pi = E[C_0 C' ; 1 in S]    (differentiate pi^{C'}).
lambda d/dlambda:   s_lam = -lambda E[C' tau ; 1 in S],   Phi_lam = -lambda E[C_0 C' tau ; 1 in S].
*Proof of the second line.* s, Phi are polynomials in pi with coefficients that are finite sums of products of terms
E exp(-(a lambda_0 + b lambda) T_I), hence smooth in lambda > 0; so a right derivative suffices. Let G'' = G_{lambda(1+eps)}. Given T_i, a
non-edge (i,j) of G' becomes an edge of G'' with probability 1 - exp(-eps lambda T_i); unconditionally a given pair is new with
probability <= eps lambda E[T e^{-lambda T}] <= eps/e, and two given pairs are both new with probability <= (eps/e)^2 (independent given T).
So up to O(eps^2) exactly one pair (i,j) is new, and then (1 in S for G', 1 not in S for G'') iff (1 in S, i not in S, j in anc'(1)):
a path from I to 1 must use the new edge. For such i, j the edge i -> j is absent from G' automatically. Hence
Phi(lambda(1+eps)) - Phi(lambda) = - sum_{(i,j)} E[C_0 ; 1 in S, i not in S, j in anc'(1), 1 - exp(-eps lambda T_i)] + O(eps^2).
Divide by eps, let eps -> 0 (monotone convergence; the limit is finite because E[T_i ; i -> j absent] = E[T e^{-lambda T}] < infinity):
sum over j gives C', sum over i gives tau. Same for s with C_0 replaced by 1. QED
(Checked: brute.py compares both formulas with numerical derivatives of the thesis formula; agreement to 8 digits.)

Along the curve s(lambda, pi(lambda)) = 1 - z (pi(lambda) exists and is C^1 since s_pi > 0):
dF/dlog(lambda) = Phi_lam - s_lam Phi_pi / s_pi = lambda s E_Q[C'] * ( - Cov_{Q*}(C_0, tau) ),
where Q* is Q weighted by C' (dQ*/dQ = C'/E_Q[C']).   **So it suffices: Cov_{Q*}(C_0, tau) < 0.**

## 3. Condition on A = anc'(1); K = |A|
{anc'(1) = A, 1 in S} = {every vertex of A reaches 1 in G' inside A} and {no G'-edge from V\A into A} and {I misses A}.
The three events concern, in turn, the sources in A, the sources outside A, and I. C_0 is a function of the sources in A
(anc_0(1) subset A), and the weight C' = |A| is constant. tau is a function of I and the sources outside A. Hence under Q*,
given A, C_0 and tau are independent, and
Cov_{Q*}(C_0, tau) = Cov_{Q*}(a(K), b(K)),   a(k) = E[C_0 | conn'_k],   b(k) = E[tau | A, |A| = k],
where conn'_k = "in a household of k, every vertex reaches 1 in G'". (brute.py checks the independence exactly for n = 3.)

**Lemma B (b decreasing).** b(k) is the mean severity of an epidemic among n - k people whose T has law
nu_k(dt) = e^{-lambda k t} nu(dt) / phi_lambda(k) (no edge into A), with fresh I and U. nu_{k+1} <= nu_k in likelihood ratio order, so couple
T^(k+1) <= T^(k) for the n-k-1 common people, same U and I, and drop one person: the infected set shrinks and each T shrinks.
So b(k+1) <= b(k). And b(1) - b(2) >= (1 - pi) E_{nu_1}[T] > 0 (the dropped person is in I with probability 1 - pi).

**Lemma A (a nondecreasing; in fact C_0 given conn'_k is stochastically nondecreasing in k).** Proof in Section 4.
Also a(1) = 1 < a(2) = 1 + (1 - phi_0(1)) / (1 - phi_lambda(1)).

**Conclusion.** For independent copies K, K~ under Q*: Cov(a(K), b(K)) = (1/2) E[(a(K) - a(K~))(b(K) - b(K~))] <= 0, and < 0 because
K = 1 and K = 2 both have positive Q*-probability (P(C' = k) = C(n-1,k-1) g_k phi_lambda(k)^{n-k} > 0, g_1 = 1, g_2 = 1 - phi_lambda(1) > 0).
So dF/dlambda > 0 on the level curve for all lambda >= lambda_0, which proves the Theorem.

## 4. Proof of Lemma A: a volume formula
Write phi' = phi_lambda, phi_0 = phi_{lambda_0}; both are decreasing in k, and phi_0(k) >= phi'(k).

**(4.1) Volume lemma.** Let x >= u_0 >= u_1 >= ... >= 0 and V_m = Vol{ x >= xi_0 >= ... >= xi_{m-1}, xi_i >= u_i for all i } (V_0 = 1).
Then sum_{j=0}^{m} V_j u_j^{m-j} / (m-j)! = x^m / m!.
*Proof.* The simplex {x >= xi_0 >= ... >= xi_{m-1} >= 0} has volume x^m/m!. Split it by the first index j with xi_j < u_j (j = m: none).
The first j coordinates give V_j; the rest satisfy u_j > xi_j >= ... >= xi_{m-1} >= 0, volume u_j^{m-j}/(m-j)!; the link
xi_{j-1} >= xi_j is automatic since xi_{j-1} >= u_{j-1} >= u_j > xi_j (for j = 0: u_0 <= x). QED

**(4.2) g_k := P(conn'_k) = (k-1)! Vol(Omega_k),  Omega_k = { 1 >= y_1 >= ... >= y_{k-1}, y_j >= phi'(j) }.**
*Proof.* In a household of N+1, split by anc'(1) = A, |A| = i+1: 1 = sum_i C(N,i) g_{i+1} phi'(i+1)^{N-i}. This triangular system has
a unique solution, and by (4.1) with x = 1, u_i = phi'(i+1), the numbers i! V_i solve it. QED

**(4.3) For a block D of d vertices and m further vertices, h(m,d) := P(no G_0-edge from the m vertices into D, and each of them
reaches D in G') = m! Vol{ phi_0(d) >= y_d >= ... >= y_{d+m-1}, y_j >= phi'(j) }.**
*Proof.* Split {no G_0-edge from the m vertices into D} by the set M (|M| = j) of those that reach D in G': the others have no
G'-edge into D or M, probability phi'(d+j) each. So phi_0(d)^m = sum_j C(m,j) h(j,d) phi'(d+j)^{m-j}. Apply (4.1) with x = phi_0(d),
u_i = phi'(d+i) (x >= u_0 because lambda >= lambda_0). QED

**(4.4) Law of C_0 given conn'_k.** {anc_0(1) = D, conn'_k} = {D connected to 1 in G_0 inside D} and {no G_0-edge from outside into D,
all outside vertices reach D in G'}; independent parts. With (4.2) for G_0 and (4.3):
P(C_0 = d, conn'_k) = C(k-1,d-1) (d-1)! Vol{1 >= y_1 >= ... >= y_{d-1}, y_j >= phi_0(j)} (k-d)! Vol{phi_0(d) >= y_d >= ... >= y_{k-1}, y_j >= phi'(j)}
                    = (k-1)! Vol{ y in Omega_k : y_j >= phi_0(j) for j < d, and y_d < phi_0(d) (if d < k) }.
(The product set lies in Omega_k: y_j >= phi_0(j) >= phi'(j), and y_{d-1} >= phi_0(d-1) >= phi_0(d) > y_d.) Hence:
**given conn'_k, C_0 has the law of D_k(y) = min{ j <= k-1 : y_j < phi_0(j) } (= k if there is none), y uniform on Omega_k.**
(volcheck.py: verified exactly, 1120 cases, k <= 7.)

**(4.5) Monotone in k.** For d <= k, {D_{k+1} >= d} = {y_j >= phi_0(j), j < d} depends on y_1..y_{k-1} only. Under the uniform law on Omega_{k+1}
the vector (y_1..y_{k-1}) has density proportional to w(y) = y_{k-1} - phi'(k) on Omega_k (length of the fibre phi'(k) <= y_k <= y_{k-1}; for k = 1
there is nothing to prove). Omega_k is closed under coordinatewise max and min, so the uniform law on it satisfies the FKG lattice condition and
is positively associated (FKG inequality for densities on R^m: Holley 1974; Preston 1974; Karlin and Rinott 1980, J. Multivariate Anal. 10,
Theorem 4.2 with Section 1 there). w and the indicator of {y_j >= phi_0(j), j < d} are both nondecreasing in y. So
P(C_0 >= d | conn'_{k+1}) = E_k[w 1{..}] / E_k[w] >= P(C_0 >= d | conn'_k).  For d = k+1 the right side is 0. Summing over d: a(k+1) >= a(k). QED

## 5. From the Theorem to Conjecture 6.2
Lam = lambda_G E[T_I]. By the thesis (proof of Theorem 6.1, and (2.16)), the second epidemic after a first epidemic with household
states P has reproduction number Lam sum_v (1 - v/n) P_v mu_{n-v}(lambda_L) = Lam F.
- Case (a): F(lambda_L, .) = E[C pi^C] is strictly increasing in pi and z = 1 - E pi^C strictly decreasing, so as a function of z it is strictly
  decreasing; h~_D = z_a is the point with Lam F(lambda_L; z_a) = 1 (existence and uniqueness: Section 5 of the first theorem's proof).
- Case (b): at the thesis's kappa~ in (0,1) the first epidemic has household rate lambda = eta(kappa~) lambda_L > lambda_L, final size z_b in (0,1)
  (z_b = 0 would leave the second epidemic supercritical), pi = exp(-kappa~ Lam z_b) in (0,1), and Lam F(lambda; z_b) = 1.
  By the Theorem, Lam F(lambda_L; z_b) < Lam F(lambda; z_b) = 1 = Lam F(lambda_L; z_a). Since F(lambda_L; .) is strictly decreasing, z_b > z_a. **QED**
Uniqueness of kappa~ is not needed: the inequality holds for every kappa~ in (0,1) that makes the second epidemic critical.

## What is proved, computed, not covered
Proved: the Theorem for lambda >= lambda_0 > 0 and Conjecture 6.2, any n >= 2, any T_I with finite positive mean (atoms at 0 allowed).
Used from elsewhere: the standard random-graph construction of final outcomes; the FKG inequality on R^m; the thesis's formula for the
second-epidemic reproduction number; existence of h~_D (first theorem's proof, Section 5).
Computed (support only):
- exact_mono.py (Fractions): for n = 3..10, 7 laws (constant, exponential, two-point, T in {0,2}, three "rare super-spreader" laws),
  rates lambda_0 <= lambda_1 < lambda_2, two values of pi: 864 cases; in each the inequality F(lambda_2) > F(lambda_1) at equal z was certified by exact
  rational brackets. No violation.
- scan2.py (150-digit decimals, random laws with 1-3 atoms, n = 3..10, 8940 cases): sign of dF/dlambda at fixed z. No violation; this
  scan also covered lambda < lambda_0 (about 30% of cases), where the proof above does not apply.
- brute.py (independent enumeration of all graphs, n = 3, exact): F = E[C_0; 1 in S], conditional independence, derivative formulas, sign of the covariance.
- tp2.py / ak.py: Lemma A exactly for k <= 8 or 9, about 650 parameter sets. (The joint law of (C_0, C') is NOT totally positive of order 2;
  only the stochastic monotonicity holds.)
Not covered: lambda below lambda_0 (numerical evidence only that the monotone statement still holds); unequal household sizes (thesis 6.2.2);
the comparison with h_D (epidemic stopped part-way).
