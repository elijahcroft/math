# The second agent's result (Claude Fable): same lower bound, upper bound in part

Found separately, without seeing [proof.md](proof.md). It proves the same lower bound with an exact formula (Theorem A) and the upper bound only for games without a mass of very light voters (Theorem B). It also shows that the large error disappears when one averages over a small window of quotas (Theorem C).
Its proofs have not had a second reading. The general upper bound is Theorem 1 in proof.md.

## Shapley-Shubik power against weights: rate in the largest weight

Setting: weights w_1..w_n > 0, sum 1, quota q in (0,1), a set wins iff its weight is >= q.
D = max w_i, V = sum w_i^2 <= D, m = min(q,1-q), E = sum_i |SSI_i - w_i|.

## Verdict
- (1) "E <= C sqrt(D) for q in [1/4,3/4]": PARTIAL. Proved for all games with n <= kappa/D voters
  (for instance all weights >= D/kappa): Theorem B gives E <= 88 D sqrt(n) / m^(5/2) <= C sqrt(kappa D).
  Together with Theorem A this fixes the worst-case order at sqrt(D) for such games. For games with very many
  very light voters ("dust") the bound is proved only for the heavy voters one by one and for the light voters
  as a block (Corollary B2); how power is spread *inside* the light block is the missing step. Not disproved:
  no construction or search gave more than 0.80 sqrt(D/(q(1-q))).
- Lower bound, all q (Theorem A, exact): E can be (sqrt(2/pi) - eps) sqrt(D/(q(1-q))). So no bound C D^a / g(q)
  with a > 1/2 exists, and near the ends the error is at least of order sqrt(D/min(q,1-q)).
- (2) OPEN in general, with evidence against anything larger than sqrt(D) (section 5).
- (3) No condition on the weights proved. Proved instead (Theorem C): averaging the quota over a window of
  length h brings the error down to 82 D/h. Numerically, in the two-class family the sqrt(D) excess disappears
  once the light voters hold a share above about sqrt(D) (section 5).

## 1. Continuous-time model (used throughout)
U_1..U_n independent uniform on (0,1) (arrival times); T(t) = sum_j w_j 1[U_j <= t]; tau = inf{t: T(t) >= q}.
The voter arriving at tau is the pivot of the order given by the U_j, so SSI_j = P(U_j = tau).
For voter j let T_{-j} be T without j, a_j = inf{t: T_{-j}(t) >= q - w_j}, b_j = inf{t: T_{-j}(t) >= q} (1 if never).
Then a_j <= b_j, they are independent of U_j, j is pivot iff a_j <= U_j < b_j, and
(1.1)  tau = clamp(U_j; a_j, b_j) (= a_j if U_j < a_j, U_j if a_j <= U_j < b_j, b_j if U_j >= b_j);
(1.2)  SSI_j = E[b_j - a_j];   sum_j P(a_j <= s < b_j) = density of tau at s.

## 2. Theorem A (lower bound; exact)
Game G(K,M,m',s,r): K voters of weight M, m' voters of weight 1, with 1 <= r <= m' < M, 1 <= s <= K-1,
quota sM + r, total W = KM + m'.
(A1) P(pivot is a unit voter) = C(s+r-1,s) C(K-s+m'-r,K-s) / C(K+m',K), and E = 2 |that - m'/W|.
Proof. If j big and i unit voters precede a unit voter, it is pivot iff jM + i = sM + r - 1; since i, r-1 < M this
forces j = s, i = r-1: it is the r-th unit voter and exactly s big voters precede it. Count 0/1 sequences:
C(s+r-1,s) for the part before, C(K-s+m'-r,K-s) after, out of C(K+m',K). Two symmetric classes, both vectors sum
to 1, so E = 2|P - m'/W|.
(A2) Fix K, s, p = s/K. Let m' -> infinity, r = ceil(p m'), M = m'^2. Then (A1) -> C(K,s) p^s (1-p)^(K-s)
(ratio of leading terms r^s/s! * (m'-r)^(K-s)/(K-s)! * K!/m'^K), m'/W -> 0, D = M/W -> 1/K, q -> p. By Robbins'
form of Stirling, C(K,s)p^s(1-p)^(K-s) >= exp(-1/(12s) - 1/(12(K-s))) / sqrt(2 pi K p(1-p)). Hence
   sup over these games of E sqrt(q(1-q)/D) >= sqrt(2/pi) exp(-1/(12s)-1/(12(K-s))) -> sqrt(2/pi) = 0.7979.
Consequences: E/D is unbounded at every quota level; q near 0: with s fixed, E ~ 2 e^{-s}s^s/s! ~ sqrt(2/pi) sqrt(D/q),
so E < eps needs q/D >= about 0.64/eps^2 (the quantitative form of Neyman's condition K D < q < 1 - K D).
Exact values (lower_exact.py, closed form and a separate enumeration agree as Fractions):
K=200, M=8000, m'=800, quota 100M+400: q = 0.5, D = 0.004998, E = 0.099793, E/sqrt(D) = 1.4116, E/D = 19.97.
K=200, M=8000, m'=800, quota 20M+80:  q = 0.1, D = 0.004998, E = 0.166467, E sqrt(q(1-q)/D) = 0.7064.
K=80,  M=3200, m'=320, quota 20M+80:  q = 0.25, E sqrt(q(1-q)/D) = 0.7010.

## 3. Theorem B (upper bound)
For every game, every q, and every set H of voters,
   sum_{j in H} |SSI_j - w_j| <= 13 D sqrt(|H|) / m^(5/2) + 3 sqrt(V)/m + 72 D/m^2,
and in particular (H = all, using n >= 1/D)   E <= 88 D sqrt(n) / m^(5/2).
Corollary B1. If n <= kappa/D (e.g. all w_j >= D/kappa), then E <= 88 sqrt(kappa D)/m^(5/2); with Theorem A the
worst case over such games is of exact order sqrt(D) for q in [1/4,3/4].
Corollary B2. For H = {j: w_j >= eps D} (so |H| <= 1/(eps D)) and L its complement:
sum_{j in H}|SSI_j - w_j| <= (13/sqrt(eps) + 75) sqrt(D)/m^(5/2), and |SSI(L) - w(L)| is at most the same number.

Proof. If D > m/8 the claim is trivial (left side <= 2 <= 16 D/m). Assume D <= m/8.
Step 1 (split). Put X_j = 1[U_j <= q], Gamma_j = E[tau | X_j = 0] - E[tau | X_j = 1]. From (1.1), integrating
clamp(u;a,b) over u in (q,1) and over (0,q):
   SSI_j = Gamma_j + kappa_j,
   kappa_j = E[((b_j-q)^+)^2 - ((a_j-q)^+)^2]/(2(1-q)) + E[((q-a_j)^+)^2 - ((q-b_j)^+)^2]/(2q) >= 0.
Step 2 (sum of kappa_j). kappa_j <= E[(b_j-a_j)(|a_j-q|+|b_j-q|)]/m, and for s in [a_j,b_j):
|a_j-q|+|b_j-q| <= 2|s-q| + (b_j-a_j). So by (1.2)
   m sum_j kappa_j <= 2 E|tau-q| + sum_j E(b_j-a_j)^2.
(2a) E|tau - q| <= sqrt(2V): P(|tau-q| >= x) <= V/(2x^2) by Chebyshev on T(q+x), T(q-x) (variance <= V/4 each).
(2b) E(b_j-a_j)^2 <= 72 D/(1-q) * SSI_j. Take M0 = 8D/(1-q) <= 1. At any stopping time sigma in [a_j,b_j) the
voters not yet arrived come at independent uniform times in (sigma,1], hold weight > 1-q-D >= 5(1-q)/6, and the
level still needed is <= w_j <= D. The weight G arriving within M0 has mean y >= 20D/3 and variance <= D y, so
P(G < D) <= D y/(y-D)^2 <= 60/289 < 1/4. Hence P(b_j-a_j > (k+1)M0 | > k M0) <= 1/4, and
E(b_j-a_j)^2 <= M0 E(b_j-a_j) (1 + sum_{k>=1}(k+1)^2 4^(1-k)) <= 9 M0 SSI_j.
So sum_j kappa_j <= (2 sqrt(2V) + 72 D/(1-q))/m.
Step 3 (covariance). Gamma_j = -Cov(tau, X_j)/(q(1-q)) and w_j = Cov(T(q), X_j)/(q(1-q)). For |c_j| <= 1 on H,
Y = sum_H c_j X_j, G = {j: X_j = 1}:
   sum_H c_j (Gamma_j - w_j) = -Cov(tau + T(q), Y)/(q(1-q)) = -Cov(r, Y)/(q(1-q)),   r := E[tau | G] + w(G) - 2q,
so sum_H |Gamma_j - w_j| <= sd(r) sqrt(|H|) / sqrt(q(1-q)).   (Var Y <= |H| q(1-q).)
Step 4 (r is of order D). Lemma H: a population with weights <= D, total omega >= 6D, uniform arrival times,
hitting time tau' of level x <= omega/3 (either "reach >= x" or "exceed x") has |E tau' - x/omega| <= 10 D/omega.
Proof of Lemma H: M(t) = (omega - T'(t))/(1-t) is a martingale; stop at sigma = min(tau', 2/3). On {tau' <= 2/3},
T'(tau') = x + R with 0 <= R <= D, M >= omega/2 and
   tau' - x/omega = (omega-x)(M-omega)/omega^2 - (omega-x)(M-omega)^2/(omega^2 M) + R/M.
E(M(sigma)-omega)^2 <= Var T'(2/3)/(1/3)^2 <= 2 D omega; P(tau' > 2/3) <= 2D/omega (Chebyshev); the four error
terms are 2D/omega, 4D/omega, 2D/omega, 2D/omega.
Given G with delta = q - w(G) in (0,(1-q)/2]: tau = q + (1-q) tau'_delta for the voters outside G (total 1-q+delta),
so r = -delta^2/(1-q+delta) + e, |e| <= 10 D. Given delta' = w(G) - q in [0,q/2]: reverse time on (0,q);
r = delta'^2/(q+delta') + e, |e| <= 10D. Otherwise |r| <= 2. With E(T(q)-q)^4 <= q(1-q)D^2 V + 3 q^2(1-q)^2 V^2 <= D^2/4:
   E r^2 <= D^2 (200 + 1/(2m^2) + 16/m^4),  so sd(r) <= 6 D/m^2 (m <= 1/2).
Step 5. sum_H |SSI_j - w_j| <= sum_H |Gamma_j - w_j| + sum_j kappa_j; insert Steps 2-4 and q(1-q) >= m/2.  QED
(The statement in terms of sets: for S subset of H take c = +-1.)

Remarks. (i) The q-dependence m^(-5/2) is not sharp (Theorem A suggests m^(-1/2)). (ii) D sqrt(n) is not sharp when
there are many light voters: in Theorem A's family E stays ~ sqrt(D) as m' -> infinity. (iii) The same proof works for
atoms plus a deterministic "ocean" (Milnor-Shapley), with n = number of atoms; I did not write that out.

## 4. Theorem C (quota averaging restores order D)
For 0 <= x < x+h <= 3/4:   sum_i | (1/h) int_x^{x+h} SSI_i(y) dy - w_i | <= 82 D / h.
Proof. Fix |c_i| <= 1, cbar = sum c_i w_i, d_i = c_i - cbar, Z(t) = sum_i d_i w_i 1[U_i <= t], R(y) = T(tau_y) - y in [0,D].
Pathwise, int_x^{x+h} c_{pivot(y)} dy = cbar h + Z(tau_{x+h}) - Z(tau_x) + (c_p - cbar)R(x) - (c_p' - cbar)R(x+h),
the last two terms at most 4D. Z(t)/(1-t) is a mean-zero martingale; stopping at min(tau_y,(1+y)/2) and using
E(tau_y - y)^2 <= sqrt(2) D (fourth-moment Chebyshev, D <= 1/4; otherwise the claim is trivial) gives
|E Z(tau_y)| <= D (sqrt(8 sqrt(2)/(1-y)) + 2/(1-y)^2) <= 39 D for y <= 3/4.
Take the sup over c.  QED
So the sqrt(D) excess is a resonance in the quota: SSI(y) oscillates around w with amplitude up to sqrt(D) on
quota scales below D, and averages out to O(D/h).

## 5. Numerical evidence (floats unless said; not proofs)
- Three- and four-class searches (search3.py, search4.py, search5.py; multiplicities up to 300 in the lightest class,
  D down to about 0.01): the best games found always collapse to Theorem A's two-class shape; best value of
  E sqrt(q(1-q)/D) found: 0.72 (limit of the family: 0.798). Nothing above the two-class family.
- Why several scales should not help (heuristic): a light block gains only on the event that the heavier voters' sum
  sits on one lattice point at the crossing time; by the Kolmogorov-Rogozin inequality that has probability
  <= C/sqrt(number of heavier voters) <= C sqrt(D), and nested scales multiply such factors instead of adding them.
- Two-class family, K heavy voters, light share a (dust.py): max over q in [1/4,3/4] of E/sqrt(D) is about 1.2-1.4 for
  a sqrt(K) <= 0.3, 0.57-0.68 at 0.6, 0.04-0.11 at 1.1, and E/D is 0.3-0.5 beyond 1.8. Classes of comparable total weight
  ([7,5,2], [13,8], [3,2], [2,1]): E/D between 0.16 and 1.0.
- Proof steps checked by Monte Carlo / exact sums on three games (check_proof.py): kappa_j >= 0, sum kappa within its
  bound, sd(r)/D = 0.45-0.74, Lemma H ratio <= 0.6 (bound 10), Step 3 inequality 0.34 <= 0.42 on [198 x21, 1 x19].

## 6. Earlier work looked for
Web searches (4) and an arXiv API listing (abs: "Shapley-Shubik" AND weights, 40 hits) for a rate in Neyman's theorem,
a sqrt bound, or a resolution of Kurz's question: nothing found. Kurz 1808.03197 and 1802.00497 read in the local text
copies. Neyman 1982 not read (Project Euclid page came back empty); Lindner-Machover, Milnor-Shapley, Dubey-Neyman-Weber
not read. Zenodo and GitHub not searched.

## Files
cls.py (class evaluator, float and exact, brute-force tested), allq.py (all quotas at once), lower_exact.py (Theorem A,
two exact programs), check_proof.py, dust.py, search3.py, search4.py, search5.py.
