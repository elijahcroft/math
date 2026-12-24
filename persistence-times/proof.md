# Clancy's conjecture on Erlang infectious periods: full proof

## In plain words
An infection circulates in a town of N people and dies out by a chance fluctuation after a time tau of size about e^{A N}. Clancy (2018) found the
number A exactly when some people are more infectious than others and the infectious period is exponential. He conjectured that A stays the same
if the infectious period has the more realistic Erlang shape (m stages, same mean). That is wrong. With m >= 2 stages A is strictly smaller, so the
infection dies out sooner than the formula says. His qualitative conclusion (more unequal infectivity means shorter persistence) survives.

## The statement
Source: D. Clancy, J. Math. Biol. 77 (2018) 545-570, after Theorem 4: "We conjecture that Theorem 1(i) remains valid, and hence also Theorem 2(i) and
Theorem 4(a), if infectious periods are allowed to follow an Erlang, rather than exponential, distribution."
Setting: k groups, shares f_i, infectivities l_i > 0, sum f_i l_i = 1, equal susceptibility, gamma = 1, beta = R0 > 1, m stages of rate m each.
Formula: A = sum f_i ln(1 + l_i D) - D/beta, beta sum f_i l_i/(1 + l_i D) = 1. Equivalently A = max over D of that expression (it is concave in D).

## Results
| | statement | status |
|---|---|---|
| T1 | For every m >= 2 and every non-constant l there is e0 > 0 such that for 1 < beta < 1 + e0: limsup ln(tau)/N < A | proved below; the e^3 integrand comes from computer algebra (symbolic m, l); its final integral is checked by hand and the limit numerically |
| T2 | m = 2, two equal groups, l = (1/5, 9/5), beta = 10: limsup ln(tau)/N <= 1.034344 < 1.045418 <= A | proved: exact rational path, two separate programs |
| T3 | same with beta = 3: limsup ln(tau)/N <= 0.283985 < 0.285994 <= A | same |
| T4 | For any m, if l' is more unequal than l (convex order; includes Clancy's f-majorization) then the minimal action V(l') <= V(l) | proved for the action V; for lim ln(tau)/N it uses the cited large-deviation upper bound |
| T5 | limsup ln(tau)/N <= ln beta - 1 + 1/beta (the value for equal infectivity) for every m and every l | proved, no citation needed except the homogeneous limit of Ball, Britton, Neal 2016 |
| N1 | true exponent, m = 2, l = (.2, 1.8): beta 10: 1.0194880856 (formula 1.0454187603); beta 3: 0.2812684476 (formula 0.2859946521) | computed (floating point) in two unrelated ways |

T1 has an explicit size: exponent <= A - (beta-1)^3 (m-1)(M3 - M2^2)/(9(m+1) M2^3) + O((beta-1)^4), with M_k = sum f_i l_i^k. M3 >= M2^2 by Cauchy-Schwarz
(M1 = 1), with equality only for constant l. The formal expansion and the numerics say this is the true first correction, not only a bound.

## 1. The large-deviation problem
y_iv = share of the population in group i, stage v; Y_i = sum_v y_iv; F = beta sum l_i Y_i. Events: infection in group i, rate W_i0 = F (f_i - Y_i); stage v to
v+1 (v < m) or recovery (v = m), rate W_iv = m y_iv.
H(y,th) = F sum_i (f_i - Y_i)(e^{th_i1} - 1) + m sum_i sum_v y_iv (e^{th_i,v+1 - th_iv} - 1), th_i,m+1 = 0.
Cost of a path with fluxes a_iv: S = int sum_iv phi(a_iv, W_iv) dt, phi(a,W) = a ln(a/W) - a + W.
Endemic point y\*_iv = f_i (1 - 1/beta)/m. V = infimum of S over paths from y\* to 0. For m = 1 the solver returns A to 1e-11 for l = (.2, 1.8), beta = 3 and 10,
and for equal infectivity with m = 2 it returns ln beta - 1 + 1/beta to 1e-14.

Why the formula holds for unequal susceptibility and fails here: with equal infectivity the infection pressure depends only on the total number infected and a
partial balance condition holds, which makes the law of the period irrelevant (Zachary 2007, used by Clancy 2018b). With unequal infectivity there is no such balance.

## 2. Theorem A (a cheap path bounds tau from above). Full proof
**Theorem A.** Let y(t), t0 <= t <= t1, have fluxes a_l(t) = r_l(t) W_l(y(t)) with r_l piecewise continuous and between 1/R and R. For every eta > 0 there is d > 0 such that if
|y(t0) - y\*| < d and sum Y_i(t1) < d, then limsup ln(tau_N)/N <= S(path) + eta. (Paths in infinite time, or with a flux ratio that blows up only at the final moment, are cut off: S is a convergent integral.)

tau_N = 1/a_N, a_N the decay rate of the quasi-stationary law q_N: P_q(T <= t) = 1 - e^{-a_N t}. We may assume a_N -> 0 (otherwise ln tau_N stays bounded on a subsequence).

*Step 1: q_N/N concentrates on {y\*, 0}.* Let mu be any weak limit of q_N scaled by N. P_q(X_t in ., T > t) = e^{-a_N t} q_N and X_t/N follows the deterministic flow uniformly in the starting point
(Kurtz: polynomial rates on a compact set, bounded jumps), so mu is invariant under the flow. By Poincare recurrence mu-almost every point p is recurrent. We show p is y\* or 0.
(i) Per head of group i let u_i be the law on {S,1,...,m}. All u_i solve the same linear Kolmogorov equation with the same F(t) <= beta max l. In unit time every state reaches S with probability
\>= kappa > 0, so the total variation distance between u_i and u_j shrinks by a factor 1 - kappa per unit time. For a recurrent point it is therefore 0: u_1 = ... = u_k = u.
(ii) On that set F = beta Y, the one-group model. Put V(u) = sum_v u_v ln u_v + sum_v u_v (1 - ln(beta/m)) - Y ln Y + (1-Y) ln(1-Y). Then dV/du_v = ln( m u_v/(beta Y (1-Y)) ) and
H(u, grad V) = [m u_1 - beta Y(1-Y)] + m sum_{v<m}(u_{v+1} - u_v) + [beta Y(1-Y) - m u_m] = 0. As e^x - 1 >= x, dV/dt = b . grad V <= H = 0, with equality only if grad V . l = 0 for all jumps l,
that is (the jumps span the space) m u_v = beta Y(1-Y) for all v, so Y = 1 - 1/beta, u = u\*. If p is not 0, then for t > 0 all u_v > 0 and Y < 1; V is constant along a recurrent orbit, so the orbit sits at u\*. Hence p = y\*. QED

*Step 2: near 0.* If at most dN people are infected, then with probability >= exp(-N d (beta max l + ln(1/k1))) all finish their stages within time 1 (each with probability k1 > 0) and no infection happens in that time.

*Step 3: near y\*.* Run the chain with rates multiplied by r_l(t). Started within d of y(t0) it stays, with probability -> 1, within C d of the path (law of large numbers and Gronwall), and there the
log-likelihood ratio divided by N is within eta/3 of S. So the original chain follows the path with probability >= (1/2) exp(-N(S + eta/2)). Then apply Step 2.

*End.* With T' = t1 - t0 + 1: 1 - e^{-a_N T'} = P_q(T <= T') >= (1 - o(1)) exp(-N(S + eta)). So tau_N <= 2T' exp(N(S + eta)) for large N. QED

## 3. T1: an explicit path that beats the formula near threshold
beta = 1 + e, M2 = sum f_i l_i^2. Let x run from e to 0 with dx/dt = -(2m/(m+1)) x (e - x). Take (shares within group i)
- Y_i = [x + 2x(e-x)(1 - l_i/M2)]/(1+e), y_iv = (1/m)[ Y_i + (2v/(m+1) - 1) x (e-x) ],
- infection flux a_i0 = x (1 - Y_i)(1 - l_i z), z = 2m(e-x)/((m+1)M2); a_iv = a_i0 - (y_i1 + ... + y_iv)'.
Checks: sum_v y_iv = Y_i; at x = e this is y\*; the force beta sum f_i l_i Y_i is exactly x.
With x = e u the ratios are a_i0/W_i0 - 1 = -l_i z and, for v >= 1, a_iv/W_iv - 1 = e (1-u)[ 2 l_i/((m+1)M2) + O(e) ], uniformly in u in [0,1] (all are rational functions of (u,e)
without poles there; the factor 1-u is exact since fluxes equal rates at y\*). So Theorem A applies, and phi = W[(r-1)^2/2 - (r-1)^3/6 + O(e^4 (1-u)^4)] gives
S = e^2 int_0^1 (1-u)/M2 du + e^3 int_0^1 (1-u) [ u((5m+4)M2^2 - (2m+4)M3) - ((7m+8)M2^2 - (2m+4)M3) ] / (3(m+1)M2^3) du + O(e^4)
  = e^2/(2 M2) - e^3 * 2[(4m+5)M2^2 - (m+2)M3]/(9(m+1)M2^3) + O(e^4).
The formula: D = e/M2 + ..., A = e^2/(2 M2) - e^3 (3 M2^2 - M3)/(3 M2^3) + O(e^4).
**S - A = - e^3 (m-1)(M3 - M2^2)/(9(m+1)M2^3) + O(e^4) < 0** for small e. QED
Programs: trial_series.py (symbolic m, l), trial_num.py (direct integration, 40 digits). For m = 2, l = (1/2, 3/2): (S-A)/e^3 = -0.0029674, -0.0034967, -0.0035497 at e = 1e-3, 1e-4, 1e-5; limit -0.0035556.
This particular path beats A only for small e (below about 0.005 in the examples tried). T2 and T3 cover larger beta.

## 4. T2: a disproof at beta = 10 that can be checked line by line
Constant fluxes on 16 segments, so y is piecewise linear from y\* = (0.225, 0.225, 0.225, 0.225) to 0 (after segment 16). h = duration, y at the START of the segment, a1, a2 = infection fluxes;
the other fluxes follow: b_i = a_i - (change of y_i1)/h, c_i = b_i - (change of y_i2)/h. All are positive.

| j | h | y11 | y12 | y21 | y22 | a1 | a2 |
|---|---|---|---|---|---|---|---|
| 1 | 0.434 | 0.225 | 0.225 | 0.225 | 0.225 | 0.444 | 0.419 |
| 2 | 0.183 | 0.217 | 0.236 | 0.188 | 0.271 | 0.421 | 0.332 |
| 3 | 0.106 | 0.206 | 0.247 | 0.142 | 0.3 | 0.384 | 0.239 |
| 4 | 0.0977 | 0.193 | 0.254 | 0.102 | 0.293 | 0.335 | 0.164 |
| 5 | 0.114 | 0.176 | 0.256 | 0.0645 | 0.246 | 0.261 | 0.0937 |
| 6 | 0.0819 | 0.151 | 0.247 | 0.0298 | 0.148 | 0.184 | 0.0469 |
| 7 | 0.075 | 0.13 | 0.232 | 0.0145 | 0.0818 | 0.13 | 0.0253 |
| 8 | 0.0808 | 0.11 | 0.213 | 0.00693 | 0.0413 | 0.0923 | 0.0143 |
| 9 | 0.0983 | 0.0903 | 0.19 | 0.00302 | 0.0177 | 0.066 | 0.00821 |
| 10 | 0.135 | 0.0698 | 0.161 | 0.00116 | 0.00575 | 0.0481 | 0.00491 |
| 11 | 0.187 | 0.0484 | 0.125 | 0.000403 | 0.00123 | 0.0345 | 0.00278 |
| 12 | 0.224 | 0.0291 | 0.0832 | 0.00015 | 0.000252 | 0.0225 | 0.00144 |
| 13 | 0.261 | 0.0159 | 0.049 | 7.33e-05 | 8.76e-05 | 0.0129 | 0.000709 |
| 14 | 0.324 | 0.00782 | 0.0254 | 3.28e-05 | 4.24e-05 | 0.00599 | 0.000323 |
| 15 | 0.434 | 0.00307 | 0.0107 | 1.32e-05 | 1.39e-05 | 0.00191 | 0.000123 |
| 16 | 0.641 | 0.000652 | 0.00301 | 4.63e-06 | 5.35e-06 | 0.00021 | 2.34e-05 |

On a segment every rate is a linear function or a product of two, so the cost is a finite sum of logarithms of rationals (mean of ln over a segment from p to q = (q ln q - p ln p)/(q-p) - 1).
- cost = 1.034343555836370168861426...; A >= psi(7.69380989) = 1.045418760285776587...; margin 0.011075.
Programs: cert.py (Python fractions, atanh series with remainder) and verify.js (BigInt intervals, repeated square roots; plus a crude quadrature 1.0343427). Same digits.
Even with all data rounded to 2 digits the cost is 1.044240 < A. beta = 3: 32 segments, 3 digits, cost 0.283983637... < 0.285994652... (cert_b3_J32_s3.json).
At the very end a flux ratio blows up; the last segment is cut just before 0 and Step 2 finishes.

## 5. Numerical value of the exponent, two unrelated programs
Program 1 (action.py): boundary value problem for Hamilton's equations, 4th order collocation. Program 2 (qsd.js): quasi-stationary distribution of the exact finite chain, up to N = 100 (1,758,275 states), slope from
ln tau + (1/2) ln N = a N + c0 + c1/N + ... . Small cases checked against a dense eigenvalue solver (check_small.py).

| l = (.2, 1.8) | program 1 | program 2, slope | formula A |
|---|---|---|---|
| beta 10, m 2 | 1.0194880856 | 1.01948809 | 1.0454187603 |
| beta 3, m 2 | 0.2812684476 | 0.28127 (fits 0.281264 to 0.281271) | 0.2859946521 |
| beta 10, m 1 | 1.0454187603 | 1.04541876 | 1.0454187603 |
| beta 3, m 1 | 0.2859946521 | 0.2859946 | 0.2859946521 |

ln tau at N = 100: beta 10: 98.5505 (m=2) against 101.2066 (m=1); beta 3: 26.5536 against 27.1842. At beta 10, m = 2 the fitted power of N is -0.5001, so the form C N^{-1/2} e^{aN} seems right.
More stages lower the exponent further: beta 10: m = 3: 1.00663, m = 5: 0.99396. Largest relative gap seen: about 2.5% (m = 2), 4.9% (m = 5), near beta = 10.
Near threshold (S-A)/e^3 from program 1 is -0.003526 at beta = 1.01 (m = 2, l = (.5, 1.5)), limit -0.003556.

Why it was not seen: at the paper's Figure 3 (R0 = 1.2, l = (5/3, 1/3)) the exponent changes only from 0.0110002 to 0.0109784 (m = 2) or 0.0109502 (m = 8). Even at N = 500 that is 0.01 to 0.025 in ln tau, invisible in a simulation.

## 6. What replaces the formula; Theorem 2(i)
**T4, proof.** Let l' be more unequal than l: there are Q_ij >= 0 with sum_j Q_ij = 1, sum_i f_i Q_ij = f_j, sum_i f_i l'_i Q_ij = f_j l_j (martingale coupling, Strassen / Hardy-Littlewood-Polya).
Take any path for l, in per-head variables u_jv and fluxes a_jv. For l' use u'_iv = sum_j Q_ij u_jv, a'_iv = sum_j Q_ij a_jv. Conservation is linear, so this is a path. The end points are the same (y\* per head does not depend on the group).
The force is the same: beta sum_i f_i l'_i U'_i = beta sum_j f_j l_j U_j. Given the force, all rates are linear in u, and phi(a,W) is jointly convex and homogeneous of degree 1, so
sum_i f_i phi(a'_i, W'_i) <= sum_i f_i sum_j Q_ij phi(a_j, W_j) = sum_j f_j phi(a_j, W_j). So V(l') <= V(l). QED (Nothing about Erlang is special here.)
From V to tau: limsup ln(tau')/N <= V(l') needs Theorem A plus approximation of near-optimal paths by paths with bounded ratios; liminf ln(tau)/N >= V(l) needs the large-deviation upper bound for such chains
(Dupuis, Ellis, Weiss 1991; Kratz and Pardoux 2018; Freidlin-Wentzell cycles) with Step 1 for the stability input. These theorems are cited; their hypotheses were not re-checked for this note.
**T5.** For l = 1 the optimal path is explicit (th = grad V above, ratios bounded), so Theorem A and the mixing give limsup ln(tau)/N <= ln beta - 1 + 1/beta for all l and m, without that citation.
So Theorem 2(i) and Theorem 4(a)(ii) (ordering) hold for Erlang periods at the level of V; Theorem 1(i) and the formula in Theorem 4(a)(i) do not.
Checks (mono.py): V decreases along l = (d, 2-d), d = 1, .9, ..., .02, for beta = 1.5, 3, 10, 30; 8 random three-group pairs: V(l) >= cost of the mixed path >= V(l').

**Replacement.** No closed form found. Available: dV/d beta = beta^{-2} int F z dt along the optimal path, z = beta sum_i (f_i - Y_i)(1 - e^{th_i1}), solved by action.py; and near threshold, for a period law T with mean 1,
s1 = E T^2/2, s2 = E T^3/6 (series_gen.py, FORMAL expansion, matches the Erlang theorem, the exponential formula and the homogeneous case):
V = A - e^3 (s1^2 - s2)(M3 - M2^2)/(3 s1^2 M2^3) + O(e^4). So the formula can only survive near threshold if E T^3/6 = (E T^2/2)^2, as for the exponential law. Constant periods: factor (s1^2-s2)/(3 s1^2) = 1/9.

## 7. Literature
- Clancy, Bull. Math. Biol. 80 (2018) 2871-2896 (open access at Springer. Read: Sect. 2, Theorem 1, and every passage on period laws, not the whole paper): its Theorem 1 allows any period law for unequal SUSCEPTIBILITY, but for unequal infectiousness only exponential periods. Discussion: it "seems likely"
  that the infectiousness formula holds for any period law, but he could not prove it. So the conjecture was repeated there in a wider form (any law), and T1-T3 contradict that too.
- Clancy 2025 (PMC12549433): no mention of Erlang periods or of the conjecture. Clancy and Stewart 2024, 2025 (Math. Biosci.), Ball and Clancy 2023 (J. Appl. Prob. 60, 895-920): abstracts only.
  Clancy 2025, Example 3, describes the model of Ball and Clancy: the infection rate depends only on the total number infected, so unequal infectiousness is not covered. **The full text of Ball and Clancy (2023) has not been read** (its abstract does not mention this conjecture); Clancy and Stewart (2025) treat exponential periods only.
- Citing papers from Europe PMC (9) and Semantic Scholar (13): by title none settles it. Zenodo: two searches, nothing relevant. Web searches for a disproof: nothing. arXiv, OpenAlex and GitHub collections not checked.
