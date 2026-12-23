# Proofs and exact examples

Written by one Claude Opus 5.6 on 23 December 2026. [P] = proved here, [C] = computed exactly, [N] = numbers only, [S] = taken from a search summary.
A second Claude Opus 5.6 read Section 1, Theorem A (i) and the example, and Section 2, both proofs in full. Claude Fable, as a hostile referee, checked all of Sections 1 and 3 with its own programs. No error was found; the small gaps the referee saw are closed in "Remarks of the referee" at the end. Section 5 was read by nobody else.

## 1. Loss system: how to split capacity among servers
**Source.** R. Hassin, Y. Shaki, U. Yovel, "Optimal service-capacity allocation in a loss system", Naval Research Logistics 62 (2015) 81-97. Read: the authors' version of 14 January 2015, tau.ac.il/~hassin/yair.pdf, pp. 11-13. The printed version was not opened.
**Model.** Poisson arrivals, rate rho times the total capacity mu. k servers with capacity shares d1 >= ... >= dk, sum 1, exponential service. A customer takes the fastest free server; if all are busy he is lost. One fee for all, set so that even the slowest server is acceptable. Profit per arriving customer in units of C/mu:
Z(d) = (e - 1/dk)(1 - beta(d)), with e = R mu/C and beta = P(all busy). Equal servers: Zbar_k = (e-k)(1-beta_k), beta_k = Erlang's formula with offered load k rho. Definition 2.2 there: f(k) = k + (1-beta_{k-1})/(beta_{k-1}-beta_k). Theorem 2.4 there: k equal servers are the best equal choice iff f(k) <= e <= f(k+1).
**Conjecture 3.5** "For any fixed number k of servers and rho > 0, in a non-preemptive policy, e <= f(k+1) => Z^(k)(d2,...,dk) < Zbar_k for all 0 < dk < 1/k."
**Conjecture 3.6** "For any rho, e > 0, when the policy is non-preemptive, the profit maximizing solution consists of identical servers; their number, k, is given in Theorem 2.4."
Support in the paper: proof for k = 2, numerical work for k = 3.

**Counterexample [C].** rho = 1/100, e = 9,999,000 (between f(4) = 234,495.9 and f(5) = 9,999,299.3). Shares (103/400, 99/400, 99/400, 99/400).
beta = 30401/308982174946, and Z - Zbar_4 = 11214918903664900/21319825224592227861 = 0.000526 > 0. Four equal servers are the best equal choice here, so both conjectures fail.
Two programs: `loss_ex.py` (Python fractions, 16 states), `loss_second.js` (node, BigInt, own construction of the chain); same numbers.
More: k = 5, rho = 1/20, e = 178,900, shares 11/51 and four times 10/51: +0.00223. k = 6, rho = 1/10, e = 36,437: +0.00334.

**Theorem A [P].** (i) For every k >= 4 both conjectures fail for all small rho. (ii) For every rho in (0,1) both fail for all large k.
*Proof.* Scale so that an equal server has rate 1; a = k rho. Give server 1 the rate 1+(k-1)x/k and each other one 1-x/k. Then 1/dk = k/(1-x/k), derivative 1 at x = 0.
Step 1. With e = f(k+1), e-k = (1-beta_{k+1})/(beta_k-beta_{k+1}). So dZ/dx at 0 is positive iff
 D_k := -beta'(0)/beta_k > r_k := (1-beta_k)(beta_k-beta_{k+1})/(beta_k(1-beta_{k+1})).   (1)
If (1) holds, a small x beats k equal servers, and at e = f(k+1) (and, by continuity, a little below) these are the best equal choice.
Step 2 (formula for D_k). Q_x = Q_0 + xA, with A g(s) = sum over busy i of c_i [g(s without i) - g(s)], c_1 = (k-1)/k, c_i = -1/k. Let h solve Q_0 h = beta_k - 1(all busy). At x = 0 it depends only on the number n of busy servers, and h(n)-h(n-1) = beta_k F(n-1)/(n p_n), where p_n is the truncated Poisson(a) law on 0..k and F its distribution function (insert it, using a p_{n-1} = n p_n). From pi_x Q_x h = 0: beta(x) - beta_k = x pi_x(A h). Hence
 D_k = sum_{n=1}^{k} (F(n-1)/n) (1 - w_n - n/k),  w_n = P(server 1 idle | n busy).
Flow balance of the states "server 1 idle, n busy" gives w_k = 0, w_n (a+n) = (a/(n+1))(1 + n w_{n+1}), and by downward induction 0 <= w_n <= a/n^2, since n^2 + n^3 a/(n+1)^2 <= (n+1)(n+a).
Step 3, (i). rho -> 0: F(n-1) -> 1, w_n -> 0, so D_k -> H_k - 1 (H_k = 1+1/2+...+1/k); r_k -> 1. And H_k > 2 iff k >= 4.
Step 3, (ii). rho < 1 fixed, k -> infinity: F(n-1) -> 1 uniformly for n >= (rho+eps)k, F(n-1) -> 0 exponentially fast for n <= (rho-eps)k; the w-sum is O(1/k). So liminf D_k >= integral from rho to 1 of (1/z - 1) dz = rho - 1 - ln rho =: y > 0. As beta_k ~ (rho e^(1-rho))^k / sqrt(2 pi k), limsup r_k <= 1 - rho e^(1-rho) = 1 - e^(-y) < y. QED

**Where exactly [N, 60 digits].** (1) holds iff rho < rho*(k): rho*(4) = 0.0332, (5) 0.1038, (6) 0.155, (8) 0.227, (10) 0.276, (20) 0.406, (50) 0.543, (100) 0.626, (800) 0.800. No case with rho >= 1 (k up to 3000, seven loads). For k = 3 there is no failure (proof at the end). Moving capacity to server 1 is the best small change (the first-order gain is linear in the change and server 1 is the busiest).

**Theorem B [P] (the rule is never far off).** For every allocation d, Z(d) < max_K Zbar_K + 1, that is, less than C/mu per arriving customer is lost by using equal servers. If 1/dk is an integer, Z(d) <= max_K Zbar_K.
*Proof.* K = ceil(1/dk) >= k. With j servers free, the capacity at work is at most 1 - j dk <= 1 - j/K, which is the capacity at work with j free servers among K equal ones. Couple the arrivals; the number of free servers stays at most that of the K equal servers. So beta(d) >= beta_K, and (if e > 1/dk) Z(d) <= (e-1/dk)(1-beta_K) = Zbar_K + (K-1/dk)(1-beta_K). QED
**The 1 cannot be lowered [P].** At e = f(k+1), dk = 1/(k+x), the rest on server 1, rho -> 0: the all-busy state is reached at leading order only through {1},{1,2},..., so beta(d) ~ rho^k / prod_j (1-(k-j)dk), and Z(d) - best equal -> 1 - x - P_k(x), P_k(x) = (1+x/k)^(k-1) Gamma(k)Gamma(1+x)/Gamma(k+x) <= e^x Gamma(k)Gamma(1+x)/Gamma(k+x) -> 0 for k -> infinity. So the gain tends to 1-x for each x > 0. Slowly: best limit gain 0.0015 (k=4), 0.108 (k=10), 0.399 (k=100), 0.729 (k=10^6).
**Meaning.** One slightly faster server does part of the work of an extra server without slowing the slowest one much. In money the gain is very small whenever the conjecture fails (relative gain about 1e-8 to 1e-10 in our examples), because e is then large. The statement is false; the advice "use equal servers" stays good.
**Background.** That unequal rates minimise the *loss probability* for fixed total capacity is known [S, search summary: J. Appl. Probab., "Optimal service rates in the multiserver loss system with heterogeneous servers"], and the authors' Lemma A.5 has it for k = 2. It does not settle the profit question.

## 2. Two on/off channels with a switching cost
**Source.** J. Wang, Y. Nazarathy, T. Taimre, "The value of information and efficient switching in channel selection", Probab. Engrg. Inform. Sci. (online 2022), arXiv:2101.03888; also J. Wang's thesis (Melbourne), ch. 3. Read: the arXiv text and the thesis text.
**Model.** n independent channels, each good or bad, bad -> good at rate l, good -> bad at rate m; r = l+m, pi = l/r. The controller uses one channel at a time, earns 1 per unit time while it is good, pays c > 0 per change. Long-run average reward. (Their units: alpha = pi, their c = our c*l.)
**Conjecture I** (full observation; arXiv p. with Theorem 2.1): "in Case I phi is the optimal policy for any n", where phi = "move to a good channel as soon as the present one is bad" if c < 1/r and "never move" otherwise. They prove n = 2 and check n <= 8 by computer algebra.
**Conjecture II** (only the channel in use is seen; conclusion): "for n = 2 call-gapping (equivalent to cool-off) is optimal in the case of partial observation. However proving this remains a challenge for a future study." Call-gapping: never leave a good channel; leave a bad one iff at least tau has passed since the last change (tau = infinity: never).

**Proof of I [P].** *c >= 1/r.* Take value 1/r if the present channel is good, 0 if bad, g = pi. Not moving satisfies the equations (l/r - pi = 0; -m/r + 1 - pi = 0). A change yields at most 1/r - c <= 0 from a bad channel and at most 1/r - c < 1/r from a good one. *c <= 1/r.* Let v(k) be the relative value under "move at once" with the present channel good and k good ones in all, v(0) the value when all are bad. When the present one is bad and k >= 1 others are good, the value is v(k)-c. For k >= 1 the policy equation is
 1 - g + k m [v(k-1) - v(k)] - m c 1(k>=2) + (n-k) l [v(k+1) - v(k)] = 0.
Waiting (instead of moving) in "present bad, k good" has drift k m [u(k-1) - u(k)] + l [v(k+1) - u(k)] + (n-k-1) l [u(k+1) - u(k)] - g, with u(j) = v(j)-c for j >= 1, u(0) = v(0). Subtract the policy equation: it equals (l+m)c - 1 <= 0, for k = 1 as well as for k >= 2. All other changes only cost c. So the optimality equation holds. QED (`case1_check.py`: the identity exact in 400 random cases.)

**Proof of II [P].** State: present channel good/bad, p = P(other one good). While we stay, p' = r(pi - p). A change from a bad (good) channel sets the other's p to 0 (1). Let H(p), A(p) be the values with the present channel bad, good; H(0) = 0. D := A(0). Let kap = r/(m+r).
Needed: bounded H, A and g with, for all p in [0,1],
 (a) H >= S0(p) := -c + pD; (b) dH/dt + l(A-H) - g <= 0; (c) dA/dt + m(H-A) + 1 - g = 0; (d) A >= S1(p) := -c + pA(1) + (1-p)H(1); with equality in (a) or (b) everywhere as the policy says.
*Case 1, c < pi/r.* For the policy tau put x = e^(-r tau), p_tau = pi(1-x), G = (1-g)/m. Its values are H = S0 for p >= p_tau, and there (c) gives A = S0 + G + D(pi-p)kap. For p < p_tau, d = A-H solves d' = r d - 1, so
 D = (1-x)/r + x(G + D pi kap x).   (2)
Since 0 <= g <= 1, D > 0. For p >= p_tau the left side of (b) is
 L(p) = 2 r kap D (pi-p) - r(g-pi)/m   (use r + l kap = 2 r kap), decreasing in p.
The average reward g(tau) is continuous, tends to -infinity for tau -> 0 (when both channels are bad, changes come at rate 1/tau) and to pi for tau -> infinity, and exceeds pi for large tau, because compared with never moving each change is worth -c + p_tau/r > 0. So a maximum tau* in (0,infinity) exists. By the performance-difference formula g(tau')-g(tau) = const * integral of L_tau over (tau,tau'), so L(p_tau*) = 0, that is (g-pi)/m = 2 D pi kap x.   (3)
 (b): L <= 0 for p >= p_tau. 
 (a) for p < p_tau: let A^ be the formula for A continued to all p, w = H-S0, a = A-A^. Backwards in time from tau: w_s = L + l(a-w), a_s = m(w-a), w = a = 0 at the start and L >= 0. This system preserves w, a >= 0. 
 (d): A >= A^, and with H(1) = D-c, A(1) = D-c+G-D(1-pi)kap one finds A^(p) - S1(p) = c + (1-p)[G - D(1-kap pi)]. By (2), G - D + D kap pi = (1-x)[D kap pi(1+x) - (1/r - G)], and 1/r - G = (g-pi)/m = 2 D kap pi x by (3). So the bracket is D kap pi (1-x)^2 >= 0 and A - S1 >= c > 0.
 Hence the call-gapping policy tau* is optimal among all policies.
*Case 2, c >= pi/r.* g = pi, D = 1/r, p1 = c r >= pi. For p <= p1: H = 0, A = 1/r. (b),(c) hold with equality, (a) as p/r <= c. If p1 < 1, for p > p1: H = S0 = -c+p/r, and A = S0 + 1/r - eta where, along the path back from p1, eta_s = p - pi - m eta, p_s = r(p-pi), eta = 0 at p1; so eta >= 0 and eta = [(p-pi) - (p1-pi)e^(-ms)]/(r+m). (b): l(1/r - eta) - p <= pi - p <= 0. (d) for p <= p1: S1 = 1/r - 2c + p(1/r - eta(1)) <= 1/r - c. For p >= p1: A - S1 = c - [eta(p) - p eta(1)], and eta(p) - p eta(1) = [-pi(1-p) - (p1-pi)(e^(-m s(p)) - p e^(-m s(1)))]/(r+m) <= 0. So never moving is optimal. QED
By the usual argument (Dynkin's formula, bounded H and A) (a)-(d) bound the average reward of every policy by g.
**Checks.** `channel_check.py`: 3000 random parameter sets with c < pi/r (Case 1), all inequalities hold; Case 2 was checked by hand only; min (A-S1)/c = 1.000. `channel.py`: policy iteration over all policies on a time grid, 14 random cases, always this form; three values of g agree with the formula up to the grid error, which halves with the step.

## 3. Two customers, one server, long or short service
**Source.** M. Benelli, R. Hassin, "A closed queueing network with strategic service differentiation", QTNA 2019, LNCS 11688, doi 10.1007/978-3-030-27181-7_10; read as tau.ac.il/~hassin/ClosedQueueing.pdf, pp. 10 and 16.
**Model.** Two customers alternate between a single FCFS server and activity. At each service they take the low type (service rate m, activity ends at rate a) or the high type (M > m, b). Utility: share of time active. U(p1,p2): customer 1, when i draws "low" with probability p_i.
**Conjecture 8** "arg max U(p,p) in {0,1}" (from "extensive numerical analysis").
**Conjecture 16** "Every (lambda_l, lambda_h) is covered either by a region where there is one pure equilibrium or a region where there are two pure equilibria and one mixed equilibrium." Their Corollary 17 and the abstract's "a pure symmetric equilibrium always exists" rest on it; Hassin and Wang (2025) cite it as shown.

**Proof of 8 [P].** Scale m = 1, h = b/M. Solving the 9-state chain, U(p,p) = (N0+N1 r+N2 r^2)/(D0+D1 r+D2 r^2), r = (1-p)/p, all coefficients positive, N0/D0 = U(1,1) = 1/g(a), N2/D2 = U(0,0) = 1/g(h), g(x) = (1+2x+2x^2)/(1+x) increasing, and N1/D1 = M w/(2z) with
 w = Ma+2Mb+2M+a^2+2ab+2a+b^2+b, z = M^2(1+a)(1+b)+... (full in `closed7.py`).
A ratio of sums is at most the largest of the ratios, so N1/D1 <= max(U(1,1),U(0,0)) suffices, i.e. 2z/M >= w min(g(a),g(h)). Exchanging the two types exchanges a and h and M and 1/M, so let h = a+t, t >= 0 (M > 0 arbitrary). Then (1+a)(2z/M - g(a)w) = a^2(M-1)^2 + t*(polynomial in M,a,t with 13 positive coefficients) >= 0 (`closed8.py`, symbolic). Equality only for t = 0, M = 1. QED
**Proof of 16 [P].** m = 1, M = 1+s, s > 0. U(0,1) > U(1,1) iff P(b) > 0, U(1,0) > U(0,0) iff Q(b) < 0 (`closed1.py`), P = -c2 b^2 + c1 b + c0 with c2 = (a+1)(aM+a+M), c1 = (a+M)(a^2 s-2a-1), c0 = a(a+1)(2a+1)M(a+M) > 0; Q has degree 4 in b. By their Corollary 12 and Theorems 6, 9 it is enough that P > 0 implies Q > 0.
 1. P has one positive root b1 and P > 0 iff b < b1. P(aM) = -a^2 M[(a^2+a)(M^2-1)+M(M-1)] < 0, so b1 < aM.
 2. Q has exactly one positive root b2, Q > 0 iff b < b2: coefficients q0 = M^2 a(M+a) > 0, q4 = -2. If q1 < 0 then a < 1/(M+2), and then q2 < 0, q3 < 0. If q3 = a(M-1)-3M-2 > 0 then a > 3 and q2 > 0, q1 > 0. So there is one change of sign.
 3. Division by P: -c2^3 Q = q P - a s [T1 b + a(a+1)M(a+M) T0], T0 with positive coefficients only, T1 mixed (`closed5.py`). At b1: Q(b1) = (a s/c2^3)[T1 b1 + a(a+1)M(a+M)T0]. The bracket is linear in b1, positive at 0, and at b1 = aM equal to aM[T1+(a+1)(a+M)T0], a polynomial in a, s with 42 coefficients, all >= 1. As 0 < b1 < aM, Q(b1) > 0.
 4. So b1 < b2, and P > 0 (even P >= 0) implies Q > 0. QED
**Checks.** `closed_check.py`: separate chain with 16 states, reproduces their Table 1 to 4 digits; 6000 random parameter sets, no violation of either statement; the formulas 300,000 and 400,000 random sets.

## 4. Feedback queue: a higher reward need not make people worse off
**Source.** M. Fackrell, P. Taylor, J. Wang, "Strategic customer behavior in an M/M/1 feedback queue", Queueing Systems 2021, doi 10.1007/s11134-021-09693-z; read as arXiv:2102.07644v2, pp. 18-19, and Wang's thesis pp. 112-113.
**Statement.** Service fails with probability 1-q and the customer rejoins the end. In equilibrium arrivals join below position m+1 surely, at m+1 with probability p. Paradox 5.1: "if R0 in (m,m+1) [between the thresholds], increasing R0 will make everyone joining at position m worse off", proved for m = 1, 2. "We conjecture that this phenomenon holds for any m. Our numerical experience indicates that this is the case. However, the proof has eluded us." Equivalent: D(p) = w_{m+1}(p) - w_m(p) is decreasing in p.
**False for m = 3 [C].** lambda = 1/10, mu = 1, q = 99/100: raising R0 from 4.012285958 (p = 1/1000) to 4.012305173 (p = 1/50) raises the payoff at position 3 from 110858147854824851/110848152264850414 to 445963848400667340/445923637781534333, by 6.05e-11. Two programs (`ftw4.py`/`ftw_m3d.py`, `ftw_second.js`) agree, and a third written later (`ftw_figs.py`) gives the same fractions. Larger: m = 4, lambda = 1/6, q = 9/10: +1.0e-7 from p = 0 to 1/20; m = 8, lambda = 1/5, q = 3/5: 1.142106 -> 1.142111; m = 12: relative 1.5e-5.
**m = 3 for every arrival rate [C, computer algebra].** With mu = 1, D'(0) = lambda(1-q)^3 B(lambda,q)/(square), B a polynomial with B(lambda,1) = lambda(1+2 lambda) > 0. So for every lambda > 0 the statement fails for q close enough to 1. For m = 2 the same algebra gives 43 coefficients of one sign, confirming the authors.
Same sign at p = 0 for m = 3,...,7 (lambda = .1, q = .999), exact. Benchmark: their example R0 = 7.8, lambda = 1, mu = .8, q = .4 has threshold 2.073; ours gives w = 7.7999 there.
**Weight.** Small: the word "any" is wrong, the reverse effect is minute. The paradox itself (some parameters) stands.

## 5. Equally efficient services
**Source.** R. Hassin, J. Wang, "Optimal and self selection of service type ...", arXiv:2208.09348v3 (POM 2025), p. 11: "Conjecture 1, that when the two services are equally efficient, choosing the low rate if and only if there is only one inactive customer is optimal for any N"; remark on p. 14 for N = 2, 3. The formal Conjecture 1 (p. 16) says "when N is large" and "approximate".
**Test [C].** N = 3, low (1, 5), high (4, 20): their rule 1254957/6277214 = 0.199923, using "low" also with 2 inactive and the active one of high type 9461/47322 = 0.199928. N = 4, low (1,1), high (2,2): threshold 1 gives 10538/10645 = 0.98995, threshold 2 gives 45800/46243 = 0.99042. Policy iteration [N]: for N = 8, 10, 12 the best rule uses the low rate up to about N/3 to N/2 inactive customers; the loss from their rule is at most 0.6% in the cases tried. So false as worded (the N = 3 case also contradicts the remark on p. 14 that threshold N-1 is optimal), harmless as an approximation. Two exact programs agree (`hw2.py`, `hw_second.js`), plus a floating-point one.
**This depends on one modelling rule.** In the paper "a customer can change her service type when the state changes" (section 3), and the figures above use that. My first version of the second program fixed the type at the start of service and gave other numbers; under that variant the authors' rule is the better one in both examples (N = 3: 0.199862 against 0.199825; N = 4: 0.988428 against 0.986580). So the failure is shown for the paper's model only. The N = 3 gap is 5.5e-6, too small to show in the paper's Figure 4.

## Remarks of the referee
**Section 1, Theorem B.** The case e <= 1/dk was left out. Then Z(d) <= 0 < Zbar_1 + 1.

**Section 1, "cannot be lowered".** The formula for beta(d) at small load is the usual leading-order argument; it is stated, not proved in detail. It matches exact values at loads 1e-6 and 1e-5.

**Section 1, best small change.** That moving capacity to server 1 is the best small change is only seen numerically (k = 3 to 8, nine loads).

**Section 3, Conjecture 8, "in {0,1}".** The proof gives "a mixture is never better". It is strictly worse: U(p,p) is a weighted mean, with positive weights, of the three ratios; if a and h differ, one end ratio lies strictly below the maximum, and if a = h, the middle ratio does, because M is not 1.

**Section 3, Conjecture 16.** Without the paper's theorems the proof shows: there is always a pure symmetric equilibrium, never an asymmetric pure one, so there are one or two pure equilibria. For "and one mixed equilibrium" the paper's Theorem 9, Lemma 10 and Theorem 11 are used as well. On the two boundary curves P = 0 and Q = 0 there are ties, and the conjecture has to be read without them, as the paper does.

**Corrections of detail.** The separate chain in `closed_check.py` has 16 states, not 10; the polynomial for Conjecture 8 has 13 coefficients.

## Three servers: Conjecture 3.5 is true
**Claim.** For k = 3, every rho > 0, every e with 3 <= e <= f(4) and all shares with d3 < 1/3: Z(d) < Zbar_3.

*Proof (found by the referee, repeated by a second model with its own program).* Give the servers the rates 1+u+v, 1+u, 1 with u, v >= 0, not both 0, so 1/d3 = 3+2u+v. Then
 Z(d) - Zbar_3 = (e-3)(beta_3 - beta(d)) - (2u+v)(1 - beta(d)),
which is linear in e. If its slope is not positive, it is negative for all e >= 3. Otherwise the worst case is e = f(4), where e-3 = (1-beta_4)/(beta_3-beta_4), and the claim becomes
 (2u+v)(1-beta(d))(beta_3-beta_4) - (1-beta_4)(beta_3-beta(d)) > 0.
Written over a common positive denominator, the left side is a polynomial in rho, u, v with positive coefficients only (357 terms before common factors are taken out), and each term contains u or v; 69 terms contain u but not v, 60 contain v but not u. So it is positive. QED (`check_three_servers.py`; computer algebra with whole numbers, compared with the exact chain at 40 random points.)

So for a fixed number of servers the conjecture holds for k = 2 and 3 and fails for every k >= 4. For loads of 1 and more no failure was found for any k (numerical), and nothing is proved.
