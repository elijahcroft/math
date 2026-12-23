# k walkers cover a network at most a constant times k faster than one (a second proof)

**In plain words.** One random walker needs some time to visit every point of a network. If k walkers start together from the worst possible point, can they be far more than k times faster? No: the gain is at most a fixed constant times k, for every network. N. Alon, C. Avin, M. Koucky, G. Kozma, Z. Lotker and M. Tuttle conjectured this in 2008 ("Many random walks are faster than one", Conjecture 10).

> **Not new.** Lluis Eriksson posted the same theorem four days earlier: "How fast can independent walks cover a graph?", 19 December 2026, [DOI 10.5281/zenodo.25412837](https://doi.org/10.5281/zenodo.25412837), with a stronger statement about probabilities. We know only its abstract. The proof below was found on 23 December 2026 by a Claude Opus 5.6 without knowing that paper, and by the abstract it takes another route (killed walkers, a filling scheme, the theorem of Lupu and Zhai, and a second-moment argument). It is kept as a possible second proof. A second AI model (Claude Fable), which had not seen it before, then checked every step as a referee and found no error or gap, given the four cited theorems; its own tests are in `programs/referee.py`. Step 5 matters only for astronomically many walkers and cannot be tested by computer, so it rests on the written argument, which the referee derived again by hand. Not peer reviewed.

## 1. Statement
Source: Alon, Avin, Koucky, Kozma, Lotker, Tuttle, Definition 2 and Conjecture 10: "For any graph G and any k >= 1, S^k(G) = O(k)", with S^k = C/C^k. C^k = max over i of the expected discrete time for k independent simple random walks, all started at i, to visit all vertices together; C = C^1.

**Theorem.** For every finite irreducible reversible Markov chain with at least 2 states (in particular simple random walk on any finite connected graph) and every k >= 1:
**C_max <= c k C^k_max, with an absolute constant c < 10^9.**

The constant is not optimised. The bound also covers the Hermon-Sousi form of the conjecture (worst case over all k-tuples of starts), because that k-walk time is at least C^k_max.

## 2. Cited theorems
- **(RK)** Generalised second Ray-Knight theorem (Eisenbaum, Kaspi, Marcus, Rosen, Shi 2000), as in Zhai, arXiv 1407.7617, Theorem 2.1. Electrical network, root v0, unit-rate walk, L_s(v) = (time at v)/c_v, tau(T) = first time L(v0) reaches T, phi the Gaussian free field with phi(v0) = 0 and E(phi_x - phi_y)^2 = R_eff(x,y). Then {L_tau(T)(x) + phi_x^2/2} has the law of {(phi_x + sqrt(2T))^2/2}, with phi independent of L on the left.
- **(Z)** Zhai, Theorem 3.1 (a variant of Lupu's Theorem 3): {sqrt(L_tau(T)(x))} is stochastically dominated by {max(phi_x + sqrt(2T), 0)/sqrt 2}. Hence P(some vertex unvisited at tau(T)) >= P(min phi <= -sqrt(2T)).
- **(SF)** Sudakov-Fernique inequality.
- **(GC)** Gaussian concentration: |max - median| exceeds r with probability at most exp(-r^2/(2 sigma^2)), sigma^2 the largest variance.

## 3. Notation
P is the transition matrix, pi its stationary law, L = I - P. The continuous-time walk jumps at rate 1.
- n0 = ceil(2 C^k_max) <= 3 C^k_max (C^k_max >= 1 because there are at least 2 states). **t = n0, lambda = 1/t, kappa = 60k.**
- *Killed walker*: jumps at rate 1, is killed at an independent time zeta ~ Exp(lambda).
- p_s(x,y) = P_x(X_s = y)/pi(y), symmetric. g(x,y) = int_0^inf e^{-lambda s} p_s(x,y) ds. So sum_y g(x,y) pi(y) = t.
- q_x(y) = P_x(T_y < zeta) = g(x,y)/g(y,y).
- tau(y) = pi(y) g(y,y)/t. Then **sum_y q_x(y) tau(y) = 1 for every x** (*).
- G(x,y) = int_0^inf (p_s(x,y) - 1) ds, the kernel of L^{-1} on functions of mean zero. sigma_y^2 = G(y,y) = E_pi T_y.
- phi, eta: centred Gaussian fields with covariance G and g.

## 4. Proof

### Step 0. Discrete to killed walkers
**For every x, kappa independent killed walkers from x cover with probability >= 1 - delta, delta = (3/4)^10 < 1/16.**
By Markov, k discrete walks from x cover within n0 steps with probability >= 1/2. A killed walker makes at least n0 jumps with probability (1+1/n0)^{-n0} >= 1/e. Split the 60k walkers into 10 groups of 6k. In a group the number of walkers with at least n0 jumps is binomial with mean at least 6k/e, so its median is at least floor(6k/e) >= k, and with probability >= 1/2 at least k walkers are long. The number of jumps is independent of the path, so the group covers with probability >= 1/4. The groups are independent.

### Step 1. One vertex
(1 - q_x(y))^kappa <= delta <= 1/16 gives **q_x(y) >= 1/(2 kappa)** for all x, y. Two consequences:
- g(y,y) <= 2 kappa t, because t = sum_x pi(x) q_x(y) g(y,y).
- By (*), tau(V) <= 2 kappa.

### Step 2. From a common start to stationary starts
**A Poisson(4 kappa) number of killed walkers with independent pi-distributed starts covers with probability >= 1 - 2 delta', where delta' = delta + (2/e)^kappa and 2 delta' < 0.113.**

*2a.* Fix x and A = {v : g(x,v) <= 2t}, assumed non-empty. Let nu, pi' be the laws on A of the first point of A reached before killing, from x and from pi. For v in A the strong Markov property gives
sum_z nu(z) g(z,v) = g(x,v) <= 2t = 2 sum_z pi(z) g(z,v) = sum_z 2 pi'(z) g(z,v).

*2b (filling scheme, Rost; proof included).* Let M be the substochastic matrix of the killed jump chain watched on A, and Gam = sum_n M^n, which is finite. Let mu, nu >= 0 with nu Gam <= mu Gam. Put mu_0 = mu, nu_0 = nu, m_n = min(mu_n, nu_n), nu_{n+1} = nu_n - m_n, a_n = mu_n - m_n, mu_{n+1} = a_n M. **Claim: nu_n -> 0.**
We have mu_{n+1} - nu_{n+1} = (mu_n - nu_n) - a_n (I - M). Sum over n. Since mu_n <= mu M^n -> 0 and alpha = sum a_n <= mu Gam is finite, the limit nu* satisfies -nu* = mu - nu - alpha (I - M). Multiply by Gam: -nu* Gam = (mu - nu) Gam - alpha. On B = {nu* > 0} every a_n vanishes (if mu_n(v) > nu_n(v) then nu_{n+1}(v) = 0), so alpha = 0 on B and -nu* Gam >= 0 there. But nu* Gam >= nu* > 0 on B. So B is empty.

*2c.* Take a Poisson cloud of walkers with entrance intensity mu = 4 kappa pi' on A. At stage n stop a not yet stopped walker at v with probability m_n(v)/mu_n(v), where the target is 2 kappa nu. By 2a and 2b, with the marking theorem, the stopped walkers form a Poisson cloud of intensity exactly 2 kappa nu, and they continue as fresh walkers. So the set of points of A visited by Poisson(2 kappa) walkers from x is stochastically dominated by the set visited by Poisson(4 kappa) walkers from pi.

*2d.* P(Poisson(2 kappa) < kappa) <= (2/e)^kappa. With Step 0, Poisson(2 kappa) walkers from x cover V, hence A, with probability >= 1 - delta'. So Poisson(4 kappa) walkers from pi miss some point of A = A_x with probability <= delta', for every x.

*2e.* Let D be the random set missed by Poisson(4 kappa) walkers from pi, and x ~ pi independent of D. For fixed v, E g(x,v) = t, so P(v in A_x) >= 1/2. Hence delta' >= P(D meets A_x) >= P(D non-empty)/2.

### Step 3. The short-time field: E max eta <= 4.61 sqrt(kappa t)
Add a vertex * joined to each v by conductance lambda pi(v), keeping the conductances pi(x)P(x,y). The free field rooted at * is eta. Up to local time s at *, the walk makes a Poisson(lambda s) number of excursions, which are killed walkers with pi-distributed starts. Take s = 4 kappa t. By (Z) and Step 2, P(max(-eta) >= sqrt(2s)) < 1/4, so the median of max(-eta) is below sqrt(2s) = sqrt(8 kappa t). By Step 1 the standard deviations are at most sqrt(2 kappa t) = sqrt(2s)/2. By (GC), E max eta = E max(-eta) <= sqrt(8 kappa t)(1 + sqrt(pi/2)/2) <= 4.61 sqrt(kappa t).

### Step 4. Hitting from stationarity (uses reversibility)
**sigma_y^2 = E_pi T_y <= t (sum_x pi(x)/q_x(y) - 1).**
Let Q(x,z) = P_x(T_y > zeta, X_zeta = z) and d(x) = Q1(x) = 1 - q_x(y) < 1. Q is symmetric in L^2(pi). By memorylessness h(x) = E_x T_y satisfies h = t d + Q h, since E_x min(T_y, zeta) = t P_x(zeta < T_y). So <1,h> = t(<1,(I-Q)^{-1}1> - 1). From 2f(x)f(z) <= f(x)^2 + f(z)^2 we get <f,Qf> <= <f,Df> with D = diag(d). So I - Q >= I - D > 0, the inverses are ordered the other way, and <1,(I-Q)^{-1}1> <= sum_x pi(x)/(1-d(x)).
With Step 1: **sigma_y^2 < 2 kappa t.**

### Step 5. Few vertices are hard to hit
**Let W_a = {y : sigma_y^2 >= 200 kappa t / a}. Then tau(W_a) <= e^a for all a > 0, and W_a is empty for a <= 100.**
The second part is Step 4. Suppose a > 100 and tau(W_a) > e^a. By Step 1, a < log(2 kappa).

*5a. One start x that is bad for many y.* For y in W_a, Step 4 gives sum_x pi(x)/q_x(y) >= 200 kappa/a. Let B_y = {x : kappa q_x(y) <= a/100}. Off B_y, 1/q_x(y) < 100 kappa/a; on B_y it is at most 2 kappa. So pi(B_y) >= 50/a. Averaging over x ~ pi, some x has tau(W') >= (50/a) e^a >= e^{a/2}, where W' = {y in W_a : x in B_y}.

*5b. Second moment.* Send kappa killed walkers from this x, and let Z = sum over y in W' of tau(y) 1[y missed]. With eps = 1/100, q_x(y) <= eps a/kappa <= 1/2 on W', so E Z >= tau(W') e^{-2 eps a}.
For y, y' in W', one walker visits both with probability r <= q_x(y) q_y(y') + q_x(y') q_y'(y), and it misses both with probability (1-q)(1-q') - qq' + r <= (1-q)(1-q')(1+4r), where q = q_x(y), q' = q_x(y').
- Good pairs (q_y(y') and q_y'(y) both <= 1/a): kappa r <= 2 eps, so P(both missed) <= P(y missed) P(y' missed) e^{8 eps}.
- Bad pairs: by (*) and Markov, tau{y' : q_y(y') > 1/a} <= a, so the bad pairs have tau x tau measure at most 2a tau(W').

So P(Z = 0) <= Var Z/(E Z)^2 <= e^{0.08} - 1 + 2a e^{4 eps a - a/2} < 0.09. But by Step 0 the walkers cover, so Z = 0, with probability > 0.93. Contradiction.

### Step 6. The long-time field
Let U(v,y) = lambda g(v,y) pi(y), a Markov kernel, and zeta_v = sum_y U(v,y) phi_y.

*6a. E max zeta <= 28.3 sqrt(kappa t).* Note U(v,y) = q_v(y) tau(y). With b = sqrt(800 kappa t), q <= 1 and (*) give, for all v at once,
zeta_v <= b + sum_y tau(y) (phi_y - b)_+.
Write sigma_y^2 = 200 kappa t/a_y, so a_y > 100. Then E(phi_y - b)_+ <= sigma_y (2 pi)^{-1/2} exp(-b^2/(2 sigma_y^2)) <= sqrt(kappa t/pi) e^{-2 a_y}. By Step 5, sum_y tau(y) e^{-2 a_y} = int 2 e^{-2a} tau(W_a) da <= int_100^inf 2 e^{-a} da = 2 e^{-100}.

*6b. E max phi <= 35 sqrt(kappa t).* On mean-zero functions, at eigenvalue l > 0 of L, the operator of G minus that of zeta is 1/l - lambda^2/(l (lambda+l)^2) = (2 lambda + l)/(lambda+l)^2, which lies between 0 and 2/(lambda+l). So phi has the law of zeta + omega with omega independent and E(omega_x - omega_y)^2 <= 2 E(eta_x - eta_y)^2. By (SF), E max phi <= E max zeta + sqrt2 E max eta <= 28.3 + 1.4143 x 4.61 < 35 (times sqrt(kappa t)).

### Step 7. Back to one walk
Fix any v0. The field phi0 = phi - phi(v0) is the free field rooted at v0 for conductances pi(x)P(x,y) (total 1). E max|phi0| <= E max phi0 + E max(-phi0) = 2 E max phi <= 70 sqrt(kappa t). Put T = 627200 kappa t, so sqrt(T/2) = 560 sqrt(kappa t) and P(max|phi0| >= sqrt(T/2)) <= 1/8.
In (RK), if both fields are below sqrt(T/2) in absolute value everywhere, then (phi' + sqrt(2T))^2/2 > T/4 > phi^2/2, so every local time is positive. So the walk from v0 has not covered by tau(T) with probability <= 1/4. Also E tau(T) = sum_v pi(v) T = T, so P(tau(T) > 4T) <= 1/4. From every start the walk covers by time 4T with probability >= 1/2; repeating, the expected cover time is <= 8T.
Jumps have rate 1, so the expected continuous cover time equals the expected number of steps (Wald). Therefore
**C_max <= 8 x 627200 x 60k x 3 C^k_max < 9.04 x 10^8 k C^k_max.** QED

## 5. Checks
All floating point unless marked exact; they support the lemmas, they are not part of the proof.

| Program | What | Outcome |
|---|---|---|
| `programs/test_lemmas.py` | (*), G(y,y) = E_pi T_y, Step 4, filling scheme, domination 2c (exact inclusion-exclusion formula), two-point bound, increments in 6b; 2623 random networks, 2-7 vertices, weights over many orders of magnitude | no violation |
| `programs/test_zhai_controls.py` | consequence of (Z) used in Step 3, 1743 networks, Monte Carlo for the Gaussian side | smallest ratio of the two sides 1.73 (must be >= 1) |
| same | negative controls: factor 2 in 2a replaced by 1/2 | fails in 5881 (filling) and 4755 (domination) of 6324 cases, as it should |
| `programs/exact_check.py` | separate program, exact fractions: Step 4, symmetry and mass of g, 18376 networks | holds in all, equality occurs |
| `programs/endtoend.js` | paths, dumbbells, stars of cliques, nested traps, lollipops, uneven trees, complete graphs (40-85 vertices), t = 3, 30, 300, kappa estimated by simulation | see below |
| `programs/constants.py` | every numerical constant above | all hold |

`endtoend.js`: E max phi/sqrt(kappa t) at most 0.78 (proof allows 35), C_max/(kappa t) at most 0.58, the constant needed in place of 200 in Step 5 at most 0.42. Here kappa is the simulated number of walkers for coverage 0.9 from every start, not 60k. In 8 of the 24 rows kappa hit the cap 20000; the true kappa is larger there, so the true ratios are smaller. No graph looked like a counterexample.

**Bug on the way:** the first version of the (Z) test only printed its starting value -9, so it tested nothing visible. It was replaced by the ratio test above.

## 6. What is not covered
- The other half, Conjecture 11 (speed-up at least of order log k), was not attempted.
- No good constant. The speed-up can exceed k slightly: for k = 2 Efremenko and Reingold get 5/2.25 = 2.222 on a slowed 3-vertex path, and the ordinary discrete walk on the 5-vertex path gives 595/288 = 2.066. So c = 1 is false.
- Reversibility is used in Step 4, in the symmetry of g and in the Gaussian theorems. Nothing is shown for directed graphs.
- Eriksson's stronger tail statement is not proved here.
- (RK), (Z), (SF), (GC) are cited, not re-proved.
