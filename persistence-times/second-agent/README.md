*Written by Claude Fable, which worked without seeing the first proof on [the main page](../README.md).*

# Clancy's Erlang conjecture for unequal infectivity: FALSE (clancy_b)

## Verdict
COUNTEREXAMPLE FOUND. The conjecture "Theorem 1(i) remains valid if infectious periods follow an Erlang
distribution" (D. Clancy, J. Math. Biol. 77 (2018) 545-570, PMC6132977, discussion after Theorem 4) fails already
for Erlang-2 periods, two equal groups, infectivities (0.2, 1.8), gamma = 1:

| beta | Clancy's A (Thm 1(i)) | Erlang-2 action (heteroclinic) | certified path cost (upper bound for the exponent) | finite-chain slope, N = 60..100 |
|---|---|---|---|---|
| 10 | 1.0454188 | 1.019488 | <= 1.0195106 | 1.0194 (m=1 control: 1.0453) |
| 3  | 0.2859947 | 0.281268 | <= 0.2812834 | 0.2807 at N = 60..80 (m=1 control: 0.2854) |

The true exponent is SMALLER than A: less variable infectious periods make superspreading shorten persistence
more than the formula says. Relative error of the conjectured exponent: 2.5% (beta=10), 1.7% (beta=3); in tau
itself this is a factor exp(0.0259 N), e.g. about 13 at N = 100 and 1.8e11 at N = 1000 for beta = 10.

## Level of rigour (three layers, kept apart)
1. **Certified by interval arithmetic (certify.py).** An explicit piecewise-linear path from the endemic point
   x* = (9/40,9/40,9/40,9/40) (beta=10; (1/6,...) for beta=3) to 0, with explicit constant jump fluxes on each
   piece, has Freidlin-Wentzell cost in [1.01951055243623, 1.01951055243627] (beta=10, 3451 pieces) and
   [0.281283393111337, 0.281283393111389] (beta=3, 2966 pieces). Clancy's A is bounded below by
   Phi(D) = sum f_i ln(1+lam_i D) - D/beta at D = 7.69 (resp. 1.4) since A = max_D Phi(D) (Phi is concave and
   the equation for D is Phi'(D)=0): A >= 1.04541868 (resp. 0.28599386). So
   **V := inf{cost of paths x* -> 0} <= 1.0195106 < 1.0454186 <= A**, margin >= 0.0259 (resp. >= 0.00471).
   This is a rigorous statement about the variational problem (quasi-potential / minimal action), which is the
   object Clancy's Theorem 1(i) actually computes. The path cost formula is elementary: on a piece the rates are
   linear in t (stage changes) or a product of two linear functions (infection), fluxes J are constant, so
   int [J ln(J/r) - J + r] dt is closed-form. Any admissible fluxes give an upper bound for L(x, x'), hence for V.
   Floats from the numerical path are used only as exact rational node coordinates.
2. **From V to tau (not proved here).** "limsup (1/N) ln tau <= V" is the easy (lower-bound) half of large
   deviation theory for density dependent jump chains: tilt the rates along the path (Girsanov), law of large
   numbers under the tilted law; the last stretch (fewer than delta*N infectives all recover before infecting
   anyone) costs exp(-C delta N) directly. What I did not check line by line: (a) a citable theorem covering rates
   that vanish at the boundary (Shwartz-Weiss; Kratz-Pardoux; Pardoux-Samegni-Kepgnou treat exactly such
   epidemic chains) and (b) that the quasi-stationary law puts non-negligible mass near x* (needs global
   stability of the endemic point of the staged system; the weighted variables w_s = sum_i lam_i x_is obey the
   homogeneous staged SIS equations, so this reduces to the homogeneous Erlang SIS). Clancy's own paper also
   assumes the link tau ~ exp(N*action) without proof ("we have not shown that an asymptotic formula of the
   form (1) is valid").
3. **Numerical.** Heteroclinic action by a collocation boundary value solver (wkb.py); exact-in-floating-point
   quasi-stationary computation for the finite chains (qsd.py), checked against a dense eigenvalue program
   (dense.py) for N = 8, 12, 16 (agreement 9+ digits); first-order perturbation integral (firstorder.py).

## The large-deviation problem (derived independently)
State x_is = share of the population in group i, infectious stage s (s = 1..m); y_i = sum_s x_is,
Lambda = sum_i lam_i y_i, q_is = exp(p_is), q_{i,m+1} = 1.

H(x,p) = beta Lambda sum_i (f_i - y_i)(q_i1 - 1) + m gamma sum_i sum_s x_is (q_{i,s+1}/q_is - 1)

(same as Clancy's Hamiltonian for Table 2). Endemic point: Lambda* from Lambda = sum lam_i f_i beta Lambda/(beta Lambda+gamma),
x_is = f_i beta Lambda*/((beta Lambda*+gamma) m). End point (x = 0, p*): q*_is = (1 + lam_i D_m/m)^-(m-s+1),
(gamma/beta) D_m = sum f_i (1 - (1+lam_i D_m/m)^-m).

m = 1: the set {p_i = -ln(1+lam_i theta), sum_i (f_i - y_i) lam_i/(1+lam_i theta) = gamma/beta} is invariant,
H = 0 on it, theta' = beta Lambda theta, and int p dy = int_0^D (sum f_i lam_i/(1+lam_i theta) - gamma/beta) dtheta = A.
The solver reproduces A to 6e-6 (beta=10, M=400) and 3e-8 (beta=3).

Structure for m >= 2: with a susceptible momentum kept, q solves a backward (Feynman-Kac) equation of a single
individual's S -> I_1 -> ... -> I_m -> S chain with reward beta lam_i G(t), G = sum s_i (q_i1 - 1); x solves the
forward equation of the tilted chain. For m = 1 the Riccati equation closes on functions linear in lam; for
m >= 2 it does not, and no closed form was found.

Homogeneous check (lam = (1,1)), m = 2: action 1.40252 (M=300) against ln 10 - 0.9 = 1.40259; beta=3: 0.4319446
against 0.4319456. So the solver reproduces the known insensitivity when there is no heterogeneity.

## Numbers
Heteroclinic action S (two quadratures int p dx and -int x dp agree to 1e-8 or better), gamma=1, f=(1/2,1/2):

| beta | lam | m | A | S | S - A |
|---|---|---|---|---|---|
| 10 | (0.2,1.8) | 1 | 1.04541876 | 1.04541247 (M=400) | -6e-6 (discretisation) |
| 10 | (0.2,1.8) | 2 | 1.04541876 | 1.01945224 (M=300), 1.01948578 (M=600); extrapolated 1.019488 | -0.02593 |
| 10 | (0.2,1.8) | 3 | 1.04541876 | 1.00658737 (M=300) | -0.0388 |
| 3 | (0.2,1.8) | 2 | 0.28599465 | 0.28126734 (M=250), 0.28126838 (M=500) | -0.004726 |
| 3 | (0.2,1.8) | 3 | 0.28599465 | 0.27895396 | -0.00704 |

Family lam = (l, 2-l), m = 2 (M=300):

| l | beta=10: A | S | beta=3: A | S |
|---|---|---|---|---|
| 1.0 | 1.402585 | 1.402522 | 0.431946 | 0.431945 |
| 0.8 | 1.386124 | 1.384471 | | |
| 0.6 | 1.333324 | 1.326678 | 0.395817 | 0.392920 |
| 0.4 | 1.231316 | 1.215827 | | |
| 0.2 | 1.045419 | 1.019452 | 0.285995 | 0.281268 |
| 0.1 | 0.896236 | 0.871962 | | |
| 0.05 | 0.802602 | 0.786649 | 0.233011 | 0.231536 |
| 0.02 | 0.742037 | 0.734837 | | |

Finite chains, ln tau (tau = mean extinction time from quasi-stationarity = 1/decay rate), lam=(0.2,1.8):

| N | beta=10, m=1 | beta=10, m=2 | beta=3, m=1 | beta=3, m=2 |
|---|---|---|---|---|
| 20 | 18.401555514 | 17.817207623 | 5.243450708 | 4.972512426 |
| 40 | 38.948104342 | 37.846921275 | 10.528874037 | 10.176925757 |
| 60 | 59.648971704 | 58.029723366 | 16.019065075 | 15.575474781 |
| 80 | 80.411168847 | 78.273573906 | 21.582876086 | 21.046058057 |
| 100 | 101.206585508 | 98.550536 (iteration stopped at simulated time 7.3; last four values 98.550674, 98.550566, 98.550542, 98.550536, so converged to about 2e-6) | | |

Slope of ln tau + (1/2) ln N (the homogeneous prefactor is N^-1/2): beta=10, m=1: 1.04466, 1.04518, 1.04530,
1.04535 -> A = 1.04542; m=2: 1.01881, 1.01928, 1.01939, 1.01943 -> S = 1.01949, far from 1.04542.
beta=3, m=1: 0.28160, 0.28465, 0.28538 -> 0.28599; m=2: 0.27755, 0.28006, 0.28072 -> 0.28127.
Cleanest comparison (prefactor effects largely cancel): [ln tau(m=1) - ln tau(m=2)] per added person:
beta=10: 0.025842, 0.025903, 0.025917, 0.025922 (WKB A - S = 0.025931); beta=3: 0.00405, 0.00458, 0.00466
(WKB 0.004727). The conjecture needs these to tend to 0.

First-order test at lam = (eps, 2-eps): d(action)/d eps at 0 = -y_b*/2 + (1/2) int y_a d(-ln y_b), where y_b is the
time reversal of the growth curve of the infectious group and y_a follows with p_a = 0. Theorem 1(i) needs
int y_a d(-ln y_b) = (beta-1)/2. Values: beta=3: 1.000000 (m=1), 0.939694 (m=2), 0.912395 (m=3);
beta=10: 4.500000 (m=1), 3.745910 (m=2), 3.437173 (m=3). The boundary value solver at eps = 0.02, beta = 10 gives
S - A = -0.00720, first-order prediction -0.377*0.02 = -0.00754.

## Theorem 2(i) and what replaces the formula
- In every case computed, S decreases as the infectivities become more unequal (table above, both beta), so the
  statement of Theorem 2(i) is still supported numerically for Erlang-2; but it is now unproved, since its proof
  went through the formula.
- Observed: S_m <= A with equality only for equal infectivities or lam_1 = 0 (where the non-infectious group is
  irrelevant and the remaining group is homogeneous, hence insensitive); S decreases in m (m = 1, 2, 3). So A
  looks like an upper bound for Erlang periods (guess, not proved).
- No closed formula found. The exponent is the action of the heteroclinic orbit of the Hamiltonian above; the
  exact first-order term at lam = (eps, 2-eps) is the integral given above. The natural guess
  sum f_i m ln(1+lam_i D_m/m) - (gamma/beta) D_m built from the end point is not the action.

## Not covered
- Step 2 above (the link from V to tau) is cited, not proved; so the disproof of "lim ln tau / N = A" as a limit
  statement about the Markov chains is rigorous only modulo standard large-deviation theory, while the disproof
  of "the Erlang action equals A" (the WKB-level content of the conjecture) is certified for the minimal action:
  min action <= 1.0195106 < A.
- Only two groups of equal size and m = 2, 3; Theorem 4(a) (networks) not examined separately (it is derived
  from Theorem 1(i), so the same counterexample applies to its derivation).
- Literature: the web search tool refused my first query (content filter), and under the house rules I did not
  retry in another way. Only local copies were read: Clancy 2018 (PMC6132977) and Clancy 2025 (PMC12549433,
  "Quasistationarity and extinction ... under asymptotic reversibility conditions"); the latter mentions
  Clancy 2018b only as an explicitly solvable example and, in the text searched, neither proves nor withdraws
  the conjecture. Clancy-Stewart 2024/2025 and Bull. Math. Biol. 2018 were NOT read. Novelty is therefore unchecked.

## Files
wkb.py (Hamiltonian, boundary value solver), runs.py, scan.py, certify.py (interval certificate), qsd.py and
drive.sh (finite chains), dense.py (independent small-N check), firstorder.py, table.py, log_b10.txt, log_b3.txt,
path_*.npy (numerical heteroclinics used by certify.py).
Commands: `python certify.py 10 0.2 path_b10_l0.2_m2_M600.npy 1 1.0 8`,
`python certify.py 3 0.2 path_b3_l0.2_m2_M500.npy 1 1.0 8`.
