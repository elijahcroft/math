# Referee report on proof.md (Theorems 1 to 4), 23 December 2026, by Claude Fable

## Verdict
| Statement | Verdict |
|---|---|
| Theorem 1 (E <= C sqrt(D/p)) | HOLDS. I found no gap. Four places need one more sentence each (list A). |
| Theorem 2 (sharpness, sqrt(8/pi) at q=1/2) | HOLDS. Two unstated but harmless points (list B). |
| Theorem 3 and its Corollary | HOLDS. |
| Theorem 4 (bounded integer weights) | HOLDS AFTER A SMALL REPAIR: three things are used but not written (list D). None changes the argument. |

Everything below "proved" means: I re-derived the step by hand. Constants were not computed by the author and not by me.
Not checked: novelty and the literature (Neyman 1982 unread by everybody), the author's own numbers in Section 7, no formal proof.

## A. Theorem 1, step by step (all re-derived)
* Reductions. D > p is trivial. For q > 1/2: i is pivotal iff P' <= 1-q < P'+w_i for the weight P' behind i; this is the ">= 1-q+eps" game,
  whose p is >= the old p. Correct.
* (0.1): sum_i I_i(t) = -d/dt P(S(t)<q); the two tails are P(S(q/2)>=q) <= exp(-q/(6D)) and P(S(3q/2)<q) <= exp(-q/(12D)). Correct.
* (0.2), (0.3): correct (integration by parts needs eta = 0 at both ends, which holds; t h_i(t) = 1(U_i>t)/(1-t) - 1 is a martingale, variance t/(1-t)).
* Kernels. A1 (wording): K_l is not band-limited as an L^1 function, but its distributional transform phi^(l xi)(pv 1/(i xi) + pi delta) is
  supported in [-1/l,1/l]; equivalently K_l is an entire function of exponential type 1/l, bounded on R, and Bernstein holds for those.
  This is what Lemma 4 uses. It can be avoided altogether: (1-z_i)K_l = phi_l * 1_[0,w_i] is band-limited in the ordinary sense.
  Psi_k for k<k* has an integrable transform vanishing near 0, no issue. Psi_{k*} (contains 1_{>0}) is never put into Lemma 3: H_{k*} = everybody.
* Lemma 1. k>=1: correct; the half-open interval is what makes "one arrival of weight >= rho_k leaves I for good" true. If S jumps over I, T_I=0.
  k=0: correct (Markov with exp(-X/D), 1-e^{-w/D} >= (1-1/e)w/D, Chernoff for the remaining weight).
* (1.1): correct; the constant is about Lambda * C (the kernel lives on scale lam_k = 20 rho_k, the intervals have length rho_k). A2: say so.
* Lemma 2: correct. |H_k| <= 4N_k also for k=0 (N_1 = 2 ceil(1/D) <= 4/D) and for k=k*=0 (n < N_1). Doob in L^2, then t >= q/4 gives the factor 1/q:
  ||sup|M|||_2 <= C sqrt(N_k/q), times (1.1) = C/N_k. Only ||eta||_oo is used.
* Lemma 3 (the key step): correct. Checked: the resolvent identity E g(x-S) = E[(1-t(1-z_i))g](x-S^(i)); convergence of the Neumann series
  (norm of 1-z_i is <= w_i O <= 1/20 on the band-limited class, and the class is shift invariant); (3.1); X is finite
  (||W_eta[f]'|| <= O ||f|| int|eta|); the j=0 error (w_i^2/2) O X <= w_i X/40; terms j>=1: sum (j+1)20^{-j} = 0.108; total 0.133 < 1/4;
  the bootstrap aX <= Y + aX/4 is legitimate because X is finite and the hypothesis is assumed for ALL eta in the unit ball and all x,
  and t^j eta stays in the class with norm <= (j+1). a = 0 (empty l) is trivial.
* Application at level k: the hypothesis is indeed available for all eta with ||eta||_* <= 1 and all x: the sum rule gives
  |sum_all V_i| <= ||eta'|| * C/N_k <= C/(q N_k), and Lemma 2 holds for every eta with sup norm <= 1. Ties at rank N_{k+1} do no harm
  (weights <= rho_{k+1} is all that is used); rho_{k+1} = rho_k gives Psi_k = 0; n >= 1/D always, so the levels are well defined; k*=0 is covered.
* Lemma 4: correct (A = 1 + O(D/q), individual error O(w_i^2/q), sum w_i^2 <= D).
* Sum over k: N_k >= 2^k/D, geometric. Correct.
A3: the constant in Theorem 1 is not explicit; A4: the proof of (3.2) for k = k* should say that Lemma 2 alone is used.

## Does Lemma 3 remove the second agent's obstacle? Yes.
The second agent could bound the heavy voters one by one and the light block as a whole, but not sum_light |SSI_i - w_i|. Lemma 3 is exactly the missing
statement: for a kernel that is smooth on a scale 20 times the weight of every light voter, V_i = w_i W'(x) up to a relative error 1/4 of the
largest value of |W'|, so all light voters deviate in proportion to their weights and the sum of absolute values is at most 5/3 of a bound for the
signed sum. The bound for the signed sum comes from the sum rule and the heavy voters (Lemma 2). No assumption on the number of light voters.
Numerics agree (section E): in games with hundreds of light voters of different weights, sum_light|SSI_i-w_i| and |sum_light(SSI_i-w_i)|
agree to within 0.003 sqrt(D/p).

## B. Theorem 2 (Section 5): correct
* jd = q(kd+re), so q = jd + qs. d = q(1-s)/j < 1/k <= D, e <= d. Correct.
* P(Bin(k,q)=ceil(kq)) sqrt(kq) >= 0.18 for all k>=2, q<=1/2, kq>=1 (binlow.py, scan; the minimum is e^{-1}/2 at kq -> 1+). (1-q)^r >= 1/8. Correct.
* q near D: j is 1 or 2, the bound is a constant. q = 1/2, k even: no r-voters, limit 2P(Bin(k,1/2)=k/2) ~ sqrt(8/(pi k)). Correct.
* B1: "by duality q <= 1/2" needs the construction for the rule "> q" as well (the mirror of ">= q" is "> 1-q"). It works verbatim, because the
  pivot is a light voter crossing in the interior. B2: the limit is m -> oo first, then s small; for finite m the probability comes from below
  (sec5.py, sec5b.py: 0.2543, 0.2636, 0.2660, 0.2664 for m = 100..3200 against the limit 0.2668).

## C. Theorem 3 and Corollary: correct
* At half-integers 1_{>0} = 1/2 + pv-Dirichlet integral, K_{lam_0} likewise, the singularities cancel, G = G_1 + G_2. Correct.
* f_1: in fact |sum_i V_i[f_1]| <= C D/(q L^2), better than claimed.
* (6.1): |G_2 (1-e^{-i th a})| <= a since |sin(a u)| <= a|sin u|; q/16 <= 2t(1-t) on [q/4,7q/4]; 1-chi lives on |th| >= 1/(40L). Correct.
* The quota shift: x/W >= (3/4)p, exponent (3p/4)(64/p)log W/16 = 3 log W. Correct. (The number 64 is tied to Lambda = 20.)
* Corollary: two fractions p_i/a_i within c1/(L a) of alpha coincide (2 c1 < 1); d=1 impossible; a prime r | d. Correct. If B is empty the count is the same.

## D. Theorem 4: correct, three sentences missing
* D1. Lemma 3 is applied to f = e^{i th0 y} g, which is not band-limited near 0. What is needed is the modulated version: work in the class
  e^{i th0 y} * (spectrum in [-O,O]). It is invariant under all integer shifts (so W_eta[f] is in it, although the voters in o change the phase),
  and for d | a_i the operator 1-z_i acts on the g-factor only, with norm <= a_i O. Define X with the derivative of e^{-i th0 x}W_eta[f](x).
  Then the proof of Lemma 3 goes through word for word, for complex f. I checked this.
* D2. The arc at alpha = 1/2 (d = 2) straddles the end of [-pi,pi]. Use th in [pi-r, pi+r]; the integrand is 2pi-periodic at half-integers.
* D3. f must be defined for all real y (Lemma 3 needs all x); it is, by the same integral.
* Checked: arcs disjoint and away from supp chi; off the half arcs ||alpha a_i|| >= 1/(160L) for every voter (cases d=1 and d>=2);
  on an arc ||alpha a_i|| >= 1/(2d) for d not dividing a_i; the averaging over the other voters of o and the two integrations by parts
  (at most v^2 terms, each with >= v-3 factors e^{-c}); Lemma 1 (k=0) for the remaining walk of weight >= W/2; Y <= C/W; at most L^2 arcs.
  v = 0 (all weights divisible by d) is allowed and harmless.
* Numerics (thm4.py, all quotas in [0.2,0.8], n growing 25 -> 400 per class): E/D stays bounded in 13 families, e.g. {2}xn+{1}: 1.000;
  {6}xn+{1}x5: 2.24, 2.38, 2.46, 2.51, 2.53; {16}xn+{1}x15: 4.24, 4.82, 5.22, 5.44, 5.57; {6,10,15}: 0.217. C(L) grows about like 0.35 L.

## E. Numerical tests (floats, my own evaluator ev.py/allq.py: Gauss-Legendre in t with n/2+1 nodes, law of S by FFT;
##    checked against brute force over permutations, an exact Fraction DP (error 6e-16) and the second agent's closed form (1e-14))
Dusty games, all quotas scanned (dusty.py, nested.py). Columns: max over quotas of sum_light|SSI-w| sqrt(p/D); same for the block; max E sqrt(p/D).
* [100x3000, 20x300, 100 each of 1,2,3,5,7] (500 light): 0.262, block equal to 4 digits, E: 0.584
* [200x1000, 400x1, 400x2]: 0.440, (sum-block) <= 0.0004, E: 0.880
* [50x2000, 25x200, 300x1, 300x2, 200x3]: 0.221, (sum-block) <= 0.0002, E: 0.515
* [64x2048, 64x128, 64x8, 600x1]: 0.144, (sum-block) <= 0.003, E: 0.501
* [40x6000, 40x4001, 30x300, 200x1, 200x2]: 0.116, E: 0.310
* nested lattices (each class lighter than one voter above), 6 games: E sqrt(p/D) between 0.30 and 0.78; scales do not add up.
Random search (search.py, 2 seeds, 1100 games, all quotas with D <= p): max E sqrt(p/D) = 1.008 at [12x1000, 100x1], q = 1/2
(the two-class family; its limit is sqrt(4/pi) = 1.128); max E sqrt(q(1-q)/D) = 0.713 (conjectured limit 0.798).
Nothing above the conjectured constant, no sign of growth.

## F. A simpler proof?
I do not see one. Lemma 3 is already short. Possible shortening: handle K_l through (1-z_i)K_l = phi_l * 1_[0,w_i] (removes A1).

## Files
ev.py, allq.py (evaluators and self-tests), dusty.py, nested.py, search.py, thm4.py, binlow.py, sec5.py, sec5b.py, out_*.txt
