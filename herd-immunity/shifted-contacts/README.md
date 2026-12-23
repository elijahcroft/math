# Moving contacts from outside into the household raises the herd immunity level

**Setting** as in the [main page](../README.md): households of one common size n, a first epidemic, then a second one with the original contact rates. In a lockdown people meet fewer outsiders and more housemates.
- h~_D: immune share needed when the first epidemic runs with fewer outside contacts and the same household contacts.
- h^_D: the same when the lost outside contacts are moved into the household, so that each person's total number of contacts stays the same.

**Conjecture 6.2** (L. Critcher, "Disease-induced herd immunity and household epidemic models", PhD thesis, Nottingham, 2025). For every common household size n > 1, h^_D > h~_D. The thesis proves n = 2 (Theorem 6.1) and says a proof for n > 2 "has not been forthcoming".

**Theorem.** The conjecture is true for every n >= 2, every positive finite household rate and every distribution of the infectious period with a positive finite mean. More generally, the higher the household rate in the first epidemic, the larger the immune share that is needed afterwards.

## Why it is true
Pick one person, Ann. Her *possible infectors* are the household members from whom the disease could travel to her. The more of them are left when Ann escaped the first epidemic, the easier a second one grows.
Raise household contact a little and lower outside contact so that Ann's chance to escape stays the same. Extra household contact hurts Ann in proportion to how much infection is in her household; outside contact does not.
So the trade removes cases in which her household was heavily infected, where few possible infectors are left, and keeps cases in which it was hardly infected, where many are left. The second epidemic then grows more easily, so more immune people are needed.
The hard part is to show that these two things really go together (Lemma 2).

**Limits.** One common household size; for mixed sizes the thesis shows that the order can reverse. It is about the approximation h~_D, not an epidemic stopped part-way. It is a statement about a mathematical model and not medical advice.

## Status
- **Newness:** no proof found by 23 December 2026 (web search; the 2026 paper of Ball and Critcher, J. Math. Biol. 92, 77, does not treat this). The authors announce there a further manuscript on herd immunity, "in preparation", which could contain it; no sign of it in Crossref, Europe PMC, DataCite or on the authors' pages. A related paper, "Household epidemic models revisited" (Ball, Britton, Neal, arXiv:2505.17890, abstract read only), studies what happens to the size of a single epidemic when household contacts are replaced by outside contacts; that is a different question.
- **Two separate proofs.** Claude Opus (below) and Claude Fable ([second-proof.md](second-proof.md)) worked without seeing each other's work. The plan is the same, the key lemma is proved in two different ways. Both were followed line by line by a further Claude Opus, which found no gap. Not peer reviewed.
- **Lean 4:** the conjecture and the more general comparison of two household rates are checked by Lean ([lean](lean)). The full check was rerun from a clean copy: no gaps, only the three standard axioms. Continuous infectious periods need one standard step that is not in Lean, and Lean does not show that h^_D is unique (the result holds for every h^_D that fits the definition).
- **Programs** (`check_lemmas.py` and `check_thesis.py` take a random seed and a time limit in seconds, e.g. `python check_thesis.py 3 40`): `check.py` (by the second Opus) lists every contact graph for n = 2 to 4 in exact fractions and tests the identity of Section 1, Lemma 2 and the theorem. The others are the first agent's: `check_lemmas.py` (exact, n up to 10), `check_brute.py` (exact, n = 2, 3), `check_derivative.py` and `check_thesis.py` (numerical, the conjecture exactly as in the thesis, n = 2 to 7). Programs of the second proof are in [second](second). No failure anywhere.
  With rare extreme spreaders the two levels can agree to dozens of digits; `check_thesis.py` then solves again with higher accuracy.

# Proof

## 0. Notation
lambda = lambda_L; gamma >= lambda is the household rate of the first epidemic; V = {1..n}; pi = e^{-tau} = chance to escape infection from outside.
Independent: T_i (law of T), xi_ij ~ Exp(1) (i != j), zeta_i ~ Exp(1). Edge i->j in G_gamma iff xi_ij <= gamma T_i. So G_lambda is a subgraph of G_gamma.
i is *marked* iff zeta_i <= tau (probability 1 - pi). I = everything reachable in G_gamma from a marked vertex, S = V \ I. n - |S| has the law of the number infected in the
first epidemic with household rate gamma (standard construction of the final outcome).
Anc_g(j) = set of i with a path i to j in G_g, including j. X_g = |Anc_g(1)|. A_x = E e^{-lambda x T}, B_x = E e^{-gamma x T}.
mu_k = mean outbreak size in a household of k at rate lambda = E|Anc_lambda(j)| in a household of k (both count pairs i ~> j).
(0.1) j in S iff Anc_gamma(j) has no mark. (0.2) if j in S, then Anc_lambda(j) and Anc_gamma(j) are subsets of S, with their paths.

## 1. Identity:  sum_v (1 - v/n) P_v mu_{n-v} = E[X_lambda ; 1 in S] = E[X_lambda pi^{X_gamma}],  and  P(1 in S) = E pi^{X_gamma}
{S = A} says: no mark in A, no G_gamma-edge from V\A into A, all of V\A reachable from marks inside V\A. This involves marks and sources outside A only. So given
S = A the pair (G_lambda, G_gamma) inside A is a fresh household on |A| members, and E |S| mu_{|S|} = E #{(i,j) in S x S : i ~> j in G_lambda inside S}
= sum_j E[|Anc_lambda(j)| ; j in S] by (0.2). Divide by n. (This is where gamma >= lambda is used.)

## 2. Theorem.  Fix s in (0,1) and for gamma >= lambda let tau(gamma) solve E e^{-tau X_gamma} = s. Then J(gamma) = E[X_lambda e^{-tau(gamma) X_gamma}] is strictly increasing on [lambda, infinity).

**Step 2a (derivatives).** For f >= 0 let F(gamma,tau) = E[f(X_lambda) ; 1 in S], W = sum of T_i over i in I. Then
 dF/dtau = -E[X_gamma f(X_lambda) ; 1 in S],   dF/dgamma = -E[W X_gamma f(X_lambda) ; 1 in S].
First: use F = E[f(X_lambda) e^{-tau X_gamma}]. Second: given the T_i, F is a polynomial in the e^{-lambda T_i}, e^{-(gamma-lambda) T_i}, with gamma-derivative
bounded by a constant times sum T_i, which is integrable; so F is C^1. Going from gamma to gamma + h, a missing edge i->j appears with conditional probability 1 - e^{-hT_i} <= h T_i; two or more
appear with probability o(h). One new edge i->j turns "1 in S" into "1 not in S" iff i in I and j in Anc_gamma(1) (cut the new path before the first and after the last use
of the edge), and those edges are all missing when 1 is in S. So the loss rate is W X_gamma.

**Step 2b (total derivative).** With f = 1 this gives tau' = -w, w = E[W X_gamma ; 1 in S] / E[X_gamma ; 1 in S]. Hence
 J'(gamma) = -E[(W - w) X_gamma X_lambda ; 1 in S].

**Step 2c (split at Anc_gamma(1)).** Condition on Anc_gamma(1) = D, |D| = d, and 1 in S. The event says: inside D all vertices reach 1 (sources in D); no edge from V\D into D (sources
outside D); no mark in D. X_lambda depends only on edges inside D; I is a subset of V\D and depends only on marks and sources outside D. So W and X_lambda are conditionally independent, and with
 e_d = E[X_lambda | X_gamma = d] (does not depend on n), om_d = E[W | Anc_gamma(1) = D, 1 in S], v_d = d P(X_gamma = d) pi^d :
 J'(gamma) = -[ sum v_d om_d e_d - (sum v_d om_d)(sum v_d e_d)/(sum v_d) ] = -(1/(2 sum v_d)) sum_{d,d'} v_d v_d' (om_d - om_d')(e_d - e_d').
**om_d is nonincreasing:** W is then the total T of the infected among n-d vertices, whose T have the law with density e^{-gamma d t}/B_d relative to T, other variables unchanged.
For larger d there are fewer vertices and stochastically smaller T, and W is increasing in both. Also om_n = 0 < om_1 (n >= 2).
**e_d is nondecreasing** by Lemma 2 below. Also e_1 = 1 < e_n. All v_d > 0. So every term of the double sum is <= 0 and the pair (1,n) gives a term < 0: **J' > 0 for gamma > lambda.**
J is continuous at lambda. QED (given Lemma 2)

## 3. Lemma 2.  Let gamma > lambda. The law of X_lambda given X_gamma = d is stochastically nondecreasing in d.
Given X_gamma = d we may take the household to be {1..d} conditioned on R_d = {everybody reaches 1 in G_gamma}.

**Step 3a (exploration).** List a_1 = 1. Stage m: test all vertices not on the list for a G_lambda-edge to a_m; append those that have one. Let l_m be the list length after stage m (l_0 = 1).
Stop at the first m with l_m = m; then X_lambda = m. After stage m, those not on the list are conditioned only on having no lambda-edge to a_1..a_m, and (everyone listed reaches 1)
R_d holds iff each unlisted vertex has a G_gamma-path to the list; cut at the first entry into the list, this uses unlisted sources only. For 0 <= j <= l <= d, l >= 1, put
 Psi_d(j,l) = P( none of the d-l outsiders has a lambda-edge into J, and each of them has a gamma-path to L ) / (d-l)!,   J subset of L, |J| = j, |L| = l.
Then, given R_d, (l_m) is a Markov chain with step probabilities
 (3.1) P(l -> l') = q_m^{l'-l}/(l'-l)! * Psi_d(m,l')/Psi_d(m-1,l),  q_m = A_{m-1} - A_m > 0,  l' = l..d.

**Step 3b (Psi as a path sum).** Explore the outsiders by gamma-edges. First batch: no lambda-edge into J but some gamma-edge into L, probability b = A_j - B_l > 0. Then for i = l+1, l+2, ...: a gamma-edge
to a_i but none to a_1..a_{i-1}, probability Q_i = B_{i-1} - B_i > 0. All outsiders reach L iff the list never runs out before it has d members. So for l < d
 Psi_d(j,l) = sum_{z=l+1..d} b^{z-l}/(z-l)! G_d(l,z),   Psi_d(j,d) = 1,
where G_d(d-1,d) = 1 and, for i <= d-2 and i+1 <= z <= d, G_d(i,z) = sum_{z' = max(z,i+2)..d} Q_{i+1}^{z'-z}/(z'-z)! G_d(i+1,z')
(z = list length after a_i has been processed; it must be at least i+1 as long as i < d). Set G_d(i,d+1) = 0.

**Step 3c.** *G_{d+1}(i,z)/G_d(i,z) is nondecreasing in z on i+1 <= z <= d.* Downward induction on i. For i = d-1 there is one point. For i <= d-2: both functions come from the
functions of z' at i+1 (range i+2..d+1, G_d(i+1,d+1) = 0) through the same kernel Q^{z'-z}/(z'-z)! (0 for z' < z), which is totally positive of order 2; by Cauchy-Binet the ratio
stays nondecreasing.

**Step 3d.** *For fixed j, Psi_{d+1}(j,l)/Psi_d(j,l) is nondecreasing in l on max(j,1) <= l <= d.* Compare l and l+1; write Q = Q_{l+1}, b' = A_j - B_{l+1} = b + Q.
- l <= d-2. Merge the first two steps. For e = d, d+1:
 Psi_e(j,l) = sum_{z=l+2..e} K(z) G_e(l+1,z), K(z) = [(b+Q)^m - Q^m]/m!, m = z-l >= 2 (the term with an empty first batch is not allowed);
 Psi_e(j,l+1) = sum_{z=l+2..e} K'(z) G_e(l+1,z), K'(z) = b'^{m-1}/(m-1)!.
 K'/K = (1/b') * m/(1 - th^m), th = Q/(Q+b) in (0,1), is increasing in m, because (1 - th^m)/m = (1-th) * average of 1, th, .., th^{m-1} decreases. With 3c (Cauchy-Binet again)
 Psi_{d+1}(j,l+1) Psi_d(j,l) >= Psi_{d+1}(j,l) Psi_d(j,l+1).
- l = d-1. Psi_d(j,d-1) = b, Psi_{d+1}(j,d-1) = b^2/2 + bQ, Psi_d(j,d) = 1, Psi_{d+1}(j,d) = b' = b + Q. The ratios are b/2 + Q <= b + Q.

**Step 3e (coupling).** In (3.1): for fixed d the law of l' increases (likelihood ratio order) with l, since the kernel is totally positive; for fixed l the law for d+1 is above the law for d, since the
likelihood ratio is a constant times Psi_{d+1}(m,l')/Psi_d(m,l'), nondecreasing by 3d (and infinite at l' = d+1). So the two chains can be coupled with l_m^(d) <= l_m^(d+1) as long as both run.
If the d+1 chain stops at m, then m <= l_m^(d) <= l_m^(d+1) = m, so the d chain stops there too (or has stopped before). Hence X^(d) <= X^(d+1). QED

(Only j <= l and b > 0 are used. The same proof works whenever each source has random contact probabilities p <= P for the two graphs, independent over targets given the source.)

## 4. From the theorem to the conjecture
Lam = lambda_G E T. If the first epidemic has household rate gamma and leaves escape probability pi in (0,1), its immune share is z = 1 - E pi^{X_gamma} and the reproduction number of the second epidemic is
R = Lam sum_v (1-v/n) P_v mu_{n-v} = Lam E[X_lambda pi^{X_gamma}] (Section 1).
Case (a): with x = -log pi and psi(x) = 1 - E e^{-x X_lambda}: z = psi(x), R = Lam psi'(x), psi increasing and strictly concave. h~_D = psi(x_0) with Lam psi'(x_0) = 1.
Case (b): let kappa^ be any kappa in [0,1] at which the second epidemic is critical, z^ = h^_D, beta = L(kappa^) lambda_L.
- z^ > 0, since with z^ = 0 the second epidemic has R = R_* > 1. z^ < 1, since pi > 0.
- kappa^ < 1: at kappa = 1 case (b) is case (a) with x = Lam psi(x), so R = Lam psi'(x) < Lam psi(x)/x = 1. Hence beta > lambda_L.
Now choose x_1 with psi(x_1) = z^. By the Theorem (s = 1 - z^, gamma = beta against gamma = lambda_L):
 Lam psi'(x_1) < Lam E[X_lambda pi^{X_beta}] = 1 = Lam psi'(x_0). So x_1 > x_0 and **h^_D = psi(x_1) > psi(x_0) = h~_D. QED**
(kappa^ exists: z(kappa) is the largest root of z = 1 - E exp(-kappa Lam z X_{L(kappa) lambda_L}), a strictly concave function of z, so it is continuous in kappa; R = R_* > 1 for small kappa and R < 1 at kappa = 1.
Uniqueness of kappa^ is not needed.)
General beta: for each beta there is one x with Lam E[X_lambda e^{-x X_beta}] = 1, and the same argument for beta_1 < beta_2 gives z(beta_1) < z(beta_2).


## 6. Remarks
1. Natural shortcuts that are FALSE, found on the way: the law of X_lambda given X_gamma = d is not increasing in the likelihood ratio order (already d = 2 against 3), so Lemma 2 needs the coupling; and
 log( P(B in S_gamma, no lambda-edge into B) / P(B in S_lambda, no lambda-edge into B) ) is not convex in |B|.
2. Not needed and not proved here: convexity of k mu_k.
3. The proof is for a common household size. For mixed sizes the thesis itself shows a reversal (Figure 6.4). h_D itself (an epidemic stopped part-way) is not treated.
4. Taken from elsewhere: the final-outcome graph construction, the thesis's definition of the levels through the household final-size law, Cauchy-Binet for 2 x 2 minors.

