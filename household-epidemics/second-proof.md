# R_0 >= R_2 in a growing epidemic: PROVED (all household sizes, all infectious-period laws, mixtures of sizes)

Source: Ball, Pellis, Trapman, arXiv:1410.4469v2, Remark 1 and Appendix A (Math. Biosci. 274 (2016)).
Conjecture: R_0 >= R_2 in a growing epidemic, R_0 <= R_2 in a declining one, strict iff the largest household size n_H > 2.

## Setting (from the paper)
Household of size n: person 0 is infected, the other n-1 are susceptible. Each person i has an infectivity; the
infectivities are i.i.d. Given it, i contacts each housemate independently with the same probability Q_i in [0,1]
(Q_i = 1 - exp(-lambda_H * total infectivity)). So the Q_i are i.i.d. copies of some Q. The law of Q may depend on n.
Arrow i -> j if i contacts j. Rank generation k = set L_k of people at directed distance k from 0; Y_k = |L_k|, mu_k = E Y_k.
Assume E Q > 0, i.e. mu_1 > 0.
Tails: T_j = sum_{l>=j} mu_l for j >= 1, so T_1 = mu_H, T_n = 0.  b = 1 - mu_1/mu_H = T_2/T_1.
g_0(l) = 1 - mu_G sum_{k>=0} mu_k / l^(k+1);  g_2(l) = 1 - (mu_G/l) (1 + mu_1/(l-b)), l > b.
R_0, R_2 are their unique roots on (0,inf) and (b,inf); both functions are strictly increasing there.
For several sizes, g_0 = sum_n a_n g_0^(n), g_2 = sum_n a_n g_2^(n), b = max b^(n), a_n = size-biased proportions.

## Theorem A (tail bound). For every n >= 2 and j = 1,...,n-1:   T_j <= (T_1/mu_1) mu_j,  equivalently  T_{j+1} <= b T_j.
For j >= 2 this is the paper's condition (84).

**Step 1 (function phi).** Let G_m be the contact graph on m people, C_m the set of those from whom there is a directed
path to person 1 (person 1 included). Seed every one of the m people independently with probability p, independently of
G_m. Person 1 is reached from a seed iff C_m contains a seed, so the probability is a_m(p) = 1 - E(1-p)^|C_m|. Put
   phi_m(p) = E sum_{i=0}^{|C_m|-1} (1-p)^i,   so a_m(p) = p phi_m(p) for all p in [0,1].
 (i) phi_m is nonincreasing in p (each term is).
 (ii) phi_m <= phi_{m+1}: G_m is the subgraph of G_{m+1} induced on m of its people (person 1 among them), so C_m is contained in C_{m+1}.

**Step 2 (one generation ahead).** Fix k with 0 <= k <= n-2 and disjoint sets l_0={0}, l_1,...,l_k. The event
{L_0=l_0,...,L_k=l_k} depends only on the contact lists of the people in l_0,...,l_{k-1}. Condition on it. Let y = |l_k| >= 1 and let
U be the m = n - |l_0| - ... - |l_k| <= n-1 people not yet infected. The lists of people in l_k and in U are still i.i.d. and
unconditioned. Hence, given the Q_i of l_k, each u in U lies in L_{k+1} independently with probability
   P_y = 1 - prod_{i in l_k} (1 - Q_i),
independently of the contact graph on U. The people infected in generations >= k+1 are exactly those in U reachable, inside U,
from L_{k+1} (a shortest path from 0 to such a person meets generations 0,1,2,... in order, so from generation k+1 on it stays in U).
By Step 1 and symmetry,
   E[ sum_{l>=k+1} Y_l | l_0..l_k ] = m E[P_y phi_m(P_y)],     E[ Y_{k+1} | l_0..l_k ] = m E[P_y].       (*)

**Step 3 (comparison with the first generation).** Let phi = phi_{n-1} and c = E[Q phi(Q)] / E[Q]. For y >= 1 and m <= n-1:
   E[P_y phi_m(P_y)] <= c E[P_y].
Proof. phi_m <= phi by (ii). Write P_y = sum_{i=1}^y Q_i prod_{h<i} (1-Q_h). Since P_y >= Q_i for each i, (i) gives phi(P_y) <= phi(Q_i).
By independence
   E[P_y phi(P_y)] <= sum_i E[prod_{h<i}(1-Q_h)] E[Q_i phi(Q_i)] = c sum_i E[prod_{h<i}(1-Q_h)] E[Q_i] = c E[P_y].

**Step 4.** Average (*) over the history (histories with L_k empty contribute 0 to both sides): T_{k+1} <= c mu_{k+1} for k = 0,...,n-2.
For k = 0 we have y = 1, m = n-1, and equality holds, so c = T_1/mu_1. This is T_j <= (T_1/mu_1) mu_j. As mu_j = T_j - T_{j+1} and
mu_1/T_1 = 1-b, it reads (1-b) T_j <= T_j - T_{j+1}, i.e. T_{j+1} <= b T_j. QED

In words: generation 1 is the most productive generation per head. Later generations have fewer people left to infect (Step 1 ii),
and several infectives acting together overlap more than one does (Step 3).

## Theorem B (the conjecture)
**Step 5 (one size n >= 2).** R_2 is built from the sizes mu'_0 = 1, mu'_k = mu_1 b^(k-1), whose tails are T'_k = b^(k-1) T_1, because mu_1 = (1-b) T_1.
Theorem A, iterated, gives T_k <= b^(k-1) T_1 = T'_k, with equality for k = 1, 2.
Let x = 1/l with l > b, so 0 < x and bx < 1. Summation by parts (all series converge absolutely) gives
sum_{k>=1} mu_k x^k = T_1 x - (1-x) sum_{k>=2} T_k x^(k-1), and the same for mu', T'. Hence
   g_2(l) - g_0(l) = mu_G x (1-x) sum_{k>=2} (T'_k - T_k) x^(k-1).                                       (**)
So g_2 - g_0 is >= 0 for l > 1, <= 0 for b < l < 1, and 0 at l = 1.
If n >= 3 and b > 0 then T'_n = b^(n-1) T_1 > 0 = T_n, so both signs are strict. If b = 0 then g_2 = g_0. If n = 2 then b = 0.

**Step 6 (mixture of sizes, roots).** For n = 1, and for any size with mu_1^(n) = 0, g_2^(n) = g_0^(n) = 1 - mu_G/l (no local spread; the paper's
b^(n) is not defined there and that size does not enter the max). Averaging (**) with weights a_n, for every l > b = max b^(n):
g_2 - g_0 has the sign of l-1 (weakly), strictly as soon as some size n >= 3 has b^(n) > 0.
Also g_0(1) = g_2(1) = 1 - mu_G(1+mu_H), so R_0 and R_2 are both > 1 (growing), both = 1, or both < 1 (declining).
 - Growing: R_2 > 1 and R_2 > b, so g_0(R_2) <= g_2(R_2) = 0; g_0 is increasing, so R_0 >= R_2.
 - Declining: b < R_2 < 1, so g_0(R_2) >= g_2(R_2) = 0 and R_0 <= R_2.

**Step 7 (strictness).** If n_H <= 2, g_0 = g_2 and R_0 = R_2. If n_H >= 3, the paper assumes throughout Section 3 that mu_1 != mu_H (it excludes the
"highly locally infectious" case and treats it separately in Remark 2, where R_0 = R_2). Then mu_1^(n) < mu_H^(n) for some n >= 3 in the population,
i.e. b^(n) > 0, and both inequalities are strict. For a single size n >= 3, b > 0 iff P(0 < Q < 1) > 0. QED

So Theorem 1(b) of the paper becomes R_* > R_I >= R_V >= R_0 >= R_2 > R_HI > 1 (growing), R_* < R_I <= R_0 <= R_2 < R_HI < 1 (declining).

## What the proof does not cover
- True (real-time) generations: the conjecture, and this proof, use rank generations, the paper's default.
- Contacts to different housemates that are dependent even given the infector's infectivity, or household members of different types.
- Extra, same proof: in the network-households model the k = 0 term is changed equally in both functions, so (**) and the conclusion are unchanged.

## Computations (checks only; no step relies on them)
- second_check1.py (exact Fractions, Markov chain on household states): sizes 3-10 and 12, extreme and many-point laws of Q. Every history inequality of Step 3,
  T_{j+1} <= b T_j, (84), sign of g_2-g_0, and mixtures of 2-4 sizes plus size 1 with mu_G chosen so that R_2 is a given rational. Seeds 1 and 77:
  5258 + 6071 = 11329 single-size cases, 10512 + 12138 = 22650 mixture evaluations, no failure. It reproduces the paper's Reed-Frost means for n = 4.
- second_check2.py (all 64 / 4096 / 1048576 contact graphs for n = 3, 4, 5; breadth-first search, no Markov chain): 19 laws; means equal those of second_check1.py exactly;
  tail bound; strict order of R_0 and R_2 with rational brackets; monotonicity of phi_m in p (21-point grid) and in m <= 4.
- scope.py: outside the model, contact list = random set of D names with D random, n = 4-7, 13385 random laws: no failure. Computed only, NOT proved.
