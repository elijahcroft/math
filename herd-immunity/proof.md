# Conjecture 4.12 of Ball, Critcher, Neal and Sirl (2023): PROVED

**Source.** F. Ball, L. Critcher, P. Neal, D. Sirl, *The impact of household structure on disease-induced herd immunity*,
J. Math. Biol. 87 (2023) 83, Section 4.4. "For any common household size n > 1, and for any lambda_G and lambda_L such that
R_* > 1, we have h~_D > h_C." (lambda_L > 0 is meant, as in their Theorem 4.11; for lambda_L = 0 the two levels are equal.)

**Theorem.** Let n >= 2, 0 < lambda_L < infinity, and let the infectious period T_I >= 0 have any law with 0 < E T_I < infinity.
If R_* > 1 then h~_D > h_C.

## The idea in plain words
Pick one person, Ann. Her "infectors" are all household members (Ann included) from whom infection could travel to her inside
the household. How well the second epidemic does is measured by the mean number of Ann's infectors who are still susceptible.
- After an epidemic: if Ann escaped, then ALL her infectors escaped. So we need her mean number of infectors, given that she escaped.
- After random vaccination of the same share of people: each housemate is still susceptible with probability s, independently.

Search for Ann's infectors one possible contact at a time. We show that at every step, whatever has been seen so far, the chance
of finding a new infector is at least as large in the first situation as in the second. So the first list is the longer one.

## 0. Notation
V = {1,...,n} is the household; phi_m = E exp(-m lambda_L T_I), so phi_0 = 1 and 0 < phi_m < 1 for m >= 1. mu_k is the mean size of an
outbreak in a household of k started by one member. Lam = lambda_G E T_I. Independent variables: T_i with the law of T_I; U_ij uniform
on (0,1), i != j; and I = random set containing each member independently with probability 1 - pi, 0 < pi < 1 (infected from outside).
Contact graph G: i -> j if and only if U_ij > exp(-lambda_L T_i). "Source i variables" means T_i and all U_ij. This is the usual
construction of the final outcome: the members ever infected are those reachable from I; S is the set of the others. So n - |S| has the
law P^D. Let C_j be the set of ancestors of j (all i with a path i to j, including j), C = |C_1|, s = P(1 in S) = 1 - z.

**(0.1)** j is in S if and only if C_j contains no member of I. Hence s = E pi^C.
**(0.2)** If j is in S then C_j is a subset of S.
**(0.3)** E(number of ancestors of a given vertex in a household of k) = mu_k: both k mu_k and k E(ancestors) count the expected number
of ordered pairs (i,j) with a path from i to j.

## 1. The epidemic side:  sum_v (1 - v/n) P^D_v mu_{n-v} = E[C pi^C] = s E[C | 1 in S]
For a fixed set A, {S = A} says: I misses A; no edge goes from V\A to A; every vertex of V\A can be reached from I inside V\A.
This involves only I and the sources outside A. So given S = A the graph inside A is a fresh household graph on |A| members, and by (0.3)
E|S| mu_|S| = E #{(i,j) in S x S : path i to j inside S}. By (0.2) every ancestor in G of a j in S is in S, along with the path. So this
number is the sum of |C_j| over j in S. Taking expectations, with (0.1), E|S| mu_|S| = n E[C pi^C]. Divide by n.

## 2. The vaccination side:  sum_v (1 - v/n) P^U_v mu_{n-v} = s E[C']
Let B contain 1, and each other vertex independently with probability s, independently of G. Let C' be the number of ancestors of 1 in
the graph G restricted to B. With a Bin(n,s) number of unvaccinated members the left side is P(1 unvaccinated) times the mean of mu at
the number of unvaccinated members given that 1 is one of them, that is s E mu_|B| = s E C' by (0.3).

## 3. Exploration
Keep a list a_1 = 1, a_2, ... . Stage m = 1, 2, ...: if the list has fewer than m entries, stop. Otherwise test every vertex v not yet
on the list, in increasing order, for the edge v -> a_m, and append v at once if it is there. The final list is the ancestor set of 1.
- **Process R:** in G, but an edge v -> a counts only if v is in B. Final length C'.
- **Process L:** in G, under the conditional law given 1 in S. Final length has the law of C given 1 in S.

A *history* H is a list of test results so far. Suppose v is about to be tested at stage m.

**Lemma 1.** In R the success probability given any history is r_m = s (phi_{m-1} - phi_m) / (1 - s + s phi_{m-1}).
*Proof.* H is an intersection of events, one for each source. For v it says "v is not in B, or v has no edge to a_1,...,a_{m-1}", of probability
1 - s + s phi_{m-1}. Success adds "v in B, no edge to a_1..a_{m-1}, edge to a_m", of probability s (phi_{m-1} - phi_m). QED

**Lemma 2.** In L the success probability given any history (of positive probability) is
(1 - phi_m/phi_{m-1}) P(v in S | H_R, A in S) >= s (1 - phi_m/phi_{m-1}) >= r_m,
where A is the current list and H_R is defined in the proof.
*Proof.*
(a) Put R = V\A. H = H_A and H_R: H_A concerns only sources in A; H_R is the intersection over w in R of H_w = "w has no edge to
a_1,...,a_{k(w)}", where k(w) = m if w was already tested at stage m and k(w) = m-1 otherwise. In particular k(v) = m-1 and P(H_v) = phi_{m-1}.
(b) On H, A is a set of ancestors of 1 containing 1. So by (0.2), on H: 1 in S if and only if A is a subset of S.
(c) For any set A: {A subset of S} says that I misses A and that no vertex reachable from I inside V\A has an edge into A (cut a path at its first
entry into A). So it involves only I and the sources outside A.
(d) By (a)-(c), P(H, 1 in S) = P(H_A) P(H_R, A in S). Let A' = A + v. On H with success, 1 in S iff A' in S, and by (c) that does not
involve source v. So
P(H, success, 1 in S) = P(H_A) P(H_v, v -> a_m) P(all H_w with w != v, A' in S)
                      = P(H_A) (1 - phi_m/phi_{m-1}) P(H_v) P(all H_w with w != v, A' in S)
                      = P(H_A) (1 - phi_m/phi_{m-1}) P(H_R, A' in S),
because P(H_v, v -> a_m) = phi_{m-1} - phi_m = (1 - phi_m/phi_{m-1}) P(H_v). Dividing gives the stated formula.
(e) Law given H_R: I and the sources stay independent. For w in R, T_w gets the density exp(-k(w) lambda_L t)/phi_{k(w)} relative to its old law, the
edges to a_1..a_{k(w)} are absent, and the other U_wj stay uniform and independent. Sources in A are unchanged. The indicators of "v in S" and
"A in S" are both decreasing functions of these independent variables (more members of I, longer T, larger U: more infection). Harris's
inequality gives P(v in S, A in S | H_R) >= P(v in S | H_R) P(A in S | H_R).
(f) The new density is decreasing in t, so the new T_w is stochastically smaller than T_w; some edges are removed and none is added. So the
graph given H_R can be coupled to be a subgraph of an unconditioned one, and P(v in S | H_R) >= P(v in S) = s. With (e): P(v in S | H_R, A in S) >= s.
(g) phi_{m-1} <= 1 - s + s phi_{m-1}, because (1-s) phi_{m-1} <= 1-s. This gives the last inequality. QED

## 4. Comparison
Take independent uniforms W_{m,v}. In R, v succeeds at stage m iff W_{m,v} < r_m. In L, iff W_{m,v} < its success probability given the L-history,
which is >= r_m by Lemma 2. (The bound depends only on the stage m, not on the history, so it does not matter that the two histories differ.)
As long as L runs, every vertex found by R up to a given test has been found by L. If L stops with m entries after stage m, then R has at
most m entries after stage m, so R has stopped too. Hence C' <= C in this coupling: **given that 1 escapes, C is stochastically at least C'.**

**Strict.** P(C' = 1) = (1 - r_1)^(n-1) with r_1 = s(1 - phi_1), 0 < r_1 < 1. In L, the first test (v = 2) succeeds with probability
(1 - phi_1) P(2 in S | 1 in S), and the other tests at stage 1 with probability at least r_1. So it is enough that P(1, 2 in S) > s^2.
Let X, Y be the indicators of 1 in S, 2 in S, and J that of 1 in I. Given J, Harris gives covariance >= 0, so
Cov(X,Y) >= Cov(E[X|J], E[Y|J]) = pi (1-pi) (x_0 - x_1)(y_0 - y_1). Here x_1 = 0, x_0 = s/pi > 0, and y_0 - y_1 >= pi^(n-1) (1 - phi_1) > 0 (nobody
else in I, and 1 -> 2). So P(C = 1 | 1 in S) < P(C' = 1), and with the domination **E[C | 1 in S] > E C'.**

With Sections 1 and 2, for every pi in (0,1):
D(pi) = sum_v (1 - v/n)(P^D_v - P^U_v) mu_{n-v} = s (E[C | 1 in S] - E C') > 0.

## 5. From D > 0 to the conjecture
Put x = -log pi and psi(x) = 1 - E exp(-x C) = z. Then psi(0) = 0, psi'(x) = E[C pi^C], psi'(0) = mu_n, and psi'' < 0.
The first epidemic, with global rate kappa lambda_G, has x = kappa Lam psi(x) (paper, Section 2.3), and R_* = Lam mu_n. By strict concavity there is a
positive solution x(kappa) exactly when kappa R_* > 1; it is unique, continuous and increasing in kappa, and tends to 0 as kappa decreases to 1/R_*.
By Section 1, R_DI(kappa) = Lam psi'(x(kappa)). It decreases from R_* > 1; at kappa = 1 it is < Lam psi(x)/x = 1. So exactly one
kappa^ in (1/R_*, 1) has R_DI = 1, and h~_D = z there is well defined and lies in (0,1). At that point
1 = R_DI = Lam s E[C | 1 in S] > Lam s E C' = R_U(h~_D),
where R_U(c) is the paper's (3.1). R_U is strictly decreasing with R_U(h_C) = 1 (paper, Section 3.1). Hence h~_D > h_C. **QED**

## Remarks
1. What is used from elsewhere: the standard final-outcome graph construction, Harris's inequality, and the paper's definitions and monotonicity of R_U.
2. The proof covers n = 2, 3 again, and any infectious period (T_I = 0 with positive probability is allowed). lambda_L = infinity is the paper's Theorem 4.1.
3. It is about h~_D, as the conjecture is; it says nothing about h_D itself (the epidemic stopped part-way), or about mixed household sizes, where the
   paper shows the order can reverse.
4. The simpler claim "the number of susceptibles in Ann's household is stochastically larger after an epidemic" is false: for n = 10,
   constant T_I, contact probability 1/100, pi = 1/2, the chance that Ann is the only one left is larger after the epidemic (0.00364 against 0.00292).
   That is why the proof compares ancestor sets and not household counts. Convexity of k mu_k is not needed and was not settled.
