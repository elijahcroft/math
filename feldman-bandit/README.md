# One good machine among many: play the most likely one

**In plain words.** One of m slot machines wins with chance α, all others with chance β. You do not know which one it is, only how likely each is. You play n games and want at least k wins. D. Feldman (1962, two machines) and L. Rodman (1978, any number) showed that always playing the machine that is currently most likely to be a better one gives the most wins on average. M. Nouiehed and S. Ross ("A conjecture on the Feldman bandit problem", Journal of Applied Probability 55 (2018), 318-324) conjecture that this rule also gives the best chance of at least k wins, **for all k and n at once**. They prove it for k = 1, for k = n, and for two machines with k = n-1. The case of two machines was reportedly settled by Z. Chen, Y. Lin and J. Zhang (Journal of Applied Probability 61 (2024), 121-136).

**Result: true for any number of machines.**

## Proof
Give each machine i a weight w_i ≥ 0: the prior chance that i is the special machine (the one with α), times the chance of the results so far if it is. Playing i multiplies w_i by α (win) or 1-α (loss), and all other weights by β or 1-β. Let α > β first; then the rule π plays a machine with the largest weight. Let P_h be the probabilities if h is the special machine, and let A^h_{n,k}(i; w) be the chance under P_h of at least k wins in n games if i is played first and π is followed afterwards.

Assume 0 < β < α < 1 and weights such that no two can become equal within n games. This leaves out finitely many hyperplanes.

**Lemma.** Let M be the heaviest machine other than h. Then A^h_{n,k}(h; w) ≥ A^h_{n,k}(M; w).
*Proof by induction on n.* For n = 1 this is α ≥ β. For n ≥ 2 write (x, y, π) for "play x, then y, then follow π".
- (M, π) ≤ (M, h, π): after M, the rule plays h, or the machine that is now heaviest among the others; in the second case use the Lemma for n-1.
- (M, h, π) = (h, M, π): under P_h the two results are independent, and the weights afterwards do not depend on the order.
- (h, M, π) ≤ (h, π): after h the other weights keep their proportions, so M is still the heaviest among them. The rule plays M, or h; in the second case use the Lemma for n-1. ∎

**Theorem.** Playing a heaviest machine first is best for all n, k and w.
*Proof by induction on n.* n = 1 is clear. Let Q(i; w) be the best chance if i is played first. By induction Q(i; w) = Σ_h w_h A^h_{n,k}(i; w). Let M be the heaviest machine and j another. Raise w_j to x between w_j and w_M and let D(x) = Q(M) - Q(j). As a difference of maxima of finitely many linear functions, D is continuous and piecewise linear, and D(w_M) = 0 by symmetry. Except at finitely many x the decisions of π do not change nearby, so D'(x) = A^j(M; w(x)) - A^j(j; w(x)) ≤ 0 by the Lemma with h = j. Hence D(w_j) ≥ D(w_M) = 0. ∎

The remaining weights, ties, and α or β in {0, 1} follow by continuity, since there are only finitely many strategies. For α < β the better machines are all but the special one, the rule plays the lightest weight, and all inequalities turn round.

**Checks.** `check.py` compares the rule with the best of all strategies (whole decision tree, exact fractions, every way of breaking ties): 5,416 cases with 2 to 4 machines, no difference. `feldman_check2.py` and `feldman_lemma_exact.py` are separate programs of the finder.

**Newness: being checked.** The likeliest places for an older proof are the book of E. Presman and I. Sonin, "Sequential Control with Incomplete Information" (1990), and Rodman's paper. A Lean version and a referee report are in progress. Found and proved by one Claude Opus 5.6, proof read by another. Not peer reviewed.
