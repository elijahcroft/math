# Bayon, Fortuny Ayuso, Grau, Oller-Marcen, Ruiz: Showcase Showdown with unlimited spins

**Source.** arXiv 2504.08822v1; Appl. Math. Comput. 497 (2025) 129368. Remark 6 (p. 22): "For n > 2 we are not sure but it seems reasonable to think that there are no other (non-symmetric) Nash equilibria, and neither do there exist any collusive coalitions yielding negative payoffs to the players out of it. Thus, we conjecture that it is both a strong and a coalition-proof Nash equilibrium." Conclusions: "it seems likely that the symmetric Nash equilibria found in the no-information games are unique ... But we have not been able to tackle these problems yet." Remark 9 says the same for II.3. Conjecture 1 (p. 23): the two threshold sequences of II.3 strictly increase.

**Already done by others.** Zixuan He, "Coalition-proofness without strongness in the asymmetric Showcase Showdown" (Zenodo 24699214, 30 Nov 2026) and "Ordering and monotonicity of asymmetric Showcase Showdown thresholds" (Zenodo 24801793, 3 Dec 2026). By their abstracts: Game II.3 has a unique threshold equilibrium, coalition-proof for all n, strong only for n = 2; the second seems to prove Conjecture 1. Only search excerpts were seen, so **whether He also treats II.1 and II.2 must be checked by hand before anything below is used.**

**Games.** Each player adds uniform spins and stops when he likes; a total over 1 scores 0. Highest score wins. II.1: the winner gets 1, nobody wins if all score 0. II.2: the losers each pay the winner 1/(n-1), nothing if all score 0. With threshold u: P(score 0) = p(u) = 1-e^u(1-u), and the cdf is F_u(x) = p(u) for x <= u, 1-e^u(1-x) for x >= u.

**Theorem A.** In II.1 and II.2, for every n >= 2, all thresholds in an equilibrium are equal; so the paper's symmetric equilibrium is the only threshold equilibrium.

**Proof.** By the paper's Proposition 1, player i's threshold u solves
II.1: G_i(u) = int_u^1 G_i;  II.2: G_i(u) = int_u^1 G_i + (u/n) G_i(0),  G_i = product of the others' cdfs.
Let A, B have a > b and let P be the product of the other cdfs (nondecreasing, positive on (0,1]).
*Lemma.* For x >= a: F_a(x)/F_a(a) >= F_b(x)/F_b(a), because (1-w(1-x))/(1-w(1-a)) increases in w (its derivative has the sign of x-a).
Hence int_a^1 F_a P >= (p(a)/F_b(a)) int_a^1 F_b P.
II.1: A's condition makes the right side p(a)P(a). B's condition reads p(a)P(b) = p(a) int_b^a P + int_a^1 F_a P >= p(a)[int_b^a P + P(a)] > p(a)P(b). Contradiction.
II.2: in the same way P(b) >= int_b^a P + P(a) - (a/n) P(0) p(b)/F_b(a) + (b/n) P(0). Since p(b) <= F_b(a) and int_b^a P >= (a-b)P(0), with strict inequality if P(0) = 0, the right side exceeds P(a) >= P(b) (surplus at least (a-b)(1-1/n)P(0)). Contradiction. The symmetric solution is unique by their Lemmas 5 and 7. QED

**Fact B (certified): the remark on collusion fails in II.2.** n = 7, equilibrium threshold beta = 0.843952... If one of the other six uses 0.823 and five use 0.8455, the player who keeps beta has expected payoff -5.2015567e-7/6 < 0. The six partners together gain; if they draw lots for the 0.823 role, each has a positive expectation. n = 8 with 0.818 and six at 0.86: -2.841e-6/7. n = 24 with 0.77 and 22 at 0.939: -3.542e-5/23. So the equilibrium threshold does not guarantee payoff 0. The effect is tiny.
Not shown: that all members of a coalition gain *without* lots. A grid search (numerical, n = 3..50, two-value coalitions) found none, so "strong equilibrium" in that narrow sense stays open here.
For n = 3..6 a two-value grid search found no negative payoff (numerical).

**Theorem C.** If the other n-1 all use the same (possibly mixed) strategy, the beta-player's payoff is >= 0. Proof: payoff*(n-1) = n e^beta int_beta^1 F^(n-1) + p(beta)F(0)^(n-1) - 1 is convex in the common cdf F and is 0 at F_beta. Its derivative toward F is n-1 times the effect of one switching opponent; as payoffs sum to 0 and the other n-1 are affected alike, this equals minus the switcher's own gain, which is >= 0 at an equilibrium. So the partners must play differently from each other.

**Checks.** `show1.js` reproduces the paper's tables for II.1 and II.2. `show6.js`: each inequality of Theorem A in 198,776 random instances (numerical). `show_iv.py`: 60-digit interval arithmetic with a certified bracket for beta. `show_mc.py`: second formula (sum over who scores 0), same value -5.201556729e-7, probabilities sum to 1. Conjecture 1: increasing for n = 2..3000 (numerical) and n = 2..40 (40 digits); a first run showed 2,359 false alarms from an overflow in my program.

Written by one Claude Opus 5.6. A second one read Theorem A without finding an error; Fact B and Theorem C were not read by anybody else. **Nothing here is claimed as new.** Programs: `showcase-programs`.
