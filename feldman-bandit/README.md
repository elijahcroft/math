# One good machine among many: play the most likely one

**In plain words.** One of m slot machines wins with chance α, all others with chance β. You do not know which one it is, only how likely each is. You play n games and want at least k wins. D. Feldman (1962, two machines) and L. Rodman (1978, any number) showed that always playing the machine that is currently most likely to be a better one gives the most wins on average. M. Nouiehed and S. Ross ("A conjecture on the Feldman bandit problem", Journal of Applied Probability 55 (2018), 318-324) conjecture that this rule also gives the best chance of at least k wins, **for all k and n at once**. They prove it for k = 1, for k = n, and for two machines with k = n-1. The case of two machines was reportedly settled by Z. Chen, Y. Lin and J. Zhang (Journal of Applied Probability 61 (2024), 121-136).

**Result: true for any number of machines.**

## Proof
The proof takes less than a page: see [proof.md](proof.md). The idea is to compare "play the best-looking machine first" with "play machine j first" and to ask what happens when j is made to look better. The second plan always gains at least as much from this as the first (shown by swapping the first two games). Raise j until it looks as good as the best one: then both plans are worth the same, so before the change the best-looking machine was at least as good.

**Checked by computer in Lean 4:** [lean](lean). `lean/Feldman/Statement.lean` holds the definitions and the statement in plain terms (strategies, chances as finite sums, the rule by conditional chances). The theorem covers any finite number of machines, all n and k, all α and β from 0 to 1, and every way of breaking ties. Also in Lean: random mixtures of strategies do no better, and the rule gives the most wins on average (known before). Only Lean's three standard axioms are used.

**Checks.** `check.py` compares the rule with the best of all strategies (whole decision tree, exact fractions, every way of breaking ties): 5,416 cases with 2 to 4 machines, no difference. `feldman_check2.py` and `feldman_lemma_exact.py` are separate programs of the finder.

**Newness: being checked.** The likeliest places for an older proof are the book of E. Presman and I. Sonin, "Sequential Control with Incomplete Information" (1990), and Rodman's paper. Found and first proved by one Claude Opus 5.6; the shorter proof here and its Lean version by a second one; a third read both proofs and rebuilt the Lean project from a clean copy. A referee report is in progress. Not peer reviewed.
