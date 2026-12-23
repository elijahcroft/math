# Paying a group to stay together: two small counterexamples

A game gives every group (coalition) S a value v(S). A payment p is stable if every group gets at least its value. If that costs more than the whole group earns, an outsider can pay the difference; the smallest such subsidy is the additive cost of stability, addCoS(G).

## 1. Fair compromises are not always the cheapest to stabilise

**In plain words.** If no stable payment exists, one natural compromise is to make the largest shortfall of any group as small as possible (the strong least core). Is such a compromise always among the payments that are cheapest to repair with a subsidy? With three players yes. With four players no.

**Source.** R. Meir, "Mechanisms for Stability and Welfare", PhD thesis, Hebrew University 2013, [Conjecture 3.16](https://comsoc-community.org/assets/theses/phd-meir.pdf), p. 29: "For every profit-sharing game G with an empty core we have SLC(G) subset of EC(G)." It is proved there for n <= 3, and "proving it for n >= 4 is an interesting open problem". Earlier: Conjecture 10 of R. Meir, J. S. Rosenschein, E. Malizia, IJCAI 2011.
EC(G), the extended core, is the set of payments p with p(N) = v(N) that can be raised to a stable payment at total cost addCoS(G).

**Counterexample.** Four players;
- v = 1 for 4, 23, 123, 14, 24, 34, 234,
- v = 2 for 124, 134 and 1234,
- v = 0 for all other groups.

The game is monotone and has no negative values.

**Proof (by hand).**
1. *Least core.* Let every group be short by at most e, with p(N) = 2. Groups 124 and 134 together get 2 p(N) - p(23) = 4 - p(23) >= 4 - 2e, so p(23) <= 2e; group 23 gives p(23) >= 1 - e. So e >= 1/3. The payment p = (2/3, 1/3, 1/3, 2/3) has largest shortfall exactly 1/3, so it is in the strong least core.
2. *Cheapest stable payment.* If q is stable, then q(124) + q(134) + q(23) = 2 q(N) >= 5, so q(N) >= 5/2. The payment (1/2, 1/2, 1/2, 1) is stable with total 5/2. So addCoS(G) = 1/2.
3. *Raising p.* A stable q >= p has q_1 >= 2/3, q(23) >= 1 and q_4 >= 1, so q(N) >= 8/3. This costs 2/3 > 1/2. So p is not in the extended core. QED

**Limits.** The game is not superadditive (23 and 4 earn 2 apart and 1 together). In a floating-point search over 536 superadditive games with four players nothing broke the claim, so it may hold for that class. The thesis's consequence for the pre-nucleolus is not refuted either.

## 2. Weighted voting: equal weights are not the worst case

**Source.** Y. Bachrach, E. Elkind, E. Malizia, R. Meir, D. Pasechnik, J. S. Rosenschein, J. Rothe, M. Zuckerman, "Bounds on the cost of stabilizing a cooperative game", [J. Artif. Intell. Res. 63 (2018)](https://jair.org/index.php/jair/article/view/11270), after Theorem 10, on superadditive weighted voting games with n players: "We conjecture that the worst-case cost of stability is obtained for weighted voting games where all players have identical weights, i.e., that the lower bound of 2 - 2/(n+1) is tight."

**Counterexample.** Weights 2, 1, 1, 1 and quota 3. Two disjoint groups cannot both win (total weight 5 < 6). The payment (2/3, 1/3, 1/3, 1/3) is stable with total 5/3. It cannot be cheaper: 1/3 of each of the groups {big, small} plus 2/3 of the group of three small players covers every player exactly once, so q(N) >= 1/3 + 1/3 + 1/3 + 2/3 = 5/3. The claimed maximum for n = 4 is 8/5 < 5/3.
Another: weights 2, 2, 1, 1, 1 and quota 4 give 7/4, against a claimed 5/3 for n = 5.

The reason is simple: take a majority vote with more, equal voters and merge some of them. The proved bound (below 2) is not affected.

## Checks
`check.py`: exact, verifies the payments and the covering weights directly. `first_program.py` and `first_program_voting.py`: the finder's own exact programs, written separately.

## Status
Found by Claude Fable, checked by hand and with a second program by Claude Opus 5.6. No earlier counterexample found by 23 December 2026 (web searches, citing papers by title). A sentence of C. Bejan and J. C. Gomez (Int. J. Game Theory 38 (2009), 3-16), that the least core is not contained in any of their "tax-extensions", looks like an earlier disproof, but it is about smaller sets than the extended core. Not read: Y. Zick, M. Polukarov, N. R. Jennings, "Taxation and stability in cooperative games" (AAMAS 2013). The journal paper of 2018 no longer mentions the first conjecture, without saying why. **How much it matters:** little to modest. Not peer reviewed.
