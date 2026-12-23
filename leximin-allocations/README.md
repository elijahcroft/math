# A fair lottery for shared classrooms always hands out more than half of what is possible

**In plain words.** Charter schools ask for classrooms in public school buildings. Each school needs a certain number of rooms in one building and names the buildings it would accept. A fair way to decide is the *leximin* lottery: make the chance of the unluckiest school as large as possible, then the chance of the second unluckiest, and so on. Fairness costs something, because sometimes many rooms stay empty. How much can be lost? The inventors of the method proved that on average at least a quarter of the best possible number of rooms is handed out, and conjectured one half after testing millions of random cases. The half is right, and here is a proof of less than a page.

**Source.** D. Kurokawa, A. D. Procaccia, N. Shah, "Leximin allocations in the real world", EC 2015 and ACM Trans. Econ. Comput. 6 (2018), [Conjecture 13](https://www.cs.toronto.edu/~nisarg/papers/leximin.pdf); also N. Shah's thesis (Carnegie Mellon 2016), Conjecture 3.1: "The expected number of units allocated by the leximin mechanism 2-approximates the maximum number of units that can be allocated simultaneously by any non-wasteful allocation (in the worst case over instances)." Theorem 14 there gives the factor 4.

**Model.** Agent i has a demand d_i (a positive whole number) and a set F_i of acceptable facilities; facility f has capacity c_f. An allocation puts each agent at one acceptable facility or nowhere, with total demand at most c_f at f. A lottery over allocations gives agent i a probability u_i of being served. Leximin takes a lottery whose sorted vector of the u_i is lexicographically largest. Agents that fit nowhere are left out.

**Theorem.** Let E be the expected number of units that leximin allocates and D >= 1 the largest number any allocation can allocate. Then **E >= (D+1)/2**, so E > D/2. With real demands the same proof gives E > D/2.

## Proof
Call a set S of agents *feasible* if all of S can be housed at once at acceptable facilities. Subsets of feasible sets are feasible. Let leximin serve the set S_k with probability p_k > 0 (k = 1..T), and let u_i be the probability that i is served. Then E = sum_i d_i u_i. Let

  P = { i : u_i <= 1/2 },  R = { i : u_i > 1/2 }.

**Step 1.** For every k:
(a) if i is not in S_k, then S_k + i is infeasible;
(b) if i is in P but not in S_k, then (S_k ∩ P) + i is infeasible.

*Proof.* (b) If it were feasible, move a small probability δ from S_k to (S_k ∩ P) + i. Agent i rises to u_i + δ, the other agents of P keep their values, agents of R lose at most δ and, for δ small, stay above 1/2 >= u_i. So the agents with value <= u_i are the same as before with the same values, except that i has left them upwards. The sorted vector is lexicographically larger: contradiction. (a) Same, with S_k + i; nobody loses.

**Step 2 (re-housing).** Fix an allocation A with D units. Call A_i the home of an agent i served by A. For a facility f let Z(f) be the agents of P with home f, and D_f = d(Z(f)) <= c_f. For each k choose, among all ways of housing the set S_k ∩ P, one (called L_k) with the largest number of agents at home. Let o_k(f) be the number of units used at f in L_k. Then
(i) if i in P is not in S_k and accepts f, then o_k(f) > c_f - d_i (otherwise i could be added, against 1(b));
(ii) if z in Z(f) is not at f in L_k, then o_k(f) > c_f - d_z. If z is not served this is (i). If z is served elsewhere and there were room at f, moving z home would give a housing of the same set with more agents at home.
The served sets do not change, so sum_f sum_k p_k o_k(f) = sum_{i in P} d_i u_i.

**Step 3 (one facility).** If Z(f) is not empty, then sum_k p_k o_k(f) >= (D_f + 1)/2.

*Proof.* Let x = min_k o_k(f), attained at k0. If x >= D_f we are done (D_f >= 1). Otherwise x < D_f, so some z in Z(f) is not at f in L_k0, and by (ii) x >= c_f - d_z + 1 >= 1. So some agent i of P is at f in L_k0, and d_i <= x. If x >= (c_f+1)/2 the average is at least (c_f+1)/2 >= (D_f+1)/2. If x < (c_f+1)/2: agent i is unserved with probability q = 1 - u_i >= 1/2, and then o_k(f) >= c_f - d_i + 1 >= c_f + 1 - x by (i). Otherwise o_k(f) >= x. So the average is at least x + q(c_f + 1 - 2x) >= (c_f+1)/2 >= (D_f+1)/2.

**Step 4 (sum).** Let A also denote the set of agents that the allocation A serves.
*Case 1: A contains an agent of P.* Step 3 summed over the facilities with Z(f) nonempty gives sum_{P} d_i u_i >= (d(A∩P) + 1)/2. Also sum_{R} d_i u_i >= d(A∩R)/2. Add: E >= (D+1)/2.
*Case 2: A lies in R.* Take any z in A. If z is not in S_k, then S_k is not inside A (else S_k + z, a subset of A, would be feasible, against 1(a)), so S_k serves at least one unit outside A. Hence
E >= sum_{A} d_i u_i + (1 - u_z) >= D/2 + d_z(u_z - 1/2) + 1 - u_z >= D/2 + 1/2, as d_z >= 1. ∎

*Real demands.* Step 3 with strict inequalities in place of "+1" gives average > D_f/2 when Z(f) is nonempty; in Case 2 already sum_A d_i u_i > D/2. So E > D/2.

## Remarks
- **Best possible.** That the factor 2 cannot be improved was noted by the authors. (D+1)/2 cannot be improved for any odd D = 2h-1: one facility of capacity 2h-1, one agent demanding 2h-1 and K agents demanding h give E = (Kh + 2h - 1)/(K+1), which tends to h.
- **Where the factor 4 came from.** The authors count the units of agents that are served away from "home" a second time. Two changes remove this: agents served more than half of the time pay for themselves, and every served set can be re-housed with as many agents at home as possible.
- **What is used of leximin:** only 1(a) and 1(b). Every lottery with these two properties satisfies the bound.
- **Not proved:** E >= (D+m)/2 with m the number of facilities that the best allocation uses. It held in all random tests.

## Checks
`check.py`: exact fractions; leximin level by level, each level certified by dual weights; the theorem and the steps 1(b), 2(ii) and 3 are tested on about 16,500 random instances (up to 6 agents, 3 facilities, capacity 20), no failure. Two controls (a false bound, a wrong cut-off) are caught. `sharp.py`: the sharpness example.

## Status
- **Two proofs:** Claude Fable proved E >= D/2 separately, with the same two ideas and a slightly simpler argument for one facility: [second-proof](second-proof).
- **Proof above:** by Claude Opus 5.6. Another Claude Opus 5.6 followed it step by step and compared the model and the wording with the thesis; no gap found.
- **Lean 4:** the conjecture, the stronger bound (D+1)/2, its sharpness, and existence and uniqueness of leximin are checked by Lean ([lean](lean)). The full check was rerun from a clean copy: no gaps, only the three standard axioms. The definitions are in `lean/Leximin/Statement.lean`. Only whole-number demands are covered there.
- **What was known:** the case of **one facility** is already published twice, inside the authors' own proof of Theorem 14 and in T. Arbiv, Y. Aumann, "Fair and Truthful Giveaway Lotteries", AAAI 2022 (Claim 3), who also show that 1/2 cannot be improved. They name several event days, on which groups can or cannot come, as future work; that is the case of several facilities, which is proved here.
- **Newness:** no proof or disproof for several facilities found by 23 December 2026. Of the papers citing the EC and the journal version 18 titles each were read; the publisher seems to list 28, so that check is incomplete.
- Not peer reviewed.
