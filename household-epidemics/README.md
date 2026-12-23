# Two ways to measure how an epidemic spreads through households

**Setting.** In a household of size n one person, 0, is infected from outside. Every person i, if ever infected, contacts a random set L_i of the other members, who are then infected unless they already were. The sets L_i are independent, and their law does not change when we rename people.
(This is the standard households model; the infectious periods may have any distribution.) Generation k is the set of people at distance k from 0 along contacts, and m_k is its mean size. So m_0 = 1.
Every infected person also infects on average M people in other households, each the first case there.

- **R_0** is the root of g_0(x) = 1 with g_0(x) = M * sum over k >= 0 of m_k x^(k+1), written with x = 1/R.
- **R_2** replaces the true means by a simple guess with the same first generation and the same total: m_1, m_1 b, m_1 b^2, ... with b = T_2/T_1, where T_j = m_j + m_(j+1) + ... . So g_2(x) = M x (1 + m_1 x/(1 - bx)) for bx < 1.

With several household sizes, both functions are averaged over the sizes with the same weights, and b is the largest b(n).

**Conjecture** (Ball, Pellis, Trapman, Math. Biosci. 274 (2016), arXiv:1410.4469, Remark 1). R_0 >= R_2 in a growing epidemic and R_0 <= R_2 in a declining one, strictly if and only if some household has more than 2 members. The authors prove it up to size 3 (size 4 for constant infectious periods).

**Theorem.** The inequalities are true for all household sizes, all mixtures of sizes and all infectious periods. They are strict as soon as some size has m_2 > 0. (m_2 = 0 for a size above 2 means that an infected person contacts either nobody or the whole household. The authors set that case aside in Remark 2.)

## Proof

**Lemma** (the authors' condition (84)). m_1 T_(j+1) <= T_2 m_j for j >= 2.

*Proof.* Fix a person v other than 0 and let D be the generation of v (infinite if never infected). By symmetry m_k = (n-1) P(D = k). Let q = P(v is not in L_i), so m_1 = (n-1)(1-q), and let e = P(2 <= D < infinity) = T_2/(n-1).

Fix the generations 0 to j-1, with v not in them. Let A be generation j-1, a = |A| >= 1, and S the set of people not yet infected. The contact sets of the people in A and S are not used so far, so they are still independent with their usual law.

1. P(D = j) = 1 - q^a.
2. If j < D < infinity, a shortest path to v starts at some i in A and then runs through S, with at least one person between i and v. So for this i: nobody else in A contacts v, which has probability q^(a-1); and i reaches v through S but not directly. The second event depends only on
   the contact sets of i and of S without v, so it is independent of the first. Its probability is at most the chance that the distance from i to v in the whole household is finite and at least 2, which is e by symmetry. Adding up over i, P(j < D < infinity) <= a q^(a-1) e.
3. 1 - q^a = (1-q)(1 + q + ... + q^(a-1)) >= (1-q) a q^(a-1). So (1-q) P(j < D < infinity) <= e P(D = j).

This holds for every choice of the first generations, so it holds on average. Multiply by (n-1)^2. QED

In words: the chance to be infected in the very next generation, among those who are still going to be infected, is smallest at the start.

**Corollary.** T_(j+1) <= b T_j for j >= 2. *Proof.* m_1 T_(j+1) <= T_2 (T_j - T_(j+1)), and m_1 + T_2 = T_1. QED

**Proof of the theorem.** With m_k = T_k - T_(k+1) and T_2 = b T_1 one finds, for one household size and bx < 1,

g_0(x) - g_2(x) = M x^2 (1-x)/(1-bx) * sum over j >= 2 of (b T_j - T_(j+1)) x^(j-1).

By the corollary the sum is >= 0, and if m_2 > 0 it is positive, because the terms b T_j - T_(j+1) >= 0 cannot all vanish: T_j is 0 for j >= n. (T_2 >= m_2 > 0, so take the last j with T_j > 0.) The same sign holds for mixtures of sizes, with bx < 1 for the largest b.
So g_0 >= g_2 for x < 1 and g_0 <= g_2 for x > 1, and g_0(1) = g_2(1). Both functions increase in x.
- *Growing:* put x = 1/R_2 < 1. Then g_0(x) >= g_2(x) = 1, so the root of g_0 = 1 is at most x, that is R_0 >= R_2.
- *Declining:* put x = 1/R_2 > 1. Then g_0(x) <= 1, so R_0 <= R_2.

Strict inequality between the functions gives strict inequality between the roots. QED

## Status
- **Newness:** no proof or counterexample found by 23 December 2026 (arXiv, titles of 46 citing works, web, a 2026 paper by one of the authors). The journal version could not be opened, so its wording is not confirmed; the last arXiv version (December 2015) says that the authors "have yet to find a complete proof".
- **Checked:** `python check.py`, exact fractions: the lemma for households of up to 9 people with random infectious periods, against a second method that lists all contact graphs for 3 and 4 people. The agent's own exact checks go up to 40 people.
- **Two separate proofs.** Two AI agents (Claude Fable and Claude Opus) worked on this without seeing each other's work, and both proved it by different routes. The proof above is Fable's, the other one is in [second-proof.md](second-proof.md). Both were followed step by step by a further Claude Opus. The proof above needs less: the contacts of one person may depend on each other.
- Not peer reviewed. How much it matters: modest. It completes a chain of inequalities in a well-cited paper.
