# Moving between habitats: when can migration not lower the total population?

**Question.** Animals live in n connected patches. In patch i the population grows logistically with rate r_i and carrying capacity K_i, and animals move from patch j to patch i at rate beta * g_ij:

x_i' = r_i x_i (1 - x_i/K_i) + beta * sum over j of (g_ij x_j - g_ji x_i).

The movement network is connected in both directions (irreducible). For every beta > 0 there is one positive equilibrium (known). Let X(beta) be its total. Compare X(beta) with K_1 + ... + K_n, the total without movement. Put a_i = r_i/K_i and u_i = 1/a_i.

**Conjecture** (Elbetch, Benzekri, Massart, Sari, arXiv:2103.13144v3, Conjecture 4.4). If u lies in the kernel of the movement matrix, then X(beta) >= K_1 + ... + K_n for every beta >= 0.

The condition says that movement alone would keep the numbers u_i in balance: for every i, the sum over j of g_ij u_j equals u_i times the sum over j of g_ji. The authors prove the conjecture when the flows balance pair by pair, and for two patches.

**Theorem.** The conjecture is true. For beta > 0 equality holds only if all r_i are equal.

*Proof.* Put y_i = x_i/u_i and F_ij = g_ij u_j for i != j. Divide the equilibrium equation of patch i by a_i x_i:

x_i - K_i = beta * sum over j of (F_ij y_j/y_i - F_ji).

Add up over i: X(beta) - (K_1 + ... + K_n) = beta * sum over i != j of F_ij (y_j/y_i - 1).

Since t - 1 >= ln t, the sum is at least the sum of F_ij (ln y_j - ln y_i). In this sum ln y_k has the factor (sum over i of F_ik) - (sum over j of F_kj), which is 0 by the condition. So X(beta) >= K_1 + ... + K_n.
Equality needs y_i = y_j whenever F_ij > 0, so all y_i equal one number c. Then the first formula gives x_i = K_i, so K_i = c/a_i and r_i = c for every i. QED

**The condition cannot be dropped.** Fix the a_i and the movement rates. If X(beta) >= K_1 + ... + K_n holds for all positive K and all beta, then u lies in the kernel.

*Proof.* At beta = 0 the equilibrium is x_i = K_i, so y_i = r_i, and the slope of X at beta = 0 is the sum of F_ij (r_j/r_i - 1). Choose K so that r_i = 1 + e h_i with small e. The slope is e times the sum over k of h_k ((sum over i of F_ik) - (sum over j of F_kj)),
plus terms of order e^2. If one bracket is not 0, some choice of h makes this negative, and then X(beta) is below the total capacity for small beta > 0. QED

## Status
- **Newness:** no proof or disproof found by 23 December 2026 (arXiv, HAL including the first author's thesis and later papers, titles of 158 citing works, web). The published version (Rev. Integr. 40, 2022) still states it as a conjecture. An anonymous 2026 manuscript on Zenodo about the same paper (10.5281/zenodo.23838087) treats another question, judging by its abstract: how often migration moves the total above or below capacity. Its full text was not read.
- **The inequality is classical.** That a balanced flow makes the sum of F_ij (y_j/y_i - 1) nonnegative is well known in matrix balancing (Eaves, Hoffman, Rothblum, Schneider 1985; see also arXiv:1704.02310, Section 4.2). New here is only that it settles the conjecture.
- **Checked:** `python check.py`, exact fractions. Found by an AI agent (Claude Fable), checked and extended by a second model (Claude Opus). Not peer reviewed.
