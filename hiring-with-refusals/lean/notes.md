# Working notes: hiring with refusals in Lean (23 December 2026)

Route used in Lean (shorter than the paper's Step 3, no uniform subsets, no conditional law):
- Work with sequences of relative ranks r_0, r_1, ... (r_t in 0..t). Rank i becomes skip r i. Final rank = composition of skips.
- Best person removed: success * n! = (1-q_1) * T, T = value where only the others arrive, reward = chance g(phi) of all refusals so far.
- B k m g = sum over all futures of g(final ranks), k to come, m seen. W = always offer to candidates. V = optimum over offers to candidates.
- Comparison lemma (couple_B, couple_W; replaces the coupling and the conditioning on X): block of c best ones seen, u >= 0 depends only on the
  block, g decreasing depends only on the m others. Then B_m(1) * W(g u) <= B_m(g) * W(u). Induction on the number still to come, the next applicant either lands
  in/above the block (c+1, m) or below it (c, m+1). Base: g at the worst possible final ranks <= average of g.
- With c = 1, u = 1 - q(best seen): offer - pass at history g >= g-average * D/number of futures >= 0. Step 2 as in the paper.

Status log:
- Statement, Operators (B, W, V, comparison lemma), Optimal (Steps 1-3 and the threshold rule): compile, no sorry.
- Orders (permutations <-> sequences of relative ranks, notebook is enough), Main (main_theorem, coin_theorem): compile, no sorry.
- Model (success = probability with independent refusals), Examples (3 applicants classical 1/2; n = 5 example without the condition: 53/120 > 52/120).
- Full check from the copy in clean/ (identical sources): all good, see check_output.txt. Finished.
