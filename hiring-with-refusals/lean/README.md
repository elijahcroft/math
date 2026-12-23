# Hiring when people may refuse: the Lean proof (23 December 2026)

## In plain words
n people are interviewed one after the other in random order; we want the very best one. If the i-th best person gets an offer, he or she
refuses with probability q_i. Nobody can be called back. **Threshold rule r:** let the first r-1 people pass, then make an offer to everybody
who is the best so far, until one accepts. Lean has checked: if q_2 >= q_3 >= ... >= q_n, some threshold rule is at least as good as every
other plan, also plans that remember who refused, make offers to people who are not the best so far, or toss coins.

## What is proved (definitions and statements: Hiring/Statement.lean)
| Name | Statement |
|---|---|
| `main_theorem` | for all n >= 1 and all q_i in [0,1] with q_2 >= ... >= q_n (q_1 arbitrary, 1 included) there is r with 1 <= r <= n such that `success` of every policy <= `success` of threshold rule r |
| `coin_theorem` | the same r is also at least as good as every policy that may toss a coin (any probability) at every step |
| `success_is_probability` | `success` (average over all n! orders of a step-by-step recursion) is the probability of a win when the order is uniform and the persons decide independently: a sum over all orders and all refusal patterns; the weights sum to 1 |
| `notes_are_enough` | the notebook (relative rank of each applicant on arrival) determines every comparison between the applicants seen so far, so a policy really may use all that was observed |
| `Examples.classical_three` | n = 3, nobody refuses: success 1/2 for r = 2 and 1/3 for r = 1 (the classical values) |
| `Examples.one_applicant` | n = 1: success 1 - q_1 |
| `Examples.condition_needed` | n = 5, only the 4th best refuses, and always: a policy that uses the refusals wins in 53 of 120 orders, every threshold rule in at most 52. So some condition on q is needed |

A policy is any function (notebook, relative rank of the present applicant) -> offer or not. The notebook lists for every earlier applicant the
relative rank on arrival and whether he or she got an offer. The policy may depend on n and q, since it is chosen after them.

## Not covered
- Randomised plans whose coin tosses are linked across steps by a hidden number not written down (they are averages of plans without coins, so
  the theorem gives the bound for them at once, but that sentence is not in Lean).
- A formula for r, uniqueness of r, and the question whether the result is new.

## Where the Lean proof differs from the written one
The order of arrival is coded by the relative ranks r_0, r_1, ... (`Orders.lean`: this is one to one). A person with present rank i has rank
`skip r i` after an arrival of rank r. `B k m g` is the sum of g(final ranks) over all futures, m seen, k to come. The best person is taken out
first (`Main.lean`, `sum_cc`), as in the paper, where the first r-1 are a subset of the ranks 2..n.
- Steps 1 and 2 are those of the paper (`V_mono`, `D_step`).
- Step 3 is replaced by something shorter. **Comparison lemma** (`couple_B`, `couple_W`): c best ones and m others have been seen; g >= 0
  depends on the final ranks of the m others and falls when they get worse; u >= 0 depends on the c best ones. Then
  B_m(1) * W(g u) <= B_m(g) * W(u), where B_m is taken in a world with the m others only. Proof: induction on the number still to come. The next
  applicant either joins the block (c+1, m) or lands below it (c, m+1), and both sides add up in the same way. At the end the m others have
  the worst possible ranks i + c, and g there is at most its average (`B_ge`). No uniform subsets, no conditional law, no repeated coupling.
  With c = 1 and u = 1 - q(best so far) this gives the paper's inequality D_r(H) >= b(H) D_r(0).
No gap was found in the written proof.

## Files
Statement; Operators (B, W, V, comparison lemma); Optimal (Steps 1 to 3, threshold rule); Orders (permutations and relative ranks); Main;
Model (probability); Examples; Audit. notes.md: working notes.

## Check again
    powershell -ExecutionPolicy Bypass -File check.ps1
Lean 4.37.1 and the compiled Mathlib in %USERPROFILE%\lean\laplacian-energy (only read); one file at a time, cap 3000 MB, waits for 2.2 GB of free
memory and for other Lean programs; then forbidden words, axioms, and leanchecker on every file. Output of the last run from a clean copy:
check_output.txt.
