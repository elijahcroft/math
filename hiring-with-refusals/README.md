# Hiring when the best people often say no

**In plain words.** You interview n people one after the other in random order and want the very best one. After each interview you can only say how that person compares with the ones before. If you make an offer it may be refused, and the better a person is, the more often he or she refuses. Nobody can be called back. What is the best plan?

**Source.** M. Tamaki and K. Ohno, "On a generalization of the secretary problem with uncertain selection", Journal of the Operations Research Society of Japan 43 (2000), 219-243 ([open copy](https://www.jstage.jst.go.jp/article/jorsj/43/1/43_KJ00001201970/_article)). The i-th best person refuses with probability q_i. They conjecture (p. 220): if q_1 ≥ q_2 ≥ ... ≥ q_n, the best plan is a threshold rule, and call this "a challenging problem". They prove it when q_2 = ... = q_n, and when q_3 = ... = q_n.

**Result: true.** Let a certain number of people pass, then make an offer to everybody who is the best so far, until one accepts. The plan needs no other information, not even who has refused before. The condition is needed only from the second best on: q_2 ≥ q_3 ≥ ... ≥ q_n.

What makes it hard at first sight: every refusal tells you something, because good people refuse more often. The proof shows that this information never changes the decision.

## Proof
Notation: a *candidate* is an applicant who is the best so far; q_1 < 1.

**Theorem.** If q_2 >= q_3 >= ... >= q_n (q_1 < 1 arbitrary), a threshold rule is optimal.

**Notation.** H = set of relative ranks (among those seen) of the applicants who refused. theta_H = product of their q's (at their true ranks). V_r(H) = largest value, over policies from stage r+1 on, of E[theta_H * (product of q over later refusals) * 1{an offer reaches the best}]; this is the joint success probability divided by p_1 = 1-q_1. b_{r-1}(H) = E theta_H when the first r-1 are a uniform (r-1)-subset of ranks {2..n}. If the applicant at r is a candidate:
offer gives (r/n) b_{r-1}(H) + V_r({1} u (H+1)), pass gives V_r(H+1). Let D_r(H) be offer minus pass. An offer to a non-candidate only adds a factor q <= 1 under the same later policy, so it never helps.

**Step 1.** V_r({1,2}) <= V_r({1}) and V_r({2}) <= V_r({1}). Use the policy of the left side on the right side. The first inequality drops a factor <= 1. For the second: a success needs the best to be still to come, so all true ranks seen are >= 2, and there q is nonincreasing, so the refuser of relative rank 1 has the larger q.

**Step 2.** D_r(0) = r/n + V_r({1}) - V_r(0) is nondecreasing in r (0 = empty history). First V_r(0) >= V_{r+1}(0) (pass the next one). Next, from history {1} the next applicant is a candidate with probability 1/(r+1); by Step 1
V_r({1}) <= (1/(r+1)) [ ((r+1)/n) b_r({1}) + V_{r+1}({1}) ] + (r/(r+1)) V_{r+1}({1}) = b_r({1})/n + V_{r+1}({1}).
Hence D_{r+1}(0) - D_r(0) >= (1 - b_r({1}))/n >= 0. Also D_n(0) = 1. Let r* = min{r : D_r(0) >= 0}.

**Step 3.** For r >= r* and every H: D_r(H) >= b_{r-1}(H) D_r(0) >= 0. Backward induction; r = n: D_n(H) = b_{n-1}(H). Let r < n and let all candidates after r get offers. Then D_r(H) = (r/n) b_{r-1}(H) - G_r(H) with
n G_r(H) = sum_{k>r} E[ theta_H (1-q_X) prod q(records strictly between r and k) | best at k, candidate at r ], X = true rank of the candidate at r.
Given X = x, the first r-1 form a uniform (r-1)-subset of {x+1..n}, and this is conditionally independent of the later product, which depends only on where the ranks 2..x-1 stand. Coupling: from a uniform m-subset of {j..n} replace j, if present, by a random unused element of {j+1..n}; the result is a uniform m-subset of {j+1..n} and every order statistic has gone up. Repeat from j = 2 to x. As q is nonincreasing on {2..n}, E[theta_H | X=x] <= b_{r-1}(H) for every x. So G_r(H) <= b_{r-1}(H) G_r(0), which is the claim.

**Conclusion.** Before r* the history is empty and passing is strictly better; from r* on, offers to all candidates are optimal for every history. QED

## Checks
- **Checked by computer in full** ([lean](lean), Lean 4 with Mathlib): the theorem for every n and all refusal chances with q_2 >= ... >= q_n, against every plan, also plans that remember who refused, ask people who are not the best so far, or toss coins; and an example with n = 5 which shows that some condition is needed. A second AI model read the statements and repeated the whole check from a clean copy. The Lean proof replaces the third step by a shorter comparison.
- `check.py`: a second reader's own program, straight from the rules, in exact fractions, with offers allowed to anybody at any time. 12,336 cases with n ≤ 5 that satisfy the condition: the threshold rule is best in all. 2,819 cases that do not: it is beaten in 61, so some condition is needed.
- `programs`: the finder's programs. Every line of the proof in exact fractions for 38,789 cases with n ≤ 7; a second program from the definition (n ≤ 6); floating point up to n = 800; the numbers of the paper's Table 2 are reproduced.

Found and proved by one Claude Opus 5.6, read line by line by a second one, who found no error.

**Newness (23 December 2026).** Nothing earlier found: seven web searches, no citing paper listed by J-STAGE, nothing in the register of deposited papers or in two public lists of solved conjectures. "Nothing found" is not proof. Not peer reviewed.
