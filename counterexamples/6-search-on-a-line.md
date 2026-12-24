# 6. Searching a line: when should you turn round early?

**The question.** Something is lost on a line, and you know how likely each place is. You start in the middle. Should you go to one end first and then to the other, or turn round early?

**What was believed.** S. Alpern and T. Lidbetter (2020) published a theorem: never turning early is best **if and only if** the chances are "forward biased", a condition tested on each side separately.

**What breaks it.** Both sides have length 1:

| side | distance | chance |
|---|---|---|
| right | 1/2 | 11/20 |
| right | 1 | 7/60 |
| left | 9/20 | 3/10 |
| left | 1 | 1/30 |

These chances are forward biased, so the theorem says not to turn early. That takes **736/600** on average. But going to 1/2 on the right, then to 9/20 on the left, then to the right end, then to the left end takes only **727/600**.

**The repair.** We also have the correct condition. Call side 1 the one with more chance per length, b₁ its length, and F₁(x), F₂(y) the chances of finding the object within those distances. Not turning early is best exactly when

(x + y)(1 − F₁(x)) ≥ (b₁ + y) F₂(y) for all 0 ≤ x < b₁ and all 0 < y up to the end of side 2.

**See it yourself.** `python check_6_search_on_a_line.py` (under a second, exact fractions). It tries every possible order.

**Why it matters.** This is a printed theorem, not a conjecture, so others may rely on it. Only one direction fails: if not turning early is best, the chances are indeed forward biased. The paper's result for evenly balanced networks and its examples hold as far as we looked.

**How sure are we?**
- **Checked completely by computer** in the proof language Lean 4: the counterexample, the correct condition, and the direction that holds (for finitely many places).
- Also short proofs on paper.
- Earlier correction: none found. An older condition by O. Kella (1993) is, by its abstract, only a sufficient one; that paper has not been read. The authors were written to on 23 December 2026.
- Not peer reviewed.

**Paper.** PDF with the full proof, and all programs: [doi.org/10.5281/zenodo.25587688](https://doi.org/10.5281/zenodo.25587688)

**Source.** S. Alpern, T. Lidbetter, "Search and delivery man problems: When are depth-first paths optimal?", *European Journal of Operational Research* 285 (2020), 965-976, Theorem 7 ([arXiv:1910.13178](https://arxiv.org/abs/1910.13178)). **Full details:** [search-without-turning](../search-without-turning)
