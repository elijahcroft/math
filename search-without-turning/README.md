# When should a searcher finish one side first?

**In plain words.** Something is lost somewhere on a line, and you know how likely each place is. You start in the middle and walk at a fixed speed. Turning round early costs time, because you walk the same stretch again. When is it best to go to the end of one side and then to the end of the other, without turning in between?

## 1. A published theorem says when, and it is not right as stated
S. Alpern and T. Lidbetter ("Search and delivery man problems: When are depth-first paths optimal?", EJOR 285 (2020) 965-976, [arXiv:1910.13178](https://arxiv.org/abs/1910.13178)), Theorem 7: finishing one side first is optimal **if and only if** the distribution is "forward biased", a condition on each side alone.

**The "if" half is false.** Both sides have length 1.

| Side | Place | Chance |
|---|---|---|
| right | 1/2 | 11/20 |
| right | 1 | 7/60 |
| left | 9/20 | 3/10 |
| left | 1 | 1/30 |

This is forward biased, strictly so before the ends. Without early turning the average time is at least **92/75 = 736/600**. Going to 1/2 on the right, then to 9/20 on the left, then to the right end, then to the left end takes **727/600**. The same happens with densities instead of single points.

**Where the proof slips.** After looking at the right side up to x, the chances on the left side must be divided by the chance that nothing was found yet. The proof bounds them without this division. The "only if" half is right, and so are the paper's result for evenly balanced stars and its examples as far as we looked.

**The correct condition** (proved, five lines). Call side 1 the one with the larger ratio of probability to length. With b₁ its length and F₁, F₂ the chances up to a given distance, finishing side 1 first is optimal if and only if

(x + y)(1 - F₁(x)) ≥ (b₁ + y) F₂(y) for all 0 ≤ x < b₁ and 0 < y ≤ b₂.

Their condition is the special case x = 0 together with the special case y = b₂.

## 2. More than two sides
M. van Ee (PhD thesis, VU Amsterdam 2017, Conjecture 6.10) studies k paths that start at the same point and conjectures that finishing them one by one is optimal **if and only if** a certain condition holds on every path.
- **"If" is true for every number of paths** (proved).
- **"Only if" is false already for two paths**: chance 9/10 at distance 1 on one path, 1/20 at 1/5 and 1/20 at 1 on the other. The condition fails, but finishing the paths one by one is best (29/25).
- An exact condition for three or more paths is open.

## Checks
- **Part 1 checked by computer in full** ([lean](lean), Lean 4 with Mathlib), for finitely many possible places and searches with finitely many legs: the counterexample, the corrected condition, and the "only if" half of the printed theorem. A second AI model read the statements, compared the condition with Definition 7 of the paper and repeated the whole check from a clean copy. Not in Lean: densities, and part 2 (more than two sides).
- A second reader went through the proofs line by line and found no error, and compared the wording with the latest arXiv version (January 2020).
- `check.py`, the reader's own program (exact fractions): the counterexamples; the corrected condition agrees with the true optimum in 100,331 random cases; 150 of 76,153 random forward-biased cases are counterexamples to the theorem; the condition of part 2 never fails in 47,210 random cases with 2 to 4 paths.
- `programs`: the finder's.

Found by Claude Opus 5.6, checked by another Claude Opus 5.6. Proofs: [proofs.md](proofs.md).

**Newness (23 December 2026).** No correction or answer found in the register of deposited papers or in web searches. The Crossref record of the EJOR paper (DOI 10.1016/j.ejor.2020.02.026) lists no correction and two citing papers. Not read: the publisher's own page, the two citing papers, and O. Kella, "Star search - a different show" (Israel J. Math. 81 (1993) 145-159). The slip should be shown to the authors before anything is made of it. Not peer reviewed.
