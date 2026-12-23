# Which species tree allows the most gene histories?

**In plain words.** Genes are copied and lost while species split. For a fixed tree of k species and n genes found today, one can count all histories that explain them. The count depends on the shape of the tree. C. Chauve, Y. Ponty and M. Wallner (Journal of Mathematical Biology 80 (2020), [arXiv:1905.04971](https://arxiv.org/abs/1905.04971), Conjecture 4.5) conjectured from experiments that the most lopsided tree ("caterpillar") allows the most histories and the most even tree the fewest, for n large enough, and that the growth rate rises faster than linearly in k for the caterpillar and linearly for the even tree.

> **Not new.** Ali Romman proved the same theorem first ([page of 27 November 2026](https://aliromman.com/math/chauve-history-growth), with a Lean proof, [DOI 10.5281/zenodo.25175551](https://doi.org/10.5281/zenodo.25175551)). Scott Schubr (editions from 10 December 2026, [archive](https://research.luminaryoddities.org/caterpillar-balanced-species-trees-duplication-loss-histories/v/3)) and Zixuan He (12 December 2026, [DOI 10.5281/zenodo.25123381](https://doi.org/10.5281/zenodo.25123381)) followed, by their abstracts with the same logarithm argument as below and with the exact growth constants. Our work was done on 23 December 2026 without knowing theirs, and adds nothing to it as far as we can see.

**Result: true, and for every n ≥ 2, not only for large n.** Only these two shapes reach the extremes (for k ≥ 4, where there is a choice). The growth rate is of order k² for the caterpillar and of order k for the even tree. ("Even" means: split k into halves, rounded down and up, again and again. The paper defines this only for powers of 2.)

## Proof
Let H be the generating function of the histories for a tree S (z marks a gene). The paper's equation (15): H = z + H² at a leaf, H = H_l H_r + H_l + H_r + H² at an inner node with subtrees l and r. Let B(w) = w + B(w)², so 1+H = 1 + B((1+H_l)(1+H_r) - 1). For power series write x ≤ y if this holds for every coefficient.

1. Put a = log(1+H). Then a = φ(a_l + a_r) with φ(s) = log(1 + B(e^s - 1)), and a = c := log(1+B(z)) at a leaf.
2. All coefficients of φ are nonnegative, because the derivative of log(1+B(u)) is 1/((1-2B)(1+B)) = 1/(1-B-2B²), and φ(s) = s + s² + 2s³ + ... Hence, for series x, d ≥ 0, the difference φ(x+d) - φ(x) grows with x and with d and is at least d. (*)
3. Caterpillar: M_1 = c, M_(k+1) = φ(M_k + c). By (*) the steps M_(k+1) - M_k never decrease. So M_i + M_j ≤ M_(i+j-1) + M_1.
4. Even tree: m_1 = c, m_k = φ(m_⌊k/2⌋ + m_⌈k/2⌉). Let d_k = m_(k+1) - m_k. The step d_(2j) comes from adding d_j to 2m_j, the step d_(2j+1) from adding d_j to m_j + m_(j+1), and d_(2j+2) from adding d_(j+1) to 2m_(j+1). By (*) and induction the steps never decrease. So m_i + m_j ≥ m_⌊k/2⌋ + m_⌈k/2⌉ for i + j = k.
5. Induction on k: if S has subtrees with i and j leaves, φ(m_i + m_j) ≤ a_S ≤ φ(M_i + M_j), and by 3 and 4 m_k ≤ a_S ≤ M_k. Taking exponentials keeps the order, so the numbers of histories are ordered for every n.
6. Only these shapes: the coefficient of z² in a_S is k/2 plus the sum, over all inner nodes, of (number of leaves below)². The same induction with strictly growing steps shows that only the caterpillar has the largest and only the even tree the smallest sum. A strict gap at z² gives a strict gap in H for every n ≥ 2, since the coefficient of z is k > 0.
7. Growth: for k ≥ 2, H becomes singular at the z = ρ where a_l + a_r = Λ := ln(5/4) at the root, and the growth rate is 1/ρ. On [0, Λ] one has s + s² ≤ φ(s) ≤ s + Ks² with K = 3.6616.
   - Even tree, below: φ(s) ≥ s and c ≥ z give kρ ≤ Λ, so 1/ρ ≥ 4.48 k (for every tree with k ≥ 2).
   - Even tree, above: for k = 2^h, going down one level turns a value b into at least (b/2)(1 - Kb), so c(ρ) ≥ Λ 2^-h ∏(1 - KΛ2^-i) ≥ 0.38 Λ/k and 1/ρ ≤ 19.1 k. For other k compare with the next power of 2: 1/ρ ≤ 38.2 k.
   - Caterpillar, below: y_j = M_j + c satisfies y_(j+1) ≥ y_j + y_j² + c, so arctan(y_j/√c) grows by at least √c/(2(1+Λ)²) in each step but stays below π/2. This gives 1/ρ ≥ (k-2)²/22.1.
   - Caterpillar, above: Y(t) = √(c/K) tan(√(cK)(t+1)) solves Y' = KY² + c and is convex, so y_j ≤ Y(j) as long as Y(j) ≤ Λ. This gives 1/ρ < 9.63 k².

   Numerically 1/ρ ≈ (4/π²) k² for the caterpillar and about 5.57 k for the even tree; these limits are not proved. QED

**Checks.** `check.py` counts histories directly for all shapes up to k = 10 and n = 12 with whole numbers: no violation, and no ties except the two extreme shapes. `dl_proof.py` tests the steps in exact fractions; `dl_growth.js` reproduces the growth rates in the paper's Table 2.

`trees_exact.py` and `trees_growth.py` are the referee's programs (849 shapes up to k = 12, and all bounds in step 7).

Proof by one Claude Opus 5.6, read step by step by another, who wrote `check.py`. A Claude Fable 5.2 as referee found it correct, and supplied the upper bound for the caterpillar and the constants in step 7. Not peer reviewed.
