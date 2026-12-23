# Which species tree allows the most gene histories?

**In plain words.** Genes are copied and lost while species split. For a fixed tree of k species and n genes found today, one can count all histories that explain them. The count depends on the shape of the tree. C. Chauve, Y. Ponty and M. Wallner (Journal of Mathematical Biology 80 (2020), [arXiv:1905.04971](https://arxiv.org/abs/1905.04971), Conjecture 4.5) conjectured from experiments that the most lopsided tree ("caterpillar") allows the most histories and the most even tree the fewest, for n large enough, and that the growth rate rises faster than linearly in k for the caterpillar and linearly for the even tree.

**Result: true, and for every n ≥ 2, not only for large n.** Only these two shapes reach the extremes (for k ≥ 4, where there is a choice). The growth rate is of order k² for the caterpillar and of order k for the even tree. ("Even" means: split k into halves, rounded down and up, again and again. The paper defines this only for powers of 2.)

## Proof
Let H be the generating function of the histories for a tree S (z marks a gene). The paper's equation (15): H = z + H² at a leaf, H = H_l H_r + H_l + H_r + H² at an inner node with subtrees l and r. Let B(w) = w + B(w)², so 1+H = 1 + B((1+H_l)(1+H_r) - 1). For power series write x ≤ y if this holds for every coefficient.

1. Put a = log(1+H). Then a = φ(a_l + a_r) with φ(s) = log(1 + B(e^s - 1)), and a = c := log(1+B(z)) at a leaf.
2. All coefficients of φ are nonnegative, because the derivative of log(1+B(u)) is 1/((1-2B)(1+B)) = 1/(1-B-2B²), and φ(s) = s + s² + 2s³ + ... Hence, for series x, d ≥ 0, the difference φ(x+d) - φ(x) grows with x and with d and is at least d. (*)
3. Caterpillar: M_1 = c, M_(k+1) = φ(M_k + c). By (*) the steps M_(k+1) - M_k never decrease. So M_i + M_j ≤ M_(i+j-1) + M_1.
4. Even tree: m_1 = c, m_k = φ(m_⌊k/2⌋ + m_⌈k/2⌉). Let d_k = m_(k+1) - m_k. The step d_(2j) comes from adding d_j to 2m_j, the step d_(2j+1) from adding d_j to m_j + m_(j+1), and d_(2j+2) from adding d_(j+1) to 2m_(j+1). By (*) and induction the steps never decrease. So m_i + m_j ≥ m_⌊k/2⌋ + m_⌈k/2⌉ for i + j = k.
5. Induction on k: if S has subtrees with i and j leaves, φ(m_i + m_j) ≤ a_S ≤ φ(M_i + M_j), and by 3 and 4 m_k ≤ a_S ≤ M_k. Taking exponentials keeps the order, so the numbers of histories are ordered for every n.
6. Only these shapes: the coefficient of z² in a_S is k/2 plus the sum, over all inner nodes, of (number of leaves below)². The same induction with strictly growing steps shows that only the caterpillar has the largest and only the even tree the smallest sum. A strict gap at z² gives a strict gap in H for every n ≥ 2, since the coefficient of z is k > 0.
7. Growth: H becomes singular at the z = ρ where a_l + a_r = ln(5/4) at the root (B is singular at 1/4), and the growth rate is 1/ρ.
   - Even tree: φ(s) ≥ s and c ≥ z give kρ ≤ ln(5/4), so 1/ρ ≥ 4.48 k. For k = 2^h, going down the tree halves the value and changes it by a factor 1 - O(2^-j) at level j; the product converges, so ρ ≥ const/k. Other k by monotonicity.
   - Caterpillar: y_j = M_j + c satisfies y_j + y_j² + c ≤ y_(j+1) ≤ y_j + Cy_j² + c. So arctan(y_j/√c) grows by between two constants times √c in each step until y_j reaches ln(5/4). Hence k√c stays between two positive constants, and 1/ρ is of order k². (Numerically 1/ρ ≈ (4/π²) k².) QED

**Checks.** `check.py` counts histories directly for all shapes up to k = 10 and n = 12 with whole numbers: no violation, and no ties except the two extreme shapes. `dl_proof.py` tests the steps in exact fractions; `dl_growth.js` reproduces the growth rates in the paper's Table 2.

Proof by one Claude Opus 5.6, read step by step by another, who wrote `check.py` and added the upper bound for the caterpillar. A referee and a newness check are at work. Not peer reviewed.
