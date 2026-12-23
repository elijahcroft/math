# The caterpillar is the extreme family tree

**In plain words.** To judge how well a branch of a family tree of species is supported, biologists compare it with trees computed from resampled data, and need to know what pure chance would give. M. Dávila Felipe and co-authors conjecture that among all trees with n species the "caterpillar" (a tree like a comb) gives chance the best score. Then one exact table for caterpillars would be a safe yardstick for all trees. **This is true for every even n**, and in a stronger form. Odd n is open.

**Source.** M. Dávila Felipe, J.-B. Domelevo Entfellner, F. Lemoine, J. Truszkowski, O. Gascuel, "Distribution and asymptotic behavior of the phylogenetic transfer distance", Journal of Mathematical Biology 2019, [doi 10.1007/s00285-019-01365-0](https://doi.org/10.1007/s00285-019-01365-0), Discussion, second conjecture: with p = ⌊n/2⌋ the expected transfer support is highest for caterpillar trees.

**Setting.** Split the n species at random into p and n-p. For an edge of the tree let H be the number of species in which this split and the split of the edge differ, and φ the smallest value of min(H, n-H) over all edges. The transfer support is 1 - φ/(p-1).

**Theorem.** Let n be even and p = n/2. For every threshold t, the chance that the transfer support is at least t is largest for the caterpillar. In particular its mean is largest.

**Proof.** Give the p chosen species the value -1 and the others +1; the total is 0. For an edge with the species E on one side let S(E) be the sum over E. Then H = n/2 + S(E), so n/2 - φ is the largest |S(E)|. So we must show: for every d ≥ 1 the number of balanced colourings with all |S(E)| ≤ d is smallest for the caterpillar.

Root the tree. For a clade T let f_T(x) count its colourings with sum x and all sums inside it in [-d, d]. Then f_T is the convolution of the functions of its two parts, cut to [-d, d]. For a caterpillar with m species f = W_m, where W_m(x) is the number of ±1 walks of m steps from 0 to x that stay in [-d, d].

*Lemma.* (W_a * W_b)(x) ≥ W_{a+b}(x) for |x| ≤ d.
Let h = 2(d+1), N_b(z) the number of free walks of b steps from 0 to z, and Θ(z) the sum of N_b(z + 2hj) over all whole numbers j; Θ is even with period 2h. By reflection the number of walks from y to x in the strip is p_b(y,x) = Θ(x-y) - Θ(x+y-h). With P(z) = Θ(z) - Θ(z-h) this gives p_b(y,x) + p_b(-y,x) = P(x-y) + P(x+y). For |z| ≤ d we have P(z) = W_b(z). For d < |z| ≤ 2d we have P(z) = -P(h-|z|) ≤ 0, while W_b(z) = 0. So W_b(x-y) + W_b(x+y) ≥ p_b(y,x) + p_b(-y,x). Multiply by W_a(y)/2, which is even in y, and add over all y in [-d, d]: the left side is (W_a * W_b)(x), the right side is W_{a+b}(x).

By induction over the clades f_T ≥ W_m for every clade with m species, and at the root f_T(0) ≥ W_n(0). QED

**Odd n: open.** The statement for every threshold is false there (for n = 7 already), but the claim about the mean held for all trees with up to 13 species. The first conjecture of the paper (that p = ⌊n/2⌋ is the worst split size) is also open; no failure for n = 5 to 12.

**Checks.** `check.py` (separate program, exact counts): all tree shapes with 5 to 11 species. The finder's programs in `second-programs/` cover up to 13 and test the lemma in 4,225 cases. The proof was read line by line by a second reader (the same model family).

**Newness.** Nothing found in the register of deposited papers (searched by subject, not yet by the authors' names), in one web search, or among two citing papers (titles only). Not peer reviewed.
