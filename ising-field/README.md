# A stronger pull does not always slow a system down

**In plain words.** Picture n people who each hold one of two opinions. At every step one random person thinks again: they are drawn towards what the others hold (strength J) and towards one side by an outside influence that is the same for everybody (strength H). A published theorem says that a stronger pull towards each other always makes the group settle more slowly. With an outside influence this is false, already for four people.

**Source.** V. Kargin, "Relaxation time is monotone in temperature in the mean-field Ising model", Statistics and Probability Letters 81 (2011) 1094-1097, [arXiv:1103.0327](https://arxiv.org/abs/1103.0327). Theorem 1: "Let G be a complete graph on n-vertices, let J_xy = J > 0 for all x, y in V, and let H_x = H for all x in V. Let λ₂ be the second-largest eigenvalue of the Glauber-Ising model. Then, it is true that λ₂ is increasing in J." (Read in the arXiv version 1 only; the printed version has not been read, and it must be before anything is said in public.)

**Counterexample.** n = 4 and exp(2H) = 55:

| exp(2J) | λ₂ |
|---|---|
| 1 | 0.750000 |
| 2 | 0.755357 |
| 3 | 0.754581 |
| 6 | 0.859183 |

From exp(2J) = 2 to 3 the second eigenvalue falls. Exact proof: at exp(2J) = 2 the chain has two eigenvalues above 0.755, at exp(2J) = 3 only one (counted in fractions).

**Where the proof breaks.** Page 5 uses "the symmetry of the model" to turn one eigenvector into another. Exchanging the two opinions turns H into -H, so this is right only for H = 0. **For H = 0 the theorem is not touched**, and the open question of Y. Peres about general graphs (Levin, Peres, Wilmer, Question 2) is about that case.

**Why it happens.** With an outside influence most people are on one side already. A little more pull then works like more outside influence and speeds single people up. Only much later does the slow escape from the all-wrong state take over.

**Also false, but published first by others:** the general conjecture as worded in the introduction (any graph, any fields). Yan Ru Pei, "Coupling monotonicity of the Glauber spectral gap fails in a uniform field", 9 December 2026, [DOI 10.5281/zenodo.24993927](https://doi.org/10.5281/zenodo.24993927), refutes it with three points in a row and the same field everywhere (abstract read, not the paper). Our example of the same kind: A path of three with exp(2H) = 20 at every point and exp(2J) = 100 on one edge: raising the other edge from 1 to 2 to 10 raises the gap 3(1-λ₂) from 0.16717 to 0.21953 to 0.32930.

**Bigger cases.** n = 10, exp(2H) = 6: the gap n(1-λ₂) rises from 0.8549 to 0.9197 when exp(2J) goes from 7/6 to 7/5 (exact, one program). At n = 40 the rise reaches 22 percent (rounded arithmetic only).

**Checks.** `check.py` (full chain on all states, fractions, written from the definition), and two programs of the finder in `second-programs/`, one of them on Kargin's own smaller chain.

**Newness (23 December 2026).** For Theorem 1 itself (complete graph, equal couplings) no earlier counterexample was found in web searches and in the register of deposited papers. The abstract of Pei's paper does not mention Theorem 1; the paper has not been read, and it must be before anything is said in public. Not peer reviewed.
