# How fast does a tumour front move?

**In plain words.** In a model of C. Colson, F. Sanchez-Garduno, H. Byrne, P. Maini and T. Lorenzi (Proceedings of the Royal Society A 477 (2021) 20210593, [arXiv:2107.11106](https://arxiv.org/abs/2107.11106)) tumour cells (density N) grow, move and break down the surrounding tissue (density M). Far ahead of the front the tissue has density mbar; kappa says how fast cells break it down. The slowest possible front speed is at least 2 sqrt(1-mbar). The authors conjecture (Conjecture 3.17) that it is exactly this when kappa ≤ kappa* = (1-mbar)/mbar, and expect a higher speed for kappa > kappa*.

**Result.** The conjecture is true, and even for kappa up to (8/3) kappa*. So the expectation for larger kappa is false between kappa* and (8/3) kappa*. In words: the speed depends only on the tissue density ahead until the cells break down tissue about three times faster than the authors expected to matter.

**Theorem.** For 0 < kappa ≤ (8/3) kappa* the conjecture's statement holds: for every speed c ≥ 2 sqrt(1-mbar) there is exactly one front with tissue density mbar ahead, and none for smaller c. For every kappa the smallest possible speed never decreases when kappa grows.

**Idea.** Follow the front backwards from its tip and watch two quantities, the steepness -n'/n compared with sqrt(1-m) (1-n), and n compared with a moving threshold. If the front were faster than claimed, neither could ever change sign, and this contradicts how the front starts. The complete proof is in [proof.md](proof.md). It uses lemmas of the paper, listed there; several of them are proved in the paper by reference to earlier work and were not derived again.

8/3 is what this argument gives, not the true limit. Numerically the speed starts to rise at 17.07, 6.19, 3.94, 3.27, 3.05 times kappa* for mbar = 0.1, 0.25, 0.5, 0.75, 0.9.

**Checks.** The referee (Claude Fable 5.2) found the key lemma right and three gaps in the first version of the conclusion (the limit m = 1, the convergence of the steepness, and a remark used without proof); all three are closed in proof.md. `tumour_exact.py`: 300,000 random cases of the algebra in exact fractions; `tum_alg.py`: 200,000 more by the finder. `tumour_shoot.py`, `tum1.py`, `tum2.js`, `tum3.py`: four numerical methods that agree on the thresholds.

**Newness:** being checked. Not peer reviewed.
