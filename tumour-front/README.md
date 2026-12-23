# How fast does a tumour front move?

**In plain words.** In a model of C. Colson, F. Sanchez-Garduno, H. Byrne, P. Maini and T. Lorenzi (Proceedings of the Royal Society A 477 (2021) 20210593, [arXiv:2107.11106](https://arxiv.org/abs/2107.11106)) tumour cells (density N) grow, move and break down the surrounding tissue (density M). Far ahead of the front the tissue has density mbar; kappa says how fast cells break it down. The slowest possible front speed is at least 2 sqrt(1-mbar). The authors conjecture (Conjecture 3.17) that it is exactly this when kappa ≤ kappa* = (1-mbar)/mbar, and expect a higher speed for kappa > kappa*.

**Result.** The conjecture is true, and even for kappa up to (8/3) kappa*. So the expectation for larger kappa is false between kappa* and (8/3) kappa*. In words: the speed depends only on the tissue density ahead until the cells break down tissue about three times faster than the authors expected to matter.

**Theorem.** For 0 < kappa <= (8/3) kappa*(mbar) the minimal speed is exactly 2 sqrt(1-mbar). So Conjecture 3.17 holds with a factor 8/3 to spare, their Lemmas 3.18, 3.19 and Theorem 3.20 no longer depend on a conjecture, and the companion hypothesis fails for kappa* < kappa <= (8/3) kappa*. Also: the minimal speed never decreases when kappa grows.

**Proof.** Wave system n' = p, p' = -cp - (1-n)n(1-m), m' = (kappa/c)m(1-m)n. Let 0 < c < 2, m_c = 1 - c^2/4, kappa m_c <= (8/3)(1-m_c). Put q = -p/n > 0, s = 1-n: n' = -qn, q' = q^2 - cq + (1-n)(1-m), s' = qn.

*Lemma.* No orbit from (1,0,0) that stays admissible ends with m1 > m_c and q -> q+(m1) = (c + sqrt(c^2 - 4(1-m1)))/2.
1. While m >= m_c: at the end q > c/2 >= (c/2)s. Where q = (c/2)s, (q-(c/2)s)' = s[(1-m) - c^2/4 - (c^2/2)n] < 0. So going backwards q > (c/2)s holds down to the point y1 where m = m_c.
2. While m <= m_c: r = sqrt(1-m)/c >= 1/2, j = kappa m/(2c^2) <= 1/3, n0 = (2r-1)/(2r-j) in [0,1), G = q/c - rs, h = n - n0. At y1, G > 0 and h > 0. Where G = 0: G' = -c r s(2r-j)(n-n0). Where h = 0 and G >= 0: h' <= -c n r[(1-n0) - j dn0/dr] < 0, using 3j <= 2r. Going backwards, neither G nor h can be the first to vanish. So q > sqrt(1-m) (1-n) for all y <= y1.
3. As y -> -infinity, q/s -> (-c + sqrt(c^2+4))/2 < 1 (their Lemma 3.1), but step 2 gives a limit >= 1. Contradiction.

*Conclusion.* The alpha0 orbit ends at some m1 >= m_c (their Lemma 3.14). If m1 > m_c, then q tends to q- or q+. q+ is excluded; if q -> q- < c/2 the orbit enters {q < c/2, m > m_c}, which is open and forward invariant, so slightly smaller alpha work too, against alpha0 = inf. So m1 = m_c, and their Remark 3.16 gives all mbar >= m_c. c >= 2 is their Lemma 3.15.

*Monotone in kappa.* Compare two alpha0 orbits as functions of n, P = qn, P' = c - n(1-n)(1-m)/P. If kappa2 > kappa1 but end value 2 < end value 1, then P2 < P1 and m2 < m1 persist and P1 - P2 is positive and nondecreasing, against P1(1) = P2(1) = 0.

(q+ and q- are the two limits (c ± sqrt(c² - 4(1-m1)))/2; alpha0(c) is the smallest shooting parameter whose orbit stays admissible, as in the paper. Lemma and remark numbers refer to the paper.)

**Checks.** `tum_alg.py`: 200,000 random cases of the algebra in exact fractions. `tum1.py`, `tum2.js`, `tum3.py` (floating point, three methods): the true threshold is 17.07, 6.19, 3.94, 3.27, 3.05 times kappa* for mbar = 0.1, 0.25, 0.5, 0.75, 0.9, always above 8/3.

Proof by one Claude Opus 5.6. Another Claude Opus 5.6 followed the lemma (steps 1 to 3) line by line; the conclusion, which uses lemmas of the paper, is with a referee now, and so is a newness check. Not peer reviewed.
