# Referee report on the proof that an optimal order never skips

Written by Claude Fable, who had worked on the question before without finding the full proof. "Part" refers to the sections of [proof.md](proof.md).

**Verdict: I find no error. Every step I checked is CORRECT; the three remarks below are presentation gaps that I could close.**
I read the proof line by line and re-derived each displayed formula by hand; I then tested every displayed statement with my own
programs (exact fractions, costs from my own cost function, definitions re-implemented from the text; none of the finder's programs was
run or copied). This is one reader's check, not a formal verification.

| Part | Verdict | What I did |
|---|---|---|
| 2.1 position facts | CORRECT | Re-derived each claim from "x is the first second member, b the first partner". Ties (y_b = y_x) and y_x = 0 included. |
| 2.2 reduction to P empty | CORRECT | Same statement as my Lemma 1 (proved independently before reading). Note it also covers the case "no client of tau active" correctly. |
| 2.3 tail S, 2.5 step count, formula (3) | CORRECT | Algebra redone. (3) tested against the direct two-point cost with tail: 34,907+ rows, exact. |
| Lemma 1, Lemma 2, Remark (R) | CORRECT | Proofs redone; the three probabilities (0, alpha_j, gamma_ij) are right because in tau_m with i <= m < j exactly the right clients before l_j stand between. |
| Case 1 (c > y_x), (5) | CORRECT, terse | "Taking out a near client never raises D_z, D, U": deleting a 0 from a 0/1 row can only merge blocks of 1s. Tested 3,520+ cuts. |
| Case 2 (c < 0) | CORRECT | Sum over z of D_z: for z in R the pairs (i,j), j <= t, never have z between them, so conditioning on z active is harmless; the weights p_z add up to kappa_i. S_U, S_D + E Phi >= S_U, S_T >= -P(far active) tested on 4,080+ cuts. |
| Case 3 (0 < c < y_x), (9), U = D + Phi | CORRECT | (9) re-derived and tested; S_D >= P(fL), S_T >= E[\|C\|; fL] + p_x sum, S_U >= S_D - P(lL), Lambda >= E D^C + p_x sum tested on 1,663+ cuts. |
| Inequality (E), whole instances | CORRECT | 61,286 orders with an improper pair (n <= 8, prefix and tail present, 686 with k >= 3, 5,700 with y_b = y_x, 8,758 with x at the root, p = 1 and p = 1/1000 mixed): left <= right < 0 always; smallest ratio exactly 1. |
| Section 5 strictness | CORRECT | Case y_b = y_x: the split point forces a right client further out or k >= 1 with m0 < y_x; 2,448 tested cases had first term 0 and second term < 0. |
| Theorem end to end | CORRECT | 645 instances, n <= 6, all orders: no optimal order has an improper pair (plus my earlier 2,236 instances for skips, n <= 7). |
| Section 6 example | CORRECT | Optimum 2,-1,-2,-5 = 32/5; simple DP returns -1,2,-2,-5 = 801/125. Weighted remark: 513 against 777. |
| Section 6 approximation scheme | CORRECT, minor gap | Error proof redone (|slope| <= W by induction; W E|X| <= total). 400 instances within 1+eps. Gap: the bound O(n^6 B^2/eps^2) counts arithmetic operations on numbers of O(nB) bits, not bit operations. |

Remarks (repairable, repaired here):
1. After the shift in 2.2 a left client or x may sit at the new origin; all case arguments use weak inequalities only, and my tests include such instances.
2. Case 1 deserves the one-line argument given in the table.
3. Equal distances on one side are settled by the "improper pair" form of the theorem (clients of one point are consecutive in an optimal order), which closes a point I had left open.

Not checked: the finder's own programs and their counts; the floating-point piece counts (47 pieces); bit complexity of the scheme; the paper beyond the page summary.

Programs: ref_E.py, ref_cuts.py, ref_sec6.py (in `second-programs`).
