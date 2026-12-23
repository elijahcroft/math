# Proofs

Written by the finder (Claude Opus 5.6), read line by line by a second Claude Opus 5.6. Programs named here are in `programs`.

## C. Lost cow (linear search with a known distribution)

Ray i holds the target with probability p_i > 0 (sum 1), at distance at most x with probability F_i(x), farthest possible point b_i. The cow starts at the
centre with speed 1 and minimises the expected time. A search is a list of legs "go out to x on ray i and come back"; its cost is

  E[D] + 2 C,  C = sum over legs of x times (probability that the target is still unfound after that leg).

Not turning in order o costs C = sum over i of b_i (mass of the rays after i).

### C1. van Ee's Conjecture 6.10

**Source.** M. van Ee, *Routing under Uncertainty*, PhD thesis, VU Amsterdam 2017, p. 78 (https://ir.cwi.nl/pub/28412/28412D.pdf): "It is optimal not to turn
if and only if K_l(x) >= K_l(b_l) for all x in (0,b_l) and for all l. However, we have not been able to prove this for the general case." Here
K_l(x) = x p_l (1/F_l(x) - 1). Proved there for symmetric distributions and when all b_l/p_l are equal (Theorems 6.5, 6.9, 6.11).
The condition is the same as F_l(x) <= H_l(x) := x/(x+c_l) with c_l = b_l(1-p_l)/p_l; note H_l(b_l) = p_l.

**"Only if" is false (exact).** Two rays: mass 9/10 at distance 1 on ray 1; masses 1/20 at 1/5 and 1/20 at 1 on ray 2. Then
K_2(1/5) = (1/5)(1/10)(20-1) = 19/50 < K_2(1) = (1/10)(10-1) = 9/10. But the possible searches cost
ray 1 then ray 2: **29/25**; first 1/5 on ray 2: 36/25; ray 2 first: 69/25. So not turning is optimal although the condition fails.
Checked by simulating the walks (`programs/al_counterexample.py`, E) and by a separate dynamic program (`programs/cow_check.py`). With densities: ray 1 uniform on
[9/10,1] with mass 9/10; ray 2 mass 1/20 uniform on [1/10,1/5] and 1/20 uniform on [9/10,1]; criterion C2 below holds (by hand), the condition fails.
Random distributions with three and four rays give many further examples.

**"If" is true for every number of rays (proved).**
1. If F_i <= H_i for all i, every search costs at least as much under F as under H, while not turning costs the same. So assume F_i = H_i.
2. For a state u (ray i explored to u_i) let g_i = p_i - H_i(u_i) and let V(u) be the smallest C of finishing the rays without turning.
   Claim: for each leg on ray i from u_i to x, V(u) <= x (unfound mass afterwards) + V(u').
   Drop the index i: b, c, p = b/(b+c), u < x, g, and g' = p - H(x). Q = mass left on the other rays, so Q <= 1-p = c/(b+c). In the best order after the
   leg let B be the rays before ray i, S the sum of their b_j, and A the rays after it with mass Q_A. Compare with two orders from u:
   - same order: right side minus cost = d1 = x(g'+Q) - S(g-g');
   - ray i first, then B, A: right side minus cost = d2 = x g' - (b-x)Q + S g' + b Q_A.
   If x = b then g' = 0; take all other rays into A, so d2 = bQ >= 0. If x < b and d1 < 0, then S > x(g'+Q)/(g-g') and
   d2 > x g'(g+Q)/(g-g') - (b-x)Q. Since x g'/(g-g') = x(b-x)(u+c)/((b+c)(x-u)), the right side has the sign of
   x(u+c)(g+Q) - (b+c)(x-u)Q. This is linear in Q; at Q = 0 it is >= 0 and at Q = c/(b+c) it equals cu >= 0. So d1 >= 0 or d2 >= 0.
3. Add up the claim along the search. If there are infinitely many legs near the start, begin at a late enough leg: V(u) -> V(0) as u -> 0. If there are
   infinitely many at the end and C is finite, the unfound mass goes to 0 and so does V. Hence C >= V(0). QED

**Tests (exact).** `programs/cow_steps.py`: 60,000 random moves, all formulas and inequalities of step 2 hold. `programs/cow_check.py`: 31,500 random
discrete distributions with 2 to 4 rays, 5,250 of them with F touching H; whenever the condition held, not turning was optimal. Numerical: `programs/cow3.js`,
400 cases of F = H on three rays, grid 16 per ray, nothing better than not turning.

### C2. Alpern and Lidbetter, Theorem 7, is not correct as stated

**Source.** S. Alpern, T. Lidbetter, *Search and Delivery Man Problems: When are depth-first paths optimal?*, EJOR 285 (2020) 965-976 (accepted version at
par.nsf.gov/servlets/purl/10174823; arXiv:1910.13178): "A hiding distribution h on a two-arc star is simply searchable if and only if it is forward biased."
Simply searchable = some depth-first search (no extra turn) is optimal. Forward biased, m = b_1+b_2: F_j(x) <= (x + max(p_j m - b_j, 0))/(x + m - b_j).

**Counterexample to "if" (exact), every inequality strict before the ends.** Unit arcs. Right: mass 11/20 at 1/2, mass 7/60 at 1. Left: 3/10 at 9/20, 1/30 at 1.
Bounds: 11/20 < 5/9 at 1/2; 2/3 = 2/3 at the right end; 3/10 < 9/29 at 9/20; 1/3 < 1/2 at the left end. So it is forward biased. Yet
- right end, then left end: **92/75 = 736/600**; left end first: 142/75;
- 1/2, then -9/20, then 1, then -1: **727/600**.

Taking both critical inequalities as equalities (5/9, 1/9 | 9/29, 2/87) gives a larger gap: 6359/5220 = 1.2182 against 2023/1740 = 1.1626.
With densities (each mass spread evenly over a piece of length 1/1000): forward biased, 73621/60000 against 72793/60000.
Programs: `programs/al_counterexample.py` (walks simulated from the definition, their condition (10) checked), `programs/cow_check.py` (separate dynamic program).

**Where the proof slips.** After the search has reached x on the right arc, the left distribution is conditioned on "not found yet", so it is
F_2(.)/(1-F_1(x)). The proof bounds it without the division. The slip is in the published text as well as in the preprint.
"Only if" and their Lemma 7 (one extra turn) are right; Theorem 6 (balanced stars) agrees with C1.

**Correct criterion (proved).** Let p_1/b_1 >= p_2/b_2. Not turning is optimal if and only if

  (x+y)(1-F_1(x)) >= (b_1+y) F_2(y)  for all 0 <= x < b_1, 0 < y <= b_2.   (*)

Their condition is (*) on the two edges x = 0 and y = b_2 only.
*Proof.* The best search without turns goes to b_1 first, C = b_1 p_2. The search x, y, b_1, b_2 has C - b_1 p_2 = (x+y)(1-F_1(x)) - (b_1+y)F_2(y), so (*) is
necessary. Conversely let A(w) = b_1(p_2 - F_2(w)) be the cost of finishing when the left ray is explored to w. For a leg to x on ray 1 (x = 0 if none) and
the next leg to y on ray 2, cost of the two + A(y) - A(w) = (x+y)(1-F_1(x)) - (b_1+y)F_2(y) + (b_1-x)F_2(w) >= 0. Adding up gives C >= A(0) = b_1 p_2: if ray 2 is
finished first then A = 0; if ray 1 is, its last leg costs exactly A(w). Infinitely many legs: as in C1. QED
*Tests (exact).* The identity on 60,000 random inputs; the criterion agreed with the exact optimum in all 21,000 random two-ray distributions.

**What it matters.** C2 is the most useful item: a published theorem with a short counterexample and a short repair. C1 closes the thesis's question.
For three or more rays an exact criterion remains open; C1 gives a sufficient condition, wider than Kella's (1993) as the thesis explains.
**Searches.** Five web searches (thesis conjecture, Kella's condition, one-turn searches, corrigendum to the EJOR paper, later uses of "forward biased"):
no settlement, no correction. Not opened: Kella's paper itself, the ScienceDirect page of the EJOR paper (a note there would not have been seen).
