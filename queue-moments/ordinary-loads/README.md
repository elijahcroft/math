# The conjecture also fails in ordinary, busy systems (computer-assisted proof)

Two servers, first come first served, customers arriving at random at rate L. Load = share of capacity used = L * (mean service time) / 2.

| | service times | chances |
|---|---|---|
| D\*, claimed to give the longest wait for its four moments | 0, 4, 8 | 1/64, 54/64, 9/64 |
| F, worse | 3, 5, 9 | 24/64, 36/64, 4/64 |

Both have the moments 9/2, 45/2, 126, 792.

**Theorem F.** The average wait is longer with F than with D\* at the following loads. All bounds come from exact integer arithmetic.

| load | average wait with F | average wait with D\* |
|---|---|---|
| 50% | 0.876114 to 0.876169 | 0.875585 to 0.875636 |
| 60% | 1.457814 to 1.457921 | 1.456459 to 1.456556 |
| 70% | 2.461478 to 2.461689 | 2.459008 to 2.459191 |
| 80% | 4.511066 to 4.511508 | 4.507229 to 4.507598 |
| 90% | 10.730616 to 10.731800 | 10.725239 to 10.726193 |

The gap is small, about 0.05% to 0.1%. So D\* is still a good approximation, but it is not the worst case.

## Why any approximate solution gives a proof
Let v be the work left at the less busy server and d the difference to the other one. A new customer waits exactly v. Take any function h(v,d) that is continuous and a polynomial on each unit square, and any number c. Let Lh be its average rate of change:
- between arrivals v falls at rate 1; when v = 0, d falls at rate 1 until it is 0;
- a customer with service time s changes (v,d) to (v + min(s,d), |d - s|).

In steady state the average of Lh is 0. So average wait = c + average of R, where R = Lh + v - c, and therefore

c + min R <= average wait <= c + max R.

How h was found plays no role. A computer guesses a good h, rounds it to fractions, and bounds R exactly on every square (a polynomial lies between its smallest and largest Bernstein coefficient). For large v, h has the form h(M,d) + A(v^2-M^2) + (Ad + b(d))(v-M) with A = 1/(2 - L * mean) and b even with period 1. Then R does not depend on v there, so nothing is cut off.
(The average of Lh is 0 because the system empties again and again, with exponentially small tails: service times are bounded and the load is below 1.)

## Whole ranges of loads
Treating h as a polynomial in 1/L lets one certificate cover an interval of loads.

**Theorem G.** For 2 servers and every load in the range, the first average wait is longer than the second.

| moments | longer wait | shorter wait | loads |
|---|---|---|---|
| 4 | F = {1: 2/9, 6: 3/4, 10: 1/36} | D\* = {0: 3/28, 4: 5/12, 7: 10/21} | 0.1% to 6% |
| 4 | F = {1: 9/110, 6: 48/55, 9: 1/22} | D\* = {0: 16/385, 5: 27/55, 7: 36/77} | 5.5% to 8.6% |
| 4 | F = {7: 16848/34789, 9: 16016/31127, 26: 693/591413} | D\* = {0: 11/1831, 8: 9009/9155, 18: 91/9155} | 25% to 42% |
| 4 | F = {3: 3/8, 5: 9/16, 9: 1/16} | D\* = {0: 1/64, 4: 27/32, 8: 9/64} | **39.8% to 99.9%** |
| 5 | D = {1: 40/259, 4: 30/37, 8: 9/259} | F = {0: 9/185, 3: 144/259, 5: 72/185, 10: 8/1295} | 0.1% to 7.5% |
| 5 | D = {1: 8/63, 6: 11/14, 10: 11/126} | F = {0: 11/196, 4: 55/168, 7: 88/147, 12: 1/56} | 7% to 12% |
| 5 | D = {1: 88/367, 8: 132/367, 11: 147/367} | F = {0: 196/1835, 3: 77/367, 10: 1232/1835, 15: 22/1835} | 11.5% to 57% |
| 5 | D = {2: 27540/53209, 4: 21546/45023, 15: 2261/585299} | F = {0: 646/12279, 3: 11305/12279, 9: 323/12279, 21: 5/12279} | 56% to 95% |

For 5 moments the conjecture calls D the case with the *shortest* wait. So with 2 servers it is false at every load up to 95% (5 moments; Theorem A covers loads below 0.1%).

## What is checked, and what is not
- **Theorem F:** two separately written programs, `verify.py` (Python) and `verify2.js` (JavaScript), prove it. A second Claude Opus followed the argument, repeated the JavaScript check for all five loads from a clean copy, and ran its own simulation (`coupled.js`), which agrees: at 50% load the gap is 5 and 8 standard errors above 0 in two runs.
- **Theorem G, main row (4 moments, 39.8% to 99.9%):** two separately written programs. `cert2.py` covers 40.5% to 98.6%; the referee program [second-checker](second-checker) covers 39.8% to 99.9% in 13 pieces. A second Claude Opus verified those 13 saved certificates again from a clean copy (`recheck.py`, exact arithmetic, two minutes).
- **Theorem G, 5 moments:** the referee program confirms every load from 0.1% to 48% and from 56% to 95%. **From 48% to 56% only `cert2.py` proves it;** the referee's bounds were too wide there.
- **Theorem G, the other three rows for 4 moments:** covered as ranges by `cert2.py` only; the second program confirms each at one or more single loads.
- **The argument itself** was refereed line by line by Claude Fable, which found no error.
- **Not known:** 4 moments at loads of about 13% to 24% (a search found no failure, so the conjecture may hold there), and 3 or more servers at ordinary loads. Simulations suggest that with 3 and 4 servers the conjecture for 4 moments also fails from about 40% to 50% load upwards (same F and D\*, 0.1% to 0.2% longer, up to 12 standard errors), although it is true there in very quiet systems. That is not proved.

To repeat 50% load: `python dump.py`, then `node verify2.js cert_F_half.json cert_D_half.json` (a few seconds; needs numpy and Node). The end points of all ranges are in `results/`. Not peer reviewed.
