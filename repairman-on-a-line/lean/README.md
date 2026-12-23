# The repairman never drives past a customer: the Lean proof (23 December 2026)

## In plain words
Customers live along one long street, on both sides of the workshop (the point 0). Every day each customer needs a visit with a certain
chance, independently of the others. The order of the visits is fixed once and for all; on each day the customers who need nothing are
left out. We want the customers to wait as little as possible in total, on average over all days.

Lean, a program that checks proofs step by step down to the rules of logic, has now checked: **if an order serves somebody later although he or she lives
on the way to a customer served earlier, then there is another order that is strictly better.** So the best order never drives past a
customer who still needs a visit. This holds for any number of customers, any places, and any chances above 0.
M. van Ee and R. Sitters had stated this as a conjecture (Algorithmica 80, 2018).

## What is proved (all definitions and statements: Repairman/Statement.lean)
`x i` = place of client i (a real number), `p i` = chance that client i needs a visit, 0 < p i <= 1. An order is a permutation of the n clients.
The **expected cost** is the definition itself: a sum over all 2^n sets A of clients of (chance that exactly A needs a visit) * (sum of the
arrival times when the clients of A are visited in the fixed order, start at 0, speed 1).

| Name | Statement |
|---|---|
| `main_theorem` | If an order has a skip, or leaves a point too early, some other order has a strictly smaller expected cost |
| `optimal_orders` | There is an optimal order; no optimal order has a skip or leaves a point too early |
| `never_drives_past` | The same in everyday words: with an optimal order the repairman never passes a client whose turn comes later. If nobody lives at 0, "drives past" and "has a skip" are the same |
| `chance_is_probability` | The chances of the sets A are not negative and add up to 1, and client i is active with probability p i |
| `Examples.two_near_first`, `two_far_first` | Two clients at a < b on one side: cost p a + q b (nearest first), and 2 p q (b - a) more in the other order |
| `Examples.best_cost`, `best_is_optimal` | Clients at -1, -2, -5, 2 with chances 1/10, 1/2, 9/10, 1/10: the order 2, -1, -2, -5 costs 32/5, and none of the 24 orders costs less |
| `Examples.second_cost` | The order -1, 2, -2, -5 (answer of the simple dynamic program) costs 801/125 |
| `Examples.positive_needed` | With a chance p i = 0 the theorem fails: a client who never needs a visit can stand anywhere |

*Skip*: client v is served after client u, and 0 <= x_v < x_u or x_u < x_v <= 0. *Leaves a point too early*: two clients live at the same point
(not 0) and somebody who lives elsewhere is served between them. Together these are the "improper pairs" of the written proof.

## Not covered
- The inequality (E) of the written proof with its exact right side, and the lower bound for the loss caused by a skip.
- Section 6 of the written proof: the exact dynamic program and the approximation scheme.
- Whether the result is new, and whether the conjecture is quoted correctly: Lean cannot check that.

## Where the Lean proof differs from the written one
Same comparison orders and same weights 1/kappa, but **no integral over cuts of the line and no lists of cases for broken pairs**.
1. *Costs from the back* (`Core.lean`). `v Q z` = expected waiting time for the clients of the list Q when the repairman stands at z:
   v(c,Q)(z) = p_c ( |z - c| (1 + W Q) + v Q (c) ) + (1 - p_c) v Q (z), with W = expected number of active clients.
2. *The weighted sum* (`D`). Go through the clients between b and x. Each left client c is moved in front of the block A of right clients
   seen so far, and the change is divided by W A. If no order were cheaper this sum could not be negative (`D_ge`; Abel summation).
3. *Three strips.* The line is split at the start z and at x: |a - b| is the sum of the three parts, so all costs split exactly. Upper strip:
   inserting a client never makes the others cheaper. Middle strip: only two places are left and the costs obey two linear recursions. Lower strip:
   an induction with one bound (`Psi`), which uses only 1 - off <= W and (1-p) r <= r' for r = (1 - off A)/W A, off A = chance that nobody in A is active.
4. *Strictness*: the additional cost of inserting x is positive as soon as somebody between b and x lives at another point of the strip (`gain_pos`).
5. *The clients before b* are not removed first; the inequality holds for every place z where they can leave the repairman, and one averages (`D_avg`).

The strips and the bound `Psi` replace Section 4 of the written proof, so Lean has checked the theorem, not that section line by line. No gap was found in the parts
used (2.1, the choice of b and x, Lemma 1, the strictness argument of Section 5).

## Files
Statement; Core (costs of lists); Strips; Combine (`exists_better`); Orders (first improper pair, permutations); Bridge (expected cost = v); Main; Examples; Audit.
notes.md: working notes.

## Check again
    powershell -ExecutionPolicy Bypass -File check.ps1
Lean 4.37.1 and the compiled Mathlib in %USERPROFILE%\lean\laplacian-energy (only read); one file at a time, cap 3000 MB, waits for 2.2 GB of free memory and
for other Lean programs; then forbidden words, axioms, and leanchecker on every file. Output of the last run from a clean copy: check_output.txt.
