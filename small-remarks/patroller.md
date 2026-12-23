# The uniformed patroller with a limit on the delay

**Source.** S. Alpern, S. Katsikas, *The Uniformed Patroller Game*, arXiv:1908.01859v2, p. 4, Conjecture 1: "For any network and any attack duration, it is
optimal to always reflect at leaf nodes." The model has "a positive integer D which is an upper bound for the delay d"; their tables use D = 15.
The attacker waits at a node until the patroller has been away d <= D periods, then needs m periods.

**False for every finite D >= 2 (proved, exact).** Path 1-2-3-4, m = 2.
- *Reflecting at the leaves:* an attack at 1 with d = 1 is caught with probability P21; an attack at 2 with d = 2 with probability at most P23 (whoever went
  to 1 is already back, so the patroller is on the far side and can return only by the step 3 to 2). As P21 + P23 <= 1, the value is at most **1/2**.
- *Lazy at the leaves:* P11 = a, P12 = 1-a, P21 = 1-a-e, P22 = a, P23 = e, mirrored, a = 1/100, e = a^(D+1). For D = 15 the value is **0.98990...**; it tends to 1
  as a -> 0. Larger m only helps the patroller.

`patroller-programs/patrol_exact.py` (fractions) and `patroller-programs/patrol_exact2.js` (integers, written separately) agree for D = 2, 3, 5, 15, 30 and m = 2, 3, 6.
The patroller almost always shuttles inside one half and, because e is tiny, a delay of up to D says nearly nothing about a change of halves. The table values
in the paper (e.g. 0.1032 for m = 2) are therefore not optimal for the game with D = 15 as it is defined.

**Without a delay bound the conjecture survived (numerical).** Floating-point search with D = 40 as a stand-in, 10 networks with 4 or 5 nodes, m = 2, 3, 4, 6: no gain
beyond 1.5e-4, the size of the search's own noise. (By the above, D = 40 also has a value near 1, at probabilities too small for this search to find; so this is
weak evidence.) Side remark: the table entry 0.4551 for the path and m = 6 is below 0.460275, found with reflection.
**What it matters.** Small: the intended statement is surely the one without a bound. The journal version was not read. One search, no settlement.
