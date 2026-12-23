# Rules for repairs and stock that sound right and are not

Counterexamples from operations research. Found by Claude Opus 5.6; each was checked with a second program by the finder and with a third, separately written one by another Claude Opus 5.6. Not peer reviewed. The third one on this page was **already known**.

## 1. Fast repairs: a published theorem fails in an extreme case

**In plain words.** A broken part goes to a slow regular repair or, for a fee, to a fast one. It seems clear that the more parts are already in slow repair, the more attractive the fast repair becomes. A published theorem says that the best policy always has this form: use the fast repair if and only if at least T parts are in the first repair stage, where T depends on the later stages and on the current failure rate. When the repair has two stages and the failure rate changes over time, this can be false.

**Source.** J. Arts, R. Basten, G.-J. van Houtum, "Repairable stocking and expediting in a fluctuating demand environment: Optimal policy and heuristics", Operations Research 64 (2016), 1285-1301 ([open copy](https://orbilu.uni.lu/bitstream/10993/35317/1/Artsetal_2016_OR.pdf)), Theorem 2 (average cost) and Theorem 3 (discounted cost); also J. Arts, PhD thesis, TU Eindhoven 2013 ([PDF](https://pure.tue.nl/ws/files/4021847/760116.pdf)), Theorems 4.1 and 4.2.

**Example** (average cost). Regular repair: two exponential stages with rates 1 and 0.6; fast repair 1.45 per part; 4 spare parts; penalty 1 per missing part and time unit; lead time of the fast repair 0.2. The failure rate switches between three states with rates 0.01, 100,000 and 0.01; switching rates 0 -> 1: 0.5, 0 -> 2: 0.05, 1 -> 0: 50, 2 -> 1: 3. In state 2:
- nothing in repair: the fast repair is better by 0.0023;
- one part in the first stage: the regular repair is better by 0.0024.

So the best policy pays for the fast repair when the workshop is empty, but not when it is busier. No policy of the form in Theorem 2 is optimal: there are no ties, so an optimal policy must take the better action in every situation that keeps coming back under it. The empty workshop keeps coming back in every state, so the policy must use the fast repair there in state 2 and the regular repair in states 0 and 1. Because of the latter, "one part in the first stage, state 2" keeps coming back too, and there it must use the regular repair. A threshold rule cannot do both.

**The gap.** Lemma 4.2 of the thesis (Lemma 2 of the paper) says that a class F of functions is preserved when a part moves from stage 1 to stage 2. Take f = 2 x1 + b(x2) with b = 0, 1, 1.5. It lies in F, but its image does not: convexity in x2 is needed and is not part of F.

`check_repairs.py` solves the example with 70 digits; the result is the same whether at most 7 or at most 9 parts may be in regular repair. The proofs of the paper are in an electronic companion that could not be opened; the gap was seen in the thesis, which follows the same route.

**Not affected:** repairs with one stage. With a constant failure rate no violation was found in about 71,000 random cases, so the theorem may well hold there. The property (4.19) that the thesis calls unproved is false as well when the rate changes.

**How much it matters.** A theorem in a leading journal needs an extra condition. For practice the effect is tiny: in the example the best threshold policy tried loses about 2e-8 per unit of time, and the failure rates are extreme.

## 1b. The part that just came in does not always weigh more

**In plain words.** Two parts are in the workshop, one just started and one halfway through. Which of them makes the next slow repair less attractive? Surely the one that just started, since it stays longer. J. Arts calls this "upstream convexity" (property (4.19) of the thesis) and writes that he was unable to prove it, and that Ghoneim and Stidham (1985) and Moretta and Ziedins (1998) had reported the same for very similar systems and had found no counterexample either.

**It is false in his model, even with a constant rate and two stages**, if the running cost may be any convex rising function c of the number of parts in repair. All stage rates are 1, parts come in at rate 24, and V(x1, x2) is the smallest expected cost with x1 parts in stage 1 and x2 in stage 2. Let D(x1, x2) = V(x1+1, x2) - V(x1, x2); the slow repair is right if and only if D is at most the fee ce for the fast one. The property says D(x1+1, x2) ≥ D(x1, x2+1).

| cost | running cost c(n) | fee | D minus fee, one more part in stage 1 | D minus fee, one more part in stage 2 |
|---|---|---|---|---|
| discounted, rate 1/5 | 4(n-39)⁺ + (n-47)⁺ | 6.1602 | D(46,0): **-4.894e-6** | D(45,1): **+1.184e-5** |
| long-run average | 2(n-39)⁺ + (n-50)⁺ | 4.0402 | D(49,0): **-6.498e-6** | D(48,1): **+1.256e-5** |

So with 45 parts in stage 1 one takes the slow repair if one more part is in stage 1, and the fast one if that part is in stage 2. The best threshold for stage 1 falls by 2 when one part is added to stage 2 (47 to 45, and 50 to 48), which also breaks the threshold rule (4.18). The property fails for any larger number of stages too: add very fast ones.

**Also false over a finite horizon:** that D rises with x2, and, in the recursion (4.4) of the thesis, that V is convex in x1. So Lemmas 4.2 and 4.3 do not follow from "c convex and rising" alone, even with a constant rate. **Not refuted:** Theorem 4.1 for a constant rate in the long run; no violation was seen there.

**Not covered.** The thesis uses a special running cost, a penalty for missing parts with Poisson demand. For that one no counterexample was found. The two older papers study different models (queues with buffers, loss systems), so their questions are not answered here.

**What is true** (a second agent, working separately). If the second difference of c is at least λ·ce everywhere, D rises in both x1 and x2; if it is at least λ·ce·max(1, μ1/μ2), the property holds.

**Checks.** Each example was proved by the finder with exact arithmetic and error bounds in two programs (`upstream/`). `check_upstream.js` is a third program, written separately; it gives the same digits. Of the two agents, one found the counterexamples; the other found none and guessed the opposite. **Size of the effect:** about one part in a million of the fee. This is a matter of principle, not of money.

**Newness.** Web search only, nothing found; the register of deposited papers has not been searched, and the 2016 paper's companion is unread.

## 2. When stock is higher, it can be right to refuse an order

**In plain words.** Several products use the same part, and orders that are refused are lost. A published rule of thumb fills an order when the stock is above some level, separately on each "lattice" of stock values (for instance even and odd stock). The step of the lattice is read off from what the products need. Here is a case in which no such step works.

**Source.** E. Nadar, M. Akan, A. Scheller-Wolf, "Experimental results indicating lattice-dependent policies may be optimal for general assemble-to-order systems", Production and Operations Management 25 (2016), 647-661. The authors conjecture, carefully, that such policies "may be optimal" for general systems, with the lattices "as stated in Rule of Thumb 1". Their more than 22,500 test cases all agreed.

**Known before:** that a simple threshold can be wrong when order sizes differ is an example in an earlier paper of the same authors (Operations Research 62 (2014), 571-579), and the reason why they introduced lattices. New, as far as found, is that the conjectured choice of the lattice fails.

**Small example.** One part, made in batches of 2 at rate 1/2, holding cost 10 per part and time unit. Products 1, 2, 3 need 1, 2, 1 parts, a lost sale costs 5, 80, 100, and orders arrive at rates 1/10, 1/5, 1/10. For product 1 the rule gives step 1, a simple threshold. The best policy (average cost 494/21 = 23.52) sells product 1 at stock 1 and refuses it at stock 2; under the rule the best cost is 24, about 2% more. Here step 2 would work.

**Stronger example.** Batches of 2 at rate 1, holding cost 5. Products 1, 2, 3 need 2, 1, 3 parts, a lost sale costs 80, 5, 60, and orders arrive at rates 1, 2, 1. The best policy, with average cost 3695040780/37950259 = 97.365, keeps producing up to stock 17 and
- sells product 2 at stock 1, refuses it at stock 2 to 12, and sells it again from 13 on.

So for product 2 every lattice step from 1 to 11 fails, in particular 1, 2 and 3, the numbers that the products need. (With steps of 12 or more almost any policy is "lattice-dependent", and the statement says nothing.) There are no ties. `check_lattice.py` finds this policy in exact fractions; it is the same with room for 24 or 32 parts.

**Why:** one part is of no use for the valuable products, so it may go. From two parts on, each part may soon be needed for them. Only when there is plenty can the cheap product be served again.

## 3. A shortage next week need not matter more than one in two weeks (already known)

**This is not our result.** Qichao Wang and Daoyu Dong, "When later capacity losses require more inventory" ([arXiv:2611.38771](https://arxiv.org/abs/2611.38771), 28 November 2026) disproved the conjecture first, with a full analysis of three periods and two demand values, and proved the companion Conjecture 2.2. We found our examples without knowing the paper and keep them only as a record.

**In plain words.** A shop knows how much its supplier can deliver in each of the next few periods. It orders up to some target level. It sounds obvious that a delivery cut in a nearer period should raise today's target at least as much as the same cut one period later. It is false.

**Source.** M. Jaksic, PhD thesis, TU Eindhoven 2016 ([PDF](https://pure.tue.nl/ws/files/41303873/20161031_Jaksic.pdf)), Conjecture 2.1, repeated in his 2018 book "Inventory Models with Uncertain Supply" (Conjecture 3.1): y_t(q - eta e_i) >= y_t(q - eta e_(i+1)), where y_t(q) is the optimal order-up-to level when the capacities q of the next n periods are known. The thesis supports it with a numerical study and a verbal argument.

**Example.** Three periods, holding cost 1 and backlog cost 2 per unit and period, no discounting, capacity 1 in each of the next two periods. Demand now is 0 (chance 4/5) or 10 (chance 1/5), next period 0, in the last period 2. Total cost when the shop orders up to y today:

| next two capacities | y = 0 | 1 | 2 | 3 | best level |
|---|---|---|---|---|---|
| (0, 1): the nearer one is lost | 14 | **64/5** | 66/5 | 72/5 | 1 |
| (1, 0): the later one is lost | 72/5 | 66/5 | **64/5** | 14 | 2 |

The conjecture needs 1 >= 2. **Why:** if the later delivery is lost, its unit has to be bought one period early and stored anyway, so it costs little extra to buy one more today. If the nearer one is lost and nothing is needed then, the shop can wait.

It also fails with the same demand law in every period (6, 0, 2 with chances 8/13, 1/13, 4/13, costs 1 and 10, capacities 4: level 10 against 12), and with uniform demand 0 to 4, uniform capacity 0 to 6, costs 1 and 20 and discount 0.99, which is close to the setting of the thesis (level 8 against 9). The thesis assumes demand with a density; since the best levels are unique and the costs convex, a little added noise does not repair the statement.

## Newness of 1 and 2
No correction or earlier counterexample found by 23 December 2026 (web search, titles of 32 papers citing the first paper and 62 citing the two papers of Nadar and co-authors, two review articles). Related: E. Altman, T. Jimenez, G. Koole (IEEE Trans. Commun. 2001) show that the best admission rules for customers of different sizes need not be monotone.
