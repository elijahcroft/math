# Three rules for stock and repairs that sound right and are not

Three small counterexamples from operations research. Found by Claude Opus 5.6; each was checked with a second program by the finder and with a third, separately written one by another Claude Opus 5.6 (`check_stock_and_orders.py`, `check_repairs.py`). Not peer reviewed.

## 1. A shortage next week need not matter more than one in two weeks

**In plain words.** A shop knows how much its supplier can deliver in each of the next few periods. It orders up to some target level. It sounds obvious that a delivery cut in a nearer period should raise today's target at least as much as the same cut one period later. It is false.

**Source.** M. Jaksic, PhD thesis, TU Eindhoven 2016 ([PDF](https://pure.tue.nl/ws/files/41303873/20161031_Jaksic.pdf)), Conjecture 2.1, repeated in his 2018 book "Inventory Models with Uncertain Supply" (Conjecture 3.1): y_t(q - eta e_i) >= y_t(q - eta e_(i+1)), where y_t(q) is the optimal order-up-to level when the capacities q of the next n periods are known. The thesis supports it with a numerical study and a verbal argument.

**Example.** Three periods, holding cost 1 and backlog cost 2 per unit and period, no discounting, capacity 1 in each of the next two periods. Demand now is 0 (chance 4/5) or 10 (chance 1/5), next period 0, in the last period 2. Total cost when the shop orders up to y today:

| next two capacities | y = 0 | 1 | 2 | 3 | best level |
|---|---|---|---|---|---|
| (0, 1): the nearer one is lost | 14 | **64/5** | 66/5 | 72/5 | 1 |
| (1, 0): the later one is lost | 72/5 | 66/5 | **64/5** | 14 | 2 |

The conjecture needs 1 >= 2. **Why:** if the later delivery is lost, its unit has to be bought one period early and stored anyway, so it costs little extra to buy one more today. If the nearer one is lost and nothing is needed then, the shop can wait.

It also fails with the same demand law in every period (6, 0, 2 with chances 8/13, 1/13, 4/13, costs 1 and 10, capacities 4: level 10 against 12), and with uniform demand 0 to 4, uniform capacity 0 to 6, costs 1 and 20 and discount 0.99, which is close to the setting of the thesis (level 8 against 9). The thesis assumes demand with a density; since the best levels are unique and the costs convex, a little added noise does not repair the statement.

## 2. When stock is higher, it can be right to refuse an order

**In plain words.** Several products use the same part and orders that are refused are lost. A published rule of thumb fills an order for a product whenever the stock is above some level (separately on each "lattice" of stock values). Here the best policy sells product 1 when there is 1 part in stock but refuses when there are 2.

**Source.** E. Nadar, M. Akan, A. Scheller-Wolf, "Experimental results indicating lattice-dependent policies may be optimal for general assemble-to-order systems", Production and Operations Management 25 (2016), 647-661. The authors conjecture, carefully, that such policies "may be optimal" for general systems, with the lattices "as stated in Rule of Thumb 1". Their more than 22,500 test cases all agreed. Without the rule of thumb the statement would say very little, because a lattice with very wide steps allows every policy; the counterexample is to the statement with the rule.

**Example.** One part, made in batches of 2 at rate 1/2, holding cost 10 per part and time unit. Products 1, 2, 3 need 1, 2, 1 parts, a lost sale costs 5, 80, 100, and orders arrive at rates 1/10, 1/5, 1/10. For product 1 the rule's lattice has step 1, so it asks for a simple threshold.
- Best average cost: **494/21 = 23.52**. Policy: make a batch only when the stock is empty; sell to product 1 at stock 1, not at stock 2; always sell to products 2 and 3.
- Best average cost under the rule: **24**, about 2% more (all policies with at most 5 parts in stock).

**Why:** one part is of no use for the valuable product 2, but two parts are. So the second part is worth protecting and the first is not. This is easy to see here, and similar effects of orders of different sizes may be known in the literature on stock rationing.

## 3. Fast repairs: a printed theorem fails in an extreme case

**In plain words.** A broken part goes to a slow regular repair or, for a fee, to a fast one. It seems clear that the more parts are already in slow repair, the more attractive the fast repair becomes. A thesis proves that the best policy always has this form. The proof has a gap, and the statement is false when the repair has two stages and the failure rate changes over time.

**Source.** J. Arts, PhD thesis, TU Eindhoven 2013 ([PDF](https://pure.tue.nl/ws/files/4021847/760116.pdf)), Theorem 4.1, 4.2 and Remark 4.3. **The journal version (Arts, Basten, van Houtum, Operations Research 64 (2016), 1285-1301) could not be opened.** It may state or prove this differently, so nothing here is a claim about that paper.

**Example** (average cost). Regular repair: two exponential stages with rates 1 and 0.6; fast repair 1.45 per part; 4 spare parts; penalty 1 per missing part and time unit; lead time of the fast repair 0.2. The failure rate switches between three states with rates 0.01, 100,000 and 0.01; switching rates 0 -> 1: 0.5, 0 -> 2: 0.05, 1 -> 0: 50, 2 -> 1: 3. In state 2:
- nothing in repair: the fast repair is better by 0.0023;
- one part in the first stage: the regular repair is better by 0.0024.

So the best policy pays for the fast repair when the workshop is empty, but not when it is busier. There are no ties, and the empty workshop is reached under every policy, so no policy of the form in Theorem 4.1 is optimal.

**The gap.** Lemma 4.2 says that a class F of functions is preserved when a part moves from stage 1 to stage 2. Take f = 2 x1 + b(x2) with b = 0, 1, 1.5. It lies in F, but its image does not: convexity in x2 is needed and is not part of F.

The unproved property (4.19) of Remark 4.3 is false too. With a constant failure rate it held in about 71,000 random cases. The practical effect is tiny, and the failure rates are extreme.

## Newness
Only ordinary web searches so far (23 December 2026); no earlier counterexample found. The journal versions of 1 and 3 have not been read. **How much it matters:** modest. The first one is an explicit conjecture, printed twice, with an example that can be checked by hand.
