# Ordering when the supplier may deliver less: "order up to a level" is not always best

**In plain words.** A shop orders every period; goods arrive L periods later; the supplier may deliver less than ordered, and the shop learns by how much m periods after ordering. A thesis states as a theorem that the best rule is always "fill up to a level", where the level depends only on the orders whose fate is still unknown. This is false as soon as m ≥ 1.

**Source.** M. Jaksic, PhD thesis, TU Eindhoven 2016, Chapter 3: Theorem 3.1, Theorem 3.2 (part 3), Conjecture 3.1 (part 1). The same statements with the same proof are in Chapter 4 of Jaksic's monograph "Inventory Models with Uncertain Supply" (Ljubljana 2018, [PDF](https://www.ef.uni-lj.si/assets/Zaloznistvo/Raziskovalne-publikacije/Znanstvene-monografije/Inventory-Models-with-Uncertain-Supply.pdf)). A journal version (M. Jaksic, M. Marinc, Economic and Business Review 18(3), 2016, 319-341) could not be opened, so nothing is claimed about it.

**Theorem 3.1 fails.** L = m = 1, two decisions to go, no discounting, holding and backorder cost 1, demand 0 or 1 (probability 1/3, 2/3), capacity 0 or 2 (1/2 each), nothing on order. Costs times 54:

| stock | order 0 | order 1 | order 2 or more | best |
|---|---|---|---|---|
| 0 | 141 | **109** | 116 | fill up to 1 |
| 1 | 74 | **72** | 116 | fill up to 2 |

No single level does both. **Gap in the proof (p. 77):** the derivative (3.15) leaves out that the order just placed is part of the next period's state. For m = 0 this does not matter.

**Conjecture 3.1(1) fails.** It says that a larger old order raises the level at least as much as an equally larger new order. Take L = m = 2, two decisions to go, demand 1, capacity 0 or 2 (1/3, 2/3), holding cost 1, backorder cost 3. With stock plus orders equal to 3, orders (old, new) = (2, 0) give costs·81 = 351, **267**, 279 (fill up to 4), and (0, 2) gives 387, 303, **285** (fill up to 5). Reason: the fate of the older order is known before the next decision, so one can wait; the fate of the newer one is not. It also fails in the thesis's own setting (L = 3, m = 2, demand 5, capacity uniform on 2 to 10, backorder cost 20): level 23 against 24.

**Theorem 3.2(3) fails, rarely.** L = m = 2, holding and backorder cost 1, demand 0 or 2 (1/4, 3/4), capacity 0 or 2 (1/2 each), stock plus orders 4: with orders (0, 0) it is best to fill up to 6, with the larger orders (0, 1) up to 5.

**Not refuted:** Conjecture 3.1(2), no violation in 531,488 exact comparisons.

**How much it matters.** How much money the simple rule loses was not measured.

`check.py` follows every delivery and uses no formula from the thesis. Found by one Claude Opus 5.6, which used two programs; checked with this third one by another. Not peer reviewed. 

**Newness (searched on 23 December 2026): the examples seem new, the general effect is partly known.** Lei Xie's MPhil thesis (Chinese University of Hong Kong, 2005) reportedly shows that such policies are not optimal when a random share of an order arrives; it could not be opened and must be read. A. Federgruen and N. Yang (2011) extend their results to delivery times only if the delivered amount is known by the next period. To be fair to the author: the thesis itself says that an older order does not always matter more, and conjectures it only when all uncertain orders start equal; the example above is of that kind.
