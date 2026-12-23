# Shops on a street with queues: stable only for an even number of shops

**In plain words.** Shops stand on a street, with customers spread evenly along it. A customer weighs the walk against the queue: the cost is the distance plus g times the shop's share of all customers. Every shop picks its place to get as many customers as possible. Can the places settle, so that no shop wants to move? This is E. Kohlberg's model of 1983. Kohlberg claimed that they never settle for more than two shops. H. Peters, M. Schröder and D. Vermeulen ("Hotelling's location model with negative network externalities", [Int. J. Game Theory 47 (2018) 811-837](https://doi.org/10.1007/s00182-018-0615-0)) found that they do for 4 and 6 shops if queues matter enough, and not for 3 and 5. Their abstract says that their results suggest a stable placement exists **if and only if the number of firms is even**.

**Results**

| Statement | Status |
|---|---|
| **Odd number n ≥ 3:** no stable placement, for every g > 0 | proved |
| **Even number, uniqueness:** for every g > 0 there is at most one stable placement, the one below | proved |
| **Even number, existence:** that placement is stable for every g ≥ 6n⁴ | proved; the bound is crude |
| **Even number n ≥ 4, small g:** no stable placement for any g below g*(n), the only positive root of an explicit equation; g*(4) = 4 + 2√5 = 8.472, then 29.887, 67.764, 126.07 for n = 6, 8, 10, growing like n³/12 | proved |
| Between g*(n) and 6n⁴ it is stable too, so that g*(n) is the exact limit | computed for n up to 18 at many values of g, no exception; **not proved** (the missing step is stated in [proof.md](proof.md), section 14) |

So "if and only if n is even" is right for every number of firms once queues weigh enough, and needs that condition for even n ≥ 4.

**The stable placement.** Each shop in the left half stands at the inner end of its own stretch of customers. From the end of the street to the middle the shares fall by the factor g/(1+g) from shop to shop. The right half is the mirror image, so exactly the two middle shops stand together.

**Idea of the proof.** When one shop moves a little, its share changes at a rate that depends on two continued fractions, one for the chain of shops on its left and one for the chain on its right: moving towards the longer chain pays. Starting from both ends, this forces every shop to the inner end of its own stretch. With an even number the two halves meet in a pair. With an odd number one shop is left over in the middle, and it always gains by a small step.

**Checks.** The full proofs are in [proof.md](proof.md). A Claude Opus 5.6 read them line by line and found no error. `check.py` and `check_threshold.py` are that reader's own programs, in exact fractions: the shares fit the definition in 1,500 random cases, no better place was found for the stable placement at g = 6n⁴ (n up to 10), a better place was found for the middle shop for n = 3, 5, 7 at five values of g, and the limits for n = 4, 6 and 8 agree. `check_hop.py` confirms the formula behind g*(n) exactly in 30 cases. The finder's programs are in `programs`. No separate second proof, no Lean proof, not peer reviewed.

**Newness (23 December 2026).** Two web searches and two searches of the register of deposited papers found no proof for general n; M. Feldotto and co-authors ([arXiv:1903.04265](https://arxiv.org/abs/1903.04265), 2019) call the even case a conjecture, and J. van Sloun ([arXiv:2501.15545](https://arxiv.org/abs/2501.15545), 2025) still quotes only 4 and 6 firms. A wider search is still running. **Not read:** the full text of the 2018 paper. Its exact wording and its limits for 4 and 6 firms must be compared with the ones here before anything is announced.

See also [shops-on-a-street](../shops-on-a-street), the same model with fixed placements.
