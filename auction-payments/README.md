# In some auctions a winner's payment can rise faster than their bid

**Conjecture.** V. Abhishek and B. Hajek, "On the Incentive to Deviate in Core Selecting Combinatorial Auctions", arXiv:1209.2131 (2012). Under the quadratic
core-selecting payment rule, the price paid by a winning buyer increases no faster than the bid. They proved it for "star networks" and wrote that it "would be rather
disturbing if the conjecture is false".

**It is false.** In the example below, raising a winning bid by 1 raises that winner's payment by 36/35.

**The rule.** Buyers each bid on one bundle of items. The bids with the largest total that fit together win. Each winner j has a Vickrey price v_j (the best total without j, minus
what the other winners bid). The *core* is the set of prices p <= bids that no other compatible group of buyers can beat. The winners pay the core point closest to v.

**Example.** Seven items 0 to 6 and ten buyers, with 0 <= d <= 1:

| Buyer | Bundle | Bid |
|---|---|---|
| w0 | {0} | 10 + d |
| w1, ..., w6 | {1}, ..., {6} | 10 each |
| L1 | {0,1,3,5} | 37 |
| L2 | {0,2,3,4,6} | 48 |
| L3 | {0,1,2,4,5,6} | 58 |

## Proof
1. **Winners.** L1, L2, L3 all contain item 0, so at most one of them can win. The best totals using one of them are 67, 68 and 68. The seven small buyers bid 70 + d, so they win.
2. **Vickrey prices.** v0 = 68 - 60 = 8, and v1 = ... = v6 = 68 - (60 + d) = 8 - d (each of w1, ..., w6 is missing from one of the two groups worth 68).
3. **Core.** The three groups require p0+p1+p3+p5 >= 37, p0+p2+p3+p4+p6 >= 48 and p0+p1+p2+p4+p5+p6 >= 58. All other groups are covered by these or by p >= 0.
4. **Payment.** Let l1 = d/5, l2 = 4/7 + 2d/7, l3 = 9/7 + 19d/35, all >= 0. Adding l1, l2, l3 to the Vickrey prices of the buyers in the first, second and third sum gives
   - p0 = 69/7 + (36/35)d
   - p1 = p5 = 65/7 - (9/35)d
   - p2 = p4 = p6 = 69/7 - (6/35)d
   - p3 = 60/7 - (18/35)d

   With these prices all three sums hold with equality, and every price is below its bid. By the Karush-Kuhn-Tucker conditions this is the core point closest to v, and it is the only one.
5. So w0 pays 69/7 when bidding 10 and 381/35 when bidding 11. The payment rises at rate **36/35 > 1** the whole way.

## Status
- **Checked:** exact fractions, from the definitions, over all 142 compatible groups (`python check.py`, needs numpy for the extra numerical test). Found by one AI agent and confirmed with two
  separately written programs. Lean proof in progress. Not peer reviewed.
- **Not covered:** the "minimum revenue core" version of the rule. In this example its rate is exactly 1, so that version is not refuted.
- **Size:** the excess is small here, 1/35.
- **Newness:** no earlier disproof found by 23 December 2026; the search is still going on.
