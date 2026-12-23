# In some auctions, bidding $1 more can cost you more than $1 more

**Conjecture.** V. Abhishek and B. Hajek, "On the Incentive to Deviate in Core Selecting Combinatorial Auctions", arXiv:1209.2131 (2012). Under the quadratic core-selecting payment rule, the
price paid by a winning buyer increases no faster than the bid. They proved it for "star networks" and wrote that it "would be rather disturbing if the conjecture is false".

> **The disproof itself is not new.** The public collection [open-math-results](https://github.com/kolinhuang0427/open-math-results/tree/main/targets/ah-1209.2131-csa-mid-gt1) of K. Huang has a counterexample with 6 winners and 4 losing bidders, in which the price rises 16/15 as fast as the bid; its audit note is dated 13 December 2026. We read it and it is correct. Ours was found in the night to 23 December 2026, without knowing it. Not in that project's two files, and so perhaps still new: the exact limit (true up to 5 winners), the upper bound sqrt(w-1)/2 and that it is reached, the minimum revenue version, which that note leaves aside, and the Lean proof of the exact limit.

**Results**
1. The conjecture is **true with at most 5 winners and false for every number of winners from 6 up**.
2. The rate has no ceiling: with w winners it is at most max(1, sqrt(w-1)/2), and this is reached whenever w-1 is a square of 3 or more.
3. For the "minimum revenue" version of the rule, closer to the one used in practice, the same statement holds up to 9 winners and **fails from 10 winners on**. The paper does not conjecture this version;
   it proves it for star networks only. So this is an extra result, not part of the disproof.

**The rule.** Buyers each bid on one bundle of items. The compatible group with the largest total wins. Winner j has a Vickrey price v_j: the best total without j, minus what the other winners bid.
The *core* is the set of prices p <= bids that no other compatible group can beat. The winners pay the core point closest to v. In the minimum revenue version, only the core points with the
smallest total are allowed.

## The example
| Buyers | Bundle | Bid |
|---|---|---|
| Winner 0 | {0} | b, between 3 and 4 |
| Winners 1 to 6 | {j} | 4 each |
| Six losers | {0,j} for j = 1 to 6 | 4 each |
| Two losers | {0,1,2,3} and {0,4,5,6} | 8 each |

**Winner 0 pays $2 when bidding $3, and $3.20 when bidding $4.**

Proof. Every loser wants item 0, so at most one loser can be in a compatible group. Since 4 < b+4 and 8 < b+12, the seven winners are the only best group. The Vickrey prices are v_0 = 0 and
v_j = 4-b. The core is p_0+p_j >= 4, p_0+p_1+p_2+p_3 >= 8, p_0+p_4+p_5+p_6 >= 8, 0 <= p <= bids. Put t = (3b-4)/5, p_0 = 2t = (6b-8)/5 and p_j = 4-b+t = (16-2b)/5. Then p_0+3p_j = 8,
p_0+p_j-4 = (4b-12)/5 >= 0, and all prices are between 0 and the bids. Also p-v is t times the sum of the two large constraints, with t > 0 and both tight. By the Karush-Kuhn-Tucker conditions
p is the core point closest to v. Its first entry rises by 6/5 per unit of bid. QED

**Why it happens.** A higher bid by winner 0 lowers the Vickrey prices of the other six. The two big losers must still be outbid, and winner 0 is in both groups, so winner 0 makes up the shortfall twice.

## Theorem 1: the rate is at most max(1, sqrt(w-1)/2)
Let W be the winners. For S inside W let c(S) be the largest total bid of compatible losers that fit once S is removed; it does not depend on the winners' bids. The core is p(S) >= c(S) for all S,
with p <= b. Put x = b-p, d = b-v and s(S) = b(S)-c(S) >= 0. Then d_j is the smallest s(S) with j in S, and x is the closest point to d in {x >= 0, x(S) <= s(S) for all S}.

Raise b_0 at rate 1. Then s(S) rises at rate 1 if 0 is in S, else 0. So d_0 rises at rate 1, and every other d_j at a rate e_j that is 0 or 1 (put e_0 = 0), except at finitely many points. The solution x is
piecewise linear. Between breakpoints, let T be the tight sets S, Z the j with x_j = 0, and U the vectors u with u(S) = 0 on T and u_j = 0 on Z.
If 0 is in Z, then p_0 = b_0 and the rate is 1. Otherwise d-x is orthogonal to U, so d'-x' is too, and x' - (1,0,...,0) lies in U. Hence x' = (1,0,...,0) + (projection of e onto U).
Let q be the projection of (1,0,...,0) onto U. The rate of p_0 is 1-x_0' = -(e.q). Since q_0 = |q|^2, the other entries have squares adding to q_0-q_0^2 <= 1/4. By Cauchy-Schwarz the rate is at most
sqrt(w-1)/2. For w <= 5 this is at most 1. QED

## Theorem 2: it fails for every w >= 6, and the bound is reached
Let n = w-1 and 2 <= k < n with nk > n+k^2. Winner 0 bids b, winners 1 to n bid B. Losers {0,j} bid B. Losers {0} with k cyclically consecutive winners bid K = h(n+k^2)B, where 1/(n+k) < h < 1/n. For b
slightly below B, put t = (K-kB+kb)/(n+k^2). The payments are p_0 = nt and p_j = B-b+kt, by the same argument as in the example. So the rate is **nk/(n+k^2)**. With k = 2 it is 2n/(n+4) > 1 for every n >= 5.
With n = k^2 it is sqrt(w-1)/2. For six winners: others bid 4, losers {0,j} bid 4, five losers {0,j,j+1} (cyclic) bid 6; then a bid of 3 pays 20/9 and a bid of 4 pays 10/3, a rate of 10/9.

## Theorem 3: the minimum revenue version holds up to 9 winners and fails from 10
*Up to 9.* The argument of Theorem 1 still works, and now the entries of q also add up to 0 (by linear programming duality the all-ones vector is orthogonal to U). Let the rate be r > 1, a the number of j with e_j = 1, m the
number of other winners apart from 0, and h = 1-q_0. The first group of entries of q sums to -r, so the second sums to r-q_0 > h >= 0. Cauchy-Schwarz gives 1/a + h^2/m < h(1-h), so a > 4+4/m. The smallest possible
a+m is 9, so w >= 10.

*Failure at 10.* Winner 0 bids b between 5 and 8, winners 1 to 6 bid 8, winners 7 to 9 bid 4. With the pairs P = {1,2}, {3,4}, {5,6}: losers {0,j} for j <= 6 bid 8, losers {0} plus {1,...,6} minus P bid 26, losers P plus {7,8,9}
bid 19. Every winner is in exactly three of the last six groups, so the revenue is at least 45, and it is 45 only if all six are tight. Then p_0 = (36b-78)/35, a rate of **36/35**. For more winners, add buyers nobody competes with.

## Further results
Full proofs are in [note/note.md](note/note.md), refereed by a second AI model.
- For the original rule, the largest possible rate is exactly 10/9 with 6 winners, 6/5 with 7 and 21/16 with 8.
- For the minimum revenue version, the rate is at most max(1, (sqrt(w)+1)/4) with w winners. This is reached for every square w from 9 up, so there is no ceiling there either.
- Two losing bidders are never enough to push the rate above 1. Three are enough, for both versions of the rule.
- A smaller example: winner 0 bids b, winners 1 to 5 bid 10, and four losers bid 30 on {0,1,2,3}, 13 on {0,4,5}, 10 on {0,4} and 10 on {0,5}. Bidding 9 costs 87/11, bidding 10 costs 9: a rate of 12/11.

## Status
- **Checked:** `python check_all.py` recomputes every example from the bundles and bids in exact fractions (Python 3 only). `check_first_example.py` checks an earlier example with rate 36/35.
- **Two AI agents** worked on this separately and both disproved the conjecture, with different examples. The theorems come from one of them; the proofs were then followed line by line by a second AI model.
  Not peer reviewed.
- **Lean 4:** the folder [lean](lean) proves the exact threshold: the conjecture holds for auctions with w winners if and only if w <= 5, and the minimum revenue version if and only if w <= 9. It uses only Lean's three standard axioms. The whole check was rerun from a clean copy. The exact worst rates and the number of losing bidders needed are proved only on paper.
  The whole check was run twice, the second time by a second AI model. Theorem 2 beyond the example with 7 winners, and Theorem 3, are written proofs only.
- **Newness:** the disproof was published first by K. Huang's project (see the top of this page). For the exact limit, the bound and the minimum revenue version nothing earlier was found by 23 December 2026. Checked: the paper itself, the
  two works listed as citing it, related papers on core-selecting rules, the public register of deposited papers, and several public collections of settled conjectures. Not read: Yu Su's 2015 thesis (University of Illinois), whose
  abstract states the same claim as a conjecture from numerical tests, and the journal version of Fritsch et al. (Theoretical Computer Science, 2024; arXiv:2204.11708).
- **A different question:** Bosshard, Wang and Seuken (arXiv:2206.03857) show that under this kind of rule a payment can *fall* when the winner bids more.
- **Not known here:** the exact worst rate for some numbers of winners, for example 13 and 14, and the exact worst rate of the minimum revenue version when the number of winners is above 9 and not a square.
