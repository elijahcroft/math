# An auction conjecture that is false, checked by computer

This folder contains a proof, checked line by line by the program Lean 4, about a conjecture from
V. Abhishek and B. Hajek, *On the Incentive to Deviate in Core Selecting Combinatorial Auctions*
(arXiv:1209.2131, 2012).

**Result: the conjecture is true for auctions with `w` winners exactly when `w` is 5 or less.** With 6
winners, or any larger number, there is an auction where it fails. So the conjecture as stated, for all
auctions, is false.

## The auction, in plain words

Several items are sold at once. Each buyer names one bundle of items and one price he offers for the
whole bundle. The seller picks the group of buyers whose bundles do not overlap and whose offers add
up to the most. These buyers are the **winners**.

The winners do not simply pay what they offered. Their payments are found in two steps.

1. **Vickrey prices.** Each winner gets a first price: the least he could have offered and still won,
   with everybody else's offers unchanged. These prices can be too low: a group of losers may be
   willing to pay the seller more.
2. **The core.** A list of payments is "in the core" if no group of buyers could offer the seller a
   better deal, and nobody pays more than he offered. The rule picks the core payments that are
   **closest** to the Vickrey prices (smallest sum of squared differences).

## The conjecture

If a winner raises his offer by 1, his payment should go up by at most 1. The authors proved this for
one special kind of auction (a "star network") and conjectured it for all auctions. They wrote that it
"would be rather disturbing if the conjecture is false".

## A counterexample with seven winners

There are seven items, numbered 0 to 6, and fifteen buyers.

| buyers | want | offer |
|---|---|---|
| buyer 0 | item 0 | `t`, which goes from 3 to 4 |
| buyers 1 to 6 | item 1, item 2, ..., item 6 | 4 each |
| buyers 7 to 12 | items 0 and 1, items 0 and 2, ..., items 0 and 6 | 4 each |
| buyer 13 | items 0, 1, 2, 3 | 8 |
| buyer 14 | items 0, 4, 5, 6 | 8 |

Buyers 0 to 6 win. Buyer 0 pays `(6t - 8)/5`. At the offer 3 he pays 2, and at the offer 4 he pays
16/5 = 3.2. **He offers 1 more and pays 1.20 more.**

Why it happens: when buyer 0 offers more, the Vickrey prices of the six other winners fall by the same
amount. Buyers 13 and 14 must still be outbid, so the missing money has to come from somewhere. Buyer 0
is the only winner who counts against both of them, so the "closest point" rule puts extra weight on
him.

## A counterexample with six winners

This one has the fewest winners possible. There are six items, numbered 0 to 5, and ten buyers.

| buyers | want | offer |
|---|---|---|
| buyer 0 | item 0 | `t`, which goes from 9 to 10 |
| buyers 1 to 5 | item 1, item 2, ..., item 5 | 10 each |
| buyer 6 | items 0, 1, 2, 3 | 30 |
| buyer 7 | items 0, 4, 5 | 13 |
| buyer 8 | items 0, 4 | 10 |
| buyer 9 | items 0, 5 | 10 |

Buyers 0 to 5 win. Buyer 0 pays `(12t - 21)/11`: 87/11 (about 7.91) at the offer 9, and 9 at the offer
10. He offers 1 more and pays 12/11 (about 1.09) more.

To get 7, 8, 9, ... winners, add buyers who each want a new item that nobody else wants. They win, pay
nothing, and change nobody else's payment.

## What is proved

The names below are the names in the Lean files.

**The conjecture is false**

* `conjecture_false`: it is not true, for all auctions, that the payment rises by at most as much as
  the offer.
* `derivative_conjecture_false`: the same for the "speed" version in the paper, called the marginal
  incentive to deviate. `hasDerivAt_payment` says that the speed in the seven-winner example is exactly
  6/5 at every offer strictly between 3 and 4.
* `counterexample`, `counterexample_relational`: all details of the seven-winner example. The second one
  does not use the function `payment`.

**The exact threshold**

* `increment_holds_iff`: the conjecture holds for all auctions with `w` winners if and only if `w ≤ 5`.
* `derivative_holds_iff`: the same for the "speed" version.
* `counterexample_every_w`: for each `w ≥ 6` an auction with `w` winners, nonempty bundles, positive
  offers and only one best group, where one winner pays `(12t - 21)/11` at every offer `t` from 9 to 10.
* `payment_rise_le`: a limit on how bad it can get. With `w` winners, a raise of any size makes the
  payment go up by at most `max(1, sqrt(w - 1)/2)` times the raise.
* `payment_pad`: adding buyers with items nobody else wants does not change the payments.

**A variant of the rule**

Real auctions often use a second rule: among the core payments with the *smallest total*, take the one
closest to the Vickrey prices. The paper proves something about it in its special "star network", but
does not conjecture anything about it in general. The same question has a similar answer.

* `minRev_increment_holds_iff`, `minRev_derivative_holds_iff`: under this variant the payment rises no
  faster than the offer in all auctions with `w` winners if and only if `w ≤ 9`.
* `minRev_counterexample_every_w`: an example for each `w ≥ 10`. One winner pays `(36t - 32)/35` at every
  offer `t` from 3 to 4. `TenWinners.lean` describes the case `w = 10`: ten winners and six losers.
* `minRevPayment_rise_le`: a raise makes the payment go up by at most `max(1, (sqrt(w) + 1)/4)` times
  the raise.

**Not proved here:** what the largest possible speed is for a given number of winners. The limits above
are upper limits. For six winners the limit is about 1.118 and the example gives 1.091; for seven it is
about 1.225 and the example gives 1.2; for ten winners under the variant it is about 1.041 and the
example gives 1.029.

## How the definitions match the paper (Section II)

| paper | Lean (`CoreAuction/Defs.lean`) |
|---|---|
| finite sets of items and buyers, one bundle and one bid per buyer | finite types `M`, `N`; `S : N → Finset M`; `b : N → ℝ` |
| feasible coalition: bundles pairwise disjoint | `Feasible` |
| winners, equation (1) | `Efficient` |
| Vickrey price, equation (2) | `vickrey`; `vickrey_isGreatest` confirms that it is the maximum in the paper |
| outcome blocked by a coalition | `Blocks`; `blocks_iff` is the paper's second form of it |
| core: no blocking coalition, and `p ≤ b` | `InCore`; `inCore_iff` is the paper's form `A p ≥ β, p ≤ b` |
| QUADRATIC with reference `r` | `IsClosestCorePoint`: in the core, and no core vector is closer to `r` |
| the payment | `payment`; `payment_spec` and `payment_unique` show it exists and is the only one |
| "price increases no faster than the bid" (abstract) | `PaymentRisesNoFasterThanBid` |
| marginal incentive to deviate at most one (introduction) | `MarginalIncentiveAtMostOne` |
| the same two, for auctions with exactly `w` winners | `IncrementHolds w`, `DerivativeHolds w` |
| point of the minimum revenue core closest to the Vickrey vector (Section III.B) | `IsClosestMinRevenue`, `minRevPayment` (in `MinRevenue.lean`) |

Choices made here:

* Bids are assumed nonnegative in the conjecture. The paper does not say so, but it makes the conjecture
  weaker and its refutation stronger.
* The marginal version is a right-hand derivative, because the paper speaks of a small increase of the
  bid. It only makes a claim where that derivative exists.
* The first version implies the second (`increment_implies_derivative`), so refuting the second is the
  stronger result. Both are refuted directly.
* `conjecture_iff_forall` says that the conjecture is the same as `IncrementHolds w` for every `w`.
* The introduction of the paper says "smaller than one" and other places say "at most one". A speed
  above 1 breaks both.

## Checks that the definitions make sense

`CoreAuction/Sanity.lean` works out the paper's own small example (two buyers offering 8 for one item
each, one buyer offering 10 for both). Lean confirms the paper's Vickrey prices 2 and 2, that the big
buyer blocks them, and that the core payments are 5 and 5. There the payment rises half as fast as the
offer, so the conjectured inequality can hold.

`CoreAuction/WrongNumber.lean` repeats the proof with the wrong payment 17/5 instead of 16/5. Lean must
reject it, and does. In a second test the formula `(6t - 8)/5` was replaced by `t - 1` everywhere in
`Example.lean`; with that formula the conjecture would survive. Lean rejected that too, because those
prices are not in the core.

`CoreAuction/SanityThreshold.lean` checks the variant on the paper's small example (again 5 and 5) and
refutes two wrong numbers. `CoreAuction/WrongThreshold.lean` tries to prove the positive half with 6 in
place of 5, and Lean must reject that too.

## Running it

`check.ps1` checks everything with a Mathlib v4.37.1 that is already built (it only reads it). It runs one
program at a time and stops any that uses much more than 3 GB of memory. The last output is in
`check_output.txt`. There is no `sorry`, no `native_decide` and no added axiom; the theorems rest on
Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

`check_example.py`, `check_six.py` and `check_ten.py` are separate exact checks of the three examples in
Python, from the definitions, over all feasible coalitions.

| file in `CoreAuction/` | content |
|---|---|
| `Defs` | definitions and the two forms of the conjecture |
| `General` | existence, uniqueness, the paper's reformulations |
| `Example`, `Main` | the seven-winner example; the conjecture is false |
| `Bound` | the upper limit; true for at most five winners |
| `Certificate` | tools for checking one auction |
| `SixWinners` | the six-winner example |
| `Padding` | adding winners whom nobody contests |
| `Threshold` | true exactly for `w ≤ 5` |
| `MinRevenue`, `TenWinners`, `MinRevThreshold` | the variant: true exactly for `w ≤ 9` |
| `Sanity`, `SanityThreshold` | checks of the definitions |
| `WrongNumber`, `WrongThreshold` | must be rejected by Lean |
| `Audit`, `AuditThreshold` | print the statements and the axioms |
