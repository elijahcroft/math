# An auction conjecture that is false, checked by computer

This folder contains a proof, checked line by line by the program Lean 4, that a conjecture from
V. Abhishek and B. Hajek, *On the Incentive to Deviate in Core Selecting Combinatorial Auctions*
(arXiv:1209.2131, 2012) is false in general. It also proves that the conjecture is true when at most
five buyers win.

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

## The counterexample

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

## What is proved

The names below are the names in the Lean files.

* `conjecture_false`: it is not true, for all auctions, that the payment rises by at most as much as
  the offer.
* `derivative_conjecture_false`: the same for the "speed" version in the paper, called the marginal
  incentive to deviate. `hasDerivAt_payment` says the speed is exactly 6/5 at every offer strictly
  between 3 and 4.
* `counterexample`: all details of the example for every offer from 3 to 4. All bundles are nonempty,
  all offers are positive, buyers 0 to 6 are the only best group, and the payment is `(6t - 8)/5`.
* `counterexample_relational`: the same at the offers 3 and 4, for any closest core point, without using
  the function `payment`.
* `payment_rise_le`: a limit on how bad it can get. With `w` winners, a raise of any size makes the
  payment go up by at most `max(1, sqrt(w - 1)/2)` times the raise.
* `conjecture_true_of_card_le_five`: so the conjecture is true with at most five winners.

Not proved: what happens with exactly six winners (the limit there is about 1.118), whether the limit is
ever reached with seven or more winners (for seven it is about 1.225, the example gives 1.2), and
anything about the variant of the rule that first asks for the smallest total payment.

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

Choices made here:

* Bids are assumed nonnegative in the conjecture. The paper does not say so, but it makes the conjecture
  weaker and its refutation stronger.
* The marginal version is a right-hand derivative, because the paper speaks of a small increase of the
  bid. It only makes a claim where that derivative exists.
* The first version implies the second (`increment_implies_derivative`), so refuting the second is the
  stronger result. Both are refuted directly.
* The introduction of the paper says "smaller than one" and other places say "at most one". The rate 6/5
  breaks both.

## Checks that the definitions make sense

`CoreAuction/Sanity.lean` works out the paper's own small example (two buyers offering 8 for one item
each, one buyer offering 10 for both). Lean confirms the paper's Vickrey prices 2 and 2, that the big
buyer blocks them, and that the core payments are 5 and 5. There the payment rises half as fast as the
offer, so the conjectured inequality can hold.

`CoreAuction/WrongNumber.lean` repeats the proof with the wrong payment 17/5 instead of 16/5. Lean must
reject it, and does. In a second test the formula `(6t - 8)/5` was replaced by `t - 1` everywhere in
`Example.lean`; with that formula the conjecture would survive. Lean rejected that too, because those
prices are not in the core.

## Running it

`check.ps1` checks everything with a Mathlib v4.37.1 that is already built (it only reads it). The last
output is in `check_output.txt`. There is no `sorry`, no `native_decide` and no added axiom; the theorems
rest on Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`.
`check_example.py` is a separate exact check of the example in Python.

Files: `Defs` (definitions), `General` (existence, uniqueness, the paper's reformulations), `Example`
(the fifteen buyers), `Main` (the conjecture is false), `Bound` (the positive theorem), `Sanity`,
`WrongNumber`, `Audit` (prints the statements and axioms).
