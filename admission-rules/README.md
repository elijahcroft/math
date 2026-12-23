# Who should be let in? Four small counterexamples on admission rules

A service with a few places (hospital beds, phone lines, rental cars) sees several kinds of customers. Some pay more, some stay longer. When should a customer be turned away although a place is free, in order to keep it for a better one? For two kinds of customers the best rule is a simple threshold. The examples here show where that simple picture ends.

**Newness: not established.** Web searches and two public lists of solved conjectures showed nothing earlier; the register of deposited papers has not been searched properly, and the likeliest older papers (Altman, Jiménez, Koole 2001; Örmeci, Burnetas, van der Wal 2001; Ross, Tsang 1989; Wu, Ayhan 2025) have not been read. Not peer reviewed.

## 1. Three kinds of customers: no threshold rule
*Source.* G. Zayas-Cabán, M. E. Lewis, "Admission control in a two-class loss system with periodically varying parameters and abandonments", Queueing Systems 94 (2020) 175-210. Theorem 1 proves a threshold rule for two classes. The authors then write: "One might conjecture that Theorem 1 extends to any finite (or even an infinite) number of customer classes", and that they could not complete this.

*It does not extend.* Take 3 places and constant rates:

| Class | Arrivals per unit time | Leaves at rate | Pays |
|---|---|---|---|
| 1 | 2 | 50 | 1 |
| 2 | 200 | 20 | 5 |
| 3 | 1 | 1/2 | 5000 |

With the best rule for the long-run average, a class 1 customer is
- **turned away when the system is empty** (letting them in would cost 45249166936475/601431213565527, about 0.075),
- **let in when one class 3 customer is there** (gain 159939646470275/1804293640696581, about 0.089),
- turned away again when two are there.

*Why.* One place is always kept for class 3. In the empty system the others are worth more to class 2. When a class 3 customer is present, class 2 is shut out, so a short class 1 visit takes nobody's place.

The same happens when future money is discounted at rate 1/100, but not at rate 1.

## 2. The order of thresholds in a two-stage loss system
*Source.* C.-Y. Ku, S. Jordan, "Access control of parallel multiserver loss queues", Performance Evaluation 50 (2002), pages 12-13 of the free manuscript. "One may conjecture" that customers with lower revenue at the second stage never get a higher threshold than those with higher revenue.

*False.* Three first-stage stations with one server each, two servers at the second stage, all arrival rates 1, service rates 100, 2, 10 and 1, chances to leave after the first stage 9/10, 9/10, 0, second-stage revenues 50, 10, 9 (new customers 1), all first-stage revenues 1, discount rate 1. When every station is busy the thresholds are 2, 1, 2: the third type gets a higher one than the second. A second example works for the long-run average.

**The same paper, Theorem 6**, says that the threshold of every type falls when the revenue of any type rises, and rises with the revenue of new customers. Taken literally both fail (a type's own revenue raises its threshold). This looks like careless wording and not like a mistake in the result.

## 3. "A larger reward per customer is enough"
*Source.* The first paper, page 15: "We conjecture that (6.4) may be enough to guarantee that it is optimal to accept class 1 customers to the system whenever there is an idle server."

*False, and checkable by hand.* One place, both arrival rates 10. Class 1 pays 2 and stays one time unit on average; class 2 pays 1 and stays 1/20. Class 2 alone earns 20/3 per time unit, so letting a class 1 customer in is worth 2 - 20/3 < 0. The authors' proved Theorem 2 is not touched.

## 4. An observed monotonicity
*Source.* M. E. Lewis, "Average optimal policies in a controlled queueing system with dual admission control", Journal of Applied Probability 38 (2001), page 15 of the manuscript: a difference of values is increasing in the chance that a rejection is honoured; "it held true in every example we considered". It fails in one example (see `second-programs/dual_exact.py`): it falls from 10.948 to 10.881 when that chance goes from 9/10 to 1. The conclusion the author draws from it, that the admission limit rises, survived 55,324 random tests.

## Checks
- `check.py`: written from the model descriptions alone, exact fractions. Confirms examples 1, 2, 3 and the two readings of Theorem 6.
- `second-programs/`: the finder's own exact programs and separate JavaScript versions. Example 4 was checked only there, by two programs of the finder.
- About twenty other theorems and conjectures on admission and repair rules were tested in the same search and survived; see the research log.
