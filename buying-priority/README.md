# Paying to be served sooner

Two questions about customers who can pay for a better place in a queue.

## 1. Is there only one stable outcome? Yes
**In plain words.** Each customer buys a speed at which priority builds up while waiting; the one with the highest priority goes next. Some customers mind waiting more than others. Everybody chooses the speed that is best for him or her, given what the others do. M. Haviv and L. Ravner ("Strategic bidding in an accumulating priority queue: equilibrium analysis", Annals of Operations Research 244 (2016), [arXiv:1510.03575](https://arxiv.org/abs/1510.03575)) show that a stable outcome exists and conjecture (5.6) that it is unique.

**Result: true**, for any number of customer types, any loads and any service times (with finite second moment).

**Why.** The average wait has a simple closed form: a customer with speed a waits (W0/a) times the integral of 1/L(t)^2 from 0 to a, where L is a concave broken line. With L as the new variable, two stable outcomes that start with different slopes would have to stay apart all the way to the last type, and there both must meet the same condition. Contradiction. As a by-product the stable outcome can be found by a search over one single number.

## 2. Is there always a stable outcome? Not if weights get cheaper in bulk
**In plain words.** Here all jobs are served at the same time and each buys a weight t, its share of the server, at price P·t^α. C.-J. Wu, L. Bui and R. Johari ([arXiv:1109.6166](https://arxiv.org/abs/1109.6166), IEEE JSAC 2012) show that a stable outcome exists for α ≥ 1 and leave α < 1 open; in their trials it always existed.

**Result.** With one type of job and load ρ it exists exactly when **α ≥ (1-ρ)/(2-ρ)**. For example there is none for ρ = 1/2, α = 1/4: everybody would rather pay almost nothing. With two types it can fail for larger α too: an exact example for α = 1/2 (loads 3/10 and 3/100, waiting costs 2 and 1). Whether it can fail for *every* α < 1 is only suggested by numbers.

## Checks
- **Checked by computer in full** ([lean](lean), Lean 4 with Mathlib): for any number of classes there is exactly one stable outcome (existence included, equal waiting costs allowed); and with one type of job in part 2 a stable outcome exists exactly when α ≥ (1-ρ)/(2-ρ). The standard formulas for the mean waiting times are taken from queueing theory and are assumptions there. A second AI model read the statements and repeated the whole check from a clean copy. Not in Lean: the example with two types of jobs.
- A second reader went through the proof of 1 and of the one-type criterion in 2 line by line and found no error.
- The reader's own programs: the closed form agrees with the usual recursion in 1,500 random systems (exact); a scan over all possible first slopes finds exactly one stable outcome in each of 1,500 random games with up to 6 types (`check_uniqueness.py`, floating point); the criterion of 2 agrees with a direct search in 3,000 cases (`../queue-limits/check.py`). The two-type example was *not* repeated by the second reader; it rests on two programs of the finder.
- `programs`: the finder's.

Found by Claude Opus 5.6, checked by another Claude Opus 5.6. Proofs: [proofs.md](proofs.md).

**Newness (23 December 2026).** No earlier answer found in the register of deposited papers, in web searches or in two public lists of solved conjectures. Read were the arXiv versions, not the printed ones. Not peer reviewed.
