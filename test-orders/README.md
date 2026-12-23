# In which order should a system be tested?

**In plain words.** A machine works only if all its parts work. Every part has a test with a cost and a known chance to pass, and some tests must come before others. You stop at the first failure. Which order is cheapest on average? S. Rostami, S. Creemers, W. Wei and R. Leus ("Sequential testing of n-out-of-n systems: Precedence theorems and exact methods", European Journal of Operational Research 274 (2019) 876-885) give three theorems of the form "if this inequality holds, some cheapest order has test i before test j". They use them to shrink the problem before solving it.

**Result: the second of the three theorems is not correct as stated.** Four tests; a must come before i and before j, and b before i.

| Test | Cost | Chance to pass |
|---|---|---|
| a | 1 | 1/10 |
| b | 10 | 9/10 |
| i | 1 | 1/2 |
| j | 4 | 1/2 |

Inequality (3.13) holds (9/50 against 29/200), so the theorem says that some cheapest order has i before j. But the only cheapest order is **a, j, b, i** with average cost **1.945**. The best order with i before j is a, b, i, j with **2.27**.

**Where the proof slips** (third line of the proof, the bound for the tests that must come before i). If i and j share a test that must come before both (here a), its chance to pass is counted twice.

**Repair** (proved below). In (3.13) replace λ(B_i) by **λ(B_i \ B_j)**: only those tests before i that are not also before j. If i and j share no earlier test, or if every test before i is also before j, nothing changes and the printed theorem is right. The other two theorems passed all tests.

**What it means for the paper.** Small: the theorem is only a tool for making the search faster. On inputs where the bad case occurs, the shrunken problem could lose the cheapest order. Whether that happened in their experiments is not known; in our random tests the printed rule was wrong in 42 of 110,396 uses.

## Proof of the repair
Notation of the paper: B_i, B_j = tests before i, before j; M₀ = tests done before j in the given order; β = tests of B_i that come after j; P(X) = product of the chances to pass; CF[X] = least average cost of doing the tests X alone. The proof needs P(M₀) CF[β] ≤ P(B_j) λ.

Let D = B_i \ B_j and T = the part of D done before j, so β = D \ T, and M₀ contains the disjoint sets B_j and T. Hence P(M₀) ≤ P(B_j) P(T). Take a cheapest order of D. A test x of β is reached there with a chance of at least P(T) times the product over the tests of β before it. So CF[D] ≥ P(T) CF[β]. Together P(M₀) CF[β] ≤ P(B_j) P(T) CF[β] ≤ P(B_j) CF[D] ≤ P(B_j) λ(D). The rest of the paper's proof stays as it is.

## Checks
- The example was worked out by hand from the definitions by a second reader, who also compared the statement in the authors' open copy of the journal article (page 8) with the working paper KBI_1806 (page 7): it is the same in both.
- `check.py`, the second reader's own program (exact fractions, 4 or 5 tests): printed condition used 110,396 times, wrong 42 times; repaired condition used 127,377 times, never wrong.
- `programs`: the finder's.

Found by Claude Opus 5.6, checked by another Claude Opus 5.6.

**Newness (23 December 2026).** No correction found in web searches or in the register of deposited papers. The publisher's page was not opened. The authors were written to on 23 December 2026. Not peer reviewed.
