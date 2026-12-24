# 1. Waiting lines: the "worst case" is not the worst

**The question.** Customers arrive at random at a line with several servers, like tills in a shop or processors in a data centre. You do not know exactly how long each customer takes, only a few averages (the average time, the average squared time, and so on). What is the longest average wait you should be ready for?

**What was believed.** V. Gupta and T. Osogami (2011) named one special pattern of service times and conjectured that nothing with the same averages waits longer.

**What breaks it.** Two servers, four averages known:

| | service times | how often |
|---|---|---|
| claimed worst case | 0, 3, 5 | 5%, 50%, 45% |
| our example | 1, 4, 6 | 15%, 75%, 10% |

All four averages are equal (15/4, 63/4, 279/4, 1287/4), but in a quiet system our example waits **longer**.

It also happens in busy systems: service times 3, 5, 9 (24, 36 and 4 out of 64) wait longer than the claimed worst case 0, 4, 8 (1, 54 and 9 out of 64) whenever the servers are busy between 40.5% and 98.6% of the time.

**See it yourself.** `python check_1_waiting_lines.py` (under a second, exact fractions). It covers the first example.

**Why it matters.** A "worst case" is used as a safety limit, and this one can be exceeded. The overshoot we found is small, under 0.5% with four averages, so it stays a good approximation. It is just not a guarantee.

**How sure are we?**
- First example: proof on paper, worked through by a second AI model.
- Busy systems: exact computer proof by two separate programs. A third method, written later, gives the same gaps (about 0.06% at half load and 0.1% at 70% load).
- Earlier disproof: none found. The printed journal version has not been read; the conjecture was read in the thesis.
- Not peer reviewed.

**Paper.** PDF with the full proof, and all programs: [doi.org/10.5281/zenodo.25587468](https://doi.org/10.5281/zenodo.25587468)

**Source.** V. Gupta, PhD thesis, Carnegie Mellon CMU-CS-11-114 (2011), Conjecture 3.1, Case 2 (i). **Full details:** [queue-moments](../queue-moments)
