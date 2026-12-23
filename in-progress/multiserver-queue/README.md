# In progress: a 2011 conjecture on waiting lines with several servers

**Not finished. Do not cite.** The full proof is still missing.

**Conjecture.** V. Gupta, PhD thesis CMU-CS-11-114 (2011), Conjecture 3.1; Gupta and Osogami, Queueing Systems 68 (2011) 339-352 (journal wording not
read yet). In a first-come-first-served line with Poisson arrivals and k >= 2 servers, suppose only the first n moments of the service time are known, n even.
Then the longest average time in the system is reached by the "lower principal representation" D*: a chance of 0 plus n/2 other values.

**Candidate counterexample, 2 servers, 4 moments.**

| | values | chances |
|---|---|---|
| D* | 0, 1, 3 | 1/6, 1/3, 1/2 |
| F | 0, 1/2, 3/2, 11/4, 13/4, 9/2 | 131/2145, 233/660, 3/350, 404/825, 5828/75075, 1/100 |

Both have moments 11/6, 29/6, 83/6, 245/6. When arrivals are rare, at rate L, the average wait should be (L^2/2) J + O(L^3), where J is the integral over x >= 0 of
(E(X-x)^+)^2. Exactly: J(D*) = 295/108, J(F) = 130093387/47567520, which is 0.126% larger. So F should give the longer wait at low enough load.

- **Checked:** the moments and both values of J, in exact fractions (`python check.py`).
- **Missing:** a full proof with a stated arrival rate and explicit error bounds; a comparison at everyday loads.
- **Earlier work:** no disproof found so far. Titles of 21 citing papers and several texts were checked; the search is not complete.
