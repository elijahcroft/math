# Conjecture 1 of Pessoa, Aloise and Cabral (weighted fair sequences, 2018) also fails with no cap on the length

**Verdict: DISPROVED** (10 symbols, any length). It is true for at most 6 symbols. 7, 8 and 9 symbols are not decided.

## In plain words
Ten tasks share a round-robin timetable that may be as long as you like. Each task has an importance (weight); we minimise the
largest "weight x longest wait". The conjecture says some best timetable never gives a less important task more turns than a more
important one. Here every best timetable, of whatever length, gives the task of weight 144 at least 9 turns for every 8 turns that
the two tasks of weight 168 get on average.

## Statement
n symbols, weights c_1 >= ... >= c_n > 0. A circular word of any length T contains every symbol; D_i = largest circular distance between
consecutive copies of i (T if there is one copy); minimise max c_i D_i. Conjecture: some optimal word has m_1 >= ... >= m_n (m_i = number of copies).
(Wording through Mousinho's 2025 dissertation, see (working folder) The 2018 paper itself was not read.)

## Example 1 (main)
Limits d = (6, 6, 8, 8, 12, 12, 14, 16, 18, 32); weights c = 2016/d = (336, 336, 252, 252, 168, 168, 144, 126, 112, 63).
- Best value over all lengths: 2016.
- In every optimal circular word 9 (m_5 + m_6) <= 16 m_7. So the smaller of m_5, m_6 is at most (8/9) m_7 < m_7.
- An optimal word, length 96, copies (16,16,12,12,8,8,**9**,6,6,3), so equality is reached:

1 3 2 4 5 7 1 8 2 3 6 4 1 9 2 7 5 3 1 4 2 10 6 8 1 3 2 4 5 7 1 9 2 3 6 4 1 7 2 8 5 3 1 4 2 9 6 7
1 3 2 4 5 10 1 8 2 3 6 4 1 7 2 9 5 3 1 4 2 7 6 8 1 3 2 4 5 9 1 7 2 3 6 4 1 10 2 8 5 3 1 4 2 7 6 9

(first slots 1 2 5 1 2 6 repeated, second slots 3 4 7 8 3 4 9 7 3 4 10 8 3 4 7 9 repeated, woven alternately.)

### Proof
1. (By hand) In a circular word of length T, m_i D_i >= T, so sum 1/D_i <= 1.
2. (By hand) A value below 2016 means D_i <= d_i - 1 for all i, so sum 1/D_i >= sum 1/(d_i - 1) = 8721634/7912905 > 1. Impossible.
   The word above has value 2016. So 2016 is the best value, and the optimal words are exactly those with D_i <= d_i for all i.
3. (By hand) State = for each symbol the number of slots since its last copy, sorted inside each class of equal limits. Start with every
   age 0. This start allows everything that any other state allows, so repeating a circular word with D_i <= d_i for ever gives a path
   in the graph of states, and from the second turn on it goes round a closed walk with the counts of the word.
   All states on it have an infinite future. States breaking "at most k symbols are due within k slots" have none.
4. (Finite computation, two programs) On the states with an infinite future there is an integer function phi, 0 <= phi <= 46, with
   phi(s) >= w + phi(t) for every step s -> t, where w = 9 if a symbol of limit 12 is placed, -16 if the symbol of limit 14 is placed, else 0.
   Adding this up round a closed walk gives 9 (m_5 + m_6) - 16 m_7 <= 0.
5. m_7 >= 1, so min(m_5, m_6) <= (8/9) m_7 < m_7, while the conjecture needs m_5 >= m_7 and m_6 >= m_7. Exchanging the names 5 and 6 does not help. QED

Equal weights are not a loophole: c = (336, 335, 252, 251, 168, 167, 144, 126, 112, 63) is strictly decreasing, has the same limits floor(2016/c_i) = d_i,
and a value below 2016 would need D <= (5,6,7,8,11,12,13,15,17,31), whose sum of reciprocals is 66052979/63303240 > 1.
Small weights: c = (21, 21, 16, 16, 10, 10, 9, 8, 7, 4), best value 128. Here optimality uses the computation that no limit of d can be lowered (Tight.java), not the density step.

**Cost of the conjecture's rule.** With c = 2016/d the best value with ordered counts, any length, is 2142 (6.25 % worse). The possible values 2079 and 2128
(limits 6 6 8 8 12 12 14 16 18 33 and ... 19 33) have no ordered word: mean(12) <= (24/25) mean(14), both programs. At 2142 there is one (m2142.txt, checked by vermono.py).

## Two more examples (same two programs)
| limits | relation in every circular word | states with infinite future (Java / JS) | largest phi |
|---|---|---|---|
| 4 8 8 10 12 12 12 14 46 46 | mean copies of limit 12 <= 23/24 of copies of limit 14 | 18,772 / 19,163 | 171 |
| 4 8 10 10 10 12 16 16 18 30 | mean copies of limit 16 <= 15/16 of copies of limit 18 | 67,351 / 69,128 | 86 |

The first has weights 19320/d = (4830, 2415, 2415, 1932, 1610, 1610, 1610, 1380, 420, 420), and sum 1/(d_i - 1) = 50642/45045 > 1 gives best value 19320 by hand.
Explicit word of length 276 with copies (69,36,36,30,23,23,23,24,6,6): witness.py. (6 6 8 8 10 12 12 14 46 46 also works, checked by the Java program only.)

## The programs
- `Eng.java` with `Pot.java` (potential) and `Comp.java` (search; also proves the strict reversal by "every walk of 180 steps has negative total"). Serves the most urgent symbol
  of a class of equal limits; allowed because names of equal symbols can be exchanged from any point on. Main example: 93,711 states.
- `cert.js`, written separately, without that rule: any symbol may be placed. 1,505,963 states reached, 98,285 with an infinite future, 132,767 steps checked, none violates.
  Run: `node --max-old-space-size=900 cert.js 12 14 8 9 6 6 8 8 12 12 14 16 18 32` (about 25 s).
- `witness.py`: checks the words, gaps, values and fractions from the definition. `cross.py` (with `Trace.java`): for 40 random small limit vectors the number of closed walks
  of each length up to 9 or 11 equals the number of circular words found by brute force.
All arithmetic is in integers or fractions.

## Why it works (explanation, not part of the proof)
Second slots carry the limits (4,4,7,8,9,16), doubled. In that small system the symbol of limit 7 cannot be seen only every 7 slots: its average wait is
at most 16/3 = 5.33. First slots carry (3,3,6,6), doubled, which fills its slots exactly, so limit 6 is seen exactly every 6 slots. 5.33 < 6, so limit 14 beats limit 12.
The computation is needed because timetables may also mix the two kinds of slots. This matters: with first slots (2,6,6,6), that is
4 8 8 12 12 12 14 16 18 32, a timetable without the reversal exists.


## What is true
**Reduction (by hand).** Call d minimal if a word with gaps at most d_i exists but none exists when any one limit is lowered. If the conjecture without a cap holds for all minimal
vectors with n symbols, it holds for all weights with n symbols. Proof: let L be the best value and d_i = floor(L/c_i), non-decreasing in i. Take a minimal d' <= d and sort it;
the sorted d' is still <= d in each place. A word for sorted d' with ordered counts is a word for d with ordered counts, so it has value <= L. The minimal vectors with n symbols are finite in number.
Conversely a minimal vector without an ordered word is a counterexample with weights c_i = L/d_i, since a value below L would need all limits lowered. So the question about limits and the question about weights are the same.

**n <= 6 (computer-assisted).** There are 1, 2, 6, 23, 123 minimal vectors for n = 2, ..., 6 (files pareto2.txt ... pareto6.txt). For each of the 155 an explicit ordered word is in mono2.txt ... mono6.txt and
`vermono.py` checks it from the definition. Completeness of the lists: `Enum.java` (n = 4, 5, 6, no bound on the limits: the smallest possible last limit is computed on the graph of the other symbols
with free slots); `Par.java` with limits up to 300 for n = 6 gives the same list. Both use Eng.java, so completeness has not been checked by a fully separate program. The number 23 for five symbols agrees with
the number of schedules quoted for pinwheel scheduling by Gasieniec, Smith and Wild (arXiv:2111.01784; search summary only, not opened).

## Not covered
- 7, 8 and 9 symbols. A full list for 7 was started and stopped unfinished; short random searches for 7, 8, 9 found nothing. So "10 is the smallest" is not claimed.
- How large the forced ratio can become. 9/8 is only the largest found here.
- The original 2018 paper was not read; the wording is second-hand.

## Novelty
Two web searches on 23 December 2026 (this conjecture; monotone frequencies in pinwheel scheduling) showed no proof or disproof. arXiv, Zenodo and GitHub were not searched, as instructed.
