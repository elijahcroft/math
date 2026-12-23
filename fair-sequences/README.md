# Weighted fair sequences: a rarer task can need more turns

**In plain words.** Eleven tasks share a circular timetable. Each task has a weight, and we want to keep the largest "weight x longest wait" as small as possible. It sounds obvious that in some best timetable a more important task never gets fewer turns than a less important one. The people who introduced the problem believed it, used it in their method and could not prove it. It is false: here is an example in which **every** best timetable, of any length, gives a task of weight 252 more turns than one of the tasks of weight 280.

## The conjecture
B. Pessoa, D. Aloise and L. Cabral, first in the report "The Carousel Scheduling Problem" ([GERAD G-2017-37](https://www.gerad.ca/papers/G-2017-37.pdf), May 2017, Conjecture 1, p. 10), in Pessoa's thesis (UFRN 2017, Conjectura 1), and then in "The weighted fair sequences problem", Computers & Operations Research 91 (2018), 121-131. In the report's words:

> Consider a CSP instance with n symbols and such that c_i >= c_{i+1}, for i = 1, ..., n-1. There exists at least one optimal solution to this instance such that m_i >= m_{i+1}, where m_i is the number of used copies of symbol x_i [...]

The problem: a circular sequence of T symbols with T <= T_MAX, "where T_MAX is a parameter of the problem"; every symbol occurs; D_i is the largest distance between consecutive copies of symbol i, counted also across the end of the cycle; the goal is to minimise the largest c_i D_i, with positive whole numbers c_i.
The authors call the claim intuitive and use it as a cut in their exact method. They tested 5 to 15 symbols with caps of 2n to 4n. M. Sinnl (Comput. Oper. Res. 2022, arXiv:2108.03024) points out that the method therefore rests on an unproven conjecture.
We have read the report and the thesis, not the journal version.

## The counterexample
Eleven tasks with weights c = (1260, 840, 840, 420, 280, 280, 280, 252, 210, 180, 105), and any cap T_MAX >= 144, or no cap at all.
- Best value: 5040. This allows the waits d_i = 5040/c_i = (4, 6, 6, 12, 18, 18, 18, 20, 24, 28, 48).
- Every best timetable has a length T that is a multiple of 48, and per 48 slots the three tasks of weight 280 get 8 turns together, while the task of weight 252 alone gets 3. So one of the three gets at most 8/3 turns per 48 slots, fewer than the less important task.

One best timetable (144 slots; turns 36, 24, 24, 12, 8, 8, 8, **9**, 6, 6, 3):

    2 1 3 4 5 1 2 8 3 1 6 10 2 1 3 4 7 1 2 9 3 1 5 8 2 1 3 4 6 1 2 10 3 1 7 8 2 1 3 4 5 1 2 9 3 1 6 11
    2 1 3 4 7 1 2 8 3 1 5 10 2 1 3 4 6 1 2 9 3 1 7 8 2 1 3 4 5 1 2 10 3 1 6 8 2 1 3 4 7 1 2 9 3 1 5 11
    2 1 3 4 6 1 2 8 3 1 7 10 2 1 3 4 5 1 2 9 3 1 6 8 2 1 3 4 7 1 2 10 3 1 5 8 2 1 3 4 6 1 2 9 3 1 7 11

## Proof
1. A task with m_i turns has m_i D_i >= T, so the sum of 1/D_i is at most (sum of m_i)/T = 1.
2. A value below 5040 would mean D_i <= d_i - 1 for all i, but the sum of 1/(d_i - 1) is 1.155 > 1. So 5040 is the best possible value, it is reached by the timetable above, and the best timetables are exactly the circular sequences with D_i <= d_i for all i.
3. Read such a sequence from left to right and note for each task within how many slots it must come again. This is a walk through a finite graph of situations. Start with "every task was just served"; after one round the walk is in the periodic situation. So every best timetable, whatever its length, is a closed walk in the part of the graph that can be reached from this start.
4. The graph has 1,574,979 situations and 2,063,482 moves, once situations are left out in which more than L turns are forced within the next L slots, and tasks with equal limits are not told apart. Remove situations without a successor or without a predecessor, again and again (closed walks survive this). What remains is six separate cycles of length 48. In each of them the limits 4, 6, 12, 18, 20, 24, 28, 48 get 12, 16, 4, 8, 3, 2, 2, 1 turns.
5. So every best timetable runs through one of these cycles a whole number of times, and the turns are as stated. Renaming the three tasks of weight 280 does not help, because the smallest of three numbers with sum 8k is at most 8k/3 < 3k. QED

Step 4 is a computation with whole numbers. It was done by three programs with the same result: two by the agent that found the example ([agent](agent), with a certificate) and [graph.js](graph.js), written separately for this check (about 10 seconds: `node graph.js`). `witness.py` checks the timetable from the definition.

**Why it happens.** The small problem with limits 3, 5, 6, 7, 12 has only two solutions, mirror images of each other, and in both the task with limit 5 is served every 4 slots on average, with waits 4, 3, 5. Stretched by four it is the task with limit 20, served every 16 slots on average. A task with limit 18 needs a turn only every 18 slots, but it cannot take over these turns because of the gap of 20.

## The first example
The first counterexample we found works only for caps from 240 to 287: [first-example](first-example). It has the same number of tasks.

## What is not claimed
- 11 tasks need not be the smallest number.
- It does not show that any published benchmark result is wrong, only that the cut can remove every best solution.

**Who found it:** Claude Fable found this example; Claude Opus 5.6 had found the first one, for limited length. Earlier in the night another Claude Fable, searching only up to about 20 slots, had guessed that the conjecture is true.
**Newness:** no earlier proof or disproof found by 23 December 2026 in two rounds of searching (web in English and Portuguese, later work of the same group up to a 2025 dissertation that still calls it unproved, neighbouring topics such as pinwheel scheduling and response time variability). Three citing papers could not be read. Not peer reviewed.
