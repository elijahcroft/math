# Weighted fair sequences: a rarer task can need more turns

**In plain words.** Ten tasks share a circular timetable. Each task has a weight, and we want to keep the largest "weight x longest wait" as small as possible. It sounds obvious that in some best timetable a more important task never gets fewer turns than a less important one. The people who introduced the problem believed it, used it in their method and could not prove it. It is false: here is an example in which **every** best timetable, of any length, gives the task of weight 144 more turns than the task of weight 168 or the task of weight 167.

## The conjecture
B. Pessoa, D. Aloise and L. Cabral, first in the report "The Carousel Scheduling Problem" ([GERAD G-2017-37](https://www.gerad.ca/papers/G-2017-37.pdf), May 2017, Conjecture 1, p. 10), in Pessoa's thesis (UFRN 2017, Conjectura 1), and then in "The weighted fair sequences problem", Computers & Operations Research 91 (2018), 121-131. In the report's words:

> Consider a CSP instance with n symbols and such that c_i >= c_{i+1}, for i = 1, ..., n-1. There exists at least one optimal solution to this instance such that m_i >= m_{i+1}, where m_i is the number of used copies of symbol x_i [...]

The problem: a circular sequence of T symbols with T <= T_MAX, "where T_MAX is a parameter of the problem"; every symbol occurs; D_i is the largest distance between consecutive copies of symbol i, counted also across the end of the cycle; the goal is to minimise the largest c_i D_i, with positive whole numbers c_i.
The authors call the claim intuitive and use it as a cut in their exact method. They tested 5 to 15 symbols with caps of 2n to 4n. M. Sinnl (Comput. Oper. Res. 2022, arXiv:2108.03024) points out that the method therefore rests on an unproven conjecture.
We have read the report and the thesis, not the journal version.

## The counterexample
Ten tasks with weights **c = (336, 335, 252, 251, 168, 167, 144, 126, 112, 63)**, and any cap T_MAX >= 96, or no cap at all.
- Best value: 2016. It allows the longest waits d = (6, 6, 8, 8, 12, 12, 14, 16, 18, 32).
- In every best timetable 9 (m_5 + m_6) <= 16 m_7. So task 5 or task 6 has at most 8/9 as many turns as the less important task 7.

One best timetable (96 slots; turns 16, 16, 12, 12, 8, 8, **9**, 6, 6, 3):

    1 3 2 4 5 7 1 8 2 3 6 4 1 9 2 7 5 3 1 4 2 10 6 8
    1 3 2 4 5 7 1 9 2 3 6 4 1 7 2 8 5 3 1 4 2 9 6 7
    1 3 2 4 5 10 1 8 2 3 6 4 1 7 2 9 5 3 1 4 2 7 6 8
    1 3 2 4 5 9 1 7 2 3 6 4 1 10 2 8 5 3 1 4 2 7 6 9

## Proof
1. A task with m_i turns has m_i D_i >= T, so the sum of 1/D_i is at most (sum of m_i)/T = 1.
2. A value below 2016 would need longest waits of at most 5, 6, 7, 8, 11, 12, 13, 15, 17, 31, but the sum of their reciprocals is 1.043 > 1. So 2016 is the best possible value, it is reached by the timetable above, and the best timetables are exactly the circular sequences with D_i <= d_i for all i.
3. Read such a sequence from left to right and note for each task within how many slots it must come again. This is a walk through a finite graph of situations. Start with "every task was just served"; after one round the walk is in the periodic situation. So every best timetable, whatever its length, is a closed walk in the part of the graph that can be reached from this start.
4. Leave out situations in which more than L turns are forced within the next L slots, and do not tell tasks with equal limits apart. The graph then has 457,220 situations. Remove situations without a successor or without a predecessor, again and again (closed walks survive this): 192 are left, and each has exactly one move.
5. Give a turn of a task with limit 12 the points +9 and a turn of the task with limit 14 the points -16. The program finds whole numbers phi such that on every remaining move phi(from) >= points + phi(to). Adding this up around a closed walk gives 9 (m_5 + m_6) - 16 m_7 <= 0. QED

Steps 4 and 5 are computations with whole numbers. Three programs, written separately, give the same result: two by the agent that found the example ([agent](agent)) and [bound.js](bound.js), written for this check:

    node bound.js "6,6,8,8,12,12,14,16,18,32" 12:9 14:-16

`witness.py` checks the timetable from the definition.

**Why it happens.** Every second slot carries a smaller system with limits 4, 4, 7, 8, 9, 16, in which the task with limit 7 is forced to come every 16/3 slots on average. The other slots carry 3, 3, 6, 6, which fill them exactly, so the tasks with limit 6 come exactly every 6 slots. Since 16/3 < 6, the task that may wait longer comes more often. Doubling gives limits 14 and 12.

## More
- **A second example, found separately:** [second-example](second-example), 11 tasks with weights (1260, 840, 840, 420, 280, 280, 280, 252, 210, 180, 105), any length.
- **The first example:** [first-example](first-example), 11 tasks, works only for caps from 240 to 287.
- **Small numbers of tasks:** without a cap the conjecture is true for up to 6 tasks. This rests on a computer enumeration that was not repeated with a separate program ([agent](agent)). For 7, 8 and 9 tasks it is open here.
- **What the rule costs:** in the example with weights 2016/d the best timetable that respects the conjectured order has value 2142, which is 6.25% worse.
- None of this shows that a published benchmark result is wrong, only that the rule can remove every best solution.

**Who found it:** two AI agents (Claude Opus 5.6 and Claude Fable) worked on the question without a cap separately, and both found counterexamples. Earlier in the night another Claude Fable, searching only up to about 20 slots, had guessed that the conjecture is true.
**Newness:** no earlier proof or disproof found by 23 December 2026 in two rounds of searching (web in English and Portuguese, later work of the same group up to a 2025 dissertation that still calls it unproved, neighbouring topics such as pinwheel scheduling and response time variability). M. Sinnl (arXiv:2108.03024) and an undergraduate thesis from the same group (P. Mousinho, UFPB 2022) also call it unproved. Not read: the 2018 journal article, P. Mousinho's master's dissertation of 2024, and three citing papers. Not peer reviewed.
