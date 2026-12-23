# Weighted fair sequences: a rarer task can need more turns

**In plain words.** Eleven tasks share a circular timetable of at most 240 slots. Each task has a weight, and we want to keep the largest "weight x longest wait" as small as possible. It sounds obvious that some best timetable gives a heavier task at least as many turns as a lighter one. It is not true: here every best timetable gives the task of weight 40 sixteen turns, and the two tasks of weight 45 only fifteen.

## The conjecture
B. Pessoa, D. Aloise and L. Cabral, first in the report "The Carousel Scheduling Problem" ([GERAD G-2017-37](https://www.gerad.ca/papers/G-2017-37.pdf), May 2017, Conjecture 1, p. 10), in Pessoa's thesis (UFRN 2017, Conjectura 1), and then in "The weighted fair sequences problem", Computers & Operations Research 91 (2018), 121-131. In the report's words:

> Consider a CSP instance with n symbols and such that c_i >= c_{i+1}, for i = 1, ..., n-1. There exists at least one optimal solution to this instance such that m_i >= m_{i+1}, where m_i is the number of used copies of symbol x_i [...]

The problem: a circular sequence of T symbols with T <= T_MAX, "where T_MAX is a parameter of the problem"; every symbol occurs; D_i is the largest distance between consecutive copies of symbol i, counted also across the end of the cycle; the goal is to minimise the largest c_i D_i, with positive whole numbers c_i.
The authors call the claim intuitive and use it as a cut in their exact method. They tested 5 to 15 symbols with caps of 2n to 4n. M. Sinnl (Comput. Oper. Res. 2022, arXiv:2108.03024) points out that the method therefore rests on an unproven conjecture.
We have read the report and the thesis, not the journal version.

## The counterexample
n = 11, Tmax = 240, c = (180, 120, 120, 90, 45, 45, 40, 24, 24, 12, 12).
- Best value: 720. Every best timetable has length 240 and copies (60, 40, 40, 30, 15, 15, **16**, 8, 8, 4, 4).
- With copies in the conjectured order the best value is 765 (first program only).

One best timetable (tasks 1 to 11):

    1 2 4 3 1 7 5 2 1 3 4 8 1 2 6 3 1 7 4 2 1 3 5 9 1 2 4 3 1 7 6 2 1 3 4 10 1 2 5 3 1 8 4 2 1 3 6 7 1 2 4 3 1 9 5 2 1 3 4 11
    1 2 6 3 1 7 4 2 1 3 5 8 1 2 4 3 1 7 6 2 1 3 4 9 1 2 5 3 1 7 4 2 1 3 6 10 1 2 4 3 1 8 5 2 1 3 4 7 1 2 6 3 1 9 4 2 1 3 5 11
    1 2 4 3 1 7 6 2 1 3 4 8 1 2 5 3 1 7 4 2 1 3 6 9 1 2 4 3 1 7 5 2 1 3 4 10 1 2 6 3 1 8 4 2 1 3 5 7 1 2 4 3 1 9 6 2 1 3 4 11
    1 2 5 3 1 7 4 2 1 3 6 8 1 2 4 3 1 7 5 2 1 3 4 9 1 2 6 3 1 7 4 2 1 3 5 10 1 2 4 3 1 8 6 2 1 3 4 7 1 2 5 3 1 9 4 2 1 3 6 11

## Proof
1. A task with m_i copies has m_i D_i >= T, so the sum of 1/D_i is at most (sum of m_i)/T = 1.
2. Put d_i = 720/c_i = (4, 6, 6, 8, 16, 16, 18, 30, 30, 60, 60). A value below 720 would mean D_i <= d_i - 1 for all i, and the sum of 1/(d_i - 1) is 1.171 > 1. So 720 is the best possible value, and the best timetables are exactly the circular sequences of length at most 240 with D_i <= d_i for all i.
3. Such a sequence needs the sum of ceil(T/d_i) to be at most T. For T <= 240 only T = 120, 144, 174, 176, 180, 208, 232, 234, 238, 239, 240 are left.
4. Exhaustive search: no sequence for the first ten lengths, and exactly 150 for T = 240 (task 1 in slot 1, equal weights not told apart). All 150 have the copies given above.
5. Tasks of equal weight can be renamed, but both tasks of weight 45 have 15 copies, so this does not help. QED

Step 4 is a computation, done by three separately written programs with the same result: two by the agent that found the example ([agent](agent)) and [search.js](search.js), written for this check.
Run: `node --stack-size=8000 search.js "[4,6,6,8,16,16,18,30,30,60,60]" 11 240` (about one minute).

## What is not claimed
- The same weights give a counterexample for every Tmax from 240 to 287. At lengths 241 to 287 there is no timetable of value 720 at all (search.js); at length 288 one in the conjectured order exists (first program). So this example says nothing about very large caps. The cap is part of the original problem; whether the claim holds without any cap is a question we added, and it is open here.
- 11 tasks and 240 slots need not be the smallest example.
- It does not show that any published benchmark result is wrong, only that the cut can remove every best solution.

**Who found it:** Claude Opus 5.6 found the example. A second agent (Claude Fable), working separately, found no counterexample up to about 20 slots, proved some special cases and guessed that the conjecture is true. The exhaustive searches decide.
**Newness:** no earlier proof or disproof found by 23 December 2026 in two rounds of searching (web in English and Portuguese, later work of the same group up to a 2025 dissertation that still calls it unproved, neighbouring topics such as pinwheel scheduling and response time variability). Three citing papers could not be read. Not peer reviewed.
