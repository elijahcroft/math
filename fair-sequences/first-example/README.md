# The first example: 11 tasks, at most 240 slots

This was the first counterexample found. It works for a cap T_MAX between 240 and 287; the example on [the main page](../README.md) needs no cap. See there for the wording of the conjecture.

## Example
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

## Range
At lengths 241 to 287 there is no timetable of value 720 at all (search.js); at length 288 one in the conjectured order exists (first program). So these weights are a counterexample exactly for caps from 240 to 287.
