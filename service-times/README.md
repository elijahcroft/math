# Impatient tasks: a longer queue can mean more time per task

**In plain words.** A server works on tasks that leave if they wait too long. It must decide in advance how much time to give the next task, and it never learns whether the task was finished. One expects: the more tasks are waiting, the less time each should get. For a well-known rule this fails when the server is lightly loaded: with 4 tasks present the rule gives 0.678 time units, with 10 tasks 0.779.

## The conjecture
K. Glazebrook and E. Punton, "Dynamic policies for uncertain time-critical tasking problems", Naval Research Logistics 55 (2008), 142-155; wording from the copy in E. L. Punton's thesis ("The Development of Processing Schedules when Successful Service Completion is Unobservable and/or Uncertain", Edinburgh 2007): "Formally, we conjecture that t(n, lambda, theta, r, nu) is decreasing in n, lambda, theta and nu but is increasing in r."
Here t(n) is the time that their Heuristic I gives when n tasks are present: the largest t that maximises
gamma(t) + E b(X + Y) - t omega (their equation (20)). lambda is the arrival rate, theta the rate at which each task is lost, and the work of a task has a Gamma(r, nu) distribution.

## What fails
Take r = nu = theta = 1.
- **In n:** for lambda = 0.1, t(4) < 0.73 < t(10); also t(4) < 0.686 < t(5). (About 0.678, 0.695 and 0.779.)
- **In lambda:** for n = 2, t < 0.86 for lambda = 0.01 and t > 0.86 for lambda = 0.1. (About 0.810 and 0.910.)

[check.py](check.py) proves these inequalities with interval arithmetic: it encloses the best rate mu*, and shows that the derivative of the objective has one sign on all of [tau, infinity) or [0, tau]. Two other programs by the agent that found the example agree and reproduce the paper's Table 1 (up to 0.03 in three entries).
In a scan of 2,625 parameter settings there was no violation in theta or r, and six tiny ones in nu that were not checked further. Those parts of the conjecture stay open.

**How much it matters:** little. It is a conjectured property of one heuristic. The authors themselves argued only for small theta.
**Newness:** no earlier report found by 23 December 2026; the three works that cite the paper (Li and Glazebrook 2010; James 2016; James, Glazebrook and Lin 2016) could not be read. Found by Claude Fable, interval proof by Claude Opus 5.6. Not peer reviewed.
