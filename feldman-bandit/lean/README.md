# Always play the arm that is most likely to be good: a computer-checked proof

**Result.** The conjecture of M. Nouiehed and S. M. Ross, "A conjecture on the Feldman bandit problem" (Journal of Applied Probability 55, 2018,
318-324), is true for any number of arms. The proof is checked by the program Lean 4.

## What it says, in plain words
There are several slot machines (*arms*). One of them is *special*: it wins with chance alpha. All others win with chance beta. Both numbers
are known, but not which arm is the special one; for each arm we only know the chance that it is. We play n games, one after the other. Before
each game we may choose any arm, and we may use what we have seen so far.

Call an arm *good* if it wins with the larger one of the two chances. The *greedy* rule says: always play an arm that is most likely to be good, given the results
so far. Greedy rules are often not the best ones, because it can pay to try out another arm in order to learn something.

Here greedy is best, in a strong sense. Fix any goal: "at least k wins in n games". The greedy rule makes the chance of reaching the goal as large as possible,
for every k and every n, although the rule does not know k or n.

Example (page 323 of the paper, checked in Lean): two arms, alpha = 0.8, beta = 0.3; arm A is special with chance 0.6. We want at least one win in two games. Greedy plays
A first. After a loss the chance that A is special is only 0.3, so greedy changes to B. It reaches the goal with chance 0.86. Always playing A gives only 0.78.

## What was known
Feldman (1962, two arms) and Rodman (1978, any number) showed that greedy has the largest *average* number of wins. Nouiehed and Ross proved the
stronger statement for k = 1 and k = n, and for two arms and k = n - 1. Two arms and all k: Chen, Lin, Zhang (2024), quoted from its abstract only.

## What is proved
All definitions and statements are in `Feldman/Statement.lean`; read this file first. The proofs are collected in `Feldman/Main.lean`.

| Name | Statement |
|---|---|
| `greedy_is_best` | **The conjecture.** For any finite number of arms, all n and k, and all alpha and beta from 0 to 1: a greedy strategy reaches "at least k wins in n games" with at least the chance of any other strategy. This holds for every greedy strategy, however it breaks ties. |
| `greedy_exists` | There is a strategy that is greedy for all n at once. So the theorem is not empty. |
| `greedy_beats_random` | Choosing among strategies at random does not help either. |
| `greedy_best_on_average` | Greedy also has the largest average number of wins (known before). |
| `chances_are_chances` | In the model all chances are at least 0 and add up to 1. |
| `posterior_is_bayes` | The chance that an arm is special, given the results so far, follows Bayes' rule. |
| `greedy_if_special_is_better`, `greedy_if_special_is_worse` | If alpha > beta, greedy plays an arm most likely to be special; if alpha < beta, an arm least likely to be special. |

What the definitions say: an outcome consists of the special arm and the list of n results; its chance is the prior chance of that arm times the chances of
the results. A strategy is any function from the results so far to the next arm. "Given the results so far" is an ordinary conditional chance in this model. Results that cannot
occur put no condition on the greedy strategy.

`Feldman/Examples.lean` checks the definitions: the example above for every p from 1/2 to 7/9 (always 0.86, as the paper says), the fall from 0.6 to 0.3, three arms with alpha > beta and
with alpha < beta, a tie, and the remark that a rule which also looks at the arms played so far is nothing more general.

## What is not covered
- Games that pay other amounts than "win" or "loss" (a remark in `../proof.md`, not checked in Lean).
- Strategies that toss a coin before every single game. They are covered through `greedy_beats_random` only by the usual argument that all coins can be tossed in advance; that argument is not in Lean.
- Infinitely many arms, and more than one special arm.
- Whether greedy is the *only* best rule. It is not; the paper has examples.
- Whether the result is new. That is a matter of searching the literature, not of Lean.

## The idea of the proof
The full proof is in `../proof.md`, less than a page. It is simpler than the first written proof, which used derivatives and limits.

1. Give every arm a *weight*: its prior chance times the chance of the results so far if it is the special one. Greedy means: play the heaviest arm (if alpha > beta).
2. Compare "play j first" with "play M first", where M is the heaviest arm other than j. Make j a little heavier. Then "play j first" gains at least as much from this as "play M first".
3. This is proved by going from n to n + 1 games. The point is that "first M, then j" and "first j, then M" are worth the same: the order of two games does not matter.
4. Now let M be the heaviest arm of all, and make j heavier until it weighs the same as M. At that point both choices are worth the same. On the way there "j first" gained at least as much as "M first".
   So before, "M first" was at least as good.

| File | Content |
|---|---|
| `Statement.lean` | definitions and statements |
| `Core.lean` | the proof in terms of weights (points 2 to 4) |
| `Model.lean` | from sums over all outcomes to the step-by-step calculation with weights |
| `Greedy.lean` | Bayes' rule; "most likely to be good" means "best weight" |
| `Main.lean` | the theorems |
| `Examples.lean`, `Audit.lean` | checks of the definitions, list of axioms |

## How to check it again

    powershell -ExecutionPolicy Bypass -File check.ps1

This compiles one file at a time with Lean 4.37.1 and an already built Mathlib v4.37.1 (path in the script), looks for forbidden shortcuts, lists the
axioms, and then runs `leanchecker` on every file. The saved output is `check_output.txt`. No `sorry`, no `native_decide`, no extra axioms. It needs about 1 GB of memory.
