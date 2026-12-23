# Keep it or swap it: the Lean proof (23 December 2026)

## In plain words
Each of n players gets a hidden random number between 0 and 1 and may swap it once for a new one, without seeing what the others do. The
highest number wins. A player with **threshold** t keeps the first number if it is at least t. An **equilibrium** is a choice of thresholds in which
nobody can win more often by changing only the own threshold. Lean has checked: for every n >= 2 there is exactly one equilibrium. In it all
use the same threshold a, the only solution of n a^(2n-2) + (n-1) a^(2n-1) = 1 in [0,1], and everybody wins with chance 1/n.

## What is proved (definitions and statements: Keep/Statement.lean)
| Name | Statement |
|---|---|
| `main_theorem` | for n >= 2 there is a with 0 < a < 1 which is the only solution of the equation in [0,1]; thresholds t_1..t_n are an equilibrium if and only if all t_i = a; with t_i = a everybody wins with chance 1/n |
| `best_reply` | threshold s is best against given thresholds of the others exactly when G_i(s) = mean of G_i, where G_i(x) = chance that all others end at or below x. This is derived from the winning chance, not assumed |
| `no_rule_is_better` | in an equilibrium no other rule helps a single player either: not even keeping the first number u with any probability k(u) |
| `below_formula` | the chance that a player with threshold t ends at or below x is t x + max(x-t, 0), derived from the rules |
| `limits_exist` | every limit used in the definitions exists |
| `mean_is_integral` | for a continuous f on [0,1] with a primitive P, the mean used here is P(1) - P(0), the ordinary integral |
| `Examples` | n = 2: equilibrium iff all t_i >= 0 with t^2 + t = 1 (golden ratio 0.618...); n = 3: 0.691 < t_i < 0.692; n = 4: 0.737 < t_i < 0.738 |

**How chances are defined.** `mean f` is the limit of (f(1/N) + f(2/N) + ... + f(N/N))/N, the average of f over a uniform number. The winning
chance of player i with threshold s is the mean over the first number u of: G_i(u) if s <= u, else the mean of G_i(v) over the second number v.
G_i is the product of the chances of the other players, because they are independent. This product rule and the formula by two draws are the
model; a probability space with 2n independent uniform numbers is not built, since the measure theory part of Mathlib is not compiled here.

## Not covered
- Uniqueness is proved among threshold strategies. The written proof also allows other strategies for everybody (every best reply is then a
  threshold, up to chance 0); in Lean that is proved only for one player who deviates from an equilibrium (`no_rule_is_better`).
- Whether the result is new.

## Where the Lean proof is shorter than the written one
Steps (1) to (4) of the written proof and the bound a_i >= 1/2 (Jensen) are replaced by one inequality between F_t(x) = t x + max(x-t, 0):
for 0 <= b < a, d = a - b and all x >= 0:   **F_b(a) (F_b(x) - F_a(x)) <= d F_b(x)**   (`key` in Unique.lean).
- x <= b: the left side is <= 0. b <= x <= a: both sides are linear in x and the inequality holds at both ends. x >= a: the left side is
  d F_b(a) (1-x), which falls; the right side grows; at x = a it reads F_b(a)(1-a) <= F_b(a).
- Multiply by P(x), the product for the other n-2 players, and take the mean (strict, because of x near 1). With the two equilibrium
  conditions this gives F_b(a) (F_b(a)P(a) - ab P(b)) < d F_b(a) P(a). As F_b(a) = ab + d, this says ab (P(a) - P(b)) < 0. But P grows.
No gap was found in the written proof.

## Files
Statement; Mean (limits, monotone functions have a mean); Game (formula, best replies); Unique (different thresholds impossible); Symmetric
(equation, root, value 1/n); Main; Examples; Integral; Audit. notes.md: working notes.

## Check again
    powershell -ExecutionPolicy Bypass -File check.ps1
Lean 4.37.1 and the compiled Mathlib in %USERPROFILE%\lean\laplacian-energy (only read); one file at a time, cap 3000 MB, waits for 2.2 GB of free
memory and for other Lean programs; then forbidden words, axioms, and leanchecker on every file. Output of the last run from a clean copy:
check_output.txt.
