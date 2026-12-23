# When should a searcher finish one side first? The Lean proof (23 December 2026)

## In plain words
Something is hidden on one of two rays that start at the same point; we know the chance of every place. We start at the common point and walk with speed 1.
Turning round early costs time, because we walk the same stretch again. When is it best to walk one ray to its end and then the other?

A published theorem (S. Alpern and T. Lidbetter, EJOR 285 (2020) 965-976, Theorem 7) says: exactly when the distribution is "forward biased", a condition
on each ray alone. Lean has checked that **the "if" half is false** (an example with four places), that the "only if" half is right, and **the corrected
condition**.

## What is proved (definitions and statements: Search/Statement.lean)
| Name | Statement |
|---|---|
| `theorem_E` | the example (right: 11/20 at 1/2, 7/60 at 1; left: 3/10 at 9/20, 1/30 at 1; both rays have length 1) is forward biased, strictly so between the centre and the ends; the search 1/2 right, 9/20 left, right end, left end is strictly better than both searches without early turning |
| `example_time`, `_right`, `_left` | the three expected times: 727/600; 92/75 = 736/600 (right ray first); 142/75 (left ray first) |
| `theorem_F` | finishing ray j first is optimal among all searches with finitely many legs **if and only if** (x + y)(1 - F_j(x)) >= (b + y) F'(y) for all 0 <= x < b, 0 < y <= b' (b, b' the lengths of ray j and of the other ray, F' for the other ray). If ray j has the larger ratio of probability to length, the same condition decides whether any search without early turning is optimal |
| `theorem_G` | the published condition is the corrected one with x = 0 only and with y = b' only; and a search without early turning can be optimal only if the distribution is forward biased |
| `firstTime_isLeast` | the time used in the definition is the first moment at which the walking searcher stands at the hiding place |
| `meanTime_eq` | the expected time equals E[D] + 2C, C = sum over the legs of length times the chance that nothing is found up to the end of the leg |

## Definitions
- `Hiding n`: n places, each with a ray, a distance > 0 and a probability; the lengths of the rays, no place beyond the end; the probabilities sum to 1.
- `Leg`: (ray, distance), out to that distance and back. A search is a finite list of legs that visits every place of positive probability. Legs may also
  be useless (shorter than an earlier one) or go beyond the end of the ray.
- `meanTime`: sum over the places of probability times first arrival time.
- `ForwardBiased`: F_j(x) <= (x + max(p_j m - b_j, 0)) / (x + m - b_j), m = b_1 + b_2, for both rays and all real x with 0 <= x <= b_j. The wording was
  taken from `proofs.md` (section C2) of the written proof; the paper itself was not opened again for this Lean text.

## How the proof of Theorem F goes
"Only if": compare with the search x, y, end, end. "If": the written proof pairs each leg on ray 1 with the next leg on ray 2. Lean does the same by
induction on the list of legs with a lower bound for the cost still to come, `low a w = b (p' - F'(w)) - a (1 - F(a) - F'(w))`, and a second form of the bound for
the moment after a leg on the other ray (`cost_ge`). The ratio condition is not needed for "ray j first is optimal if and only if". No gap was found in
the written proof.

## Not covered
- Distributions with densities, and searches with infinitely many legs (section C2 mentions both).
- "Finish a ray" means: walk to its end `len`. If the last place of a ray lies before the end, take that distance as the length.
- More than two rays (section C1), and the question whether the correction is new.

## Files
Statement; Walk (first arrival); Cost (E[D] + 2C); Criterion (Theorems F and G); Example (Theorem E); Audit (prints definitions, statements, axioms).

## Check again
    powershell -ExecutionPolicy Bypass -File check.ps1
Lean 4.37.1 and the compiled Mathlib in %USERPROFILE%\lean\laplacian-energy (only read); one file at a time, cap 3000 MB, waits for 2.2 GB of free
memory and for other Lean programs; then forbidden words, axioms, and leanchecker on every file. Output of the last run from a clean copy:
check_output.txt. Axioms used: propext, Classical.choice, Quot.sound.
