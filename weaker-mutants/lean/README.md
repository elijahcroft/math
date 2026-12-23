# Quiet places are not always the better start: the Lean proof (23 December 2026)

## In plain words
Every place of a network is held by one individual. At each step one individual has a child, fitter ones more often, and the child replaces
somebody according to the arrows of the network. One mutant appears; everybody else has fitness 1, the mutant has fitness r. Will its
descendants take over? Compare two ways to pick the place of the first mutant:
- **random start:** every place is equally likely;
- **temperature start:** a place is more likely the more often it is replaced (this is where mutants appear when mutations happen at birth).

For fitter mutants the random start is known to be better or equal. Lean has checked that **for weaker mutants (r < 1) this is false**: for
every r between 0 and 1 there is a network in which the temperature start is strictly better. Four places are enough for very weak mutants. For
equal fitness (r = 1) the random start is never worse, and both are equal only if all places are replaced equally often.

## What is proved (definitions and statements: Mutant/Statement.lean)
| Name | Statement |
|---|---|
| `solution_theorem` | r > 0, strongly connected network: the first-step equations have exactly one solution, the chance of taking over |
| `theorem_A` | the network with 4 places, r = 1/10000: random start < temperature start |
| `four_gap_exact`, `four_values` | the exact fractions: sum of (1 - T_v) x_v = -16753181283328598040734173172/192514589201471590957971284161387866957501 |
| `four_solution` | the same network, every r > 0, all 16 sets of mutants: the chance as a quotient of two explicit polynomials in r |
| `theorem_B` | the same network: temperature start better for every 0 < r <= 3/10000, random start better for every r >= 33/100000 |
| `theorem_C` | **for every 0 < r < 1 there is a finite network with random start < temperature start** |
| `clusters_of_four` | more exactly: 4k places are enough if r^k <= 3/10000 (r = 1/2: k = 12, 48 places) |
| `theorem_D` | r = 1: temperature start <= random start, with equality exactly if all temperatures are 1 |
| `well_mixed` | check of the definitions: if all k places are equally likely for every child, the chance is Moran's (1 - r^-m)/(1 - r^-k) |

## The model, and where the equations come from
`w x y` is the chance that the child of x goes to place y (rows sum to 1, y = x allowed, every place can be reached from every other).
One step: parent x with chance fitness(x) / total fitness, then y with chance `w x y`; y gets the type of x. `allMutants n A` is the chance that
everybody is a mutant after n steps, starting from the set A (defined step by step). `fixation A` is its least upper bound, and Lean proves that it is
the limit (`allMutants_tendsto`). For the limit f(A) = sum over the possible steps of chance times f(new set) (`fixation_mean`). Multiply by the total
fitness; steps in which parent and replaced individual have the same type change nothing and drop out. What is left, for every set A that is
neither empty nor everything, is

sum over x in A, y not in A of r w(x,y) (f(A+y) - f(A)) + sum over x not in A, y in A of w(x,y) (f(A-y) - f(A)) = 0,

with f(empty) = 0 and f(all) = 1. T_v = sum over u of w(u,v). The difference (random start - temperature start) times the number of places is
the sum of (1 - T_v) f({v}), called `gap` (`gap_eq`).

## How the proofs go
- **One solution only:** the difference of two solutions has its largest value at some largest set; an arrow leaves that set, so a larger set has the same
  value; contradiction unless the value is 0.
- **A and B:** `programs/four_solution.py` computes the solution as polynomials in r; Lean checks the 14 equations and the sign.
- **C:** each of the 4 places becomes a cluster of k places; a child leaves its cluster only with chance e. As in the written proof, the clusters
  behave for e -> 0 like the 4-place network with fitness r^k. The Lean proof does not follow the process in time. It takes a convergent subsequence of the
  solutions for e -> 0 and shows, by dividing the equation at "all clusters uniform" by e, that the limit solves the 4-place equations for r^k; by
  uniqueness it is that solution. So no estimate of the speed of mixing is needed.
- **D:** as in the written proof (section 5, step 4). The weights with sum over y of w(v,y) x_y = T_v x_v come from a determinant that is 0.
No gap was found in the parts of the written proof that were formalised.

## Not covered
- How small e must be in Theorem C (only that some e works), and the smaller examples with 5 and 9 places.
- The networks whose connections are the same in both directions (section 4 of the written proof), and "three places are never enough".
- The theorem for fitter mutants (r > 1), which is due to T. Correia, and the question whether the result is new.
- The step from the recursion `allMutants` to a random process on infinite sequences of steps; the recursion is the definition here.

## Files
Statement; Solution (limit, uniqueness); Four (A, B); Clusters (C); Neutral (D); Audit (prints definitions, statements, axioms). `programs`: the
polynomials of the 4-place network (Python with sympy; not needed for the check). notes.md: working notes.

## Check again
    powershell -ExecutionPolicy Bypass -File check.ps1
Lean 4.37.1 and the compiled Mathlib in %USERPROFILE%\lean\laplacian-energy (only read); one file at a time, cap 3000 MB, waits for 2.2 GB of free
memory and for other Lean programs; then forbidden words, axioms, and leanchecker on every file. Output of the last run from a clean copy:
check_output.txt. Axioms used: propext, Classical.choice, Quot.sound.
