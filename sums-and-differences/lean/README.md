# Sums against differences on a network: the Lean proof (23 December 2026)

## In plain words
Give every point of a network its own whole number. Write on every connection the *sum* of the two numbers at its ends and count how many different
sums appear. Choose the numbers so that this count is as small as possible: that is the **sum index**. Do the same with the *difference* (larger minus
smaller number): that is the **difference index**. J. Haslegrave conjectured (2023) that the difference index is never larger than the sum index.

Lean, a program that checks proofs step by step down to the rules of logic, has now checked: **this is false.** For every k >= 4 there is a finite connected
network for which k different sums are enough, but k different differences are not.

## What is proved (definitions and statements: SumDiff/Statement.lean)
| Name | Statement |
|---|---|
| `main_theorem` | For every k >= 4 there is a finite connected graph with sum index exactly k and difference index at least k + 1 |
| `conjecture_false` | Not every finite graph has difference index <= sum index |
| `indices_are_attained` | For finite graphs both counts are finite, both minima are reached by some numbering, and no numbering does better. So the two definitions mean what the words say |
| `Examples.sumIndex_triangle`, `diffIndex_triangle` | The triangle has sum index 3 and difference index 2 (numbers 0, 1, 2: sums 1, 2, 3, differences 1, 2) |

Graphs are Mathlib's `SimpleGraph` on a finite type; a numbering is an injective function from the vertices to the integers.

## Not covered
- The 86-point network with difference index at least 5: that is a separate computer search and is not checked by Lean.
- The exact difference index of any of these graphs, and small examples. The graph used here for k = 4 is a ball of radius 19,440,000 (the written proof
  gets by with 1110); only its existence and its two properties matter.
- Whether the result is new, and whether the conjecture is quoted correctly: Lean cannot check that.

## The proof in Lean
Same graphs and same plan as the written proof (README of sums-and-differences); two steps are done in a different way.
1. *Graph* (`Ball.lean`). Vertices: integer vectors reached from z = (1, 1, 1, -2, 0, ..., 0) by at most R steps v -> 2 e_i - v; v and w are joined if v /= w and v + w = 2 e_i
   for some i. Reading the vector as digits in base 4R + 5 gives k sums; the k connections at z have k different sums under every numbering.
2. *Seven points force two independent relations* (`Labels.lean`, Lemma 1 of the written proof). A triangle v1 v2 v3 and three paths z, w_i, v_i. If all relations were parallel, two of the seven
   points would get the same number. The step "same sum, same length, no cancellation, so the same steps" is `perm_of_vecs`.
3. *Counting* (`Count.lean`, Lemma 2). Instead of rounding down, everything is multiplied by the minor Delta /= 0 of the two relations: Delta (f(v) - f(z)) is a combination of the other K - 2
   differences with coefficients at most 150 R. So a numbering with K <= k differences allows at most (300 R + 1)^(k-2) vertices.
4. *The ball is larger* (`le_card_ball`): radius 2 m u, m = k - 1, gives at least (u + 1)^m vertices. With u = (600 m)^(m-1) this exceeds the bound of step 3.

No gap was found in the written proof.

## Files
Statement; Labels; Count; Ball; Main; Examples; Audit. notes.md: working notes.

## Check again
    powershell -ExecutionPolicy Bypass -File check.ps1
Lean 4.37.1 and the compiled Mathlib in %USERPROFILE%\lean\laplacian-energy (only read); one file at a time, cap 3000 MB, waits for 2.2 GB of free memory and
for other Lean programs; then forbidden words, axioms, and leanchecker on every file. Output of the last run from a clean copy: check_output.txt.
