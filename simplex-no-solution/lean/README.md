# The "exists" half of the simplex conjecture is false, checked by Lean

Lean is a program that checks a mathematical proof one logical step at a time. This folder holds a proof that
Lean 4.37.1 (with its library Mathlib v4.37.1) accepted on 23 December 2026.

## In plain words

Take a list of positive whole numbers q = (q1, ..., qn). The paper (Braun, Davis, Hanely, Lane, Solus,
*Integers* 24 (2024), #A60) builds a simplex from it, the many-dimensional version of a triangle: its corners are
the n unit vectors e1, ..., en and the point -q.

Two properties matter:

- **IDP**: blow the simplex up by a whole number k. Every whole-number point inside the blown-up copy must be a sum
  of k whole-number points of the original.
- **Reflexive**: a certain mirror shape of the simplex (its "dual") also has whole-number corners. For these
  simplices it means that every qi divides 1 + q1 + ... + qn.

Conjecture 1 of the paper says: choose how often each number is repeated, and choose which numbers divide which
(at least one division must happen). Then there is exactly one simplex that fits and is both IDP and reflexive.

The theorem here gives choices where there is none at all.

## What is proved

`SimplexMissing/Main.lean`:

- `no_idp_reflexive`: for every y >= 2 there are no positive r1 < r2 < r3 < r4 < r5 whose only divisibilities are
  r1|r3, r1|r4, r2|r3, r2|r5, such that the simplex of q = (r1, r2, r3, r4, r5, ..., r5), with r5 repeated y times,
  is reflexive and IDP.
- `existence_half_false`: so the "there is at least one" half of Conjecture 1 is false. The case used is y = 2, a
  simplex in 6 dimensions.
- `conjecture1_false`: so Conjecture 1 as a whole is false.

`SimplexMissing/Geometry.lean`, the facts from the paper that the proof needs. They are proved here, not assumed:

- `box_of_idp`: IDP implies the box-point condition (a point of height 2 or more has a height-one point below it).
- `corollary_one`: Corollary 1 of the paper, 1 + sum of (qi mod qj) = qj, for reflexive IDP simplices.
- `reflexive_iff`: Theorem 1 of the paper, the divisibility test for reflexive.

`SimplexMissing/Arith.lean` is Steps 1 to 5 of `../PROOF.md`, with whole numbers only.

## Definitions used (`SimplexMissing/Defs.lean`, and the end of `Main.lean`)

- The simplex is the real convex hull of e1, ..., en and -q in n-dimensional space.
- IDP is the real definition with blown-up copies, for every k >= 1. The paper words it with a cone;
  `idp_iff_cone` proves that the two wordings agree for these simplices.
- Reflexive is the paper's own cone definition. `reflexive_iff` shows it agrees with the divisibility test.
- **The numbers are listed in increasing order, r1 < ... < rd.** The text of Conjecture 1 does not repeat this, but
  the paper's Theorem 7 states it and its remarks on three distinct numbers need it: without it, (2, 6, 9) and
  (3, 12, 8) would both fit the same choices. The order matters. If the five numbers could come in any order, the
  theorem would be false: (6, 175, 1050, 168, 1400) with the last number doubled is IDP and reflexive (found by
  computer, not by Lean).

## What is not proved here

- Anything about y = 1. (A computer search finds one simplex there; Lean says nothing about it.)
- Anything about whether this result is new.
- The definitions were compared with the wording of the paper by the AI that wrote the proof, not by a
  mathematician.

## Checks made

- No `sorry`, no added axioms, no `native_decide`. `axioms.txt` shows what Lean reports: only `propext`,
  `Classical.choice` and `Quot.sound`, the three standard ones.
- All files were replayed with `leanchecker`, Lean's separate checker, with no errors.
- `Sanity.lean` shows that the definitions can be met: the segment from -1 to 1 is IDP and reflexive. It also shows
  that (15, 64, 960, 3120, 4160) with the last number doubled is reflexive but not IDP.
- Deliberately wrong versions were rejected: y >= 1 in place of y >= 2, 4161 in place of 4160, and a shifted
  point in Step 5.

## Running it again

On this computer, in PowerShell, from this folder (about two minutes):

    powershell -ExecutionPolicy Bypass -File check.ps1

It uses the Mathlib already built in a local build folder and only reads from it. For another
place, add `-Packages <folder that holds mathlib, batteries, ...>`.

On another computer, with Lean's installer `elan` in place:

    lake exe cache get
    lake build
    lake env lean SimplexMissing/Audit.lean

The first command downloads several gigabytes. This second route has not been tried with this folder.

## Credit

The proof follows `../PROOF.md`. The one change is in Step 5, where the point is written out directly as
(w^2 - 1)(2w^2 - w + 2)P + 2 instead of being found by a remainder argument. Part of a Lean file on the "unique"
half (github.com/foraevum/solved-conjectures) was read for background. No code was copied from it. Both use the
standard trick of multiplying the corner weights of a point by 1 + q1 + ... + qn.
