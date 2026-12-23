# The 48-dot counterexample, checked by Lean

Lean is a program that checks mathematical proofs one logical step at a time. This folder holds a proof
that Lean 4.37.1 (with its library Mathlib v4.37.1) accepted on 22 December 2026.

## What is proved

`LaplacianEnergy/Main.lean`, theorem `counterexample`: the 48-vertex graph G defined in `Graph.lean`

- is connected,
- has 48 vertices,
- has LE(G) ≤ 72,
- and has 2(n − α(G)) ≥ 78.

Theorem `conjecture_false`: it is not true that LE(G) ≥ 2(n − α(G)) for every connected graph. This is
statement N2b (Table 1, row 40) of T. Cazenave, arXiv:2611.03879v2.

LE(G) is defined in `Basic.lean` as Σ |μᵢ − 2m/n|, using Mathlib's own Laplacian matrix and eigenvalues.
α(G) is Mathlib's own `SimpleGraph.indepNum`.

Added later the same night:

- `Alpha.lean`, theorem `indepNum_eq`: α(G) is exactly 9 for the 48-vertex graph, so the floor is exactly 78.
- `Family.lean`, theorem `gap`: for every m ≥ 9, K(m,2) with two attached cliques misses the floor by at least
  2m − 6. Theorem `weakened_conjecture_false`: lowering the floor by any fixed amount does not save the statement.
- `Small.lean`, theorem `counterexample`: a connected graph with 24 vertices, 79 edges, α = 4 and LE < 40.
- `Extra.lean`: helper lemmas for these.

## What is not proved here

- The decimal value LE(G) ≈ 71.2004. Lean proves LE(G) ≤ 72, which is all the argument needs.
- That 24 vertices is the smallest possible.

The disproof itself is not new: github.com/alvinhhh/solved-conjectures published one, also in Lean, dated
11 December 2026, with a 40-vertex graph.

## Checks made

- No `sorry`, no added axioms, no `native_decide`. `#print axioms` lists only `propext`,
  `Classical.choice` and `Quot.sound`, the three standard ones.
- `Basic`, `Graph` and `Main` were also replayed with `leanchecker`, with no errors.
- The edge list of G in Lean is identical to `../graph.g6`.
- Two deliberately wrong versions (total 71 in place of 72; 215 edges in place of 216) were rejected.
- The definitions were compared with the wording of the paper by the AI that wrote the proof, not by a
  mathematician.

## Running it again

With Lean's installer `elan` in place, run these in a copy of this folder:

    lake exe cache get
    lake build
    lake env lean Audit.lean

The first command downloads several gigabytes of prebuilt library files.
