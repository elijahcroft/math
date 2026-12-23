# "Fewest changes" finds the right tree: a computer-checked proof

This folder contains a proof in Lean 4 (with Mathlib) of Theorems 1 and 2 of the page
`math/maximum-parsimony/README.md`. Lean checks every step, so nobody has to trust the written
argument. What a reader still has to check is that the definitions say what they should. They are all
in one short file, `Parsimony/Statement.lean`, and are explained below.

## What is proved

Take a family tree `T` of `n` species. Each species shows one of two states of some feature (a
*character*, for example "has wings" or "has no wings"). The *score* of a character on a tree is the
least number of changes along the edges that explains it. Collect all characters with score `k`
on `T`, and forget the tree. Can the tree be recovered as the one with the smallest total score?

| Name in `Parsimony/Main.lean` | Statement |
|---|---|
| `atMost_unique` | Theorem 1. If `k >= 1` and `n >= 4k+1`, then on the characters with score **at most** `k` on `T`, every other tree has a larger total score than `T`. |
| `exact_unique` | Theorem 2. If `k >= 1` and `n >= 6k-2`, the same holds for the characters with score **exactly** `k` on `T`. |
| `exact_unique_sharper` | **One better than the page:** for `k >= 3`, `n >= 6k-3` is enough. The first new case is `k = 3`, `n = 15`. |
| `atMost_unique_iff`, `exact_unique_iff` | The same as "a tree is at least as good as `T` if and only if it is `T`". |
| `PhyloTree.lemma1` | Lemma 1, parts (a) and (c). |
| `PhyloTree.lowering` | At most `2k-1` leaves lower a character of score `k` (for `n >= 4k+1`), and at most `2k-2` if some other tree gives it a higher score. |
| `PhyloTree.card_score_eq` | Steel's fact: the number of characters with a given score depends only on `n`. |

Nothing is taken from the literature. In particular the case `k = 2`, `n = 10`, for which the page
cites a known theorem, is proved here.

**Not proved here:** Theorem 3 of the page (trees one local swap apart); the case `k = 2`, `n = 9`
(known, Fischer 2019, says the page); and the conjecture for `k >= 3` in the remaining range
`4k+1 <= n <= 6k-4`. According to the page that range is open for trees further than one local swap
apart, so the first open cases are now `k = 3` with `n = 13` and `n = 14`.

## What the definitions say

- **`PhyloTree n`**: a finite graph (Mathlib's `SimpleGraph`) that is connected and has no cycle. The
  vertices with one neighbour are the leaves; they carry the labels `0, ..., n-1`, each used once.
  Every other vertex has exactly three neighbours. There is no root. ("Connected and no cycle" is
  word for word what Mathlib calls `IsTree`; the file with that name is not in the partial Mathlib
  build used here, so the two conditions are written out.)
- **`changes`**: give every vertex a state; this counts the edges whose two ends differ.
- **`score`**: the minimum of `changes` over all ways to give states to all vertices that agree with
  the character on the leaves. This is the definition itself, not an algorithm.
- **`Iso`**: two trees are the same if a one-to-one map between their vertices respects edges and labels.

`Parsimony/Examples.lean` checks that the definitions are not empty: it builds the two trees `01|23`
and `02|13`, shows that they are different and that the character `1100` has score 1 on the first,
and builds a tree with ten leaves, so that Theorem 2 can also be applied with `k = 2`.

## How the proof goes, and where it differs from the page

- `Defs`: for the inductions the tree is drawn hanging from its leaf 0. For every branch one keeps the
  best cost when the upper end has state 0 and when it has state 1 (the usual bottom-up computation).
- `Lemma1`: Lemma 1, by induction over branches instead of removing two neighbouring leaves. For every
  branch there are three situations (one of the states is preferred from outside, or neither).
- `Few`: **a new lemma that is not on the page.** If a character of score `k` has at least `2k-1`
  leaves that lower it, then one of its states occurs on at most `k` leaves. Then its score is at most
  `k` on every tree. In step 2 of Theorem 2 only characters with `Y > k` matter, so there `2k-1` can be
  replaced by `2k-2`. This gives both the case `k = 2`, `n = 10` and the bound `6k-3`.
- `Steel`: Steel's fact, by a recursion for generating polynomials that depends only on `n`.
- `Clusters`: if two trees differ, some split of the first is not a split of the second.
- `Counting`: the double counting of Theorems 1 and 2, as on the page.
- `Statement`, `Bridge`: the definitions with graphs, and the proof that the drawing has the same score
  as the graph and determines it.
- `Main`: the final theorems. `Audit` prints them with the axioms they use.

No mistake was found in the written proof of Lemma 1, Theorem 1 and Theorem 2.

## How to check it again

    powershell -ExecutionPolicy Bypass -File check.ps1

This compiles all files one after the other with Lean 4.37.1 and an already built Mathlib v4.37.1
(`-Packages` says where it is), looks for forbidden shortcuts (`sorry`, `native_decide`, extra axioms) and
runs `leanchecker` as a second check. The output of the last full run is in `check_output.txt`.
The only axioms used are the three standard ones: `propext`, `Classical.choice`, `Quot.sound`.

`check_numbers.py` is separate from the proof. It computes scores directly from the definition for random
trees with 5 to 9 leaves and compares them with the statements above, including the new lemma.

Written by an AI agent (Claude Opus). The improvement to `6k-3` has not been checked against the
literature and has not been reviewed by a person.
