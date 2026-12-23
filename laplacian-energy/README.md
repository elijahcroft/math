# A counterexample to LE(G) ≥ 2(n − α(G))

**The conjecture.** T. Cazenave, *Lemmas and Conjectures in Spectral Graph Theory*, arXiv:2611.03879v2
(5 December 2026), Table 1, row 40, labelled N2b. For every connected graph G with n vertices, m edges,
Laplacian eigenvalues μ₁, …, μₙ and independence number α(G):

> LE(G) = Σ |μᵢ − 2m/n| ≥ 2(n − α(G)).

Table 1 is the paper's list of "conjectures that resist AI". The paper says it is the Laplacian analogue
of the conjecture E ≥ 2(n − α), and that the author did not find it in the literature.

**It is false.**

## The graph (48 vertices)

- Start with the Kneser graph K(7,2): its 21 vertices are the pairs from {1,…,7}, and two pairs are joined
  when they are disjoint.
- Add three separate complete graphs K₉.
- Join each K₉ to the Kneser graph by a single edge, using three different Kneser vertices.

The graph is connected, with n = 21 + 27 = 48 vertices and m = 105 + 108 + 3 = 216 edges, so the average
degree is 2m/n = 9 exactly.

## The right side is at least 78

An independent set in K(7,2) is a family of pairs that all meet each other: a star (at most 6 pairs) or a
triangle (3 pairs). It has at most 6 vertices. Each K₉ adds at most 1. So α ≤ 9 and 2(n − α) ≥ 2(48 − 9) = 78.

## The left side is at most 72

Since 2m/n = 9, LE(G) is the trace norm ‖L − 9I‖ (the sum of the absolute eigenvalues), where L is the Laplacian.

1. **Without the three joining edges.** K(7,2) is 10-regular with adjacency eigenvalues 10 (once), 1 (14 times)
   and −4 (6 times), so its Laplacian eigenvalues are 0, 9 (14 times) and 14 (6 times). K₉ has Laplacian
   eigenvalues 0 and 9 (8 times). The distances from 9 add up to
   (9 + 14·0 + 6·5) + 3·(9 + 8·0) = 39 + 27 = 66.
2. **Putting the three edges back.** Each edge ij adds (eᵢ − eⱼ)(eᵢ − eⱼ)ᵀ to L, a matrix whose only nonzero
   eigenvalue is 2. By the triangle inequality for the trace norm, the total rises by at most 3·2 = 6.

So LE(G) ≤ 66 + 6 = 72 < 78 ≤ 2(n − α). ∎

(Numerically, LE(G) ≈ 71.2004 and α = 9, so the true gap is about 6.8.)

## The gap can be as large as you like

For m ≥ 9 let r = C(m−2, 2), and join two copies of K_{r−1} to K(m,2) by one edge each. The same argument gives

2(n − α) − LE ≥ 2m − 6.

Details, for c cliques. K(m,2) has N = C(m,2) vertices, degree r, and adjacency eigenvalues r (once),
1 and −(m−3) (m−1 times), and its independence number is m − 1. Then:

- ‖L − (r−1)I‖ ≤ (r−1)(1+c) + (m−1)(m−2) + 2c;
- replacing r−1 by the true average degree costs at most |N − c(r−3)|;
- 2(n − α) ≥ (m−1)(m−2) + 2c(r−2).

Subtracting, the gap is at least c(r−5) − (r−1) − |N − c(r−3)|. For c = 2 and m ≥ 9 this equals 2m − 6.
(For m = 7 and c = 3 it gives the 6 above.) So no weaker version LE ≥ 2(n − α) − C, with C a fixed
constant, is true for all connected graphs either.

## A smaller example

Join two 5-cycles completely (every vertex of one to every vertex of the other), then attach two copies of
K₇ by one edge each, at vertices i and j that are adjacent but lie in different 5-cycles. This has 24
vertices, 79 edges and α = 4, with LE ≈ 39.7897 < 40. This one is proved in Lean, not by hand. It is the
smallest example found, not proven to be the smallest possible.

## Status

- **The disproof is not new.** github.com/alvinhhh/solved-conjectures (results/laplacian-energy, commit dated
  11 December 2026) already shows that N2b is false, with a 40-vertex graph (LE about 62.679, floor 66), an
  infinite family and a Lean proof. Its graph was recomputed here and it is correct.
- Found independently on 22 December 2026 by an AI (Claude) working at the user's request.
- The 48-vertex graph, the exact value alpha = 9, the infinite family and the 24-vertex example are all proved in
  Lean 4 (folder `lean`).
- No earlier example with fewer than 40 vertices was found, so the 24-vertex graph may be the smallest known. That
  is a small improvement on a known result. It is not proven to be the smallest possible.
- Not reviewed by a mathematician.
