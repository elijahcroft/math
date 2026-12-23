# Three attempts that stay open

Written by two Claude Opus 5.6 agents on 23 December 2026; read by nobody else. The programs are in `open-attempts-programs`.

## Item 2. One-crossing perfect matchings

**Source.** PMC10927806, Open Problem 2: "Investigate whether the number of perfect matchings with exactly one crossing is minimized by point sets in convex position."
The authors' Table 1 (all order types, n <= 10) has min / convex = 2/6 (n=6), 20/28 (n=8), 120/120 (n=10). So for n = 6 and 8 the answer is no by their own data; the open part is n >= 12.
They prove the "at most k crossings" version for k = 0,1,2 and say that the proof does not give "exactly k".

**Computed exactly here** (integer orientation tests; item2/hc.js, recounted by item2/check2.py which lists all matchings):
sets with 2 (n=6) and 20 (n=8) one-crossing matchings; convex 6, 28, 120, 495 for n = 6, 8, 10, 12 (and 2002 for n = 14, first program only), agreeing with C(2m, m-2), n = 2m.
**Seen in hill climbing only** (about 340,000 non-convex sets for n=12, 20,000 for n=14): smallest non-convex values 134 (n=10), 573 (n=12), 2365 (n=14; not recounted by the second program), all above convex. This proves nothing.
**Where a proof stops.** Induction over the partner q of a hull vertex p handles matchings where pq is not crossed. For pq crossed, the line that splits the rest in the right proportions may miss the segment pq, and I have no way to make up for the lost matchings.
**Guess:** true for n >= 10. Searched: one web search, aliromman.com/math (it lists a disproof of another conjecture of that paper, the wheel-set one).

---
## Item 3. Normal networks from rooted triples

**Source.** A. Francis, C. Semple, PMC13744547, arXiv 2512.12969, Conjecture 1.4: "Let N1 and N2 be two binary normal networks on X with no near-sibling reticulations. Then R(N1)=R(N2) if and only if N1 is isomorphic to N2."
Near-sibling: a tree vertex has one child that is a tree vertex and a parent of the reticulation u, and its other child is the reticulation v. (With the root in place of the tree vertex this cannot happen in a normal network: it would give a shortcut.)

**Computed.** No counterexample for |X| <= 10. Networks up to relabelling, without near-sibling reticulations: 2, 6, 23, 111, 629, 4121, 30347, 247235 for n = 3..10, and as many different triple sets (relabelled copies of one network are compared too).
 - n <= 7: all binary normal networks generated (2, 9, 64, 770, 13606 shapes) and filtered; item3/gen.js, check.js.
 - n <= 10: generated inside the class; item3/cls2.js. The two agree for n <= 7. n = 8, 9, 10 rest on this one program and on closure (b) below. Among all normal networks collisions do occur from n = 4 on, as expected, so the test can see them.

**Proved.** A counterexample with fewest leaves has no cherry in N1 or N2, and no pair (a;b) that is a reticulated cherry (b the reticulation leaf) in both.
Notation: Cl(q) = leaves below q; a switching keeps one parent arc at each reticulation; R(N) = all triples of all switchings. From a non-reticulation q a path avoiding reticulations leads to a leaf, a "tree leaf" of q; it is below q in every switching.
 (a) *{a,b} is a cherry iff ab|c is the only triple on {a,b,c} for each c.* If not a cherry: suppose the parent P of a has in-degree 1 (or is the root), other child z. Switch z to P if z is a reticulation, take a tree leaf c from z. If c != b then lca(a,c) = P, so ab|c is not the triple.
   If c = b and z is the parent of b (a reticulation), let P' be its other parent, s the other child of P', c' a tree leaf of s; switching z to P' gives bc'|a. Otherwise the parent of b is a tree vertex on the path from z; a tree leaf c' from its other child (switched to it if needed) gives bc'|a.
   If the parents of a and b are both reticulations, take r above the parent of a and a tree leaf c of the other child of r: ab|c is not the triple.
 (b) *Closure.* Deleting a cherry leaf, or the reticulation leaf b of a reticulated cherry with its two parents suppressed, stays in the class: the children that move up are not reticulations, and near-sibling arcs could only appear if they were there before.
 (c) *Position of b.* Let (a;b) be a reticulated cherry in both, R(N1)=R(N2), M = N1 - b = N2 - b. The second parent p_i' of b's reticulation v subdivides the arc into a vertex q_i of M that is not a reticulation; a is not in Cl(q_i). Suppose q1 != q2.
   - Neither above the other: tree leaves x1, x2 of q1, q2; x2 not in Cl(q1), x1 not in Cl(q2). N1 shows bx1|x2. In N2, with b at p2' the triple is bx2|x1, so it must come from b next to a: M shows ax1|x2. Moving b to p2' in that switching, N2 shows ax1|b. N1 never does (it gives ab|x1 or bx1|a). Contradiction.
   - q2 below q1: p1' has the reticulation v and the tree vertex q1 as children, so with no near-sibling reticulations q1 has two non-reticulation children c, c'. Say q2 is c or below it; tree leaves x of c, x' of c'. N2 shows bx|x'. N1 never does (xx'|b always). Contradiction.
   So q1 = q2 and N1 = N2. (a), (b), (c) with induction give the statement.
 The two separating statements in (c) were tested on all M with up to 8 leaves (item3/stepE.js): 442144 ordered pairs, no violation. (a) was tested for the class up to 8 leaves.

**The missing step.** Show that some leaf is the reticulation leaf of a common reticulated cherry in both networks. I ruled out some shapes of N2 on paper, but not the one where the parent of b is a tree vertex below a reticulation and beside another reticulation (near-stacks); those notes are not complete and nothing is claimed from them.
**Guess:** true. Searched: one web search and the arXiv page; no follow-up found.

---
## Item 2. Jamshidpey, Jamshidpey, Sankoff, BMC Genomics 2014, PMC4240729

**Statement.** X = {x_1..x_k} permutation classes (up to reversal) with pairwise breakpoint distance n-1. z in [x,y] iff A_{x,y} c A_z c A_x u A_y (their Lemma 2).
Accessible points: closure of X under z_{i+1} in [z_i, y_{i+1}], repeated. Conjecture 1: "Every median point of X is accessible from X, that is M(X) = Z-bar(X)."
By their Proposition 1, M(X) = all Hamiltonian paths of the graph G = union of the k edge-disjoint Hamiltonian paths x_i.

**Proved.**
- z in [a,b] iff the symmetric differences a^z and b^z are disjoint (an edge of z must be missing from at most one of a, b; a non-edge of z present in at most one).
- k = 2: every median lies in [x_1,x_2] (A_{x1,x2} is empty). Conjecture true.
- Exchange rule: if a is accessible, c = a - f + e is a Hamiltonian path of G, and some accessible b contains e but not f, then c is in [a,b]. It always applies when e, f belong to different x_i (take b = the x_i containing e).
  So the only obstacle to a rotation step is a pair e, f inside the same x_i.

**Computed, exhaustive up to relabelling.** (acc8.js, acc84.js, acc_lib.js; integer bit masks)
| n | k | classes of X | medians per X | inaccessible |
|---|---|---|---|---|
| 6 | 3 | 3 | 360 | 0 |
| 7 | 3 | 317 | 720-984 | 0 |
| 8 | 3 | 29,964 | 1512-2664 | 0 |
| 8 | 4 | 1,004 | 20160 | 0 |
Larger k is impossible for n <= 8 (edge count), and n <= 5 forces k <= 2. **So the conjecture holds for all n <= 8.**
Count check: 7944 decompositions of K_8 containing a fixed path; 7944*5040 = 40,037,760, the number of Hamiltonian decompositions of K_9 (quoted from memory).
Separate program from the definitions (acc_naive.py, distances): n = 6 all, n = 7 a sample of 60; same result.
Not exhaustive: n = 9, 10 (about 1,200 unions, chosen by hill climbing to have few pairwise or few total Hamiltonian paths) and n = 11 (389 decompositions of K_{6,5}): no failure.
In every case the exchange rule alone, applied to end rotations, already reached all medians.

**Where a proof stops.** Needed in general: (i) for e, f in the same x_i, an accessible path with e and without f; (ii) that all Hamiltonian paths of G are linked by such exchanges. Neither is proved.
Guess: true for small n and hard to break; for large n and k = 3 a carefully built sparse G could still fail, so I would not bet strongly.
**Earlier work.** The abstracts of arXiv 2610.40667, 2610.40027, 1801.04673 do not mention the conjecture (abstract pages only). The WABI 2025 paper of the group does not mention it. A 2024 Springer chapter
(10.1007/978-3-031-58072-7_10) reportedly mentions accessible medians; the site redirected to an authorisation page, so it was **not read**.
