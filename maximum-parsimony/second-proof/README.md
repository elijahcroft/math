# A second proof of the one-swap theorem, and moves of whole branches

Report by a second AI agent (Claude Fable), which worked without seeing the first proof. Theorem A here is Theorem 3 of the [main page](../README.md), with a different proof. Theorem A2 is new.
A second model (Claude Opus) checked the formula in Theorem A2 with its own program (`spr_check.py`, 222 cases). The exhaustive search was later extended to 14 species: see the main page.

## Verdict: PARTIAL

No counterexample. The conjecture is still open in general. What I have:

- **Proved:** in the NNI neighbourhood the true tree wins as soon as n ≥ 3k+3. This replaces Fischer's n ≥ 12k, and it covers both Conjecture 1 (n ≥ 4k+1) and her stronger Conjecture 2 (n ≥ 3k+3) for NNI neighbours.
- **Proved:** 3k+3 cannot be lowered. For every k ≥ 2 and 2k+3 ≤ n ≤ 3k+2 there is a tree T with an NNI neighbour that scores strictly lower on A_k(T).
- **Proved:** the same n ≥ 3k+3 bound for SPR moves across two internal vertices.
- **Computed exactly:** k = 3 with n = 12 and n = 13, over all trees; every SPR neighbour for n ≤ 48; every TBR neighbour for (n,k) = (12,3), (13,3), (15,4), (17,4), (18,5).

The step that stops the proof: no lower bound on l(A_k(T), T') for trees T' far from T. Even SPR at distance ≥ 3 is only computed, not proved.

## 1. Statement and status

Source: M. Fischer, arXiv:2403.01282v5 (Ann. Comb. 29 (2025) 615–635). I could only read it through an automated summary of the HTML version, so the wording below is a close paraphrase, not a verbatim copy.

- A binary character is a map f: X → {a,b}. l(f,T) is its parsimony score on T. A_k(T) is the set of all f with l(f,T) = k, with f and its complement both included.
- **Conjecture 1:** T a binary phylogenetic X-tree, |X| = n, k < n/4. Then T is the unique maximum parsimony tree for A_k(T).
- **Conjecture 2 (same paper, stronger):** the same for k ≤ (n−3)/3.
- **Known (from the paper's summary):** true for k = 1, and for k = 2 with n ≥ 9. Within the NNI neighbourhood, true for n ≥ 12k. For k near n/2 an NNI neighbour can beat T. Simulations by Goloboff–Wilkinson suggest k = 3 with n ≥ 12, k = 4 with n ≥ 15, k = 5 with n ≥ 18.

**Still open?** I found no proof or disproof. Searched on 23 Dec 2026: web search (two extended queries), the arXiv API (two queries), Fischer's arXiv author listing through Oct 2026, and the abstracts of 2303.03238, 2408.07011 and 2610.41725. Not searched: Zenodo and GitHub.

## 2. Theorem A (proved): NNI neighbourhood, sharp bound

**Theorem A.** Let T be a binary phylogenetic tree with n leaves, k ≥ 1, n ≥ 3k+3. For every NNI neighbour T' of T, l(A_k(T),T') > l(A_k(T),T).

**Theorem B (sharpness).** For every k ≥ 2 and n with 2k+3 ≤ n ≤ 3k+2 there are T and an NNI neighbour T' with l(A_k(T),T') < l(A_k(T),T). So T is not even a maximum parsimony tree there.

**Notation.** G_m(x) = Σ_{j≥0} C(m−1−j, j) 2^j x^j for m ≥ 1, and G_0 = 0. So G_1 = G_2 = 1, G_3 = 1+2x, G_4 = 1+4x, G_5 = 1+6x+4x². M(H)(z) = Σ_j m_j(H) z^j is the matching polynomial of a graph H. P_N is the path on N vertices, with M(P_0) = 1 and m_j(P_N) = C(N−j, j). Hence G_m(x) = M(P_{m−1})(2x).

**Step 1 (Fitch).** Let e = uv be an inner edge, with subtrees T1, T2 at u and T3, T4 at v, of sizes n1..n4. For a character f let S_i ∈ {{a},{b},{a,b}} be the Fitch root set of f on T_i and k_i its score on T_i. Rooting T on e, Fitch's algorithm (Fitch 1971, Hartigan 1973) gives l(f,T) = k1+k2+k3+k4 + c(S1,S2 | S3,S4). Here c counts the empty intersections when combining (S1∗S2)∗(S3∗S4), with X∗Y = X∩Y if non-empty, else X∪Y.

**Step 2 (finite check, all 81 cases; also Fischer's Prop. 1).** Let T' swap T2 and T4. Then c(S1,S4 | S3,S2) ≠ c(S1,S2 | S3,S4) only when two root sets are {a} and two are {b}:
- S1 = S2 ≠ S3 = S4: cost 1 on T, 2 on T'.
- S1 = S4 ≠ S2 = S3: cost 2 on T, 1 on T'.
- S1 = S3 ≠ S2 = S4: cost 2 on both.

The other swap (T2 with T3) is the same with the last two rows exchanged.

**Step 3 (cited, and checked by brute force for all sizes ≤ 12).** Steel 1993 / Steel–Charleston 1995, quoted as Theorem 2 in Fischer: on any rooted binary tree with m leaves, the number of characters with root set {a} and score j is C(m−j−1, j) 2^j = [x^j] G_m. It depends only on m.

**Step 4 (exact formula).** Let G = G_{n1} G_{n2} G_{n3} G_{n4} = Σ g_j x^j. By Steps 1–3, the characters of A_k(T) that cost one more on T' number 2 g_{k−1}, and those that cost one less number 2 g_{k−2}. So

  **D_k := l(A_k(T),T') − l(A_k(T),T) = 2 (g_{k−1} − g_{k−2})**, with g_{−1} = 0.

This depends only on the four sizes, symmetrically, and is the same for both NNI neighbours across e. Checked against brute force over all characters in 4044 cases (random trees, n ≤ 14).

**Step 5.** g_j = 2^j m_j(H), where H is the disjoint union of the paths P_{n_i−1} over the i with n_i ≥ 2. H has N = n−4 vertices and c ≤ 4 components. So D_k > 0 ⇔ 2 m_{k−1}(H) > m_{k−2}(H).

**Lemma 1.** For a,b ≥ 2: M(P_a) M(P_b) = M(P_{a+b−1}) + z² M(P_{a−2}) M(P_{b−2}).

*Proof.* The edge recurrence gives M(P_{a+b−1}) = M(P_a)M(P_{b−1}) + z M(P_{a−1})M(P_{b−2}), and the end-vertex recurrence gives M(P_b) = M(P_{b−1}) + z M(P_{b−2}). Subtracting: M(P_a)M(P_b) − M(P_{a+b−1}) = z M(P_{b−2}) [M(P_a) − M(P_{a−1})] = z² M(P_{b−2}) M(P_{a−2}). ∎

**Lemma 2.** Let H be a disjoint union of c ≥ 1 paths with at least one vertex each, N vertices in total, and L = N−c+1. For every integer j with 1 ≤ j and 2j ≤ L+2:

  m_j(H) · j (L−j+1) ≥ m_{j−1}(H) · (L−2j+2)(L−2j+1).

That is, H is at least as good as the single path P_L, for which equality holds.

*Proof.* Induction on N, then on the number of components with ≥ 2 vertices.

- *Base (at most one such component):* M(H) = M(P_L). If L ≥ 2j, then C(L−j, j) · j(L−j+1) = (L−j+1)! / ((j−1)!(L−2j)!) = C(L−j+1, j−1)(L−2j+2)(L−2j+1), so equality holds. If 2j ∈ {L+1, L+2}, both sides are 0.
- *Step:* take two components P_a, P_b with a,b ≥ 2 and let A be the rest. By Lemma 1, m_j(H) = α_j + β_{j−2}, where α belongs to H' = A ∪ P_{a+b−1} ∪ P_1 and β to H'' = A ∪ P_{a−2} ∪ P_{b−2}.
  - H' has the same N, c and L and one fewer large component, so the inequality holds for α by induction.
  - H'' has N−4 vertices and c'' ≤ c components, so L'' ≥ L−4. It remains to show β_{j−2} · j(L−j+1) ≥ β_{j−3}(L−2j+2)(L−2j+1).
  - For j ≤ 2 this is trivial since β_{j−3} = 0. It is also trivial if the right-hand product is 0. The case H'' empty occurs only for H = P_2 ∪ P_2, where L = 3 forces j ≤ 2.
  - Otherwise j ≥ 3, u := L−2j+1 ≥ 1 and u'' := L''−2j+5 ≥ u. Induction on H'' at index j−2 (allowed, as 2(j−2) ≤ L''+2) gives β_{j−2}(j−2)(u''+j−2) ≥ β_{j−3} u''(u''+1).
  - t ↦ t(t+1)/(t+j−2) is increasing for t > 0, and (j−2)(u+j−2) ≤ j(u+j) = j(L−j+1). Hence β_{j−2} ≥ β_{j−3} u(u+1) / (j(u+j)), which is the claim.
  - Adding the α and β inequalities finishes the step. ∎

(Lemma 2 checked numerically on 48,863 (forest, j) pairs; Lemma 1 checked for a,b ≤ 14.)

**Step 6 (proof of Theorem A).**
- k = 1: D_1 = 2 g_0 = 2 > 0.
- k ≥ 2: put j = k−1 ≥ 1. n ≥ 3k+3 forces n ≥ 9, so c ≥ 1, and L = n−3−c ≥ n−7 ≥ 3j−1 ≥ 2j−2.
- Lemma 2 applies. Also m_{j−1}(H) > 0, because H has a matching of size ≥ (L−1)/2 ≥ j−1, and j(L−j+1) > 0.
- Write L = 3j+r with r ≥ −1. Then 2(L−2j+2)(L−2j+1) − j(L−j+1) = (3r+5) j + 2(r+1)(r+2) ≥ 2j > 0.
- So 2 m_j(H) > m_{j−1}(H), i.e. g_{k−1} > g_{k−2}, i.e. D_k > 0. ∎

**Step 7 (proof of Theorem B).** Take an inner edge with subtree sizes (2,2,2,n−6): three cherries and any subtree on m = n−6 ≥ 1 leaves. Then G = G_m, with g_j = C(m−1−j, j) 2^j, and g_j / g_{j−1} = 2(m−2j+1)(m−2j) / (j(m−j)). This exceeds 1 exactly when m ≥ 3j. With j = k−1: if n−6 < 3(k−1) and g_{k−2} > 0 (i.e. n ≥ 2k+3), then g_{k−1} < g_{k−2} and D_k < 0. ∎

Examples: n = 8, k = 2 gives D = −2, which is Fischer's Example 1. n = 11, k = 3 gives D = −4. n = 14, k = 4 gives D = −16.

**Self-checks on Theorem A.** A direct scan of all size quadruples for n ≤ 70 confirms D_k > 0 whenever n ≥ 3k+3, and D_k ≤ 0 for (2,2,2,n−6) whenever n ≤ 3k+2. The bases k = 1 and c = 1, and the zero-product cases, are handled explicitly above.

## 3. SPR moves

**Setting.** Write T as a path of subtrees Q_0 – w_1(Q_1) – … – w_r(Q_r) – Q_{r+1}, with a subtree P (p leaves) attached on the edge next to Q_0. T' re-attaches P on the edge next to Q_{r+1}. Every SPR move has this form; r = 1 is NNI. Let q_i = |Q_i|.

**Proposition C (exact formula; derivation rigorous given Step 3, except ν as noted).**

  D_k = 2 [x^k] (1−x) G_p(x) V(x),
  V = x Σ_{S ⊆ {0..r+1}} ν_{r+2−|S|}(x) Π_{i∈S} 2x G_{q_i−1} Π_{i∉S} G_{q_i},
  ν_ℓ = Σ_{m=1}^{ℓ−2} G_m (1 + x + … + x^{⌊(ℓ−2−m)/2⌋}).

So D_k depends only on p and the multiset {q_i}.

*Derivation.* V counts characters of T − P whose Fitch root set is {b} at the old attachment edge and not {b} at the new one. Root sets {a,b} of the Q_i act as identities, which reduces the count to a/b-words scanned from both ends. The number of characters with root set {b} at a given edge does not depend on the edge (Steel), which gives the (1−x) form.

*Status of ν.* The closed form for ν_ℓ was found by fitting. It is then verified exactly by a transfer computation for all ℓ ≤ 60, not proved for all ℓ.

*Checks.* The whole formula agrees with brute force in 1665 cases (n ≤ 14, r ≤ 5). An equivalent closed form D_k = [x^k] G_p Φ was also checked on 400 random profiles.

**Theorem A2 (proved): SPR at distance r = 2.** For r = 2 the word count gives V = x (2 g0g1g2g3 + Σ_i h_i Π_{j≠i} g_j), with g_i = G_{q_i} and h_i = 2x G_{q_i−1}. This is a finite enumeration of 81 words. Using G_{a+b} = G_a G_b + 2x(G_a G_{b−1} + G_{a−1} G_b):

  V = x G_{q0+q1} G_{q2} G_{q3} + x G_{q0} G_{q1} G_{q2+q3}.

So D_k is the sum of two NNI differences of n-leaf configurations, (p, q0+q1, q2, q3) and (p, q0, q1, q2+q3). By Theorem A it is positive for n ≥ 3k+3. The additivity was also checked on 3000 random profiles.

**Why r ≥ 3 is not proved.** For r = 3, V equals the three-term NNI path sum minus x² Π g_i, and the corrections grow with r. Term-by-term use of Lemma 2 only gives n ≥ 3k+2r+2, which I did not write out in full and do not claim.

**Computed (exact integers, `spr_scan.py`).** All 4,527,086 SPR size profiles with n ≤ 48: D_k > 0 whenever n ≥ 3k+3, no exception. This uses ν_ℓ only for ℓ ≤ 47, inside the verified range. The worst failing profiles sit at n = 3k+2, both for NNI and for r ≥ 2; for example p = 2, q = (3,2,2,2), n = 11, k = 3 gives a tie, D = 0.

## 4. Exhaustive and neighbourhood computations

**All trees, k = 3 (branch and bound, exact).** One labelled tree per unrooted shape; the lower bound is the score restricted to the taxa inserted so far.

| n | shapes | trees with score ≤ l(A_3(T),T) | \|A_3(T)\| | l(A_3(T),T) | best other tree found (TBR/NNI neighbour, worst shape) |
|---|---|---|---|---|---|
| 12 (Conj. 2 boundary) | 37 | only T, for every shape | 1120 | 3360 | 3368 |
| 13 (smallest open case of Conj. 1) | 66 | only T, for every shape | 1632 | 4896 | 4924 |

- Two programs: `bb.js` (Node, own Fitch and alignment code) ran every shape. `bb.py` (Python big integers) was run separately on shapes 0 and 1 for n = 12 and shapes 0 and 5 for n = 13, and visited exactly the same number of nodes (e.g. 3,971,844 and 4,235,220 for n = 13).
- A third variant, `bb2.py`, did 8 of the n = 12 shapes with the same outcome before I stopped it for time.
- Control cases: n = 8, k = 2 finds the two better trees for the balanced shape (score 99 against 100). n = 9, k = 3 finds over 100,000 trees at or below T's score.
- k = 4 is out of reach for this method: the bound does not prune until about n−2 taxa are placed.

**TBR neighbourhoods, every shape (`run_tbr.py`).** T is strictly best in every case, and the minimum is always attained at an NNI neighbour.

| (n, k) | shapes | distinct TBR neighbours scored |
|---|---|---|
| (12, 3) | 37 | 19,526 |
| (13, 3) | 66 | 45,872 |
| (15, 4) | 265 | 294,528 |
| (17, 4) | 1132 | 1,873,648 |
| (18, 5) | 2410 | 4,766,800 |

**SPR neighbourhoods by brute force, every shape:** (12,3), (13,3), (14,3), (15,4), (16,4). The minima agree with the size formula (excess 8, 28, 56, 40, 152 on the full alignment).

**Sampled larger cases:** (21,5), (21,6), (22,6) on caterpillar, balanced, cherry-caterpillar and random trees. The full SPR neighbourhood is worse than T, and every steepest-descent SPR climb from a random tree ended at T. This is heuristic evidence only.

## 5. Where the proof stops, and my guess

- **Missing step:** a lower bound on Σ_{f∈A_k(T)} l(f,T') for T' outside the neighbourhoods above. Scores are not superadditive over taxon subsets, and A_k(T) is tied to T, so chains of NNI moves do not compose. Even SPR at distance ≥ 3 needs a sharper tool than Lemma 2, which loses one vertex per component, or than the mean/mode bound for real-rooted polynomials, which misses by less than one index.
- **Guess: both conjectures are true, and 3k+3 is the right threshold.** Reasons: the NNI threshold is exactly 3k+3; in every computation the closest competitor is an NNI neighbour; k = 3 is exhaustively confirmed at n = 12 and 13; SPR is confirmed for n ≤ 48.

## 6. Proved, computed, cited

- **Proved here:** Theorems A, B, A2; Lemmas 1 and 2; the formula D_k = 2(g_{k−1} − g_{k−2}); Proposition C apart from the closed form of ν_ℓ.
- **Cited:** correctness of Fitch's algorithm; Steel's root-set count (re-verified for sizes ≤ 12).
- **Computed exactly:** everything in section 4; the SPR scan to n = 48; ν_ℓ for ℓ ≤ 60.
- **Heuristic only:** the hill-climbs.
- **Read through a summarising tool only:** Fischer's paper and the other abstracts.
