> **23 December 2026.** Written by an AI model (Claude Opus) and refereed line by line by a second one (Claude Fable), which wrote its own exact program and found no error. The points it raised are worked in. Not peer reviewed.

# How fast can a winner's payment rise with his own bid? Core-selecting auctions with the quadratic rule

## 0. Summary

Abhishek and Hajek (arXiv:1209.2131, 2012) conjectured that under the quadratic core-selecting payment rule "the price paid by a winning buyer increases no faster than the bid". Write w for the number of winners and "rate" for the derivative of a winner's payment in his own bid, the other bids being fixed.

| | quadratic rule | minimum-revenue variant |
|---|---|---|
| upper bound on the rate | max(1, √(w−1)/2) (Thm 1) | max(1, (√w+1)/4) (Thm 6) |
| when the bound is at least 1, the root term is attained exactly for | w−1 = k², k ≥ 2 | w = p², p ≥ 3 |
| rate at most 1 | exactly for w ≤ 5 | exactly for w ≤ 9 |
| exact worst rate, small w | w = 6: 10/9, w = 7: 6/5, w = 8: 21/16 (Thm 4) | w = 9: 1, w = 16: 5/4, w = 25: 3/2 |
| fewest losers with rate > 1 | exactly 3 (Thm 5) | exactly 3 (Thm 5) |

So the conjecture, which is about the quadratic rule, is false. The same statement also fails for the minimum-revenue variant, about which the paper makes no conjecture. No constant bounds the rate under either rule.

**The smallest example in winners** (6 winners, 4 losers). Winner 0 wants item 0 and bids b₀. Winners 1 to 5 each want their own item j and bid 10. Losers: {0,1,2,3} at 30, {0,4,5} at 13, {0,4} at 10, {0,5} at 10. When b₀ goes from 9 to 10, winner 0's payment goes from 87/11 to 9, that is, up by 12/11.

## 1. Definitions (from the paper)

Each buyer bids a nonnegative amount for one bundle of items. A set of buyers is *feasible* if their bundles are disjoint. W is a feasible set with the largest total bid; its members are the winners. For a set S write b(S) for the sum of b over S.

- *Core*: price vectors p on W with p ≤ b and Σ_{W\C} p ≥ Σ_{C\W} b for every feasible C. Taking C = W−j gives p_j ≥ 0.
- *Vickrey price*: v_j = max{b(C) : C feasible, j ∉ C} − b(W−j).
- *Quadratic rule*: the core point nearest to v.
- *Minimum-revenue variant*: the point nearest to v among the core points with the least total Σp.

We study winner 0, over the bids b₀ for which W stays efficient. If W is efficient at b₀ it is efficient for every larger b₀. Put n = w−1 and call the other winners 1,…,n.

**Constraint sets.** For a feasible set L of losers let N(L) be the set of winners whose bundles meet a bundle in L, and r(L) = b(L). The set L ∪ (W\N(L)) is feasible, and every feasible set is L ∪ (a subset of W\N(L)). Since p ≥ 0, the core is

  {0 ≤ p ≤ b, p(N(L)) ≥ r(L) for every feasible loser set L ≠ ∅}.

Efficiency says that the *slack* s(L) = b(N(L)) − r(L) is ≥ 0. If N(L) = ∅ then r(L) = 0 and the constraint is empty. The best coalition without j is either W−j, or L ∪ (W\N(L)) with j∈N(L), of value b(W) − s(L); one with j∉N(L) has value b(W) − s(L) − b_j ≤ b(W−j). Hence

  b_j − v_j = min(b_j, min{s(L) : j ∈ N(L)}). (1)

**Discounts.** Put x = b − p and d = b − v. The core becomes P = {0 ≤ x ≤ b, x(N) ≤ s_N for each constraint set N}. The quadratic rule takes the point of P nearest to d. The variant takes the point nearest to d among the points of P with the largest x(W).

**Effect of b₀.** Loser bids do not change. So s_N has slope 1 in b₀ if 0 ∈ N and slope 0 otherwise. By (1), d₀ has slope exactly 1, and every other d_j is piecewise linear with slope δ_j ∈ {0,1}. Moreover:

 (2) If δ_j = 1 on an interval, then there d_j = s_N for some N containing both 0 and j. Hence d_j ≥ d₀.

Put δ₀ = 0 and D = {j : δ_j = 1}.

## 2. The derivative formula

**Lemma 1.** As a function of b₀, the payment vector under either rule is continuous and piecewise linear. On each open interval between finitely many break points, either p₀ = b₀ throughout (rate 1), or p₀ = 0 throughout (rate 0), or the following holds. Call winner j *free* if 0 < p_j < b_j. Let T be the family of constraint sets that are tight and let

  U = {u ∈ R^W : u(N) = 0 for N ∈ T, u_j = 0 for j not free}, q = the orthogonal projection of e₀ to U.

Then the rate is −Σ_{j∈D} q_j, and q₀ = |q|². For the variant, also Σ_j q_j = 0.

*Proof.*
1. *Piecewise linearity.* d is piecewise linear in b₀. The largest value of x(W) on P is the value of a linear program whose right-hand sides are linear in b₀, so it is piecewise linear. Between break points of these data, fix which inequalities are tight. The triples (b₀, x, multipliers) satisfying the KKT conditions form a convex polyhedron. Its projection to (b₀, x) is convex and has at most one x for each b₀, so it is a segment or a point. Finitely many closed segments cover the graph, so x is continuous and piecewise linear.
2. On a linear piece every constraint slack is affine, so it is identically zero or has at most one zero. After adding finitely many break points, T and the free set are constant on each interval.
3. *KKT, quadratic rule.* d − x is a combination of 1_N (N ∈ T) and e_j (j not free). That is, d − x ∈ U^⊥.
4. *KKT, variant.* There is one extra constraint, x(W) ≥ its maximum, so d − x ∈ span(U^⊥, 1_W). By linear programming duality and complementary slackness, 1_W is a combination of 1_N (N tight at x) and e_j (j not free). So 1_W ∈ U^⊥, and again d − x ∈ U^⊥. Also Σ_j q_j = ⟨q,1_W⟩ = 0.
5. If 0 is not free on the interval then p₀ = b₀ or p₀ = 0. Let 0 be free. Let ′ be the derivative in b₀. Then d′ − x′ ∈ U^⊥. For N ∈ T, x′(N) = s_N′ = 1 if 0 ∈ N and 0 if not. For j not free, x_j is 0 or the constant b_j, so x_j′ = 0. So x′ − e₀ ∈ U.
6. d′ − e₀ = δ. So δ − (x′ − e₀) ∈ U^⊥, that is, x′ = e₀ + (projection of δ to U). The rate is 1 − x₀′ = −⟨proj_U δ, e₀⟩ = −⟨δ, q⟩. Finally q₀ = ⟨q, e₀⟩ = |q|². ∎

**Normal form.** If q ≠ 0, write q = (1, −y)/(1+|y|²) with y ∈ R^n. Then y is the shortest vector with

  y(N) = 1 for N ∈ T with 0 ∈ N, y(N) = 0 for N ∈ T with 0 ∉ N, y_j = 0 for j not free (3)

(here y(N) means the sum over N\{0}), since q/q₀ is the shortest u ∈ U with u₀ = 1. Being shortest, y is a combination Σ μ_N 1_N of the sets in (3), restricted to free coordinates. So |y|² = Σ{μ_N : 0 ∈ N}. The rate is

  Σ_{j∈D} y_j / (1+|y|²). (4)

## 3. Upper bound for the quadratic rule

**Theorem 1.** With w winners the rate is at most max(1, √(w−1)/2) in absolute value. So the conjecture holds for w ≤ 5.

*Proof.* Σ_{j≠0} q_j² = q₀ − q₀² ≤ 1/4. By Cauchy–Schwarz over at most w−1 coordinates, |Σ_D q_j| ≤ √(w−1)/2. The other cases of Lemma 1 have rate 0 or 1. ∎

*Equality.* If a rate from (4) equals √(w−1)/2, then q₀ = ½ and all other q_j are equal and negative, so y_j = 1/√(w−1) for all j. As y ≠ 0, some tight N contains 0, and y(N) = 1 makes √(w−1) an integer. Theorem 3 gives the converse.

## 4. Every hypergraph is realised

**Theorem 2.** Let T = {S₁,…,S_N} be subsets of {1,…,n}, each with at least 2 elements, such that some y has y(S_i) = 1 for all i. Let y be the shortest such vector. Then there is an auction with n+1 winners in which the quadratic rule has rate

  R(T) = Σ_j max(y_j,0) / (1+|y|²).

*Proof.* Let L_j be the number of sets S_i containing j, and X = N+1. Winner j wants item j. Bids:
- winner 0: b₀, near β = N+½;
- winner j: X+L_j+1 if y_j > 0, and X+L_j if not;
- for each j with y_j > 0, a loser on {0,j}, bidding so that its slack at b₀ = β is X+L_j;
- for each i, a loser on {0}∪S_i, bidding so that its slack at b₀ = β is ½+|S_i|X.

The loser bids are positive: β+1, and N + Σ_{j∈S_i}(L_j + [y_j>0]).

1. All losers want item 0, so a feasible set has at most one loser. All slacks are positive, so W is the unique efficient set.
2. At b₀ = β, (1) gives d₀ = β, because every slack is at least β. If y_j > 0 then j lies in some S_i (a shortest y vanishes off the sets), and d_j = X+L_j. This is because the pair slack is X+L_j, winner j's own bid is larger by 1, and ½+|S_i|X ≥ ½+2X > X+L_j. If y_j ≤ 0 then d_j = b_j = X+L_j for the same reason.
3. Take x₀ = ½, x_j = X. Then d − x = Σ_i 1_{{0}∪S_i}. Each {0}∪S_i is tight. For the pairs, ½+X < X+L_j. And 0 < x₀ < b₀; x_j = X ≤ b_j, with equality only when L_j = 0. So KKT holds with all multipliers equal to 1, and p₀ = N.
4. Let U = {u : u₀+u(S_i) = 0 for all i} and x′ = e₀ + proj_U δ, where δ is the indicator of {j : y_j > 0}. For b₀ near β the d_j with y_j > 0 have slope 1 and the other d_j (j ≠ 0) are constant, by the strict inequalities in step 2. Since δ − proj_U δ ∈ U^⊥ = span(1_{{0}∪S_i}), the multipliers can be moved linearly, 1+(b₀−β)λ_i′, and stay positive near β. If L_j = 0 then e_j ∈ U and δ_j = 0, so x_j′ = 0. All other conditions in step 3 are strict and persist. So x+(b₀−β)x′ is the projection near β, and by the computation in Lemma 1 the rate is −⟨δ,q⟩ = R(T). ∎

**Theorem 3.** For 2 ≤ k ≤ n there is an auction with n+1 winners and rate nk/(n+k²). Hence:
- the conjecture fails for every w ≥ 6 (k = 2 gives 2n/(n+4) > 1 for n ≥ 5);
- if w−1 = k² with k ≥ 2, the bound √(w−1)/2 of Theorem 1 is attained.

*Proof.* Take all k-subsets of {1,…,n} in Theorem 2, or the n cyclic windows of length k. The vector y = 1/k is a multiple of the sum of the sets, so it is the shortest solution. |y|² = n/k² and R = (n/k)/(1+n/k²). ∎

**A hand-checkable example** (7 winners). Winner 0 bids b₀; winners 1 to 6 bid 4 on their own items. Losers: {0,j} at 4 for j = 1..6, and {0,1,2,3}, {0,4,5,6} at 8 each. For 3 ≤ b₀ ≤ 4:
- v = (0, 4−b₀, …, 4−b₀).
- With λ = (3b₀−4)/5 the payments are p₀ = 2λ and p_j = 4−b₀+λ.
- p₀+3p_j = 8. p₀+p_j−4 = (4b₀−12)/5 ≥ 0. 0 ≤ p ≤ b.
- p − v = λ(1_{0123}+1_{0456}) with λ > 0, so p is the projection.
- p₀ = (6b₀−8)/5 goes from 2 to 3.2.

*Reason in words.* Raising b₀ by 1 lowers the Vickrey price of each other winner by 1. The two big losers' constraints must still be met. Winner 0 is in both, so he makes up part of the shortfall in both.

## 5. Exact worst rate for 6, 7 and 8 winners

**Theorem 4.** For the quadratic rule the largest possible rate is 10/9 for 6 winners, 6/5 for 7 and 21/16 for 8.

*Proof.* Theorem 3 gives these values: (n,k) = (5,2), (6,2), (7,3). For the upper bound let R* be the claimed value and c = 1/(2R*). So c = 9/20, 5/12, 8/21 for n = 5, 6, 7. Suppose some auction has rate R > R*. As R* > 1, (4) applies. Let P = {j : y_j > 0}. Then Σ_P y_j ≥ R(1+|y|²) > R*(1+|y|²). Completing squares,

  Σ_{j∈P} (y_j−c)² + Σ_{j∉P} y_j² < |P|c² − 1. (5)

1. *All y_j are positive.* (n−1)c² = 4·81/400, 5·25/144, 6·64/441, all below 1. So |P| ≤ n−1 contradicts (5). Hence P = {1,…,n} and all these winners are free. No tight set avoids 0, since y would have sum 0 on it.
2. *Sizes.* Let N ∈ T with 0 ∈ N and s = |N\{0}|. Here s ≥ 1, since y(N) = 1. By Cauchy–Schwarz and (5), (1−sc)² < s(nc²−1).
 - n = 5: (20−9s)² < 5s. For s = 1,…,5 the left sides are 121, 4, 49, 256, 625. Only s = 2 is possible.
 - n = 7: (21−8s)² < 7s. For s = 1,…,7: 169, 25, 9, 121, 361, 729, 1225. Only s = 3 is possible.
 - n = 6: (12−5s)² < 6s. For s = 1,…,6: 49, 4, 9, 64, 169, 324. Only s = 2 and s = 3 are possible.
3. *One size k (n = 5, 7).* y = Σμ_N 1_N gives Σy_j = k Σμ_N = k|y|². Cauchy–Schwarz gives k²|y|⁴ ≤ n|y|², so |y|² ≤ n/k². So R ≤ k|y|²/(1+|y|²) ≤ nk/(n+k²) = R*, a contradiction.
4. *n = 6.* Put ζ_j = 12y_j − 5. By (5), |ζ|² < 144(6·25/144 − 1) = 6. A tight pair has ζ-sum 12−10 = 2 and a tight triple has ζ-sum 12−15 = −3.
 - A pair and a triple cannot share exactly one element. If the shared value is z, then |ζ|² ≥ z²+(2−z)²+(3+z)²/2 = (5z²−2z+17)/2 ≥ 8.4.
 - A pair cannot lie inside a triple: the third element would have ζ = −5.
 - So every pair is disjoint from every triple. Every j is in some set, because y_j > 0. So {1,…,6} splits into A, the union of the pairs, and B, the union of the triples (either may be empty).
 - Let m_A, m_B be the sums of μ over pairs and over triples. As in step 3, applied to y on A and on B separately, Σ_A y = 2m_A with m_A = Σ_A y² ≤ |A|/4, and Σ_B y = 3m_B with m_B = Σ_B y² ≤ |B|/9.
 - So 5Σy = 10m_A+15m_B = 6(m_A+m_B)+4m_A+9m_B ≤ 6|y|²+|A|+|B| = 6(1+|y|²). So R ≤ 6/5, a contradiction. ∎

**Other numbers of winners.** Steps 1 to 3 work for any n for which a k exists such that, with R* = nk/(n+k²), 4R*² > n−1 and only s = k satisfies (1−sc)² ≤ s(nc²−1). Then the worst rate is exactly nk/(n+k²). An exact computation (settled.py) finds this for w = 5, 6, 8–12, 15–19, 23–28, 34–40, 46–53, 61–69 and 78–80 in the range w ≤ 80.

It is **not** true that the worst rate is always max_k nk/(n+k²). For 21 winners the maximum of that formula is 20/9 = 2.2222…, but the rate 1120/503 = 2.2266… occurs. In Theorem 2 take blocks A, B of 4 elements and C of 12, with the sets B, A∪{b} (b∈B), and A minus one element plus two elements of C. Then y = 3/16 on A, 1/4 on B and 7/32 on C is the only solution of y(S) = 1. Twenty of these sets suffice; check_new2.py prints them. The first undecided case is w = 13, between 12/7 ≈ 1.7143 and √3 ≈ 1.7321.

## 6. How many losers are needed

Here winners may want any bundles and losers may be compatible with each other.

**Theorem 5.** (a) With at most two losers the rate is at most 1, under both rules. (b) Three losers can give a rate above 1, under both rules.

*Proof of (a).* With one loser there is one constraint set, a special case of the argument for two. Let the losers have constraint sets N₁, N₂. If the losers are compatible there is a third constraint set N₁₂ = N₁∪N₂. Let 0 be free and q ≠ 0, otherwise the rate is 0 or 1. Let A, B be the sets of free winners j ≠ 0 in N₁, N₂. We use (3) and (4).

*Case 1: T is not {N₁,N₂} with 0 ∈ N₁∩N₂.* We show that the positive entries of y sum to at most 1. By (4) the rate is then below 1.
- No tight set contains 0: y = 0.
- T is a single set containing 0: y is constant on its free elements, with sum 1.
- T = {N₁,N₂}, 0 ∈ N₁ only: y = μ1_A+ν1_B with y(A) = 1 and y(B) = 0. If B = ∅ this is the previous case. Otherwise ν = −μ|A∩B|/|B|, so y is μ on A\B, μ(1−|A∩B|/|B|) on A∩B and ν on B\A. As y(A) = 1, μ > 0. So positive entries lie in A, where all entries are ≥ 0, and they sum to 1.
- N₁₂ ∈ T. Let A₀ be the intersection of A∪B with those tight sets N_i that contain 0, minus those tight sets N_i that do not. We check that y has sum 1 on A₀ and sum 0 on each of the remaining cells, on which only that sum is prescribed; so the shortest y is constant on A₀ and 0 elsewhere.
 - T = {N₁₂}: A₀ = A∪B.
 - T = {N₁,N₁₂}, 0 ∈ N₁: y(A) = 1, y(B\A) = 0, A₀ = A.
 - T = {N₁,N₁₂}, 0 ∉ N₁: y(A) = 0, y(B\A) = 1, A₀ = B\A.
 - T = {N₁,N₂,N₁₂}, 0 ∈ N₁∩N₂: y(A) = y(B) = y(A∪B) = 1, so y(A∩B) = 1 and y(A\B) = y(B\A) = 0, A₀ = A∩B.
 - T = {N₁,N₂,N₁₂}, 0 ∈ N₁ only: y(A) = 1, y(B) = 0, y(A∪B) = 1, so y(B\A) = y(A∩B) = 0 and y(A\B) = 1, A₀ = A\B.
 - The cases with N₁ and N₂ exchanged are the same.

*Case 2: T = {N₁,N₂}, 0 ∈ N₁∩N₂.* Then y = μ1_A+ν1_B, y(A) = y(B) = 1 and |y|² = μ+ν. Subtracting y(A∩B) gives μ|A\B| = ν|B\A|.
- If A\B = ∅, then y(B\A) = 0, so ν|B\A| = 0. So y is supported on A and constant there, with sum 1, and the rate is below 1. The same holds if B\A = ∅.
- Otherwise μ and ν have the same sign, and it is positive since y(A) = 1. If D has at most one element in A\B, then Σ_D y ≤ μ + y(B) = 1+μ < 1+|y|², so the rate is below 1. The same holds for B\A.
- So suppose D has at least two elements in A\B and at least two in B\A. Let λ₁, λ₂ ≥ 0 be the multipliers of N₁, N₂, and let ρ ≥ 0 be the multiplier of the extra constraint in the variant (ρ = 0 for the quadratic rule). For free elements x₀ = d₀+ρ−λ₁−λ₂, and x_j = d_j+ρ−λ₁ for j ∈ A\B.
 - Take j ≠ j′ in D∩(A\B). By (2), d_j = s_N with N = N₁ or N₁₂, and both contain 0, j and j′. So d_j = s_N ≥ x(N) ≥ x₀+x_j+x_j′, that is, λ₁−ρ ≥ x₀+x_j′.
 - By (2), d_j′ ≥ d₀. So x_j′ = d_j′+ρ−λ₁ ≥ d₀+ρ−λ₁ = x₀+λ₂.
 - Together λ₁ ≥ λ₂+ρ+2x₀ > λ₂, since x₀ > 0. By symmetry λ₂ > λ₁, a contradiction. ∎

*Proof of (b).* Winner 0 bids b₀ on item 0, winners 1 to 6 bid 7 each and winners 7 to 10 bid 5 each on their own items. The losers want {0,1,2,3} at 21, {0,4,5,6} at 21 and {0,1,…,10} at 52. For 6 ≤ b₀ ≤ 7 put t = 7−b₀.
- All losers want item 0. The slacks are 7−t, 7−t and 17−t, all positive. By (1), d₀ = 7−t, d_j = 7−t for 1 ≤ j ≤ 6, and d_j = 5 for j ≥ 7.
- Let x₀ = 1+t/23. Let x_j = (7−t−x₀)/3 = 2−8t/23 for 1 ≤ j ≤ 6, and x_j = (17−t−x₀−6x₁)/4 = 1+6t/23 for j ≥ 7. All three constraints are tight.
- The multipliers are λ₃ = 5−x₇ = 4−6t/23 for the big loser and λ₁ = λ₂ = 7−t−x₁−λ₃ = 1−9t/23. They are positive for t ≤ 1, and x₀+2λ₁+λ₃ = 7−t = d₀, as required.
- Also 0 < x < b. So this is the projection, and p₀ = 7−t−x₀ = 6−24t/23. The rate is **24/23**. ∎

The example in Section 0 has 6 winners, the fewest possible, and 4 losers. For it, at b₀ = 10−t: x₀ = 1+t/11, x₁ = x₂ = x₃ = 3−4t/11, x₄ = x₅ = 8−6t/11, with multipliers 7−7t/11 for {0,1,2,3} and 2−5t/11 for {0,4,5}. We have not determined the fewest losers for 6 winners, or the fewest winners for 3 losers.

**Theorem 5(b) for the variant.** In the three-loser example the loser who wants all 11 items bids 52, so every core point has revenue at least 52. The quadratic-rule point has revenue exactly 52. So it is also the nearest point among the core points of least revenue, and the payments and the rate 24/23 are the same under the variant.

## 7. The minimum-revenue variant

**Theorem 6.** With w winners the rate under the minimum-revenue variant is at most max(1, (√w+1)/4). In particular it is at most 1 for w ≤ 9.

*Proof.* Let 0 be free and q ≠ 0. Let D⁻ = {j : q_j < 0} and E = {j ≠ 0 : q_j ≥ 0}, with a and e elements. By Lemma 1 the rate is at most R = −Σ_{D⁻} q_j.
1. By Σ_j q_j = 0, Σ_E q_j = R − q₀. This is ≥ 0. If e = 0 then R = q₀ ≤ 1. If a = 0 then R = 0. Let a, e ≥ 1.
2. Put σ = R/q₀ ≥ 1. By Cauchy–Schwarz, q₀ − q₀² = Σ_{j≠0} q_j² ≥ q₀²(σ²/a+(σ−1)²/e) ≥ q₀²(2σ−1)²/(a+e). The last step is Cauchy–Schwarz again. Since a+e ≤ w−1, 1/q₀ ≥ 1+(2σ−1)²/(w−1).
3. So R = σq₀ ≤ σ(w−1)/(w−1+(2σ−1)²). With p = √w > 1, the claim R ≤ (p+1)/4 follows from (p²−1)+(2σ−1)² ≥ 4(p−1)σ, and the difference of the two sides is p²−4pσ+4σ² = (p−2σ)² ≥ 0. ∎

*Equality.* If a rate from (4) equals (p+1)/4 with e ≥ 1, then 2σ = p, a+e = w−1 and all |q_j| (j ≠ 0) are equal, so y_j = ±(2σ−1)/(w−1) = ±1/(p+1). As y(N) = 1 for some tight N, p+1 is an integer. Theorem 7 gives the converse for p ≥ 3.

**Theorem 7.** Let a ≥ 4, 2 ≤ k ≤ a−2, e ≥ 1. Let S₁,…,S_N be k-subsets of {1,…,a} such that every element lies in the same number h of them. Then there is an auction with w = 1+a+e winners in which the minimum-revenue variant has rate

  ake / (e(a+k²)+(a−k)²).

Special cases:
- m ≥ 2 disjoint groups of size s ≥ 2 (a = ms, k = s): the rate is m/(1+m/s+(m−1)²/e). With s = m and e = m² it is at least m/3, so **the rate is unbounded**.
- w = p² with p ≥ 3, a = p(p+1)/2, k = p+1, e = (p+1)(p−2)/2, cyclic windows: the rate is (p+1)/4. **So the bound of Theorem 6 is attained for every square w ≥ 9.**

*The auction.* Let E = {a+1,…,a+e}, τ = k/a, ε = 1/(2a) and X = 1−τ+ε(2τ−1). Winner j wants item j. Winner 0 bids b₀, close to 1 and at most 1. All other winners bid 1. There is one more item, *, wanted by every loser and by no winner. Losers:
- for each j ≤ a, {0,j,*} at bid 1;
- for each i, A_i = {0}∪S_i together with *, at bid K_A = 1+k−ε−kX;
- for each i, C_i = W\A_i together with *, at bid K_C = (a−k)(1−X)+eε.

*Proof.*
1. *Counting.* Nk = ah, so h/N = τ, and 0 < τ < 1. Since 1−X = τ(1−ε)+(1−τ)ε, we have 0 < 1−X < 1. So K_C > 0. Also K_A = 1−ε+k(1−X) > 0.
2. *Efficiency.* All losers want *, so a feasible set has at most one loser. The slacks are b₀ for the pairs, s_A = ε+kX−t for A_i and s_C = (a−k)X+e(1−ε) for C_i, where t = 1−b₀. We show s_A > b₀ and s_C > 1.
 - s_A−b₀ = ε+kX−1. Let u = k(1−τ) = k(a−k)/a. Since k(a−k) ≥ 2(a−2) ≥ a, u ≥ 1. Now ε+kX−1 = (u−1)+ε(1+kτ−u) = (u−1)(1−ε)+εkτ > 0.
 - s_C−1 ≥ (a−k)X−ε+(e−1)(1−ε) ≥ 2X−ε. If τ ≥ ½ then X ≥ 1−τ ≥ 2/a, so 2X > ε. If τ < ½ then X > 1−τ−ε > ½−ε, so 2X−ε > 1−3ε > 0, as ε ≤ 1/8.
 - All slacks are positive, so W is the unique efficient set.
3. *Vickrey prices.* By (1), d₀ = min(b₀, b₀, s_A) = b₀, d_j = min(1, b₀, s_A, s_C) = b₀ for 1 ≤ j ≤ a, and d_j = min(1, s_C) = 1 for j ∈ E. So v₀ = 0, v_j = 1−b₀ for 1 ≤ j ≤ a, and v_j = 0 on E.
4. *The candidate.* For numbers θ, φ put x₀ = b₀−θ, x_j = b₀−τθ−(1−τ)φ for 1 ≤ j ≤ a, and x_j = 1−φ on E. Require A_i and C_i to be tight:
  (1+kτ)θ + k(1−τ)φ = (k+1)b₀ − s_A,
  (a−k)τθ + ((a−k)(1−τ)+e)φ = (a−k)b₀ + e − s_C.
 The determinant is Δ = (a−k)(1−τ)+e(1+kτ) > 0, because the terms ±k(a−k)τ(1−τ) cancel. So θ, φ are unique and linear in b₀. At b₀ = 1 the solution is θ = 1−ε, φ = ε, which gives x₀ = ε, x_j = X and x_j = 1−ε on E.
5. *The candidate is in the core.* At b₀ = 1 the following are strict: 0 < x₀ < 1, 0 < X < 1, 0 < 1−ε < 1, and the pair constraint x₀+X < 1. For the last one, x₀+X = 1−τ(1−2ε) < 1. All stay strict for b₀ slightly below 1. The constraints A_i, C_i hold with equality. As at most one loser can be in a feasible set, there are no other constraints.
6. *Revenue is minimal.* For any z in P and any i, z(W) = z(A_i)+z(C_i) ≤ s_A+s_C. The candidate attains equality. Revenue is b(W)−x(W), so the candidate has the least revenue in the core. Every other minimum-revenue point z also has z(A_i) = s_A and z(C_i) = s_C for all i.
7. *It is the nearest point.* By step 3, (d−x)₀ = θ, (d−x)_j = τθ+(1−τ)φ for 1 ≤ j ≤ a, and (d−x)_j = φ on E. This is d−x = (θ/N)Σ_i 1_{A_i} + (φ/N)Σ_i 1_{C_i}, because each j ≤ a lies in h of the A_i and N−h of the C_i. By step 6, (z−x)(A_i) = (z−x)(C_i) = 0 for every minimum-revenue z. So ⟨d−x, z−x⟩ = 0 and |z−d|² = |z−x|²+|x−d|². So x is the unique nearest point.
8. *The rate.* p₀ = b₀−x₀ = θ. Differentiate the two equations of step 4 in b₀; s_A has slope 1 and s_C slope 0. The right sides become k and a−k. Cramer's rule gives θ′ = [k((a−k)(1−τ)+e) − k(1−τ)(a−k)]/Δ = ke/Δ. With τ = k/a, Δ = ((a−k)²+e(a+k²))/a. So θ′ = ake/(e(a+k²)+(a−k)²).
9. *Special cases.* For groups, a = ms and k = s give ms²e/(e(ms+s²)+s²(m−1)²) = m/(m/s+1+(m−1)²/e). The condition s ≤ ms−2 holds for m, s ≥ 2. For s = m, e = m² the denominator is at most 3. For squares, a/k = p/2, a/k² = p/(2(p+1)) and (a/k−1)²/e = (p−2)/(2(p+1)), so the rate is (p/2)/(1+(p−1)/(p+1)) = (p+1)/4. For p ≥ 3, 2 ≤ k ≤ a−2, and cyclic windows of length k in {1,…,a} meet the hypothesis with N = a, h = k. ∎

**Corollary.** For the variant the rate can exceed 1 exactly when w ≥ 10. For w = 10 take a = 7, k = 5, e = 2 (rate 35/34) or a = 6, k = 4, e = 3 (rate 36/35). For larger w add winners whom no loser conflicts with. The worst rate for w winners is at least (⌊√w⌋+1)/4 for w ≥ 9, so Theorem 6 is never off by more than 1/4.

Best value of the family of Theorem 7 against the bound (exact arithmetic, settled.py):

| w | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 20 | 25 | 30 |
|---|---|---|---|---|---|---|---|---|---|---|
| family | 1.0294 | 1.0769 | 1.1111 | 1.1441 | 1.1842 | 1.2121 | 1.25 | 1.3644 | 1.5 | 1.6169 |
| bound | 1.0406 | 1.0792 | 1.1160 | 1.1514 | 1.1854 | 1.2182 | 1.25 | 1.3680 | 1.5 | 1.6193 |

**Example with four losers** (11 winners, variant). Winner 0 bids b₀ and winners 1 to 10 bid 4 each. Losers: {0,1,2,3} and {0,4,5,6} at 12, {4,…,10} and {1,2,3,7,8,9,10} at 21. When b₀ goes from 3 to 4 the payment goes from 45/23 to 3, a rate of 24/23. By Theorem 5(a) two losers never suffice, and by Theorem 5(b) three do.

## 8. Computation

All of it is exact rational arithmetic unless marked "floating point". None of it is needed for the proofs, except the list of further w after Theorem 4, the 21-winner example and the table in Section 7.
- `verify1.py` lists all feasible coalitions from the bundles, applies the paper's definitions literally, and tests claimed prices by KKT.
- `verify2.py` computes the projection with a separate exact active-set solver that is given no answer. For the variant it projects v−M·1 for M = 10⁶ and M = 2·10⁶ and checks that the results agree.
- `check_new.py` runs the examples of Sections 0, 6 and 7 through both programs, and Theorem 7 (bids exactly as stated) through the second for eight parameter sets with up to 26 winners.
- `check_new2.py` confirms Theorem 2 on 8,068 random hypergraphs, 1,074 of them with a negative y_j. It also confirms the 21-winner example, and finds a largest rate of 1 in 35,759 random auctions with two losers.
- `tests.py` confirms the slopes nk/(n+k²) for n = 5..16, and finds no violation of Theorems 1 and 6 (the latter for w ≤ 8) in about 18,000 random auctions.
- `settled.py` gives the list after Theorem 4 and the table above.
- `enum67.py` (floating point) checks all 1,430,147 independent families of pairs and triples on 6 points. The maximum is 1.2 and the next value is 1.1852, in agreement with Theorem 4.
- `classes.py`, `climb.py` (floating point) are searches; the first one found the 21-winner example.

## 9. What was known, and what we looked for

- Abhishek and Hajek prove the bound 1 for a star network, for both rules. They also show that every core-selecting rule has worst rate at least 1−1/w. Their star network has no losing buyer who wants item 0 and exactly one other winner's item, unless a whole group has size one. Such buyers, or a large loser covering everything, are what the examples here use.
- Bosshard, Wang and Seuken (arXiv:2206.03857) and Fritsch et al. (arXiv:2204.11708) study whether a payment can *decrease* when the bid rises, which is a different question.
- We found no earlier report of a proof or a disproof in our searches (web, arXiv, and the papers above, partly read through summaries). Not checked: Yu Su's 2015 Illinois thesis under Hajek, which could not be opened and according to a search summary repeats the conjecture on the basis of simulations; citation indexes (rate-limited); Zenodo.

## 10. Open

- Quadratic rule: the exact worst rate for w = 13, 14, 20, 21, 22 and other w not listed after Theorem 4.
- Variant: the exact worst rate for non-square w ≥ 10.
- The fewest losers for a given number of winners.
