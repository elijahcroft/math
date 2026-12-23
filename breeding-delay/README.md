# An in-between waiting time can be the deadly one

**In plain words.** An animal lives in two places and moves between them. It eats, waits for a while, and only then breeds. If the wait is very short the population survives, if it is very long it dies out. Is there one critical waiting time in between? S. J. Schreiber conjectures so. It is false: there are cases where a short wait is fine, a longer one is deadly, a still longer one is fine again, and only a very long one is deadly for good.

**Source.** S. J. Schreiber, "Coexistence and extinction in flow-kick systems: an invasion growth rate approach", Journal of Mathematical Biology 2025, [doi 10.1007/s00285-025-02283-0](https://doi.org/10.1007/s00285-025-02283-0), arXiv:2507.02157, two-patch model, matrix (20). "... then there are two critical values of τ, 0 < τ_* ≤ τ^*, such that r(μ) > 0 for 0 < τ < τ_* and r(μ) < 0 for τ > τ^*. I conjecture that τ_* = τ^*."

**Setting.** The population grows while rare exactly if the largest eigenvalue of
[[(1-d) g₁, d g₂], [d g₁, (1-d) g₂]], with gᵢ = exp(-mᵢ τ)(1 + bᵢ τ),
is above 1. Here d is the share that moves, mᵢ the death rate and bᵢ the gain in place i, and the mean gain is larger than the mean death rate.

## False in general
d = 1/10, gains 12 and 1/10, death rates 4 and 1/100 (exact bounds, no rounding):

| Waiting time | Population |
|---|---|
| 1/50, 1/10, 1/4, 1/2 | survives |
| 3/4, 1 | **dies out** |
| 3/2, 2, 3, 100 | survives |
| 400, 500, 700 | dies out |

*Why.* One place is fast (high gain, high death rate) and carries short waits. The other is slow and carries long ones. In between neither is strong enough. The finder's second program shows the same in the full model with changing food (rounded arithmetic, other numbers). In 8,527 random cases with unequal death rates, 164 had three critical times and none more.

## True when the death rates are equal
**Theorem.** If m₁ = m₂ = m, then for every d in (0,1) and all gains with mean s > m there is exactly one critical waiting time.

*Proof.* Put u = 1 + sτ, k = |b₁-b₂|/(b₁+b₂), w = k(1-1/u), c = 1-2d, a = 1-d, S = √(d² + c w²). The largest eigenvalue is exp(-mτ) u (a+S), so its logarithm is G(u) - (m/s)(u-1) with G(u) = ln u + φ(w), φ = ln(a+S). At u = 1 this is 0 with slope 1 - m/s > 0, and it tends to minus infinity. Further u²G'' = Q = -1 + φ''(k-w)² - 2φ'(k-w), where φ' = cw/(S(a+S)) and φ'' = c/(a+S)² · (d²(a+2S)/S³ - 1).
- If d ≥ 1/2, S is concave in w, so φ'' ≤ 0. Also S(a+S) ≥ S² = a² + |c|(1-w²) ≥ 2|c|w(1-w), so -2φ'(k-w) ≤ 1. Hence Q ≤ 0 and G is concave.
- If d < 1/2, then φ''(k-w)² falls in w wherever φ'' > 0. If Q ≥ 0, then φ''(k-w)² ≥ 1 + 2φ'(k-w) > φ'(k-w), so φ'(k-w) is rising there and Q is strictly falling. So Q changes sign at most once, from plus to minus, and G is first convex and then concave.

In both cases G(u) - (m/s)(u-1) has exactly one zero for u > 1. QED

**Checks.** `check.py` (separate program): the table with exact bounds, and 1,500 random cases with equal death rates, always one critical time. The proof was read line by line by a second reader (the same model family). Programs of the finder in `second-programs/`.

**Newness.** Nothing found in the register of deposited papers (searched by subject and by the author's name), in web searches, or among three citing papers (titles only). One conjecture in one paper; not peer reviewed.
