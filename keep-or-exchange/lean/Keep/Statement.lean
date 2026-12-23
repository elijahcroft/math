import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Keep it or swap it: the statement

`n` players. Each gets a hidden random number, uniform between 0 and 1, and may swap it once for a new
one. Nobody sees what the others do. The highest final number wins. Player `i` uses a threshold `t i`:
keep the first number if it is at least `t i`, otherwise take the second one.
-/

namespace Keep

open Finset Filter Topology

/-- The average of `f` over the `N` numbers `1/N, 2/N, ..., N/N`. -/
noncomputable def average (f : ℝ → ℝ) (N : ℕ) : ℝ := (∑ k ∈ range N, f (((k : ℝ) + 1) / N)) / N

/-- The mean of `f u` for a uniform random number `u` between 0 and 1, that is, the integral of `f` from
0 to 1, as the limit of the averages. (That all limits used below exist is proved: `LimitsExist`.) -/
noncomputable def mean (f : ℝ → ℝ) : ℝ := limUnder atTop (average f)

/-- The chance that the final number of a player with threshold `t` is at most `x`.
`u` is the first number: if `t ≤ u` it is kept, otherwise a second number `v` is drawn. -/
noncomputable def below (t x : ℝ) : ℝ :=
  mean fun u => if t ≤ u then (if u ≤ x then 1 else 0) else mean fun v => if v ≤ x then 1 else 0

variable {n : ℕ}

/-- The chance that all players other than `i` end with a number of at most `x`
(the players are independent, so the chances are multiplied). -/
noncomputable def othersBelow (t : Fin n → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  ∏ j ∈ univ.erase i, below (t j) x

/-- The chance that player `i` wins with the threshold `s`, if the others use their thresholds in `t`.
`u` is the first number of player `i`: if `s ≤ u` it is kept, otherwise a second number `v` is drawn. -/
noncomputable def winChance (t : Fin n → ℝ) (i : Fin n) (s : ℝ) : ℝ :=
  mean fun u => if s ≤ u then othersBelow t i u else mean fun v => othersBelow t i v

/-- Equilibrium: no player can win more often by using another threshold, if the others keep theirs. -/
def IsEquilibrium (t : Fin n → ℝ) : Prop :=
  ∀ i, (0 ≤ t i ∧ t i ≤ 1) ∧ ∀ s, 0 ≤ s → s ≤ 1 → winChance t i s ≤ winChance t i (t i)

/-- **Main theorem.** For every number `n ≥ 2` of players there is a number `a` between 0 and 1 with
`n a^(2n-2) + (n-1) a^(2n-1) = 1`; it is the only such number in `[0, 1]`; the thresholds `t` are an
equilibrium if and only if all of them are equal to `a`; and then everybody wins with chance `1/n`. -/
def MainTheorem : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ a : ℝ, 0 < a ∧ a < 1 ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ((n : ℝ) * x ^ (2 * n - 2) + ((n : ℝ) - 1) * x ^ (2 * n - 1) = 1 ↔ x = a)) ∧
    (∀ t : Fin n → ℝ, IsEquilibrium t ↔ ∀ i, t i = a) ∧
    ∀ i : Fin n, winChance (fun _ => a) i a = 1 / n

/-- The formula for `below`. -/
def BelowFormula : Prop :=
  ∀ t x : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ x → x ≤ 1 → below t x = t * x + max (x - t) 0

/-- All limits in the definitions exist: the averages converge to the numbers named above. -/
def LimitsExist : Prop :=
  (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    Tendsto (average fun v => if v ≤ x then 1 else 0) atTop (𝓝 x) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Tendsto (average fun u =>
      if t ≤ u then (if u ≤ x then 1 else 0) else mean fun v => if v ≤ x then 1 else 0) atTop
      (𝓝 (below t x))) ∧
  ∀ (n : ℕ) (t : Fin n → ℝ), (∀ j, 0 ≤ t j ∧ t j ≤ 1) → ∀ i,
    Tendsto (average (othersBelow t i)) atTop (𝓝 (mean (othersBelow t i))) ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      Tendsto (average fun u => if s ≤ u then othersBelow t i u else mean fun v => othersBelow t i v) atTop
        (𝓝 (winChance t i s))

/-- The best reply to given thresholds of the others: threshold `s` is best for player `i` exactly when
the chance to win with the number `s` in the hand equals the chance to win with a new number. -/
def BestReply : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (t : Fin n → ℝ), (∀ j, 0 ≤ t j ∧ t j ≤ 1) → ∀ (i : Fin n) (s : ℝ), 0 ≤ s → s ≤ 1 →
    ((∀ r, 0 ≤ r → r ≤ 1 → winChance t i r ≤ winChance t i s) ↔
      othersBelow t i s = mean (othersBelow t i))

/-- In an equilibrium no rule whatever does better, not only no threshold: let player `i` keep the
first number `u` with any probability `κ u`. If the averages of the resulting winning chance converge
to `w`, then `w` is at most the chance with the threshold `t i`. -/
def NoRuleIsBetter : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (t : Fin n → ℝ), IsEquilibrium t → ∀ (i : Fin n) (κ : ℝ → ℝ),
    (∀ u, 0 ≤ κ u ∧ κ u ≤ 1) → ∀ w : ℝ,
    Tendsto (average fun u => κ u * othersBelow t i u + (1 - κ u) * mean (othersBelow t i)) atTop (𝓝 w) →
    w ≤ winChance t i (t i)

end Keep
