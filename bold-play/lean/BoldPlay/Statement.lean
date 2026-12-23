import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Bold play when prices rise: the statement

A player wants to buy something. Money is measured in units of today's price of that thing,
so the goal is to own `1`. She may bet as often as she likes, one bet after the other.

* `w` is the chance to win a bet, `1 - w` the chance to lose it.
* A stake `s` that wins brings a gain of `r * s`; a stake that loses is gone.
* After every bet the price is multiplied by `1 + a` (inflation). Since fortunes are measured in
  units of the present price, every fortune is divided by `1 + a` after the bet.

*Bold play* stakes everything, or, if that is enough, just what is needed to reach the goal.
Everything here is stated for real numbers `r a w`; the theorems add the assumptions on them.
-/

namespace BoldPlay

/-- The fortune after a won bet with stake `s`, in units of the new price. -/
noncomputable def afterWin (r a f s : ℝ) : ℝ := (f + r * s) / (1 + a)

/-- The fortune after a lost bet with stake `s`, in units of the new price. -/
noncomputable def afterLoss (a f s : ℝ) : ℝ := (f - s) / (1 + a)

/-- A strategy names the next stake. It may use all results so far (`true` = won, `false` = lost,
the first bet first) and the present fortune. -/
abbrev Strategy := List Bool → ℝ → ℝ

/-- The stake that is really placed: nobody can stake less than nothing or more than she has.
So every function is a legal strategy, and every legal strategy is covered. -/
noncomputable def placed (σ : Strategy) (h : List Bool) (f : ℝ) : ℝ := max 0 (min (σ h f) f)

/-- `chance r a w σ n h f` is the chance to own at least the goal `1` now or after one of the next
`n` bets, if strategy `σ` is used, the results so far are `h` and the present fortune is `f`. -/
noncomputable def chance (r a w : ℝ) (σ : Strategy) : ℕ → List Bool → ℝ → ℝ
  | 0, _, f => if 1 ≤ f then 1 else 0
  | n + 1, h, f =>
      if 1 ≤ f then 1
      else w * chance r a w σ n (h ++ [true]) (afterWin r a f (placed σ h f))
        + (1 - w) * chance r a w σ n (h ++ [false]) (afterLoss a f (placed σ h f))

/-- The chance to reach the goal at some time, starting with fortune `f`: the limit
(= supremum, since it grows with `n`) of the chances to reach it within `n` bets. -/
noncomputable def success (r a w : ℝ) (σ : Strategy) (f : ℝ) : ℝ := ⨆ n, chance r a w σ n [] f

/-- Bold play: stake everything, or just as much as is needed to reach the goal with one win.
(With stake `(1 + a - f) / r` a win leads exactly to the goal.) -/
noncomputable def bold (r a : ℝ) : Strategy := fun _ f => min f ((1 + a - f) / r)

/-- Bold play is optimal: from no starting fortune below the goal does any strategy
reach the goal with a larger chance. -/
def BoldIsOptimal (r a w : ℝ) : Prop :=
  ∀ f, 0 ≤ f → f < 1 → ∀ σ : Strategy, success r a w σ f ≤ success r a w (bold r a) f

/-- The same question in the language of dynamic programming: the best chance to reach the goal
within `n` bets, as a supremum over all stakes at every step. -/
noncomputable def best (r a w : ℝ) : ℕ → ℝ → ℝ
  | 0, f => if 1 ≤ f then 1 else 0
  | n + 1, f =>
      if 1 ≤ f then 1
      else sSup ((fun s => w * best r a w n (afterWin r a f s)
        + (1 - w) * best r a w n (afterLoss a f s)) '' Set.Icc 0 f)

/-- The number `p = (1 + a) / (1 + r)` of the written proof: the smallest fortune from which
one won bet is enough. -/
noncomputable def reach (r a : ℝ) : ℝ := (1 + a) / (1 + r)

/-! ## The statements that are proved in `Main.lean` -/

/-- **Main theorem.** The casino is fair or unfavourable (`w ≤ 1 / (1 + r)`), and prices grow by less than
a win brings (`0 < a < r`). For every `k` with `p ^ k < r` (such `k` exist):
bold play is optimal if and only if `(1 - w) * V (p ^ k / r) ≥ w * w ^ k`,
where `V` is the success chance of bold play. -/
def MainTheorem : Prop :=
  ∀ r a w : ℝ, 0 < a → a < r → 0 < w → w ≤ 1 / (1 + r) → ∀ k : ℕ, reach r a ^ k < r →
    (BoldIsOptimal r a w ↔
      w * w ^ k ≤ (1 - w) * success r a w (bold r a) (reach r a ^ k / r))

/-- Fair casino, `r < 1`: bold play is optimal if and only if `1 + a ≥ r (1 + r)`. -/
def FairSmall : Prop :=
  ∀ r a : ℝ, 0 < a → a < r → r < 1 → (BoldIsOptimal r a (1 / (1 + r)) ↔ r * (1 + r) ≤ 1 + a)

/-- Fair casino, `r = 1` (red and black with an honest coin): bold play is always optimal. -/
def FairOne : Prop := ∀ a : ℝ, 0 < a → a < 1 → BoldIsOptimal 1 a (1 / 2)

/-- Fair casino, `r > 1`: bold play is never optimal. -/
def FairLarge : Prop := ∀ r a : ℝ, 0 < a → a < r → 1 < r → ¬ BoldIsOptimal r a (1 / (1 + r))

/-- Unfavourable or fair, `r ≤ 1`, `w ≤ 1 / 2`: bold play is always optimal (known since 2005). -/
def SmallChance : Prop :=
  ∀ r a w : ℝ, 0 < a → a < r → r ≤ 1 → 0 < w → w ≤ 1 / 2 → BoldIsOptimal r a w

/-- Unfavourable or fair, `r < 1`, `1 + a ≥ r (1 + r)`: bold play is optimal. -/
def HighInflation : Prop :=
  ∀ r a w : ℝ, 0 < a → a < r → r ≤ 1 → 0 < w → w ≤ 1 / (1 + r) → r * (1 + r) ≤ 1 + a →
    BoldIsOptimal r a w

/-- `r < 1` and `1 + a < r (1 + r)`, the only range below `r = 1` in which bold play can fail:
bold play is optimal if and only if `V ((1 - r) / r ^ 2) ≥ w (2 w - 1) / (1 - w) ^ 2`. -/
def LowInflation : Prop :=
  ∀ r a w : ℝ, 0 < a → a < r → r < 1 → 0 < w → w ≤ 1 / (1 + r) → 1 + a < r * (1 + r) →
    (BoldIsOptimal r a w ↔
      w * (2 * w - 1) / (1 - w) ^ 2 ≤ success r a w (bold r a) ((1 - r) / r ^ 2))

/-- `r > 1`: bold play is optimal if and only if `V (1 / r) ≥ w / (1 - w)`. -/
def LargeGain : Prop :=
  ∀ r a w : ℝ, 0 < a → a < r → 1 < r → 0 < w → w ≤ 1 / (1 + r) →
    (BoldIsOptimal r a w ↔ w / (1 - w) ≤ success r a w (bold r a) (1 / r))

/-- Without inflation (`a = 0`) bold play is optimal in every fair or unfavourable casino of this kind
(a theorem of Dubins and Savage, 1965; the written proof quotes it, here it is proved). -/
def NoInflation : Prop :=
  ∀ r w : ℝ, 0 < r → 0 < w → w ≤ 1 / (1 + r) → BoldIsOptimal r 0 w

/-- The definition of "optimal" by strategies and the one by dynamic programming agree. -/
def SameQuestion : Prop :=
  ∀ r a w : ℝ, 0 < r → 0 < a → 0 < w → w < 1 →
    (BoldIsOptimal r a w ↔
      ∀ f, 0 ≤ f → f < 1 → ⨆ n, best r a w n f = success r a w (bold r a) f)

end BoldPlay
