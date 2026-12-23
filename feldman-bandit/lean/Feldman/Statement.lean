import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Basic.Real.Basic

/-!
# The Feldman bandit with any number of arms: definitions and statements

Source: M. Nouiehed, S. M. Ross, "A conjecture on the Feldman bandit problem",
Journal of Applied Probability 55 (2018), 318-324.

This file contains definitions and statements only. The statements are proved in
`Feldman/Main.lean`; read this file first.

The game: there are finitely many arms (slot machines). Exactly one of them, the *special* arm, wins
with chance `α`; every other arm wins with chance `β`. Nobody knows which arm is special, but for
each arm the chance that it is the special one is known (the *prior*). We play `n` games; before each
game we choose an arm, and we may use the results of the earlier games.

How to read the formulas: `Bool` has the two values `true` (a win) and `false` (a loss).
`Fin n → Bool` is a list of `n` results; the games are numbered `0, 1, ..., n - 1`. `∑ ω ∈ E, f ω` is
the sum of `f ω` over all `ω` in the finite set `E`, and `∏` is a product.
-/

namespace Feldman
open Finset

/-- The data of the problem: the two win chances and the prior chances. -/
structure Bandit (Arm : Type) [Fintype Arm] where
  /-- the chance that the special arm wins -/
  α : ℝ
  /-- the chance that any other arm wins -/
  β : ℝ
  /-- `prior i` is the chance, before the first game, that arm `i` is the special arm -/
  prior : Arm → ℝ
  α_nonneg : 0 ≤ α
  α_le_one : α ≤ 1
  β_nonneg : 0 ≤ β
  β_le_one : β ≤ 1
  prior_nonneg : ∀ i, 0 ≤ prior i
  prior_sum : ∑ i, prior i = 1

/-- A strategy says which arm to play next when the results so far are given (a list of wins and
losses, oldest first; the empty list before the first game). The arms played so far need not be
listed: they follow from the strategy and the results. -/
abbrev Strategy (Arm : Type) := List Bool → Arm

/-- The first `t` of the results `r`, that is, what is known just before game number `t`. -/
def earlier {n : ℕ} (r : Fin n → Bool) (t : ℕ) : List Bool := (List.ofFn r).take t

/-- The number of wins. -/
def wins {n : ℕ} (r : Fin n → Bool) : ℕ := #{t | r t = true}

/-- What can happen in `n` games: which arm is the special one, and the `n` results. -/
abbrev Outcome (Arm : Type) (n : ℕ) := Arm × (Fin n → Bool)

section
variable {Arm : Type} [Fintype Arm] [DecidableEq Arm] (B : Bandit Arm) {n : ℕ}

/-! ## The chances -/

/-- The chance that arm `i` wins a game when `h` is the special arm. -/
def Bandit.winChance (h i : Arm) : ℝ := if i = h then B.α else B.β

/-- The chance that a game on arm `i` has the given result when `h` is the special arm. -/
def Bandit.resultChance (h i : Arm) (result : Bool) : ℝ :=
  if result then B.winChance h i else 1 - B.winChance h i

/-- The chance of one outcome when the strategy `σ` is used: the prior chance of the special arm
`ω.1`, times the chance of each result; in game `t` the arm `σ (earlier ω.2 t)` is played. -/
def Bandit.outcomeChance (σ : Strategy Arm) (ω : Outcome Arm n) : ℝ :=
  B.prior ω.1 * ∏ t : Fin n, B.resultChance ω.1 (σ (earlier ω.2 t)) (ω.2 t)

/-- The chance of an event (a set of outcomes) when the strategy `σ` is used. -/
def Bandit.chance (σ : Strategy Arm) (E : Finset (Outcome Arm n)) : ℝ :=
  ∑ ω ∈ E, B.outcomeChance σ ω

/-- The conditional chance of the event `E`, given the event `F`. (If `F` has chance `0`, this is
`0 / 0`, which is `0` in Lean.) -/
noncomputable def Bandit.condChance (σ : Strategy Arm) (E F : Finset (Outcome Arm n)) : ℝ :=
  B.chance σ (E ∩ F) / B.chance σ F

/-! ## The events -/

/-- The event "at least `k` wins in `n` games". -/
def atLeast (Arm : Type) [Fintype Arm] (n k : ℕ) : Finset (Outcome Arm n) :=
  {ω | k ≤ wins ω.2}

/-- The event "the first `t` results are those of `r`". -/
def seen (Arm : Type) [Fintype Arm] (r : Fin n → Bool) (t : ℕ) : Finset (Outcome Arm n) :=
  {ω | earlier ω.2 t = earlier r t}

/-- The event "arm `i` is the special arm". -/
def special (n : ℕ) (i : Arm) : Finset (Outcome Arm n) := {ω | ω.1 = i}

/-- The event "arm `i` is a good arm": it wins with the larger one of the two chances. If `α > β`
only the special arm is good; if `α < β` all arms except the special one are good. -/
noncomputable def Bandit.good (n : ℕ) (i : Arm) : Finset (Outcome Arm n) :=
  {ω | B.winChance ω.1 i = max B.α B.β}

/-! ## The greedy rule -/

/-- The strategy `σ` is greedy in the first `n` games: whatever the results `r` are, in each game `t`
it plays an arm that is most likely to be good, given the results seen so far. If several arms are
most likely, `σ` may play any of them, and this choice may depend on the results in any way.
(Results that cannot occur put no condition on `σ`: then all the conditional chances are `0`.) -/
def Bandit.IsGreedy (n : ℕ) (σ : Strategy Arm) : Prop :=
  ∀ (r : Fin n → Bool) (t : Fin n) (i : Arm),
    B.condChance σ (B.good n i) (seen Arm r t) ≤
      B.condChance σ (B.good n (σ (earlier r t))) (seen Arm r t)

/-- The expected number of wins in `n` games. -/
def Bandit.expectedWins (σ : Strategy Arm) (n : ℕ) : ℝ :=
  ∑ ω : Outcome Arm n, B.outcomeChance σ ω * wins ω.2

end

/-! ## The statements -/

/-- **The conjecture of Nouiehed and Ross.** For all `n` and `k`, a greedy strategy `σ` makes the
chance of at least `k` wins in `n` games as large as any strategy `τ` can make it. Here `α` may be
larger than, smaller than or equal to `β`, the number of arms is any finite number, and ties may be
broken in any way. -/
def GreedyIsBest : Prop :=
  ∀ (Arm : Type) [Fintype Arm] [DecidableEq Arm] (B : Bandit Arm) (n k : ℕ) (σ τ : Strategy Arm),
    B.IsGreedy n σ → B.chance τ (atLeast Arm n k) ≤ B.chance σ (atLeast Arm n k)

/-- Greedy strategies exist: one strategy is greedy for every number of games. So the statement
above is not empty. -/
def GreedyExists : Prop :=
  ∀ (Arm : Type) [Fintype Arm] [DecidableEq Arm] (B : Bandit Arm),
    ∃ σ : Strategy Arm, ∀ n, B.IsGreedy n σ

/-- Choosing a strategy at random does not help: if strategy `τ j` is used with chance `q j`, the
chance of at least `k` wins is still not larger than under a greedy strategy. -/
def GreedyBeatsRandom : Prop :=
  ∀ (Arm : Type) [Fintype Arm] [DecidableEq Arm] (B : Bandit Arm) (n k : ℕ) (σ : Strategy Arm),
    B.IsGreedy n σ →
    ∀ (J : Type) [Fintype J] (q : J → ℝ) (τ : J → Strategy Arm), (∀ j, 0 ≤ q j) → ∑ j, q j = 1 →
      ∑ j, q j * B.chance (τ j) (atLeast Arm n k) ≤ B.chance σ (atLeast Arm n k)

/-- A greedy strategy also has the largest expected number of wins. (This was known before: Feldman
for two arms, Rodman for any number.) -/
def GreedyBestOnAverage : Prop :=
  ∀ (Arm : Type) [Fintype Arm] [DecidableEq Arm] (B : Bandit Arm) (n : ℕ) (σ τ : Strategy Arm),
    B.IsGreedy n σ → B.expectedWins τ n ≤ B.expectedWins σ n

/-! ## Statements which show that the definitions say what they should -/

/-- The chances of the outcomes are at least `0` and add up to `1`. -/
def ChancesAreChances : Prop :=
  ∀ (Arm : Type) [Fintype Arm] [DecidableEq Arm] (B : Bandit Arm) (n : ℕ) (σ : Strategy Arm),
    (∀ ω : Outcome Arm n, 0 ≤ B.outcomeChance σ ω) ∧
      B.chance σ (univ : Finset (Outcome Arm n)) = 1

/-- Bayes' rule: given the first `t` results, the chance that arm `h` is special is proportional to
its weight, that is, its prior chance times the chance of each of these results if `h` is special. -/
def PosteriorIsBayes : Prop :=
  ∀ (Arm : Type) [Fintype Arm] [DecidableEq Arm] (B : Bandit Arm) (n : ℕ) (σ : Strategy Arm)
    (r : Fin n → Bool) (t : ℕ) (h : Arm),
    let weight := fun h : Arm =>
      B.prior h * ∏ s : Fin n with s.val < t, B.resultChance h (σ (earlier r s)) (r s)
    B.condChance σ (special n h) (seen Arm r t) = weight h / ∑ i, weight i

/-- If `α > β`, greedy means: always play an arm that is most likely to be the special one. -/
def GreedyIfSpecialIsBetter : Prop :=
  ∀ (Arm : Type) [Fintype Arm] [DecidableEq Arm] (B : Bandit Arm) (n : ℕ) (σ : Strategy Arm),
    B.β < B.α → (B.IsGreedy n σ ↔ ∀ (r : Fin n → Bool) (t : Fin n) (i : Arm),
      B.condChance σ (special n i) (seen Arm r t) ≤
        B.condChance σ (special n (σ (earlier r t))) (seen Arm r t))

/-- If `α < β`, greedy means: always play an arm that is least likely to be the special one. -/
def GreedyIfSpecialIsWorse : Prop :=
  ∀ (Arm : Type) [Fintype Arm] [DecidableEq Arm] (B : Bandit Arm) (n : ℕ) (σ : Strategy Arm),
    B.α < B.β → (B.IsGreedy n σ ↔ ∀ (r : Fin n → Bool) (t : Fin n) (i : Arm),
      B.condChance σ (special n (σ (earlier r t))) (seen Arm r t) ≤
        B.condChance σ (special n i) (seen Arm r t))

end Feldman
