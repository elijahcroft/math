import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The repairman on a line: the statement

`n` clients live along a line; client `i` lives at the real number `x i`. The repairman starts at `0`.
The order of the visits is fixed in advance. On a given day client `i` needs a visit ("is active")
with probability `p i`, independently of the others. The repairman then visits the active clients
in the fixed order, leaving out the others, at speed `1`. We look at the sum of the arrival times
of the active clients, and at its mean over all possible days.
-/

namespace Repairman

open Finset

variable {n : ℕ}

/-- An order of the visits: `σ k` is the client whose turn comes at step `k` (steps `0, ..., n - 1`). -/
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

/-- The clients who are visited if exactly those in the set `A` are active: the fixed order, with the
others left out. (`List.finRange n` is the list of all steps `0, 1, ..., n - 1`.) -/
def tour (σ : Order n) (A : Finset (Fin n)) : List (Fin n) :=
  ((List.finRange n).map σ).filter (fun i => i ∈ A)

/-- The sum of the arrival times at the clients of a list, if the repairman now stands at `place`
and the clock shows `time`. Going from `place` to client `c` takes the time `|x c - place|`. -/
noncomputable def waiting (x : Fin n → ℝ) : (place time : ℝ) → List (Fin n) → ℝ
  | _, _, [] => 0
  | place, time, c :: rest =>
      (time + |x c - place|) + waiting x (x c) (time + |x c - place|) rest

/-- The probability that exactly the clients in `A` are active. -/
noncomputable def chance (p : Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  (∏ i ∈ A, p i) * ∏ i ∈ Aᶜ, (1 - p i)

/-- The expected cost of an order: the mean, over all sets `A` of active clients, of the sum of the
arrival times, starting at the point `0` at time `0`. -/
noncomputable def expectedCost (x p : Fin n → ℝ) (σ : Order n) : ℝ :=
  ∑ A : Finset (Fin n), chance p A * waiting x 0 0 (tour σ A)

/-- An order is optimal if no order has a smaller expected cost. -/
def IsOptimal (x p : Fin n → ℝ) (σ : Order n) : Prop :=
  ∀ τ : Order n, expectedCost x p σ ≤ expectedCost x p τ

/-- Client `v` lies on the way from the start `0` to client `u`: on the same side and strictly closer.
(A client at the start itself counts as lying on the way to everybody who is not at the start.) -/
def OnTheWay (x : Fin n → ℝ) (v u : Fin n) : Prop :=
  (0 ≤ x v ∧ x v < x u) ∨ (x u < x v ∧ x v ≤ 0)

/-- The order has a skip: some client `σ j` is served after a client `σ i` although `σ j` lies on the
way from the start to `σ i`. -/
def HasSkip (x : Fin n → ℝ) (σ : Order n) : Prop :=
  ∃ i j : Fin n, i < j ∧ OnTheWay x (σ j) (σ i)

/-- The order leaves a point too early: `σ i` and `σ j` live at the same point, not the start, and
between them somebody who lives at another point is served. -/
def LeavesTooEarly (x : Fin n → ℝ) (σ : Order n) : Prop :=
  ∃ i k j : Fin n, i < k ∧ k < j ∧ x (σ i) = x (σ j) ∧ x (σ i) ≠ 0 ∧ x (σ k) ≠ x (σ i)

/-- **Main theorem.** Let every client be active with a positive probability. If an order has a skip, or
leaves a point too early, then some other order has a strictly smaller expected cost. -/
def MainTheorem : Prop :=
  ∀ (n : ℕ) (x p : Fin n → ℝ), (∀ i, 0 < p i ∧ p i ≤ 1) →
    ∀ σ : Order n, HasSkip x σ ∨ LeavesTooEarly x σ →
      ∃ τ : Order n, expectedCost x p τ < expectedCost x p σ

/-- **Corollary.** There is an optimal order, and no optimal order has a skip or leaves a point too
early. -/
def OptimalOrders : Prop :=
  ∀ (n : ℕ) (x p : Fin n → ℝ), (∀ i, 0 < p i ∧ p i ≤ 1) →
    (∃ σ : Order n, IsOptimal x p σ) ∧
      ∀ σ : Order n, IsOptimal x p σ → ¬ HasSkip x σ ∧ ¬ LeavesTooEarly x σ

/-- The repairman drives past somebody: on his way from a place `a` (the start, or a client served
earlier) to the client `σ k` he passes the point of a client `σ j` whose turn comes later. (It
happens on every day on which these clients are active and nobody else is served between leaving `a`
and reaching `σ k`; such days have a positive probability if all `p i` lie strictly between `0` and `1`.) -/
def DrivesPast (x : Fin n → ℝ) (σ : Order n) : Prop :=
  ∃ k j : Fin n, k < j ∧ ∃ a : ℝ, (a = 0 ∨ ∃ i : Fin n, i < k ∧ a = x (σ i)) ∧
    ((a < x (σ j) ∧ x (σ j) < x (σ k)) ∨ (x (σ k) < x (σ j) ∧ x (σ j) < a))

/-- The same in the words of the title: an optimal order never drives past a client. If nobody lives at
the start, "drives past" and "has a skip" are the same thing. -/
def NeverDrivesPast : Prop :=
  ∀ (n : ℕ) (x p : Fin n → ℝ), (∀ i, 0 < p i ∧ p i ≤ 1) → ∀ σ : Order n,
    (IsOptimal x p σ → ¬ DrivesPast x σ) ∧
      ((∀ i, x i ≠ 0) → (DrivesPast x σ ↔ HasSkip x σ))

/-- The numbers `chance p A` are the probabilities of a distribution: not negative, with sum `1`, and
client `i` is active with probability `p i`. -/
def ChanceIsProbability : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
    (∀ A, 0 ≤ chance p A) ∧ ∑ A : Finset (Fin n), chance p A = 1 ∧
      ∀ i, ∑ A : Finset (Fin n) with i ∈ A, chance p A = p i

end Repairman
