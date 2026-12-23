import Repairman.Main
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Small examples: the definitions say what they should
-/

namespace Repairman.Examples

open Repairman

/-! ### Two clients on the same side -/

/-- The order "second client first". -/
def swapped : Order 2 := Equiv.swap 0 1

/-- Clients at `a < b` on the right, with probabilities `p` and `q`. Nearest first: both are reached
at the least possible time. -/
theorem two_near_first (a b p q : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    expectedCost ![a, b] ![p, q] (Equiv.refl (Fin 2)) = p * a + q * b := by
  have h1 : |a| = a := abs_of_nonneg ha
  have h2 : |b| = b := abs_of_nonneg (by linarith)
  have h3 : |a - b| = b - a := by rw [abs_of_nonpos (by linarith)]; ring
  rw [expectedCost_eq]
  simp [List.finRange_succ, v_cons, h1, h2, h3]
  ring

/-- Driving past the nearer one costs `2 (b - a)` more on every day on which both are active. -/
theorem two_far_first (a b p q : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    expectedCost ![a, b] ![p, q] swapped = p * a + q * b + p * q * (2 * (b - a)) := by
  have h1 : |a| = a := abs_of_nonneg ha
  have h2 : |b| = b := abs_of_nonneg (by linarith)
  have h3 : |b - a| = b - a := abs_of_nonneg (by linarith)
  rw [expectedCost_eq]
  simp [List.finRange_succ, v_cons, h1, h2, h3, swapped]
  ring

/-! ### Exact computation for concrete numbers -/

def Wq {n : ℕ} (p : Fin n → ℚ) : List (Fin n) → ℚ
  | [] => 0
  | c :: Q => p c + Wq p Q

/-- The cost of a list in rational numbers. -/
def vq {n : ℕ} (y p : Fin n → ℚ) : List (Fin n) → ℚ → ℚ
  | [], _ => 0
  | c :: Q, z => p c * (|z - y c| * (1 + Wq p Q) + vq y p Q (y c)) + (1 - p c) * vq y p Q z

lemma Wq_cast {n : ℕ} (p : Fin n → ℚ) (Q : List (Fin n)) :
    ((Wq p Q : ℚ) : ℝ) = W (fun i => (p i : ℝ)) Q := by
  induction Q with
  | nil => simp [Wq]
  | cons c Q ih => simp [Wq, ih]

lemma vq_cast {n : ℕ} (y p : Fin n → ℚ) (Q : List (Fin n)) (z : ℚ) :
    ((vq y p Q z : ℚ) : ℝ) = v (fun i => (y i : ℝ)) (fun i => (p i : ℝ)) Q z := by
  induction Q generalizing z with
  | nil => simp [vq]
  | cons c Q ih => simp only [vq, v_cons, ← ih, ← Wq_cast]; push_cast; ring

lemma expectedCost_cast {n : ℕ} (y p : Fin n → ℚ) (σ : Order n) :
    expectedCost (fun i => (y i : ℝ)) (fun i => (p i : ℝ)) σ
      = ((vq y p ((List.finRange n).map σ) 0 : ℚ) : ℝ) := by
  rw [expectedCost_eq, vq_cast]; simp

/-! ### The four clients of Section 6 of the paper proof -/

/-- Clients at `-1, -2, -5, 2` ... -/
def place : Fin 4 → ℚ := ![-1, -2, -5, 2]

/-- ... with probabilities `1/10, 1/2, 9/10, 1/10`. -/
def prob : Fin 4 → ℚ := ![1/10, 1/2, 9/10, 1/10]

lemma place_real : (fun i => (place i : ℝ)) = ![-1, -2, -5, 2] := by
  funext i; fin_cases i <;> simp [place]

lemma prob_real : (fun i => (prob i : ℝ)) = ![1/10, 1/2, 9/10, 1/10] := by
  funext i; fin_cases i <;> simp [prob]

/-- The order `2, -1, -2, -5`: first the client at `2` (number 3), then those at `-1, -2, -5`. -/
def best : Order 4 where
  toFun := ![3, 0, 1, 2]
  invFun := ![1, 2, 3, 0]
  left_inv := by decide
  right_inv := by decide

/-- The order `-1, 2, -2, -5`, found by the simple dynamic program. -/
def second : Order 4 := Equiv.swap 1 3 * Equiv.swap 2 3

theorem best_cost :
    expectedCost ![-1, -2, -5, 2] ![1/10, 1/2, 9/10, 1/10] best = 32 / 5 := by
  rw [← place_real, ← prob_real, expectedCost_cast]
  have : vq place prob ((List.finRange 4).map best) 0 = 32 / 5 := by decide +kernel
  rw [this]; norm_num

/-- `32/5` is the least expected cost over all 24 orders. -/
theorem best_is_optimal : IsOptimal ![-1, -2, -5, 2] ![1/10, 1/2, 9/10, 1/10] best := by
  intro τ
  rw [best_cost, ← place_real, ← prob_real, expectedCost_cast]
  have h : ∀ τ : Order 4, 32 / 5 ≤ vq place prob ((List.finRange 4).map τ) 0 := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).2 (h τ)
  refine le_trans (le_of_eq ?_) this
  norm_num

theorem second_visits : (List.finRange 4).map (fun k => place (second k)) = [-1, 2, -2, -5] := by
  decide +kernel

theorem second_cost :
    expectedCost ![-1, -2, -5, 2] ![1/10, 1/2, 9/10, 1/10] second = 801 / 125 := by
  rw [← place_real, ← prob_real, expectedCost_cast]
  have : vq place prob ((List.finRange 4).map second) 0 = 801 / 125 := by decide +kernel
  rw [this]; norm_num

/-! ### The probabilities have to be positive -/

/-- A client at `1` who never needs a visit and a client at `2` who always does: the order "`2` first"
has a skip and is optimal. So `0 < p i` cannot be dropped in the main theorem. -/
theorem positive_needed :
    HasSkip ![1, 2] swapped ∧ IsOptimal ![1, 2] ![0, 1] swapped := by
  have h1 : (fun i => ((![1, 2] : Fin 2 → ℚ) i : ℝ)) = ![1, 2] := by
    funext i; fin_cases i <;> simp
  have h2 : (fun i => ((![0, 1] : Fin 2 → ℚ) i : ℝ)) = ![0, 1] := by
    funext i; fin_cases i <;> simp
  constructor
  · exact ⟨0, 1, by decide, Or.inl (by simp [swapped])⟩
  · intro τ
    rw [← h1, ← h2, expectedCost_cast, expectedCost_cast, Rat.cast_le]
    have h : ∀ τ : Order 2, vq ![1, 2] ![0, 1] ((List.finRange 2).map swapped) 0
        ≤ vq ![1, 2] ![0, 1] ((List.finRange 2).map τ) 0 := by decide +kernel
    exact h τ

end Repairman.Examples
