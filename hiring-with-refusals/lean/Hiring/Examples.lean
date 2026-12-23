import Hiring.Main
import Hiring.Model
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Small examples: the definitions say what they should, and some condition on `q` is needed
-/

namespace Hiring.Examples

open Finset Hiring

/-- Everybody's decision is known in advance: `d i = true` means that person `i` refuses. -/
noncomputable def sure {n : ℕ} (d : Fin n → Bool) : Fin n → ℝ := fun i => if d i = true then 1 else 0

lemma chance_sure {n : ℕ} (d : Fin n → Bool) (π : Policy) (σ : Order n) :
    ∀ (later : List (Fin n)) (h : Notes),
      chance (sure d) π σ later h = if wins π σ d later h = true then 1 else 0
  | [], _ => by simp [chance, wins]
  | t :: later, h => by
      simp only [chance, wins, chance_sure d π σ later, sure]
      by_cases hp : π h (relRank σ t) = true <;> by_cases hd : d (σ t) = true <;> simp [hp, hd]

/-- Then the success chance is the number of orders that lead to a win, divided by `n!`. -/
lemma success_sure {n : ℕ} (d : Fin n → Bool) (π : Policy) (c : ℕ)
    (hc : #{σ : Order n | wins π σ d (List.finRange n) [] = true} = c) :
    success (sure d) π = c / (n.factorial : ℝ) := by
  unfold success
  simp only [chance_sure, sum_boole, hc]

/-- The classical problem with three applicants, nobody refuses: let one pass, then take the next who is
the best so far; success chance 1/2. Taking the first one gives 1/3. -/
theorem classical_three : success (sure (fun _ : Fin 3 => false)) (threshold 2) = 1 / 2
    ∧ success (sure (fun _ : Fin 3 => false)) (threshold 1) = 1 / 3 := by
  constructor
  · rw [success_sure _ _ 3 (by decide +kernel)]; norm_num [Nat.factorial]
  · rw [success_sure _ _ 2 (by decide +kernel)]; norm_num [Nat.factorial]

/-- One applicant who refuses with probability `x`: success chance `1 - x`. -/
theorem one_applicant (x : ℝ) : success (fun _ : Fin 1 => x) (threshold 1) = 1 - x := by
  have : List.finRange 1 = [0] := by decide
  simp [success, this, chance, threshold, relRank]

/-- Five applicants; only the fourth best refuses, and always. (So `q_4 > q_3`: the condition fails.) -/
def fourth : Fin 5 → Bool := fun i => decide (i = 3)

/-- Threshold rule 2, but after a refusal of the second applicant the third one passes too: the refusal
tells that the second applicant is the fourth best, so all others to come are better. -/
def clever : Policy := fun h j => decide (2 ≤ h.length + 1 ∧ j = 0) && !decide (h = [(0, false), (0, true)])

/-- **Some condition is needed.** In this example a policy that uses who has refused beats every
threshold rule (53/120 against at most 52/120). -/
theorem condition_needed : ∀ r, 1 ≤ r → r ≤ 5 →
    success (sure fourth) (threshold r) < success (sure fourth) clever := by
  intro r h1 h2
  rw [success_sure fourth clever 53 (by decide +kernel)]
  have hr : ∀ c : ℕ, c < 53 → (c : ℝ) / ((5).factorial : ℝ) < ((53 : ℕ) : ℝ) / ((5).factorial : ℝ) :=
    fun c hc => div_lt_div_of_pos_right (by exact_mod_cast hc) (by positivity)
  interval_cases r
  · rw [success_sure fourth _ 32 (by decide +kernel)]; exact hr _ (by norm_num)
  · rw [success_sure fourth _ 52 (by decide +kernel)]; exact hr _ (by norm_num)
  · rw [success_sure fourth _ 52 (by decide +kernel)]; exact hr _ (by norm_num)
  · rw [success_sure fourth _ 42 (by decide +kernel)]; exact hr _ (by norm_num)
  · rw [success_sure fourth _ 24 (by decide +kernel)]; exact hr _ (by norm_num)

end Hiring.Examples
