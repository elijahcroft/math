import Priority.Main
import Priority.OneClass
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Examples, to test the definitions
-/

namespace Priority

open Finset

/-- **One class.** The only equilibrium rate is `r C W₀ / (1 - r)`. -/
theorem Examples.single (Q : Queue 1) (b : Fin 1 → ℝ) :
    IsEquilibrium Q b ↔ b = fun _ => Q.load 0 * Q.cost 0 * Q.W0 / (1 - Q.load 0) := by
  have hα := alpha_pos Q
  simp only [Fin.sum_univ_one] at hα
  have hr := Q.load_pos 0
  have hC := Q.cost_pos 0
  have hW0 := Q.W0_pos
  have key : IsEquilibrium Q fun _ => Q.load 0 * Q.cost 0 * Q.W0 / (1 - Q.load 0) := by
    set b₀ := Q.load 0 * Q.cost 0 * Q.W0 / (1 - Q.load 0) with hb₀
    have hpos : 0 < b₀ := by positivity
    have hb : ∀ _ : Fin 1, 0 < b₀ := fun _ => hpos
    obtain ⟨W, hW⟩ := (wait_exists_unique 1 Q (fun _ => b₀) hb).1
    have hWb : W b₀ = Q.W0 / (1 - Q.load 0) := by
      have := hW b₀ hpos
      simpa using this
    refine Solves.isEquilibrium (W := W) ⟨hb, hW, fun i => ?_⟩
    have hL : L Q (fun _ => b₀) b₀ = 1 := L_eq_one hb fun _ => le_rfl
    have hi : i = 0 := Subsingleton.elim _ _
    simp only [M, area, hL, hWb, hi]
    have h1 : b₀ * (1 - Q.load 0) = Q.load 0 * Q.cost 0 * Q.W0 := by rw [hb₀]; field_simp
    have h2 := hpos.ne'
    have h3 := hα.ne'
    field_simp
    linear_combination -h1
  exact ⟨fun h => equilibrium_unique h key, fun h => h ▸ key⟩

/-- Two classes with loads `1/4`, `1/4`, waiting costs `49/48`, `14/5`, and `W₀ = 1`. -/
noncomputable def Examples.pair : Queue 2 where
  load := ![1 / 4, 1 / 4]
  cost := ![49 / 48, 14 / 5]
  W0 := 1
  load_pos := by intro i; fin_cases i <;> norm_num
  load_lt_one := by rw [Fin.sum_univ_two]; norm_num
  cost_pos := by intro i; fin_cases i <;> norm_num
  W0_pos := one_pos

/-- **Two classes.** In this queue the only equilibrium is `b = (1, 2)`; the mean waits are `16/7` and `12/7`. -/
theorem Examples.pair_equilibrium (b : Fin 2 → ℝ) : IsEquilibrium Examples.pair b ↔ b = ![1, 2] := by
  have hb : ∀ i, 0 < (![1, 2] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> norm_num
  have key : IsEquilibrium Examples.pair ![1, 2] := by
    obtain ⟨W, hW⟩ := (wait_exists_unique 2 Examples.pair ![1, 2] hb).1
    have hW1 : W 1 = 16 / 7 := by
      rw [hW 1 one_pos]
      simp only [sum_filter, Fin.sum_univ_two, Examples.pair]
      norm_num
    have hW2 : W 2 = 12 / 7 := by
      rw [hW 2 two_pos]
      simp only [sum_filter, Fin.sum_univ_two, Examples.pair]
      norm_num [hW1]
    have hL1 : L Examples.pair ![1, 2] 1 = 7 / 8 := by
      simp only [L, sum_filter, Fin.sum_univ_two, Examples.pair]
      norm_num
    have hL2 : L Examples.pair ![1, 2] 2 = 1 := by
      simp only [L, sum_filter, Fin.sum_univ_two, Examples.pair]
      norm_num
    have hW0 : Examples.pair.W0 = 1 := rfl
    refine Solves.isEquilibrium (W := W) ⟨hb, hW, fun i => ?_⟩
    fin_cases i
    · show M _ _ 1 = 1 / (49 / 48 * 1)
      simp only [M, area, hL1, hW1, hW0]
      norm_num
    · show M _ _ 2 = 1 / (14 / 5 * 1)
      simp only [M, area, hL2, hW2, hW0]
      norm_num
  exact ⟨fun h => equilibrium_unique h key, fun h => h ▸ key⟩

/-- The formula `V` for the mean time in the system solves the linear equation known for discriminatory processor
sharing with exponential sizes (load `ρ`, mean size `1`, others of weight `1`): `V(t) = 1 + ρ (V(t) + V(1)) / (1 + t)`. -/
theorem Examples.V_balance {ρ t : ℝ} (hρ : ρ < 1) (ht : 0 < t) :
    V ρ t = 1 + ρ * (V ρ t + V ρ 1) / (1 + t) := by
  have h1 : 1 - ρ ≠ 0 := by linarith
  have h2 : 1 - ρ + t ≠ 0 := by linarith
  have h3 : 1 - ρ + 1 ≠ 0 := by linarith
  have h4 : 1 + t ≠ 0 := by linarith
  unfold V
  field_simp
  ring

/-- Load `1/2`, price `x ^ (1/4)`: there is no symmetric equilibrium. -/
theorem Examples.no_equilibrium : ¬ ∃ w, IsSymmetricEquilibrium (1 / 2) 1 1 (1 / 4) w := by
  rw [one_class (1 / 2) 1 1 (1 / 4) (by norm_num) (by norm_num) one_pos one_pos]
  norm_num

end Priority
