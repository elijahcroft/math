import SumDiff.Main
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# A small example: the triangle has sum index 3 and difference index 2
-/

namespace SumDiff.Examples

open SumDiff

/-- Three vertices, all joined to each other. -/
abbrev triangle : SimpleGraph (Fin 3) := ⊤

lemma sums_triangle (f : Fin 3 → ℤ) :
    sums triangle f = (({f 0 + f 1, f 0 + f 2, f 1 + f 2} : Finset ℤ) : Set ℤ) := by
  ext s
  simp only [sums, Set.mem_ofPred_eq, SimpleGraph.top_adj, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, v, h, rfl⟩
    fin_cases u <;> fin_cases v <;> first
      | exact absurd rfl h
      | simp [add_comm (f 1) (f 0), add_comm (f 2) (f 0), add_comm (f 2) (f 1)]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨0, 2, by decide, rfl⟩
    · exact ⟨1, 2, by decide, rfl⟩

lemma differences_triangle (f : Fin 3 → ℤ) :
    differences triangle f = (({|f 0 - f 1|, |f 0 - f 2|, |f 1 - f 2|} : Finset ℤ) : Set ℤ) := by
  ext s
  simp only [differences, Set.mem_ofPred_eq, SimpleGraph.top_adj, Finset.coe_insert,
    Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, v, h, rfl⟩
    fin_cases u <;> fin_cases v <;> first
      | exact absurd rfl h
      | simp [abs_sub_comm (f 1) (f 0), abs_sub_comm (f 2) (f 0), abs_sub_comm (f 2) (f 1)]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨0, 2, by decide, rfl⟩
    · exact ⟨1, 2, by decide, rfl⟩

theorem sumIndex_triangle : sumIndex triangle = 3 := by
  obtain ⟨-, ⟨f, hf, h⟩, -, -⟩ := indices_are_attained _ triangle
  rw [← h, sums_triangle, Set.ncard_coe_finset, Finset.card_eq_three]
  have h1 : f 0 ≠ f 1 := hf.ne (by decide)
  have h2 : f 0 ≠ f 2 := hf.ne (by decide)
  have h3 : f 1 ≠ f 2 := hf.ne (by decide)
  exact ⟨_, _, _, by omega, by omega, by omega, rfl⟩

theorem diffIndex_triangle : diffIndex triangle = 2 := by
  obtain ⟨-, -, ⟨f, hf, h⟩, hle⟩ := indices_are_attained _ triangle
  apply le_antisymm
  · have h1 := (hle ![0, 1, 2] (by decide)).2
    rw [differences_triangle, Set.ncard_coe_finset] at h1
    exact h1.trans (by decide)
  · by_contra hcon
    rw [← h, differences_triangle, Set.ncard_coe_finset] at hcon
    have h0 := Finset.card_le_one.1 (Nat.lt_succ_iff.1 (not_le.1 hcon))
    have e1 := h0 (|f 0 - f 1|) (by simp) (|f 0 - f 2|) (by simp)
    have e2 := h0 (|f 0 - f 1|) (by simp) (|f 1 - f 2|) (by simp)
    have h1 : f 0 ≠ f 1 := hf.ne (by decide)
    have h2 : f 0 ≠ f 2 := hf.ne (by decide)
    have h3 : f 1 ≠ f 2 := hf.ne (by decide)
    rcases abs_cases (f 0 - f 1) with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
      rcases abs_cases (f 0 - f 2) with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
      rcases abs_cases (f 1 - f 2) with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
      rw [a1, a2] at e1 <;> rw [a1, a3] at e2 <;> omega

end SumDiff.Examples
