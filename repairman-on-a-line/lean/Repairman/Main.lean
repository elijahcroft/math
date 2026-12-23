import Repairman.Orders
import Repairman.Bridge
import Mathlib.Data.Fintype.Lattice

/-!
# The theorems of `Statement.lean`
-/

namespace Repairman

theorem main_theorem : MainTheorem := by
  intro n x p hp σ h
  have key : ∃ P u C v S, (List.finRange n).map σ = P ++ u :: C ++ v :: S ∧ Imp x u C v := by
    rcases h with ⟨i, j, hij, h⟩ | ⟨i, k, j, hik, hkj, h1, h2, h3⟩
    · obtain ⟨P, C, S, hL, -⟩ := finRange_split i j hij
      refine ⟨P.map σ, σ i, C.map σ, σ j, S.map σ, by rw [hL]; simp, ?_⟩
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · obtain ⟨P, C, S, hL, hC⟩ := finRange_split i j (hik.trans hkj)
      exact ⟨P.map σ, σ i, C.map σ, σ j, S.map σ, by rw [hL]; simp,
        Or.inr (Or.inr ⟨h1, h2, σ k, List.mem_map_of_mem (hC k hik hkj), h3⟩)⟩
  obtain ⟨O, hO, hlt⟩ := better_of_imp x hp _ key
  obtain ⟨τ, rfl⟩ := exists_order σ O hO
  exact ⟨τ, by rwa [expectedCost_eq, expectedCost_eq]⟩

theorem optimal_orders : OptimalOrders := by
  intro n x p hp
  refine ⟨?_, fun σ hσ => ?_⟩
  · obtain ⟨σ, hσ⟩ := Finite.exists_min (expectedCost x p)
    exact ⟨σ, hσ⟩
  · rw [← not_or]
    intro h
    obtain ⟨τ, hτ⟩ := main_theorem n x p hp σ h
    exact absurd (hσ τ) (not_le.2 hτ)

/-- Whoever is passed on the way from `a` to `b` lies on the way from the start to `a` or to `b`. -/
lemma hasSkip_of_drivesPast {n : ℕ} (x : Fin n → ℝ) (σ : Order n) (h : DrivesPast x σ) :
    HasSkip x σ := by
  obtain ⟨k, j, hkj, a, ha, h⟩ := h
  rcases ha with rfl | ⟨i, hik, rfl⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨k, j, hkj, Or.inl ⟨h1.le, h2⟩⟩
    · exact ⟨k, j, hkj, Or.inr ⟨h1, h2.le⟩⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases le_total 0 (x (σ j)) with h0 | h0
    · exact ⟨k, j, hkj, Or.inl ⟨h0, h2⟩⟩
    · exact ⟨i, j, hik.trans hkj, Or.inr ⟨h1, h0⟩⟩
    · exact ⟨i, j, hik.trans hkj, Or.inl ⟨h0, h2⟩⟩
    · exact ⟨k, j, hkj, Or.inr ⟨h1, h0⟩⟩

theorem never_drives_past : NeverDrivesPast := by
  intro n x p hp σ
  refine ⟨fun hσ h => ((optimal_orders n x p hp).2 σ hσ).1 (hasSkip_of_drivesPast x σ h),
    fun h0 => ⟨hasSkip_of_drivesPast x σ, ?_⟩⟩
  rintro ⟨i, j, hij, h | h⟩
  · exact ⟨i, j, hij, 0, Or.inl rfl, Or.inl ⟨lt_of_le_of_ne h.1 (h0 _).symm, h.2⟩⟩
  · exact ⟨i, j, hij, 0, Or.inl rfl, Or.inr ⟨h.1, lt_of_le_of_ne h.2 (h0 _)⟩⟩

end Repairman
