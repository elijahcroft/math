import SimplexMissing.Main

/-!
# Sanity checks on the definitions (not used in the theorem)

They show that `IDP` and `Reflexive` are not accidentally impossible to satisfy.
-/

namespace SimplexMissing

theorem split_int : ∀ (k : ℕ) (a : ℤ), -k ≤ a → a ≤ k →
    ∃ v : Fin k → ℤ, (∀ j, -1 ≤ v j ∧ v j ≤ 1) ∧ ∑ j, v j = a
  | 0, a, h, h' => ⟨fun _ => 0, fun _ => by norm_num, by simp at h h' ⊢; omega⟩
  | k + 1, a, h, h' => by
    push_cast at h h'
    obtain ⟨s, h1, h2, h3, h4⟩ : ∃ s : ℤ, -1 ≤ s ∧ s ≤ 1 ∧ -k ≤ a - s ∧ a - s ≤ k := by
      rcases lt_trichotomy a 0 with h0 | h0 | h0
      · exact ⟨-1, by omega, by omega, by omega, by omega⟩
      · exact ⟨0, by omega, by omega, by omega, by omega⟩
      · exact ⟨1, by omega, by omega, by omega, by omega⟩
    obtain ⟨v, hv, hsum⟩ := split_int k (a - s) h3 h4
    refine ⟨Fin.cons s v, fun j => ?_, by rw [Fin.sum_univ_succ]; simp [hsum]⟩
    refine Fin.cases ⟨h1, h2⟩ (fun i => ?_) j
    simpa using hv i

/-- The segment `[-1, 1]`, which is `Δ_(1,q)` for `q = (1)`, is IDP and reflexive. -/
theorem segment_idp_reflexive :
    IDP (simplex (fun _ : Fin 1 => 1)) ∧ Reflexive (simplex (fun _ : Fin 1 => 1)) := by
  constructor
  · intro k hk w hw
    rw [mem_smul_simplex_iff _ (by exact_mod_cast hk)] at hw
    have hw' : Ineq (fun _ : Fin 1 => 1) ((k : ℤ) : ℝ) (toReal w) := by exact_mod_cast hw
    obtain ⟨h1, h2⟩ := ineq_int.1 hw'
    have h3 := h2 0
    simp [vol] at h1 h3
    obtain ⟨v, hv, hsum⟩ := split_int k (w 0) (by omega) (by omega)
    refine ⟨fun j _ => v j, fun j => ?_, ?_⟩
    · rw [mem_simplex_iff]
      have : Ineq (fun _ : Fin 1 => 1) ((1 : ℤ) : ℝ) (toReal fun _ => v j) := by
        rw [ineq_int]
        have := hv j
        refine ⟨by simp; omega, fun i => by simp [vol]; omega⟩
      exact_mod_cast this
    · funext i
      rw [Finset.sum_apply, hsum, Subsingleton.elim i 0]
  · exact (reflexive_iff fun _ => one_pos).2 fun _ => one_dvd _

/-- For `y = 2` the numbers `(15, 64, 960, 3120, 4160)` do give a reflexive simplex, so by the main
theorem it is not IDP. -/
theorem y2_reflexive_not_idp :
    Reflexive (simplex (qVec 2 15 64 960 3120 4160)) ∧
      ¬ IDP (simplex (qVec 2 15 64 960 3120 4160)) := by
  have hr : Reflexive (simplex (qVec 2 15 64 960 3120 4160)) := by
    refine (reflexive_iff ?_).2 ?_
    · decide
    · decide
  exact ⟨hr, fun hi => no_idp_reflexive 2 le_rfl
    ⟨15, 64, 960, 3120, 4160, by norm_num, by norm_num, by norm_num, hr, hi⟩⟩

end SimplexMissing
