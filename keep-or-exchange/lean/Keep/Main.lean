import Keep.Unique
import Keep.Symmetric

/-!
# The main theorem
-/

namespace Keep

open Finset

theorem main_theorem : MainTheorem := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hN : 1 ≤ N := by omega
  obtain ⟨a, a0, a1, ha⟩ := exists_root hN
  have form : ∀ x : ℝ, ((N + 1 : ℕ) : ℝ) * x ^ (2 * (N + 1) - 2)
      + (((N + 1 : ℕ) : ℝ) - 1) * x ^ (2 * (N + 1) - 1) = eqn N x := fun x => by
    have e1 : 2 * (N + 1) - 2 = 2 * N := by omega
    have e2 : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
    rw [e1, e2, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rfl
  refine ⟨a, a0, a1, fun x x0 _ => ?_, fun t => ?_, fun i => ?_⟩
  · rw [form]
    exact ⟨fun h => root_unique hN x0 a0.le (h.trans ha.symm), fun h => h ▸ ha⟩
  · rw [equilibrium_iff hn]
    constructor
    · rintro ⟨ht, h⟩ i
      have hc : t = fun _ => t i := funext fun j => all_equal ht h j i
      have h2 := h i
      rw [hc] at h2
      exact root_unique hN (ht i).1 a0.le
        (((const_iff (ht i).1 (ht i).2 N i).1 h2).trans ha.symm)
    · intro h
      have hc : t = fun _ => a := funext h
      subst hc
      exact ⟨fun _ => ⟨a0.le, a1.le⟩, fun i => (const_iff a0.le a1.le N i).2 ha⟩
  · rw [win_const a0.le a1.le N i, Nat.cast_add, Nat.cast_one]

end Keep
