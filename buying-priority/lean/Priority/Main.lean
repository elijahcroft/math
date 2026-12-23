import Priority.Unique
import Priority.Shooting
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exactly one equilibrium
-/

namespace Priority

open Finset

/-- Existence, when the waiting costs are listed in increasing order (equal costs allowed). -/
theorem exists_of_monotone {n : ℕ} (Q : Queue (n + 1)) (hC : Monotone Q.cost) : ∃ b, IsEquilibrium Q b := by
  -- continue loads and costs to all natural numbers
  let ix : ℕ → Fin (n + 1) := fun k => ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩
  have hix : ∀ i : Fin (n + 1), ix i = i := fun i => Fin.ext (min_eq_left (Nat.le_of_lt_succ i.2))
  have hmono : Monotone ix := fun a c hac => min_le_min_right n hac
  set r : ℕ → ℝ := fun k => Q.load (ix k) with hr
  set m : ℕ → ℝ := fun k => 1 / (Q.cost (ix k) * Q.W0) with hm
  have hrange : ∀ g : ℕ → ℝ, ∑ k ∈ range (n + 1), g k = ∑ i : Fin (n + 1), g i := fun g =>
    (Fin.sum_univ_eq_sum_range g (n + 1)).symm
  have hsum : ∑ k ∈ range (n + 1), r k = ∑ i, Q.load i := by
    rw [hrange]; exact sum_congr rfl fun i _ => by simp only [hr, hix]
  obtain ⟨β, G, y, hβ, hprof, hM, hG⟩ := shoot (α := 1 - ∑ k, Q.load k) (r := r) (m := m) (alpha_pos Q)
    (fun k => Q.load_pos _) (fun k => one_div_pos.2 (mul_pos (Q.cost_pos _) Q.W0_pos))
    (fun a c hac => one_div_le_one_div_of_le (mul_pos (Q.cost_pos _) Q.W0_pos)
      (mul_le_mul_of_nonneg_right (hC (hmono hac)) Q.W0_pos.le))
    (n := n) (by rw [hsum]; exact Q.load_lt_one.le)
  let b : Fin (n + 1) → ℝ := fun i => β i
  have hb : ∀ i, 0 < b i := fun i => hβ i
  have hGL : ∀ t, L Q b t = G t := by
    intro t
    rw [hG, L_eq hb, hrange, sub_add, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [hr, hix]
    have hbi := hb i
    show Q.load i * max (1 - t / b i) 0 = Q.load i - (Q.load i / b i * t - Q.load i / b i * max (t - b i) 0)
    rcases le_total t (b i) with h | h
    · rw [max_eq_left (sub_nonneg.2 ((div_le_one hbi).2 h)), max_eq_right (sub_nonpos.2 h)]; ring
    · rw [max_eq_right (sub_nonpos.2 ((one_le_div hbi).2 h)), max_eq_left (sub_nonneg.2 h)]
      field_simp
      ring
  obtain ⟨W, hW⟩ := (wait_exists_unique _ Q b hb).1
  have hs : Solves Q b W := by
    refine ⟨hb, hW, fun i => ?_⟩
    have h1 : area Q W (b i) = y (b i) :=
      (queue_prof hb hW).area_unique hprof (hb i).le fun u _ _ => hGL u
    have h2 := hM i i.2
    simp only [hm, hix] at h2
    rw [← h2]
    show (area Q W (b i) - b i * (1 / L Q b (b i) ^ 2)) / b i ^ 2 = (y (b i) - b i * (1 / G (b i) ^ 2)) / b i ^ 2
    rw [h1, hGL]
  exact ⟨b, hs.isEquilibrium⟩

/-- The same queue with the classes listed in another order. -/
def Queue.reorder {N : ℕ} (Q : Queue N) (σ : Equiv.Perm (Fin N)) : Queue N where
  load := fun i => Q.load (σ i)
  cost := fun i => Q.cost (σ i)
  W0 := Q.W0
  load_pos := fun i => Q.load_pos _
  load_lt_one := by rw [Equiv.sum_comp σ Q.load]; exact Q.load_lt_one
  cost_pos := fun i => Q.cost_pos _
  W0_pos := Q.W0_pos

theorem sum_filter_reorder {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : Fin N → Prop) [DecidablePred p] (g : Fin N → ℝ) :
    ∑ k with p (σ k), g (σ k) = ∑ k with p k, g k := by
  rw [sum_filter, sum_filter]
  exact Equiv.sum_comp σ fun k => if p k then g k else 0

theorem isWait_reorder {N : ℕ} {Q : Queue N} {σ : Equiv.Perm (Fin N)} {b : Fin N → ℝ} {W : ℝ → ℝ}
    (h : IsWait (Q.reorder σ) (fun i => b (σ i)) W) : IsWait Q b W := by
  intro a ha
  have h1 := h a ha
  have e1 : ∑ k, (Q.reorder σ).load k = ∑ k, Q.load k := Equiv.sum_comp σ Q.load
  have e2 := sum_filter_reorder σ (fun k => b k < a) fun k => Q.load k * W (b k) * (1 - b k / a)
  have e3 := sum_filter_reorder σ (fun k => a < b k) fun k => Q.load k * (1 - a / b k)
  rw [e1] at h1
  rw [← e2, ← e3]
  exact h1

theorem equilibrium_exists {N : ℕ} (Q : Queue N) : ∃ b, IsEquilibrium Q b := by
  rcases N with _ | n
  · exact ⟨fun i => i.elim0, fun i => i.elim0, waitSol Q _, waitSol_isWait, fun i => i.elim0⟩
  · obtain ⟨b, hb, W, hW, hbest⟩ :=
      exists_of_monotone (Q.reorder (Tuple.sort Q.cost)) (Tuple.monotone_sort Q.cost)
    set σ := Tuple.sort Q.cost
    have hbσ : (fun i => (b ∘ σ.symm) (σ i)) = b := by funext i; simp
    refine ⟨b ∘ σ.symm, fun i => hb _, W, isWait_reorder (σ := σ) (by rw [hbσ]; exact hW), fun i a ha => ?_⟩
    have h1 : Q.cost (σ (σ.symm i)) * W (b (σ.symm i)) + b (σ.symm i) ≤ Q.cost (σ (σ.symm i)) * W a + a :=
      hbest (σ.symm i) a ha
    rw [Equiv.apply_symm_apply] at h1
    exact h1

/-- **Exactly one equilibrium**, whatever the waiting costs. -/
theorem exactly_one_equilibrium_any_costs : ExactlyOneEquilibriumAnyCosts := fun _ Q => by
  obtain ⟨b, hb⟩ := equilibrium_exists Q
  exact ⟨b, hb, fun d hd => equilibrium_unique hd hb⟩

/-- **Conjecture 5.6 of Haviv and Ravner is true.** -/
theorem exactly_one_equilibrium : ExactlyOneEquilibrium := fun N Q _ => exactly_one_equilibrium_any_costs N Q

end Priority
