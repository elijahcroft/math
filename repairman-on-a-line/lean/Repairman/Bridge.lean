import Repairman.Statement
import Repairman.Core
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The expected cost of the definition is the cost `v` of lists

`mean p l G` is the mean of `G (active clients of l, in the order of l)`.
-/

namespace Repairman

open Finset

variable {n : ℕ}

noncomputable def mean (p : Fin n → ℝ) : List (Fin n) → (List (Fin n) → ℝ) → ℝ
  | [], G => G []
  | c :: l, G => p c * mean p l (fun r => G (c :: r)) + (1 - p c) * mean p l G

lemma sum_eq_mean (p : Fin n → ℝ) (l : List (Fin n)) (hl : l.Nodup) (G : List (Fin n) → ℝ) :
    ∑ A ∈ l.toFinset.powerset, ((∏ i ∈ A, p i) * ∏ i ∈ l.toFinset \ A, (1 - p i))
      * G (l.filter (fun i => i ∈ A)) = mean p l G := by
  induction l generalizing G with
  | nil => simp [mean]
  | cons c l ih =>
    obtain ⟨hc, hl'⟩ := List.nodup_cons.1 hl
    have hc' : c ∉ l.toFinset := by simpa using hc
    rw [List.toFinset_cons, sum_powerset_insert hc', mean, ← ih hl', ← ih hl', mul_sum, mul_sum,
      add_comm]
    congr 1
    · refine sum_congr rfl fun A hA => ?_
      have hA' := mem_powerset.1 hA
      have hcA : c ∉ A := fun h => hc' (hA' h)
      have h1 : insert c l.toFinset \ insert c A = l.toFinset \ A := by
        ext i
        simp only [mem_sdiff, mem_insert, not_or]
        constructor
        · rintro ⟨h | h, h', h''⟩
          · exact absurd h h'
          · exact ⟨h, h''⟩
        · rintro ⟨h, h'⟩
          exact ⟨Or.inr h, fun h0 => hc' (h0 ▸ h), h'⟩
      have h2 : (c :: l).filter (fun i => i ∈ insert c A) = c :: l.filter (fun i => i ∈ A) := by
        rw [List.filter_cons_of_pos (by simp)]
        congr 1
        refine List.filter_congr fun i hi => ?_
        have : i ≠ c := fun h => hc (h ▸ hi)
        simp [this]
      rw [prod_insert hcA, h1, h2]; ring
    · refine sum_congr rfl fun A hA => ?_
      have hA' := mem_powerset.1 hA
      have hcA : c ∉ A := fun h => hc' (hA' h)
      rw [insert_sdiff_of_notMem _ hcA, prod_insert (fun h => hc' (mem_sdiff.1 h).1),
        List.filter_cons_of_neg (by simpa using hcA)]
      ring

lemma toFinset_order (σ : Order n) : ((List.finRange n).map σ).toFinset = univ := by
  ext i
  simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, mem_univ, iff_true]
  exact ⟨σ.symm i, by simp⟩

lemma sum_chance (p : Fin n → ℝ) (σ : Order n) (G : List (Fin n) → ℝ) :
    ∑ A : Finset (Fin n), chance p A * G (tour σ A) = mean p ((List.finRange n).map σ) G := by
  have h := sum_eq_mean p ((List.finRange n).map σ)
    ((List.nodup_finRange n).map σ.injective) G
  rw [toFinset_order, powerset_univ] at h
  exact h

lemma mean_add_const (p : Fin n → ℝ) (l : List (Fin n)) (a : ℝ) (G : List (Fin n) → ℝ) :
    mean p l (fun r => a + G r) = a + mean p l G := by
  induction l generalizing G with
  | nil => rfl
  | cons c l ih => simp only [mean, ih]; ring

lemma mean_waiting (x p : Fin n → ℝ) (l : List (Fin n)) (z t : ℝ) :
    mean p l (waiting x z t) = v x p l z + t * W p l := by
  induction l generalizing z t with
  | nil => simp [mean, waiting]
  | cons c l ih =>
    have h : (fun r => waiting x z t (c :: r))
        = fun r => (t + |x c - z|) + waiting x (x c) (t + |x c - z|) r := rfl
    rw [mean, h, mean_add_const, ih, ih, v_cons, W_cons, abs_sub_comm z (x c)]; ring

/-- The expected cost of the definition, computed from the back. -/
theorem expectedCost_eq (x p : Fin n → ℝ) (σ : Order n) :
    expectedCost x p σ = v x p ((List.finRange n).map σ) 0 := by
  unfold expectedCost
  rw [sum_chance p σ (waiting x 0 0), mean_waiting]; ring

lemma mean_one (p : Fin n → ℝ) (l : List (Fin n)) : mean p l (fun _ => 1) = 1 := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [mean, ih]; ring

lemma mean_mem (p : Fin n → ℝ) (i : Fin n) (l : List (Fin n)) (hl : l.Nodup) :
    mean p l (fun r => if i ∈ r then 1 else 0) = if i ∈ l then p i else 0 := by
  induction l with
  | nil => simp [mean]
  | cons c l ih =>
    obtain ⟨hc, hl'⟩ := List.nodup_cons.1 hl
    simp only [mean, ih hl']
    by_cases h : i = c
    · subst h
      simp only [List.mem_cons, true_or, ite_true, mean_one, hc, ite_false]; ring
    · simp only [List.mem_cons, h, false_or, ih hl']; ring

theorem chance_is_probability : ChanceIsProbability := by
  intro n p hp
  refine ⟨fun A => ?_, ?_, fun i => ?_⟩
  · exact mul_nonneg (prod_nonneg fun i _ => (hp i).1)
      (prod_nonneg fun i _ => by linarith [(hp i).2])
  · have h := sum_chance p (Equiv.refl _) (fun _ => 1)
    rw [mean_one] at h
    simpa using h
  · have h := sum_chance p (Equiv.refl _) (fun r => if i ∈ r then 1 else 0)
    rw [mean_mem p i _ ((List.nodup_finRange n).map (Equiv.refl _).injective)] at h
    simp only [tour, List.mem_filter, List.mem_map, List.mem_finRange, Equiv.refl_apply, true_and,
      exists_eq, decide_eq_true_eq, mul_ite, mul_one, mul_zero, ite_true] at h
    rw [sum_filter]; exact h

end Repairman
