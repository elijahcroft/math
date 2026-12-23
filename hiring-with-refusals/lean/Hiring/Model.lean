import Hiring.Statement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# `chance` is the probability of a win in the model with independent refusals
-/

namespace Hiring

open Finset

variable {n : ℕ}

theorem weight_sum (q : Fin n → ℝ) : ∑ d : Fin n → Bool, weight q d = 1 := by
  have h := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) (fun i b => if b = true then q i else 1 - q i)
  rw [Fintype.piFinset_univ] at h
  unfold weight
  rw [← h]
  exact prod_eq_one fun i _ => by simp

/-- change the mind of person `i` -/
def flip (i : Fin n) (d : Fin n → Bool) : Fin n → Bool := Function.update d i (!d i)

lemma flip_flip (i : Fin n) : Function.Involutive (flip i) := by
  intro d; unfold flip; simp

lemma weight_flip (q : Fin n → ℝ) (i : Fin n) (d : Fin n → Bool) (hd : d i = false) :
    (1 - q i) * weight q (flip i d) = q i * weight q d := by
  unfold weight
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i)]
  have : ∏ j ∈ univ.erase i, (if flip i d j = true then q j else 1 - q j)
      = ∏ j ∈ univ.erase i, (if d j = true then q j else 1 - q j) :=
    prod_congr rfl fun j hj => by
      have : flip i d j = d j := by unfold flip; exact Function.update_of_ne (ne_of_mem_erase hj) _ _
      rw [this]
  rw [this]
  have h2 : flip i d i = true := by unfold flip; simp [hd]
  simp only [h2, hd]
  simp
  ring

/-- Person `i` refuses with probability `q i`, independently of everything that does not depend on
his or her decision. -/
lemma refuse (q : Fin n → ℝ) (i : Fin n) (F : (Fin n → Bool) → ℝ) (hF : ∀ d, F (flip i d) = F d) (c : ℝ) :
    ∑ d : Fin n → Bool, weight q d * (if d i = true then F d else c)
      = q i * ∑ d : Fin n → Bool, weight q d * F d + (1 - q i) * c := by
  have key : ∀ G : (Fin n → Bool) → ℝ, (∀ d, G (flip i d) = G d) →
      ∑ d : Fin n → Bool, weight q d * (if d i = true then G d else 0)
        = q i * ∑ d : Fin n → Bool, weight q d * G d := by
    intro G hG
    have h1 : (1 - q i) * ∑ d : Fin n → Bool, weight q d * (if d i = true then G d else 0)
        = q i * ∑ d : Fin n → Bool, weight q d * (if d i = true then 0 else G d) := by
      rw [mul_sum, mul_sum, ← Equiv.sum_comp (flip_flip i).toPerm]
      refine sum_congr rfl fun d _ => ?_
      simp only [Function.Involutive.coe_toPerm, hG]
      have hh : flip i d i = !d i := by unfold flip; simp
      rw [hh]
      cases hd : d i
      · simp only [Bool.not_false, ite_true]
        rw [← mul_assoc, weight_flip q i d hd]; simp [mul_assoc]
      · simp
    have h2 : ∑ d : Fin n → Bool, weight q d * G d
        = ∑ d : Fin n → Bool, weight q d * (if d i = true then G d else 0)
          + ∑ d : Fin n → Bool, weight q d * (if d i = true then 0 else G d) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    rw [h2, mul_add, ← h1]; ring
  have e : ∀ d : Fin n → Bool, weight q d * (if d i = true then F d else c)
      = weight q d * (if d i = true then F d else 0)
        + (weight q d * c - weight q d * (if d i = true then c else 0)) := fun d => by
    split_ifs <;> ring
  simp only [e]
  rw [sum_add_distrib, sum_sub_distrib, key F hF, key (fun _ => c) fun _ => rfl, ← sum_mul, weight_sum]
  ring

lemma wins_flip (π : Policy) (σ : Order n) (i : Fin n) (d : Fin n → Bool) :
    ∀ (later : List (Fin n)) (h : Notes), (∀ t ∈ later, σ t ≠ i) →
      wins π σ (flip i d) later h = wins π σ d later h
  | [], _, _ => rfl
  | t :: later, h, ht => by
      have h1 : flip i d (σ t) = d (σ t) := by
        unfold flip; exact Function.update_of_ne (ht t (by simp)) _ _
      have h2 := fun h => wins_flip π σ i d later h fun s hs => ht s (by simp [hs])
      simp only [wins, h1, h2]

lemma chance_eq (q : Fin n → ℝ) (π : Policy) (σ : Order n) :
    ∀ (later : List (Fin n)) (h : Notes), later.Nodup →
      chance q π σ later h = ∑ d : Fin n → Bool, weight q d * (if wins π σ d later h = true then 1 else 0)
  | [], _, _ => by simp [chance, wins]
  | t :: later, h, hn => by
      rw [List.nodup_cons] at hn
      have ih := fun h => chance_eq q π σ later h hn.2
      by_cases hp : π h (relRank σ t) = true
      · have hF := refuse q (σ t)
          (fun d => if wins π σ d later (h ++ [(relRank σ t, true)]) = true then (1 : ℝ) else 0)
          (fun d => by
            rw [wins_flip π σ (σ t) d later _ fun s hs he => hn.1 (σ.injective he ▸ hs)])
          (if (σ t : ℕ) = 0 then 1 else 0)
        simp only [chance, wins, hp, ite_true, ih]
        rw [add_comm, ← hF]
        refine sum_congr rfl fun d _ => ?_
        by_cases hd : d (σ t) = true <;> simp [hd]
      · simp only [chance, wins, ih]
        simp [hp]

theorem success_is_probability : SuccessIsProbability := by
  intro n q π
  refine ⟨?_, weight_sum q⟩
  unfold success
  rw [sum_div]
  refine sum_congr rfl fun σ _ => ?_
  rw [chance_eq q π σ _ _ (List.nodup_finRange n), sum_div]
  refine sum_congr rfl fun d _ => ?_
  ring

end Hiring
