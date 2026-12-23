import Search.Statement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The formula `E[D] + 2 C`

`C` is the sum over the legs of (length of the leg) times (probability that the object is not yet found after the leg).
The state `u` says how far each ray has been explored.
-/

namespace Search

open Finset

variable {n : ℕ}

/-- The probability that the object is not found when ray `j` is explored up to `u j`. -/
noncomputable def unfound (h : Hiding n) (u : Ray → ℝ) : ℝ := ∑ i, if h.dist i ≤ u (h.ray i) then 0 else h.prob i

/-- What is explored after a leg `(k, x)`. -/
noncomputable def explore (u : Ray → ℝ) (k : Ray) (x : ℝ) : Ray → ℝ := fun j => if j = k then max (u j) x else u j

/-- `C`, starting from the state `u`. -/
noncomputable def cost (h : Hiding n) : (Ray → ℝ) → List Leg → ℝ
  | _, [] => 0
  | u, (k, x) :: legs => x * unfound h (explore u k x) + cost h (explore u k x) legs

/-- Every place of positive probability is explored already or visited by one of the legs. -/
def Covers (h : Hiding n) (u : Ray → ℝ) (legs : List Leg) : Prop :=
  ∀ i, 0 < h.prob i → h.dist i ≤ u (h.ray i) ∨ ∃ l ∈ legs, l.1 = h.ray i ∧ h.dist i ≤ l.2

lemma Covers.tail {h : Hiding n} {u : Ray → ℝ} {k : Ray} {x : ℝ} {legs : List Leg} (hc : Covers h u ((k, x) :: legs)) :
    Covers h (explore u k x) legs := by
  intro i hi
  rcases hc i hi with h1 | ⟨l, hl, h1, h2⟩
  · left
    unfold explore
    split_ifs
    · exact h1.trans (le_max_left _ _)
    · exact h1
  · rcases List.mem_cons.1 hl with rfl | hl
    · left
      simp only at h1 h2
      simp only [explore, h1, ite_true]
      exact h2.trans (le_max_right _ _)
    · exact .inr ⟨l, hl, h1, h2⟩

lemma delay_eq (h : Hiding n) (legs : List Leg) (u : Ray → ℝ) (hc : Covers h u legs) :
    ∑ i, (if h.dist i ≤ u (h.ray i) then 0 else h.prob i * (firstTime (h.ray i) (h.dist i) legs - h.dist i))
      = 2 * cost h u legs := by
  induction legs generalizing u with
  | nil =>
    simp only [cost, mul_zero]
    refine sum_eq_zero fun i _ => ?_
    split_ifs with h1
    · rfl
    · have : ¬ 0 < h.prob i := fun hi => by
        rcases hc i hi with h2 | ⟨l, hl, -⟩
        · exact h1 h2
        · simp at hl
      rw [le_antisymm (not_lt.1 this) (h.prob_nonneg i), zero_mul]
  | cons l legs ih =>
    obtain ⟨k, x⟩ := l
    have h1 := ih (explore u k x) hc.tail
    rw [cost, mul_add, ← h1, unfound, ← mul_assoc, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases g1 : h.dist i ≤ u (h.ray i)
    · have g2 : h.dist i ≤ explore u k x (h.ray i) := by
        unfold explore
        split_ifs
        · exact g1.trans (le_max_left _ _)
        · exact g1
      simp [g1, g2]
    · by_cases g3 : k = h.ray i ∧ h.dist i ≤ x
      · have g2 : h.dist i ≤ explore u k x (h.ray i) := by
          simp only [explore, g3.1, ite_true]
          exact g3.2.trans (le_max_right _ _)
        rw [ite_eq_right g1, ite_eq_left g2, ite_eq_left g2]
        simp [firstTime, g3]
      · have g2 : ¬ h.dist i ≤ explore u k x (h.ray i) := by
          unfold explore
          split_ifs with g4
          · intro g5
            rcases le_max_iff.1 g5 with g5 | g5
            · exact g1 g5
            · exact g3 ⟨g4.symm, g5⟩
          · exact g1
        simp only [g1, g2, firstTime, g3, ite_false]
        ring

lemma IsSearch.covers {h : Hiding n} {legs : List Leg} (hs : IsSearch h legs) : Covers h (fun _ => 0) legs :=
  fun i hi => .inr (hs.visits i hi)

/-- The expected time from the definition (walked distance) equals `E[D] + 2 C`. -/
theorem meanTime_eq {h : Hiding n} {legs : List Leg} (hs : IsSearch h legs) :
    meanTime h legs = ∑ i, h.prob i * h.dist i + 2 * cost h (fun _ => 0) legs := by
  rw [← delay_eq h legs _ hs.covers, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [ite_eq_right (not_le.2 (h.dist_pos i))]
  ring

/-! ## `F`, `p` and the probability that nothing is found -/

lemma ray_cases (j k : Ray) : k = j ∨ k = j.other := by cases j <;> cases k <;> simp [Ray.other]

lemma other_ne (j : Ray) : j.other ≠ j := by cases j <;> simp [Ray.other]

lemma other_other (j : Ray) : j.other.other = j := by cases j <;> rfl

lemma unfound_eq (h : Hiding n) (j : Ray) (u : Ray → ℝ) : unfound h u = 1 - h.F j (u j) - h.F j.other (u j.other) := by
  rw [← h.prob_sum, unfound, Hiding.F, Hiding.F, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases ray_cases j (h.ray i) with hj | hj
  · rw [hj]
    by_cases g : h.dist i ≤ u j <;> simp [g, (other_ne j).symm]
  · rw [hj]
    by_cases g : h.dist i ≤ u j.other <;> simp [g, other_ne j]

lemma unfound_nonneg (h : Hiding n) (u : Ray → ℝ) : 0 ≤ unfound h u :=
  sum_nonneg fun i _ => by split_ifs; exacts [le_rfl, h.prob_nonneg i]

lemma p_add (h : Hiding n) (j : Ray) : h.p j + h.p j.other = 1 := by
  rw [← h.prob_sum, Hiding.p, Hiding.p, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases ray_cases j (h.ray i) with hj | hj <;> simp [hj, other_ne j, (other_ne j).symm]

lemma F_nonneg (h : Hiding n) (j : Ray) (x : ℝ) : 0 ≤ h.F j x :=
  sum_nonneg fun i _ => by split_ifs; exacts [h.prob_nonneg i, le_rfl]

lemma F_le_p (h : Hiding n) (j : Ray) (x : ℝ) : h.F j x ≤ h.p j := by
  refine sum_le_sum fun i _ => ?_
  have := h.prob_nonneg i
  by_cases g1 : h.ray i = j <;> by_cases g2 : h.dist i ≤ x <;> simp [g1, g2, this]

lemma F_end (h : Hiding n) (j : Ray) {x : ℝ} (hx : h.len j ≤ x) : h.F j x = h.p j := by
  refine sum_congr rfl fun i _ => ?_
  by_cases g : h.ray i = j
  · have : h.dist i ≤ x := (g ▸ h.dist_le i).trans hx
    simp [g, this]
  · simp [g]

lemma F_zero (h : Hiding n) (j : Ray) : h.F j 0 = 0 :=
  sum_eq_zero fun i _ => ite_eq_right fun g => absurd g.2 (not_le.2 (h.dist_pos i))

end Search
