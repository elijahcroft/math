import Search.Criterion

/-! # Theorem E: a forward biased distribution for which turning early is strictly better -/

namespace Search

open Finset

lemma example_F_right (x : ℝ) : exampleHiding.F .right x = (if 1 / 2 ≤ x then 11 / 20 else 0) + if 1 ≤ x then 7 / 60 else 0 := by
  simp [Hiding.F, exampleHiding, Fin.sum_univ_four]

lemma example_F_left (x : ℝ) : exampleHiding.F .left x = (if 9 / 20 ≤ x then 3 / 10 else 0) + if 1 ≤ x then 1 / 30 else 0 := by
  simp [Hiding.F, exampleHiding, Fin.sum_univ_four]

lemma example_p_right : exampleHiding.p .right = 2 / 3 := by
  simp [Hiding.p, exampleHiding, Fin.sum_univ_four]; norm_num

lemma example_p_left : exampleHiding.p .left = 1 / 3 := by
  simp [Hiding.p, exampleHiding, Fin.sum_univ_four]; norm_num

lemma example_bound_right (x : ℝ) : bound exampleHiding .right x = (x + 1 / 3) / (x + 1) := by
  rw [bound, example_p_right]
  simp only [exampleHiding]
  rw [max_eq_left (by norm_num)]
  congr 1 <;> ring

lemma example_bound_left (x : ℝ) : bound exampleHiding .left x = x / (x + 1) := by
  rw [bound, example_p_left]
  simp only [exampleHiding]
  rw [max_eq_right (by norm_num)]
  congr 1 <;> ring

lemma example_strict (j : Ray) (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    exampleHiding.F j x < bound exampleHiding j x := by
  have h2 : ¬ 1 ≤ x := not_le.2 h1
  cases j
  · rw [example_F_right, example_bound_right, lt_div_iff₀ (by linarith)]
    simp only [h2, ite_false]
    split_ifs with g <;> linarith
  · rw [example_F_left, example_bound_left, lt_div_iff₀ (by linarith)]
    simp only [h2, ite_false]
    split_ifs with g <;> linarith

lemma example_forwardBiased : ForwardBiased exampleHiding := by
  intro j x h0 h1
  have h1 : x ≤ 1 := h1
  rcases h0.lt_or_eq with g0 | g0
  · rcases h1.lt_or_eq with g1 | g1
    · exact (example_strict j x g0 g1).le
    · subst g1
      cases j
      · rw [example_F_right, example_bound_right]; norm_num
      · rw [example_F_left, example_bound_left]; norm_num
  · subst g0
    rw [F_zero]
    cases j
    · rw [example_bound_right]; norm_num
    · rw [example_bound_left]; norm_num

lemma example_isSearch : IsSearch exampleHiding exampleSearch := by
  constructor
  · intro l hl
    simp only [exampleSearch, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> norm_num
  · intro i _
    fin_cases i
    · exact ⟨(.right, 1 / 2), by simp [exampleSearch], rfl, le_rfl⟩
    · exact ⟨(.right, 1), by simp [exampleSearch], rfl, le_rfl⟩
    · exact ⟨(.left, 9 / 20), by simp [exampleSearch], rfl, le_rfl⟩
    · exact ⟨(.left, 1), by simp [exampleSearch], rfl, le_rfl⟩

/-- The expected time of the better search. -/
theorem example_time : meanTime exampleHiding exampleSearch = 727 / 600 := by
  norm_num [meanTime, exampleHiding, exampleSearch, firstTime, Fin.sum_univ_four]

/-- Right ray first, then the left ray: `92/75 = 736/600`. -/
theorem example_time_right : meanTime exampleHiding (finishFirst exampleHiding .right) = 92 / 75 := by
  norm_num [meanTime, exampleHiding, finishFirst, Ray.other, firstTime, Fin.sum_univ_four]

/-- Left ray first, then the right ray. -/
theorem example_time_left : meanTime exampleHiding (finishFirst exampleHiding .left) = 142 / 75 := by
  norm_num [meanTime, exampleHiding, finishFirst, Ray.other, firstTime, Fin.sum_univ_four]

theorem theorem_E : TheoremE := by
  have hlt : ∀ j, meanTime exampleHiding exampleSearch < meanTime exampleHiding (finishFirst exampleHiding j) := by
    intro j
    cases j
    · rw [example_time, example_time_right]; norm_num
    · rw [example_time, example_time_left]; norm_num
  refine ⟨example_forwardBiased, fun j x h0 h1 => example_strict j x h0 h1, example_isSearch, hlt, ?_⟩
  rintro ⟨j, -, hj⟩
  exact absurd (hj _ example_isSearch) (not_le.2 (hlt j))

end Search
