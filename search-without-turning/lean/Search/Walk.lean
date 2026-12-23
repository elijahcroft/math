import Search.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # `firstTime` is the first time at which the walking searcher stands at the point -/

namespace Search

/-- If the legs have length `≥ 0` and one of them reaches the point `(j, d)`, `d > 0`, then `firstTime` is the smallest time
`t ≥ 0` at which the searcher is there. -/
theorem firstTime_isLeast {j : Ray} {d : ℝ} (hd : 0 < d) (legs : List Leg) (h0 : ∀ l ∈ legs, 0 ≤ l.2)
    (hv : ∃ l ∈ legs, l.1 = j ∧ d ≤ l.2) :
    IsLeast {t : ℝ | 0 ≤ t ∧ position legs t = (j, d)} (firstTime j d legs) := by
  induction legs with
  | nil => obtain ⟨l, hl, -⟩ := hv; simp at hl
  | cons l legs ih =>
    obtain ⟨k, x⟩ := l
    have hx : 0 ≤ x := h0 (k, x) (by simp)
    by_cases hc : k = j ∧ d ≤ x
    · simp only [firstTime, hc, and_self, ite_true]
      refine ⟨⟨hd.le, by simp [position, hc.2]⟩, ?_⟩
      rintro t ⟨ht, hp⟩
      simp only [position] at hp
      split_ifs at hp with h1 h2
      · exact (Prod.mk.inj hp).2.ge
      · linarith [(Prod.mk.inj hp).2]
      · linarith [hc.2]
    · have hv' : ∃ l ∈ legs, l.1 = j ∧ d ≤ l.2 := by
        obtain ⟨l, hl, h⟩ := hv
        rcases List.mem_cons.1 hl with rfl | hl
        · exact absurd h hc
        · exact ⟨l, hl, h⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := ih (fun l hl => h0 l (List.mem_cons_of_mem _ hl)) hv'
      simp only [firstTime, hc, ite_false]
      constructor
      · refine ⟨by linarith, ?_⟩
        have hpos : 0 < firstTime j d legs := by
          rcases h1.lt_or_eq with h | h
          · exact h
          · exfalso
            rw [← h] at h2
            clear ih h3 h hv' hv hc h1
            have key : ∀ L : List Leg, (∀ l ∈ L, 0 ≤ l.2) → (position L 0).2 = 0 := by
              intro L hL
              cases L with
              | nil => rfl
              | cons l L =>
                have : 0 ≤ l.2 := hL l (by simp)
                obtain ⟨k, x⟩ := l
                simp only at this
                simp [position, this]
            have := key legs fun l hl => h0 l (List.mem_cons_of_mem _ hl)
            rw [h2] at this
            simp only at this
            linarith
        have n1 : ¬ 2 * x + firstTime j d legs ≤ x := by linarith
        have n2 : ¬ 2 * x + firstTime j d legs ≤ 2 * x := by linarith
        simp only [position, n1, n2, ite_false]
        rw [add_sub_cancel_left]
        exact h2
      · rintro t ⟨ht, hp⟩
        simp only [position] at hp
        split_ifs at hp with g1 g2
        · obtain ⟨e1, e2⟩ := Prod.mk.inj hp
          exact absurd ⟨e1, by linarith⟩ hc
        · obtain ⟨e1, e2⟩ := Prod.mk.inj hp
          exact absurd ⟨e1, by linarith⟩ hc
        · have := h3 ⟨by linarith, hp⟩
          linarith

end Search
