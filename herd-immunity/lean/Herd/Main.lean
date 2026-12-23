import Herd.General

/-!
# The theorems

`core_theorem`, `conjecture_4_12` and `kappa_theorem` prove the statements of `Herd/Statement.lean`.
-/

namespace Herd
open Finset

/-- A law with finitely many values, as in the statement file, has the properties listed in `GeneralLaw`. -/
noncomputable def PeriodLaw.toGeneral (T : PeriodLaw) : GeneralLaw where
  avg := T.avg
  avg_add f g _ _ := by simp only [PeriodLaw.avg, mul_add, Finset.sum_add_distrib]
  avg_mul c f _ := by
    simp only [PeriodLaw.avg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  avg_nonneg f _ h := Finset.sum_nonneg fun t ht => mul_nonneg (T.prob_nonneg t ht) (h t (T.value_nonneg t ht))
  avg_one := by simpa [PeriodLaw.avg] using T.prob_sum
  mean := T.mean
  mean_spec := by
    constructor
    · rintro _ ⟨M, rfl⟩
      exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (min_le_left _ _) (T.prob_nonneg t ht)
    · intro b hb
      obtain ⟨M, hM⟩ := exists_nat_ge (∑ t ∈ T.values, t)
      refine le_trans (le_of_eq ?_) (hb ⟨M, rfl⟩)
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only
      rw [min_eq_left ((Finset.single_le_sum (f := fun t => t) (fun t ht => T.value_nonneg t ht) ht).trans hM)]
  mean_pos := by
    obtain ⟨t, ht, h1, h2⟩ := T.not_always_zero
    exact Finset.sum_pos' (fun t ht => mul_nonneg (T.prob_nonneg t ht) (T.value_nonneg t ht))
      ⟨t, ht, mul_pos h2 h1⟩

theorem core_theorem : CoreStatement := fun T _ _ _ hl h0 h1 hn => T.toGeneral.core hl h0 h1 hn

theorem conjecture_4_12 : Conjecture_4_12 := fun T _ _ _ hl hG hn hR =>
  T.toGeneral.conjecture_4_12 hl hG hn hR

theorem kappa_theorem : KappaStatement := fun T _ _ _ hl hG hn hR => T.toGeneral.kappa hl hG hn hR

end Herd
