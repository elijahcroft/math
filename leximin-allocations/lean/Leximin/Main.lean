import Leximin.Sharp

/-! # The theorems: proofs of the statements in `Leximin/Statement.lean` -/

namespace Leximin
open Finset

/-- **Theorem.** With `D ≥ 1` the number of units of any allocation, leximin allocates in
expectation at least `(D + 1) / 2` units. -/
theorem half_plus_bound : HalfPlus := by
  intro N M _ _ _ _ S p hp A hA h1
  linarith [half_plus hp hA h1]

/-- **Conjecture 13 of Kurokawa, Procaccia and Shah is true.** -/
theorem conjecture_13 : Conjecture13 := by
  intro N M _ _ _ _ S _ p hp
  obtain ⟨A, hA, hmax⟩ := exists_mem_eq_sup (univ.filter S.IsAllocation)
    ⟨fun _ => none, by simpa using isAllocation_empty S⟩ S.units
  rw [Setting.maxUnits, hmax]
  by_cases h1 : 1 ≤ S.units A
  · linarith [half_plus hp (mem_filter.1 hA).2 h1]
  · have h0 : S.units A = 0 := by omega
    rw [h0]
    have : 0 ≤ S.expectedUnits p :=
      sum_nonneg fun B _ => mul_nonneg (hp.1.nonneg B) (Nat.cast_nonneg _)
    simpa using this

/-- Leximin-optimal lotteries exist. -/
theorem leximin_exists : LeximinExists := by
  intro N M _ _ _ _ S
  exact exists_isLeximin S

/-- All leximin-optimal lotteries agree in the utilities and in the expected number of units. -/
theorem leximin_unique : LeximinUnique := by
  intro N M _ _ _ _ S p q hp hq
  refine ⟨served_unique hp hq, ?_⟩
  rw [expectedUnits_eq, expectedUnits_eq]
  exact sum_congr rfl fun i _ => by rw [served_unique hp hq i]

/-- The bound `(D + 1) / 2` is best possible for every odd `D`. -/
theorem half_plus_sharp : HalfPlusSharp := by
  classical
  intro h ε hh hε
  obtain ⟨K, hK⟩ := exists_nat_gt (((h : ℝ) - 1) / ε)
  refine ⟨K, oneRoom h K hh, inferInstance, oneRoom_maxUnits hh, fun p hp => ?_⟩
  rw [oneRoom_expectedUnits hh hp, oneRoom_maxUnits hh, Nat.cast_sub (by omega)]
  have h1 : ((h : ℝ) - 1) / (K + 1) < ε := by
    rw [div_lt_iff₀ hε] at hK
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  push_cast
  linarith

/-- The factor 1/2 is best possible. -/
theorem factor_sharp : FactorSharp := by
  intro r hr
  obtain ⟨h, hh⟩ := exists_nat_gt (r / (2 * r - 1))
  have hr' : 0 < 2 * r - 1 := by linarith
  have h0 : (0 : ℝ) < h := lt_trans (by positivity) hh
  have h1 : 1 ≤ h := by exact_mod_cast h0
  rw [div_lt_iff₀ hr'] at hh
  obtain ⟨K, S, hdec, hmax, hS⟩ := half_plus_sharp h (r * (2 * h - 1) - h) h1 (by linarith)
  refine ⟨K, S, hdec, fun p hp => (hS p hp).trans_eq ?_⟩
  rw [hmax, Nat.cast_sub (by omega)]
  push_cast
  ring

end Leximin
