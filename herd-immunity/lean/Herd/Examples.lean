import Herd.Checks
import Mathlib.Analysis.Real.Sqrt

/-!
# Examples with numbers

Households of two, everyone is infectious for exactly one time unit, and the local rate is `log 2`, so
an infected member contacts the other with probability 1/2.
-/

namespace Herd.Examples
open Finset Herd

/-- `T = 1` always. -/
noncomputable def one : PeriodLaw where
  values := {1}
  prob _ := 1
  value_nonneg := by simp
  prob_nonneg := by simp
  prob_sum := by simp
  not_always_zero := ⟨1, by simp⟩

/-- `T = 0` with probability 1/3, `T = 5` with probability 2/3: another law allowed by the theorem. -/
noncomputable def two : PeriodLaw where
  values := {0, 5}
  prob t := if t = 0 then 1 / 3 else 2 / 3
  value_nonneg := by simp
  prob_nonneg t _ := by split_ifs <;> norm_num
  prob_sum := by rw [Finset.sum_pair (by norm_num)]; norm_num
  not_always_zero := ⟨5, by simp, by norm_num, by norm_num⟩

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem one_avg (f : ℝ → ℝ) : one.avg f = f 1 := by simp [PeriodLaw.avg, one]

theorem one_mean : one.mean = 1 := one_avg _

theorem contact_half : contactProb (Real.log 2) 1 (0 : Fin 2) 1 = 1 / 2 := by
  have : Real.exp (-(Real.log 2 * 1)) = 1 / 2 := by
    rw [mul_one, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  simp only [contactProb, this]; norm_num

theorem one_phi (k : ℕ) : phi (one.toGeneral.moment log2_pos) k = (1 / 2) ^ k := by
  rw [phi_eq, one_avg, show -((k : ℝ) * Real.log 2 * 1) = k * (-Real.log 2) by ring, Real.exp_natCast_mul,
    Real.exp_neg, Real.exp_log (by norm_num), one_div]

theorem rep1 : Rep one.avg (Real.log 2) (one.toGeneral.moment log2_pos) := one.toGeneral.rep log2_pos

theorem mom1 : Mom (one.toGeneral.moment log2_pos) := one.toGeneral.mom log2_pos

theorem mu_zero : mu one.avg (Real.log 2) 0 = 0 := by simp [mu]

/-- One member alone: outbreak size 1. -/
theorem mu_one : mu one.avg (Real.log 2) 1 = 1 := by
  have h1 := beta_rec mom1 1
  have h2 := mu_beta rep1 mom1 1
  simp [Finset.sum_range_succ, beta_zero mom1, one_phi] at h1 h2
  rw [h2, h1]

/-- Two members: mean outbreak size 3/2. -/
theorem mu_two : mu one.avg (Real.log 2) 2 = 3 / 2 := by
  have h1 := beta_rec mom1 1
  have h2 := beta_rec mom1 2
  have h3 := mu_beta rep1 mom1 2
  simp [Finset.sum_range_succ, beta_zero mom1, one_phi] at h1 h2 h3
  rw [h1] at h2 h3
  linarith

/-- Each member escapes from outside with probability 1/2: nobody, one, both infected with
probabilities 1/4, 1/4, 1/2. -/
theorem PD_values : PD one.avg (Real.log 2) 2 (1 / 2) 0 = 1 / 4 ∧
    PD one.avg (Real.log 2) 2 (1 / 2) 1 = 1 / 4 ∧ PD one.avg (Real.log 2) 2 (1 / 2) 2 = 1 / 2 := by
  have h2 := triangular rep1 mom1 2 2 (1 / 2)
  have h1 := triangular rep1 mom1 2 1 (1 / 2)
  have h0 := PD_total one log2_pos 2 (1 / 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_phi] at h0 h1 h2
  norm_num [Nat.choose] at h0 h1 h2
  norm_num
  refine ⟨h2, ?_, ?_⟩ <;> linarith

/-- The fraction infected is 5/8. -/
theorem fraction_value : fractionInfected one.avg (Real.log 2) 2 (1 / 2) = 5 / 8 := by
  obtain ⟨h0, h1, h2⟩ := PD_values
  simp only [fractionInfected, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2]
  norm_num

/-- The left side of the core inequality is 7/128 here. -/
theorem core_value : ∑ v ∈ range (2 + 1), (1 - v / (2 : ℕ) : ℝ) *
    (PD one.avg (Real.log 2) 2 (1 / 2) v -
      PU 2 (fractionInfected one.avg (Real.log 2) 2 (1 / 2)) v) * mu one.avg (Real.log 2) (2 - v) = 7 / 128 := by
  obtain ⟨h0, h1, h2⟩ := PD_values
  simp only [fraction_value, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, PU, Nat.sub_self,
    mu_zero, mu_one, mu_two, Nat.sub_zero, show 2 - 1 = 1 from rfl]
  norm_num [Nat.choose]

/-! With the global rate 2 we have `R_* = 3`, `h_C = 2 - √2 = 0.5857...` and `h̃_D = 5/8 = 0.625`. -/

theorem Rstar_value : Rstar one.avg (Real.log 2) (2 * one.mean) 2 = 3 := by
  rw [Rstar, mu_two, one_mean]; norm_num

theorem vaccine_value : IsVaccineLevel one.avg (Real.log 2) (2 * one.mean) 2 (2 - √2) := by
  have h1 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  simp only [RU, Finset.sum_range_succ, Finset.sum_range_zero, PU, Nat.sub_self, one_mean,
    mu_zero, mu_one, mu_two, Nat.sub_zero, show 2 - 1 = 1 from rfl]
  norm_num [Nat.choose]
  nlinarith

theorem disease_value : IsDiseaseLevel one.avg (Real.log 2) (2 * one.mean) 2 (5 / 8) := by
  have hlow : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at this ⊢; linarith
  have hhigh : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have he : escape (2 * one.mean) (4 / 5 * Real.log 2) (5 / 8) = 1 / 2 := by
    rw [escape, one_mean, show -(4 / 5 * Real.log 2 * (2 * 1) * (5 / 8)) = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log (by norm_num), one_div]
  refine ⟨4 / 5 * Real.log 2, ?_, by linarith, ⟨by norm_num, by norm_num, ?_⟩, ?_⟩
  · rw [Rstar_value]; linarith
  · rw [he, fraction_value]
  · obtain ⟨h0, h1, h2⟩ := PD_values
    rw [he]
    simp only [RDI, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, Nat.sub_self, one_mean,
      mu_zero, mu_one, mu_two, Nat.sub_zero, show 2 - 1 = 1 from rfl]
    norm_num

/-- The theorem applied to this example. -/
example : (5 / 8 : ℝ) > 2 - √2 :=
  (conjecture_4_12 one (Real.log 2) 2 2 log2_pos (by norm_num) le_rfl (by rw [Rstar_value]; norm_num)).2.2
    _ _ vaccine_value disease_value

end Herd.Examples
