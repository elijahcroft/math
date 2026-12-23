import Herd.Checks
import Mathlib.Tactic.NormNum

/-!
# Examples with numbers

Households of two; everyone is infectious for exactly one time unit. With the local rate `log m` an infected member
fails to contact the other with probability `1 / m`.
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

theorem one_avg (f : ℝ → ℝ) : one.avg f = f 1 := by simp [PeriodLaw.avg, one]

theorem one_mean : one.mean = 1 := one_avg _

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem log4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)

theorem log2_lt_log4 : Real.log 2 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)

theorem contact_half : contactProb (Real.log 2) 1 (0 : Fin 2) 1 = 1 / 2 := by
  have : Real.exp (-(Real.log 2 * 1)) = 1 / 2 := by
    rw [mul_one, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  simp only [contactProb, this]; norm_num

section
variable {m : ℝ} (hm : 0 < Real.log m) (hm0 : 0 < m)
include hm hm0

theorem one_phi (k : ℕ) : phi (one.toGeneral.moment hm) k = (1 / m) ^ k := by
  rw [phi_eq, one_avg, show -((k : ℝ) * Real.log m * 1) = k * (-Real.log m) by ring, Real.exp_natCast_mul,
    Real.exp_neg, Real.exp_log hm0, one_div]

/-- Each member escapes from outside with probability `p`: nobody is infected with probability `p²`, exactly one with
probability `2 p (1 - p) / m`. -/
theorem PD_two (p : ℝ) : PD one.avg (Real.log m) 2 p 0 = p ^ 2 ∧
    PD one.avg (Real.log m) 2 p 1 = 2 * p * (1 - p) / m ∧
    PD one.avg (Real.log m) 2 p 2 = 1 - p ^ 2 - 2 * p * (1 - p) / m := by
  have hr : Rep one.avg (Real.log m) (one.toGeneral.moment hm) := one.toGeneral.rep hm
  have h2 := triangular hr (one.toGeneral.mom hm) 2 2 p
  have h1 := triangular hr (one.toGeneral.mom hm) 2 1 p
  have h0 := PD_total one hm 2 p
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_phi hm hm0] at h0 h1 h2
  norm_num [Nat.choose] at h0 h1 h2
  have h3 : PD one.avg (Real.log m) 2 p 1 = 2 * p * (1 - p) / m := by
    rw [h2] at h1
    field_simp at h1 ⊢
    linarith
  refine ⟨h2, h3, ?_⟩
  rw [h2, h3] at h0
  linarith

theorem fraction_two (p : ℝ) : fractionInfected one.avg (Real.log m) 2 p = 1 - p ^ 2 - p * (1 - p) / m := by
  obtain ⟨h0, h1, h2⟩ := PD_two hm hm0 p
  simp only [fractionInfected, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2]
  push_cast
  ring

end

theorem mu_zero : mu one.avg (Real.log 2) 0 = 0 := by simp [mu]

/-- One member alone: outbreak size 1. -/
theorem mu_one : mu one.avg (Real.log 2) 1 = 1 := by
  have h1 := beta_rec (one.toGeneral.mom log2_pos) 1
  have h2 := mu_beta (one.toGeneral.rep log2_pos) (one.toGeneral.mom log2_pos) 1
  simp [Finset.sum_range_succ, beta_zero (one.toGeneral.mom log2_pos)] at h1 h2
  rw [h1] at h2
  exact h2

/-- Two members: mean outbreak size 3/2. -/
theorem mu_two : mu one.avg (Real.log 2) 2 = 3 / 2 := by
  have h1 := beta_rec (one.toGeneral.mom log2_pos) 1
  have h2 := beta_rec (one.toGeneral.mom log2_pos) 2
  have h3 := mu_beta (one.toGeneral.rep log2_pos) (one.toGeneral.mom log2_pos) 2
  simp [Finset.sum_range_succ, beta_zero (one.toGeneral.mom log2_pos), one_phi log2_pos] at h1 h2 h3
  rw [h1] at h2 h3
  have h4 : mu one.toGeneral.avg (Real.log 2) 2 = 3 / 2 := by linarith
  exact h4

/-! ### The core inequality with numbers

Local rate `log 2` and escape probability `1/5`, or local rate `log 4` and escape probability `4/15`: both epidemics
infect 22/25 = 88 % of the population. The threshold sums of the second epidemic are 7/50 and 7/45. -/

theorem same_fraction : fractionInfected one.avg (Real.log 2) 2 (1 / 5) = 22 / 25 ∧
    fractionInfected one.avg (Real.log 4) 2 (4 / 15) = 22 / 25 := by
  rw [fraction_two log2_pos (by norm_num), fraction_two log4_pos (by norm_num)]
  norm_num

theorem second_values :
    ∑ v ∈ range (2 + 1), (1 - v / (2 : ℕ) : ℝ) * PD one.avg (Real.log 2) 2 (1 / 5) v *
      mu one.avg (Real.log 2) (2 - v) = 7 / 50 ∧
    ∑ v ∈ range (2 + 1), (1 - v / (2 : ℕ) : ℝ) * PD one.avg (Real.log 4) 2 (4 / 15) v *
      mu one.avg (Real.log 2) (2 - v) = 7 / 45 := by
  obtain ⟨a0, a1, a2⟩ := PD_two log2_pos (by norm_num) (1 / 5)
  obtain ⟨b0, b1, b2⟩ := PD_two log4_pos (by norm_num) (4 / 15)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a0, a1, a2, b0, b1, b2, Nat.sub_self,
    mu_zero, mu_one, mu_two, Nat.sub_zero, show 2 - 1 = 1 from rfl]
  norm_num

/-- The core theorem applied to these numbers. -/
example : (7 / 50 : ℝ) < 7 / 45 := by
  have h := core_theorem one (Real.log 2) (Real.log 2) (Real.log 4) (1 / 5) (4 / 15) 2 log2_pos le_rfl log2_lt_log4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (same_fraction.1.trans same_fraction.2.symm)
  rwa [second_values.1, second_values.2] at h

/-! ### The levels with numbers

Local rate `log 2`, global rate 2. Then `R_* = 3` and `h̃_D = 5/8`. -/

theorem Rstar_value : Rstar one.avg (Real.log 2) (2 * one.mean) 2 = 3 := by
  rw [Rstar, mu_two, one_mean]; norm_num

theorem disease_value : IsDiseaseLevel one.avg (Real.log 2) (2 * one.mean) 2 (5 / 8) := by
  have hhigh : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have he : escape (2 * one.mean) (4 / 5 * Real.log 2) (5 / 8) = 1 / 2 := by
    rw [escape, one_mean, show -(4 / 5 * Real.log 2 * (2 * 1) * (5 / 8)) = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have := log2_pos
  refine ⟨4 / 5 * Real.log 2, by linarith, by linarith, ⟨by norm_num, by norm_num, ?_⟩, ?_⟩
  · rw [he, fraction_two log2_pos (by norm_num)]; norm_num
  · obtain ⟨h0, h1, h2⟩ := PD_two log2_pos (by norm_num) (1 / 2)
    rw [he]
    simp only [Rsecond, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, Nat.sub_self, one_mean,
      mu_zero, mu_one, mu_two, Nat.sub_zero, show 2 - 1 = 1 from rfl]
    norm_num

/-- The conjecture applied to this example: `ĥ_D` exists, and all its possible values are larger than `h̃_D = 5/8`. -/
theorem shifted_example : (∃ h, IsShiftedLevel one.avg 2 (Real.log 2) one.mean 2 h) ∧
    ∀ h, IsShiftedLevel one.avg 2 (Real.log 2) one.mean 2 h → 5 / 8 < h := by
  have h := conjecture_6_2 one (Real.log 2) 2 2 log2_pos (by norm_num) le_rfl (by rw [Rstar_value]; norm_num)
  exact ⟨h.2.1, fun h' h1 => h.2.2 _ _ disease_value h1⟩

end Herd.Examples
