import Priority.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Field
import Mathlib.Tactic.LinearCombination

/-!
# The second theorem: one class of jobs, price `P x ^ α`
-/

namespace Priority

open Filter Topology

/-- The derivative of `t ^ α` at `t = 1` is `α`. -/
theorem hasDerivAt_rpow_one (α : ℝ) : HasDerivAt (fun t : ℝ => t ^ α) α 1 := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (Real.log t * α)) (Real.exp (Real.log 1 * α) * ((1 : ℝ)⁻¹ * α)) 1 :=
    ((Real.hasDerivAt_log one_ne_zero).mul_const α).exp
  have h2 : Real.exp (Real.log 1 * α) * ((1 : ℝ)⁻¹ * α) = α := by simp
  rw [h2] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht using Real.rpow_def_of_pos ht α

/-- The threshold case is the weighted inequality between the arithmetic and the geometric mean. -/
theorem threshold_case {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    t * (1 + κ) / (κ + t) ≤ t ^ (κ / (1 + κ)) := by
  have h1 : (0 : ℝ) < 1 + κ := by linarith
  have h2 := Real.geom_mean_le_arith_mean2_weighted (w₁ := κ / (1 + κ)) (w₂ := 1 / (1 + κ)) (p₁ := 1) (p₂ := t)
    (by positivity) (by positivity) zero_le_one ht.le (by field_simp; ring)
  rw [Real.one_rpow, one_mul] at h2
  have h3 : t ^ (κ / (1 + κ)) * t ^ (1 / (1 + κ)) = t := by
    rw [← Real.rpow_add ht]
    have : κ / (1 + κ) + 1 / (1 + κ) = 1 := by field_simp; ring
    rw [this, Real.rpow_one]
  have h4 : 0 < t ^ (κ / (1 + κ)) := Real.rpow_pos_of_pos ht _
  have h5 : κ / (1 + κ) * 1 + 1 / (1 + κ) * t = (κ + t) / (1 + κ) := by ring
  rw [h5] at h2
  have h6 := mul_le_mul_of_nonneg_left h2 h4.le
  rw [h3, mul_div_assoc', le_div_iff₀ h1] at h6
  rw [div_le_iff₀ (by linarith)]
  exact h6

theorem price_bound {κ α t : ℝ} (hκ : 0 < κ) (hα : κ / (1 + κ) ≤ α) (ht : 0 < t) :
    α * ((1 + κ) * (t - 1) / (κ + t)) ≤ t ^ α - 1 := by
  have h1 : (0 : ℝ) < 1 + κ := by linarith
  have h0 : 0 < κ / (1 + κ) := by positivity
  set α₀ := κ / (1 + κ) with hα₀
  have hx : 0 < t ^ α₀ := Real.rpow_pos_of_pos ht _
  have h2 := one_add_mul_self_le_rpow_one_add (s := t ^ α₀ - 1) (by linarith) (p := α / α₀) ((one_le_div h0).2 hα)
  have h3 : (1 + (t ^ α₀ - 1)) ^ (α / α₀) = t ^ α := by
    rw [add_sub_cancel, ← Real.rpow_mul ht.le, mul_div_cancel₀ _ h0.ne']
  rw [h3] at h2
  have h4 := threshold_case hκ ht
  have h5 : t * (1 + κ) / (κ + t) - 1 = α₀ * ((1 + κ) * (t - 1) / (κ + t)) := by
    have : κ + t ≠ 0 := by positivity
    rw [hα₀]; field_simp; ring
  have h6 : α₀ * ((1 + κ) * (t - 1) / (κ + t)) ≤ t ^ α₀ - 1 := by rw [← h5]; linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (div_pos (h0.trans_le hα) h0).le
  have h8 : α / α₀ * (α₀ * ((1 + κ) * (t - 1) / (κ + t))) = α * ((1 + κ) * (t - 1) / (κ + t)) := by
    rw [← mul_assoc, div_mul_cancel₀ _ h0.ne']
  rw [h8] at h7
  linarith

theorem V_sub {ρ t : ℝ} (hρ : ρ < 1) (ht : 0 ≤ t) :
    V ρ 1 - V ρ t = ρ * (t - 1) / ((1 - ρ) * (1 - ρ + t)) := by
  have h1 : 1 - ρ ≠ 0 := by linarith
  have h2 : 1 - ρ + t ≠ 0 := by linarith
  have h3 : 1 - ρ + 1 ≠ 0 := by linarith
  unfold V
  field_simp
  ring

theorem one_class_sufficient {ρ c P α : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (hc : 0 < c) (hP : 0 < P)
    (hα : (1 - ρ) / (2 - ρ) ≤ α) : ∃ w, IsSymmetricEquilibrium ρ c P α w := by
  have hκ : 0 < 1 - ρ := by linarith
  have h2 : 0 < 2 - ρ := by linarith
  have hα0 : 0 < α := (div_pos hκ h2).trans_le hα
  set K := c * ρ / (α * (1 - ρ) * (2 - ρ)) with hK
  have hK0 : 0 < K := by positivity
  have hw : 0 < (K / P) ^ (1 / α) := Real.rpow_pos_of_pos (div_pos hK0 hP) _
  refine ⟨(K / P) ^ (1 / α), hw, fun x hx => ?_⟩
  set w := (K / P) ^ (1 / α) with hwd
  have hwα : P * w ^ α = K := by
    rw [hwd, ← Real.rpow_mul (div_pos hK0 hP).le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    field_simp
  have ht : 0 < x / w := div_pos hx hw
  have hxα : P * x ^ α = K * (x / w) ^ α := by
    rw [← hwα, mul_assoc, ← Real.mul_rpow hw.le ht.le, mul_div_cancel₀ _ hw.ne']
  rw [div_self hw.ne', hwα, hxα]
  generalize x / w = t at ht
  have e : (1 + (1 - ρ)) = 2 - ρ := by ring
  have h3 := price_bound (κ := 1 - ρ) (α := α) hκ (by rw [e]; exact hα) ht
  have h4 := mul_le_mul_of_nonneg_left h3 hK0.le
  have h5 := V_sub hρ ht.le
  have h6 : K * (α * ((1 + (1 - ρ)) * (t - 1) / (1 - ρ + t))) = c * (V ρ 1 - V ρ t) := by
    have : 1 - ρ + t ≠ 0 := by positivity
    rw [h5, hK, e]; field_simp
  rw [h6] at h4
  linarith

theorem one_class_necessary {ρ c P α : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (hc : 0 < c) (hP : 0 < P) {w : ℝ}
    (h : IsSymmetricEquilibrium ρ c P α w) : (1 - ρ) / (2 - ρ) ≤ α := by
  obtain ⟨hw, h⟩ := h
  have hκ : 0 < 1 - ρ := by linarith
  have h2 : 0 < 2 - ρ := by linarith
  set K := P * w ^ α with hK
  have hK0 : 0 < K := mul_pos hP (Real.rpow_pos_of_pos hw _)
  have hmain : ∀ t, 0 < t → c * V ρ 1 + K ≤ c * V ρ t + K * t ^ α := by
    intro t ht
    have h1 := h (w * t) (mul_pos hw ht)
    rw [div_self hw.ne', mul_div_cancel_left₀ _ hw.ne', Real.mul_rpow hw.le ht.le, ← mul_assoc] at h1
    exact h1
  have hVd : HasDerivAt (V ρ) (-(ρ / ((1 - ρ) * (2 - ρ)))) 1 := by
    have d1 : HasDerivAt (fun t : ℝ => t * (1 - ρ) + 1) (1 * (1 - ρ)) 1 :=
      ((hasDerivAt_id (1 : ℝ)).mul_const (1 - ρ)).add_const 1
    have d2 : HasDerivAt (fun t : ℝ => (1 - ρ) * (1 - ρ + t)) ((1 - ρ) * 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).const_add (1 - ρ)).const_mul (1 - ρ)
    have h3 : 1 - ρ + 1 ≠ 0 := by linarith
    have d3 := d1.div d2 (mul_ne_zero hκ.ne' h3)
    refine d3.congr_deriv ?_
    have h4 : 2 - ρ = 1 - ρ + 1 := by ring
    rw [h4]
    field_simp
    ring
  have hfoc : K * α = c * (ρ / ((1 - ρ) * (2 - ρ))) := by
    have hmin : IsLocalMin (fun t => c * V ρ t + K * t ^ α) 1 := by
      filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
      rw [Real.one_rpow, mul_one]; exact hmain t ht
    have h3 := hmin.hasDerivAt_eq_zero ((hVd.const_mul c).add ((hasDerivAt_rpow_one α).const_mul K))
    linarith
  have hρ' : 0 < c * (ρ / ((1 - ρ) * (2 - ρ))) := by positivity
  have hα0 : 0 < α := by
    rw [← hfoc] at hρ'
    exact (mul_pos_iff_of_pos_left hK0).1 hρ'
  have hK1 : c * V ρ 1 + K ≤ c * V ρ 0 := by
    have hcont : ContinuousAt (fun t : ℝ => c * V ρ t + K * t ^ α) 0 := by
      have c1 : ContinuousAt (V ρ) 0 := by
        have h3 : (1 - ρ) * (1 - ρ + 0) ≠ 0 := by rw [add_zero]; exact mul_ne_zero hκ.ne' hκ.ne'
        have c2 : Continuous fun t : ℝ => t * (1 - ρ) + 1 := (continuous_id.mul continuous_const).add continuous_const
        have c3 : Continuous fun t : ℝ => (1 - ρ) * (1 - ρ + t) :=
          continuous_const.mul (continuous_const.add continuous_id)
        exact ContinuousAt.div c2.continuousAt c3.continuousAt h3
      exact (continuousAt_const.mul c1).add
        (continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)))
    have h3 : Tendsto (fun t : ℝ => c * V ρ t + K * t ^ α) (𝓝[>] 0) (𝓝 (c * V ρ 0 + K * 0 ^ α)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hα0.ne', mul_zero, add_zero] at h3
    refine ge_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using hmain t ht
  have h5 := V_sub hρ le_rfl
  have h6 : V ρ 0 - V ρ 1 = ρ / (1 - ρ) ^ 2 := by
    have : V ρ 0 - V ρ 1 = -(V ρ 1 - V ρ 0) := by ring
    rw [this, h5, add_zero]; field_simp; ring
  have h7 : K ≤ c * (ρ / (1 - ρ) ^ 2) := by rw [← h6]; linarith
  have h8 := mul_le_mul_of_nonneg_right h7 hα0.le
  rw [hfoc] at h8
  have h9 : c * (ρ / ((1 - ρ) * (2 - ρ))) = c * (ρ / (1 - ρ) ^ 2) * ((1 - ρ) / (2 - ρ)) := by
    field_simp
  rw [h9] at h8
  exact le_of_mul_le_mul_left h8 (by positivity)

/-- **The second theorem.** -/
theorem one_class : OneClassTheorem := fun _ _ _ _ hρ0 hρ hc hP =>
  ⟨fun ⟨_, hw⟩ => one_class_necessary hρ0 hρ hc hP hw, one_class_sufficient hρ0 hρ hc hP⟩

end Priority
