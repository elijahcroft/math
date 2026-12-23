import Keep.Mean
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact

/-!
# The mean is the integral

For a continuous `f` on `[0,1]` with a primitive `Φ` the averages converge to `Φ 1 - Φ 0`, which is the
integral of `f` from 0 to 1 by the fundamental theorem of calculus.
-/

namespace Keep

open Finset Filter Topology

theorem mean_is_integral (f Φ : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hΦ : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Φ (f x) (Set.Icc 0 1) x) :
    Tendsto (average f) atTop (𝓝 (Φ 1 - Φ 0)) ∧ mean f = Φ 1 - Φ 0 := by
  suffices h : Tendsto (average f) atTop (𝓝 (Φ 1 - Φ 0)) from ⟨h, h.limUnder_eq⟩
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hu
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hN1 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNδ : 1 / (N : ℝ) < δ := by
    have h1 : (N₀ : ℝ) ≤ N := by exact_mod_cast (by omega : N₀ ≤ N)
    exact (div_lt_comm₀ hδ hN').1 (hN₀.trans_le h1)
  have step : ∀ k ∈ range N, |f (((k : ℝ) + 1) / N) / N - (Φ (((k : ℝ) + 1) / N) - Φ ((k : ℝ) / N))|
      ≤ ε / 2 / N := by
    intro k hk
    have g := (grid (mem_range.1 hk)).2
    have x0 : 0 ≤ (k : ℝ) / N := by positivity
    have hw : ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / N := by ring
    have hlt : (k : ℝ) / N < ((k : ℝ) + 1) / N := by
      have : (0 : ℝ) < 1 / N := by positivity
      linarith
    obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope Φ f hlt
      (fun x hx => ((hΦ x ⟨x0.trans hx.1, hx.2.trans g⟩).continuousWithinAt).mono
        (Set.Icc_subset_Icc x0 g))
      (fun x hx => (hΦ x ⟨x0.trans hx.1.le, hx.2.le.trans g⟩).hasDerivAt
        (Icc_mem_nhds (x0.trans_lt hx.1) (hx.2.trans_le g)))
    rw [hw] at hs
    have hs' : Φ (((k : ℝ) + 1) / N) - Φ ((k : ℝ) / N) = f c / N := by
      rw [hs]; field_simp
    have hclose := hd (((k : ℝ) + 1) / N) ⟨x0.trans hlt.le, g⟩ c ⟨x0.trans hc.1.le, hc.2.le.trans g⟩ (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hc.2])]
      linarith [hc.1])
    rw [Real.dist_eq] at hclose
    rw [hs', ← sub_div, abs_div, abs_of_pos hN']
    exact div_le_div_of_nonneg_right hclose.le hN'.le
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum step)
  rw [sum_sub_distrib, tele Φ hN1, ← sum_div, sum_const, card_range, nsmul_eq_mul] at hsum
  rw [Real.dist_eq]
  have : (N : ℝ) * (ε / 2 / N) = ε / 2 := by field_simp
  rw [this] at hsum
  exact lt_of_le_of_lt hsum (half_lt_self hε)

end Keep
