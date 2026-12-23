import Herd.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The level with increased contacts at home

* `shifted_exists`: a factor `κ` between 0 and 1 as in the definition of `ĥ_D` exists.
* `shifted_gt`: every such `ĥ_D` is larger than `h̃_D`.
-/

set_option linter.unusedSectionVars false

namespace Herd
open Finset Polynomial Topology Filter

theorem psi_strict {d : ℕ → ℝ} {n : ℕ} (h : IsLaw d n) {x y : ℝ} (hxy : x < y) : psi d n x < psi d n y :=
  h.sum_lt fun k hk => by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have := Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left hxy hk'))
    linarith

/-- Every fraction between 0 and 1 is infected at some pressure of infection from outside. -/
theorem psi_onto {d : ℕ → ℝ} {n : ℕ} (h : IsLaw d n) {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    ∃ x, 0 < x ∧ psi d n x = z := by
  have hx : 0 ≤ -Real.log (1 - z) := neg_nonneg.2 (Real.log_nonpos (by linarith) (by linarith))
  have e0 : psi d n 0 = 0 := by simp [psi]
  have e1 : z ≤ psi d n (-Real.log (1 - z)) := by
    have h2 : ∑ k ∈ range (n + 1), d k * z ≤ psi d n (-Real.log (1 - z)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp [h.zero]
      · refine mul_le_mul_of_nonneg_left ?_ (h.nonneg k)
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have h3 : Real.exp (-(k * -Real.log (1 - z))) ≤ Real.exp (Real.log (1 - z)) :=
          Real.exp_le_exp.2 (by nlinarith)
        rw [Real.exp_log (by linarith)] at h3
        linarith
    rwa [← Finset.sum_mul, h.sum, one_mul] at h2
  obtain ⟨x, hx1, hx2⟩ := intermediate_value_Icc hx psi_continuous.continuousOn
    (show z ∈ Set.Icc _ _ from ⟨by rw [e0]; exact h0.le, e1⟩)
  refine ⟨x, lt_of_le_of_ne hx1.1 ?_, hx2⟩
  rintro rfl
  rw [e0] at hx2
  linarith

/-- The local rate of the first epidemic with increased contacts at home. -/
theorem boost_mul {lamG lamL : ℝ} (hl : 0 < lamL) {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) :
    boost lamG lamL n κ * lamL = lamL + lamG / (n - 1) * (1 - κ) := by
  have h1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [boost]
  field_simp

namespace GeneralLaw
variable (T : GeneralLaw) {lamL lamG : ℝ} {n : ℕ}

theorem Rsecond_eq (lam Lam γ p : ℝ) : Rsecond T.avg γ lam Lam n p = Lam * T.sec lam n γ p := rfl

/-- For every `κ` in `[0, 1]` there is one escape probability that makes the second epidemic critical. -/
theorem critical_exists (hl : 0 < lamL) (hn : 2 ≤ n) {Lam : ℝ}
    (hR : 1 < Rstar T.avg lamL Lam n) {γ : ℝ} (hγ : lamL ≤ γ) :
    ∃ p, 0 < p ∧ p < 1 ∧ Lam * T.sec lamL n γ p = 1 := by
  obtain ⟨_, h2, h3⟩ := T.sec_props hl hγ (by omega : 1 ≤ n)
  have hc : ContinuousOn (fun p => Lam * T.sec lamL n γ p) (Set.Icc 0 1) :=
    continuousOn_const.mul (T.sec_continuousOn (γ := fun _ => γ) (p := fun p => p) continuousOn_const
      (fun _ _ => hl.trans_le hγ) continuousOn_id lamL n)
  have e0 : Lam * T.sec lamL n γ 0 = 0 := by rw [h2, mul_zero]
  have e1 : Lam * T.sec lamL n γ 1 = Rstar T.avg lamL Lam n := by rw [h3, Rstar]
  obtain ⟨p, hp, hp1⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc
    (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨by rw [e0]; exact zero_le_one, by rw [e1]; exact hR.le⟩)
  simp only at hp1
  refine ⟨p, lt_of_le_of_ne hp.1 ?_, lt_of_le_of_ne hp.2 ?_, hp1⟩
  · rintro rfl; rw [e0] at hp1; exact zero_ne_one hp1
  · rintro rfl; rw [e1] at hp1; linarith

theorem shifted_exists (hl : 0 < lamL) (hG : 0 < lamG) (hn : 2 ≤ n)
    (hR : 1 < Rstar T.avg lamL (lamG * T.mean) n) : ∃ h, IsShiftedLevel T.avg lamG lamL T.mean n h := by
  have hn1 : 1 ≤ n := by omega
  have hn' : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set Lam := lamG * T.mean with hLamdef
  have hLam : 0 < Lam := mul_pos hG T.mean_pos
  let γ : ℝ → ℝ := fun κ => boost lamG lamL n κ * lamL
  have hγ : ∀ κ ∈ Set.Icc (0 : ℝ) 1, lamL ≤ γ κ := fun κ hκ => by
    simp only [γ]
    rw [boost_mul hl hn]
    have := mul_nonneg (div_pos hG hn').le (sub_nonneg.2 hκ.2)
    linarith
  have hγ0 : ∀ κ ∈ Set.Icc (0 : ℝ) 1, 0 < γ κ := fun κ hκ => hl.trans_le (hγ κ hκ)
  have hγc : ContinuousOn γ (Set.Icc 0 1) := by
    have : γ = fun κ => lamL + lamG / (n - 1) * (1 - κ) := funext fun κ => boost_mul hl hn κ
    rw [this]
    exact (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  -- the critical escape probability `f κ`
  have hex : ∀ κ, ∃ p, κ ∈ Set.Icc (0 : ℝ) 1 → 0 < p ∧ p < 1 ∧ Lam * T.sec lamL n (γ κ) p = 1 := fun κ => by
    by_cases hκ : κ ∈ Set.Icc (0 : ℝ) 1
    · obtain ⟨p, hp⟩ := T.critical_exists hl hn hR (hγ κ hκ)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hκ⟩
  choose f hf using hex
  have hcrit : ∀ κ ∈ Set.Icc (0 : ℝ) 1, T.sec lamL n (γ κ) (f κ) = 1 / Lam := fun κ hκ => by
    rw [eq_div_iff hLam.ne', mul_comm]; exact (hf κ hκ).2.2
  have hsec : ∀ p, ContinuousOn (fun κ => T.sec lamL n (γ κ) p) (Set.Icc 0 1) := fun p =>
    T.sec_continuousOn hγc hγ0 (continuousOn_const (c := p)) lamL n
  have hfc : ContinuousOn f (Set.Icc 0 1) := by
    intro κ0 h0
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rcases lt_or_ge a 0 with ha0 | ha0
      · filter_upwards [self_mem_nhdsWithin] with κ hκ
        exact ha0.trans (hf κ hκ).1
      · have h1 := (T.sec_props hl (hγ κ0 h0) hn1).1 a (f κ0) ha0 ha (hf κ0 h0).2.1.le
        rw [hcrit κ0 h0] at h1
        filter_upwards [self_mem_nhdsWithin, (hsec a κ0 h0).eventually (gt_mem_nhds h1)] with κ hκ h2
        by_contra hcon
        push Not at hcon
        rcases hcon.eq_or_lt with h3 | h3
        · rw [← h3, hcrit κ hκ] at h2; exact lt_irrefl _ h2
        · have h4 := (T.sec_props hl (hγ κ hκ) hn1).1 (f κ) a (hf κ hκ).1.le h3 (ha.le.trans (hf κ0 h0).2.1.le)
          rw [hcrit κ hκ] at h4; exact lt_asymm h2 h4
    · rcases lt_or_ge 1 b with hb1 | hb1
      · filter_upwards [self_mem_nhdsWithin] with κ hκ
        exact (hf κ hκ).2.1.trans hb1
      · have h1 := (T.sec_props hl (hγ κ0 h0) hn1).1 (f κ0) b (hf κ0 h0).1.le hb hb1
        rw [hcrit κ0 h0] at h1
        filter_upwards [self_mem_nhdsWithin, (hsec b κ0 h0).eventually (lt_mem_nhds h1)] with κ hκ h2
        by_contra hcon
        push Not at hcon
        rcases hcon.eq_or_lt with h3 | h3
        · rw [h3, hcrit κ hκ] at h2; exact lt_irrefl _ h2
        · have h4 := (T.sec_props hl (hγ κ hκ) hn1).1 b (f κ) ((hf κ0 h0).1.le.trans hb.le) h3 (hf κ hκ).2.1.le
          rw [hcrit κ hκ] at h4; exact lt_asymm h2 h4
  -- the final size equation
  have hDc : ContinuousOn (fun κ => κ * Lam * fractionInfected T.avg (γ κ) n (f κ) + Real.log (f κ)) (Set.Icc 0 1) :=
    ((continuousOn_id.mul continuousOn_const).mul (T.fraction_continuousOn hγc hγ0 hfc n)).add
      (hfc.log fun κ hκ => (hf κ hκ).1.ne')
  have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hD0 : 0 * Lam * fractionInfected T.avg (γ 0) n (f 0) + Real.log (f 0) < 0 := by
    rw [zero_mul, zero_mul, zero_add]
    exact Real.log_neg (hf 0 i0).1 (hf 0 i0).2.1
  have hD1 : 0 < 1 * Lam * fractionInfected T.avg (γ 1) n (f 1) + Real.log (f 1) := by
    have e1 : γ 1 = lamL := by simp only [γ]; rw [boost_mul hl hn]; ring
    have hx : 0 < -Real.log (f 1) := neg_pos.2 (Real.log_neg (hf 1 i1).1 (hf 1 i1).2.1)
    have e2 : f 1 = Real.exp (-(-Real.log (f 1))) := by rw [neg_neg, Real.exp_log (hf 1 i1).1]
    have hd := dd_law (T.mom hl) hn1
    have h1 := mul_MM_lt_psi hd hx
    have h2 : Lam * MM (dd (T.moment hl) n) n (-Real.log (f 1)) = 1 := by
      rw [← second_eq (T.rep hl) (T.mom hl) hn1, ← e2]
      have := (hf 1 i1).2.2
      rwa [e1] at this
    have h3 : fractionInfected T.avg lamL n (f 1) = psi (dd (T.moment hl) n) n (-Real.log (f 1)) := by
      rw [← fraction_eq (T.rep hl) (T.mom hl) hn1, ← e2]
    rw [e1, h3, one_mul]
    have h4 := mul_lt_mul_of_pos_left h1 hLam
    have h5 : Lam * (-Real.log (f 1) * MM (dd (T.moment hl) n) n (-Real.log (f 1))) = -Real.log (f 1) := by
      rw [mul_left_comm, h2, mul_one]
    linarith
  obtain ⟨κ, hκ, hκ0⟩ := intermediate_value_Icc (zero_le_one' ℝ) hDc
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hD0.le, hD1.le⟩)
  simp only at hκ0
  have k0 : 0 < κ := lt_of_le_of_ne hκ.1 (by rintro rfl; exact hD0.ne hκ0)
  have k1 : κ < 1 := lt_of_le_of_ne hκ.2 (by rintro rfl; exact hD1.ne' hκ0)
  obtain ⟨p0, p1, p2⟩ := hf κ hκ
  have hesc : escape Lam κ (fractionInfected T.avg (γ κ) n (f κ)) = f κ := by
    rw [escape, show -(κ * Lam * fractionInfected T.avg (γ κ) n (f κ)) = Real.log (f κ) by linarith, Real.exp_log p0]
  refine ⟨fractionInfected T.avg (γ κ) n (f κ), κ, k0, k1, ⟨?_, ?_, ?_⟩, ?_⟩
  · have h1 := Real.log_neg p0 p1
    have h2 : 0 < κ * Lam * fractionInfected T.avg (γ κ) n (f κ) := by linarith
    exact pos_of_mul_pos_right h2 (mul_pos k0 hLam).le
  · have h1 := fraction_eq (T.rep (hγ0 κ hκ)) (T.mom (hγ0 κ hκ)) hn1 (-Real.log (f κ))
    rw [neg_neg, Real.exp_log p0] at h1
    rw [h1]
    exact psi_lt_one (dd_law (T.mom (hγ0 κ hκ)) hn1) _
  · rw [← hLamdef, hesc]
  · rw [← hLamdef, hesc]; exact p2

/-- **`ĥ_D > h̃_D`**, for every `ĥ_D` and `h̃_D` that fit the definitions. -/
theorem shifted_gt (hl : 0 < lamL) (hG : 0 < lamG) (hn : 2 ≤ n) {h h' : ℝ}
    (h1 : IsDiseaseLevel T.avg lamL (lamG * T.mean) n h) (h2 : IsShiftedLevel T.avg lamG lamL T.mean n h') :
    h < h' := by
  have hn1 : 1 ≤ n := by omega
  have hn' : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set Lam := lamG * T.mean with hLamdef
  have hLam : 0 < Lam := mul_pos hG T.mean_pos
  have hd := dd_law (T.mom hl) hn1
  obtain ⟨κ, _, _, ⟨_, _, a1⟩, a2⟩ := h1
  obtain ⟨κ', b0, b1, ⟨c0, c1, c2⟩, b2⟩ := h2
  rw [← hLamdef] at c2 b2
  -- the first epidemic of `h̃_D`
  rw [Rsecond_eq, sec, escape, second_eq (T.rep hl) (T.mom hl) hn1] at a2
  rw [escape, fraction_eq (T.rep hl) (T.mom hl) hn1] at a1
  -- an epidemic with the local rate `lamL` that infects the fraction `h'`
  obtain ⟨x, hx0, hx⟩ := psi_onto hd c0 c1
  have hγ : lamL < boost lamG lamL n κ' * lamL := by
    rw [boost_mul hl hn]
    have := mul_pos (div_pos hG hn') (sub_pos.2 b1)
    linarith
  have e2 : escape Lam κ' h' < 1 := by
    rw [escape, Real.exp_lt_one_iff, neg_lt_zero]
    exact mul_pos (mul_pos b0 hLam) c0
  have key := T.core_self hl hγ (Real.exp_pos (-x)) (Real.exp_pos _) e2 hn
    (by rw [fraction_eq (T.rep hl) (T.mom hl) hn1, hx]; exact c2)
  rw [second_eq (T.rep hl) (T.mom hl) hn1] at key
  have h3 := mul_lt_mul_of_pos_left key hLam
  rw [Rsecond_eq, sec, escape] at b2
  rw [b2, ← a2] at h3
  have h4 := lt_of_mul_lt_mul_left h3 hLam.le
  rw [a1, ← hx]
  refine psi_strict hd ?_
  by_contra hcon
  push Not at hcon
  rcases hcon.eq_or_lt with h5 | h5
  · rw [h5] at h4; exact lt_irrefl _ h4
  · exact lt_asymm h4 (MM_anti hd h5)

end GeneralLaw

end Herd
