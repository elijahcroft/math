import BoldPlay.Common

/-!
# No inflation, win chance at least `1 / 2`

For `p = 1 / (1 + r)` (no inflation) and `1 / 2 ≤ w ≤ p` the cost function has the properties `SubAdd`
and `Split`. This is a proof of the theorem of Dubins and Savage (1965) for these casinos,
in the form that is needed later.
-/

namespace BoldPlay

variable {r p w L : ℝ} {F G : ℝ → ℝ}

theorem classic_step (h : Par r p w L) (hp1 : p * (1 + r) = 1) (hw2 : 1 / 2 ≤ w)
    (hF : Prof p w F) (hG : Prof p w G) (hN : Next r p L F G) (hle : ∀ u, 0 ≤ u → F u ≤ G u)
    (hS : SubAdd F) (hA : Above F) (hT : Split r L F) :
    SubAdd G ∧ Above G ∧ Split r L G := by
  have hL := h.L0
  have hw := h.w0
  have hr := h.r0
  have hp := h.p0
  have hL1 : L ≤ 1 := by
    have := h.q
    by_contra hc
    nlinarith [not_le.1 hc]
  have h1p : 1 / p = 1 + r := by rw [div_eq_iff hp.ne']; linarith
  -- `(R)`: from `C (u + L * u) = C (u / w)`
  have hR : ∀ u, 0 ≤ u → r * F u ≤ F (L * u) := by
    intro u hu
    have e1 := hS u (L * u) hu (by positivity)
    have e2 : u + L * u = u / w := by rw [div_eq_mul_one_div, h.L_eq]; ring
    have e3 := hF.hom_div hw hu
    have e4 : F (u / w) = (1 + r) * F u := by
      rw [e3, ← mul_assoc, mul_comm (1 + r), hp1, one_mul]
    rw [e2, e4] at e1
    linarith
  have h2w : F (2 * w - 1) ≤ 2 * p - 1 := by
    have := hA w w hw.le h.w1.le hw.le h.w1.le (by linarith)
    rw [hF.at_w, show w + w - 1 = 2 * w - 1 by ring] at this
    linarith
  have hE : Edge r p L F G := by
    refine edge_next h hF hG hN hA fun t ht0 ht1 hl hl2 => ?_
    have e1 := hS (1 - (w + w * t)) (2 * w - 1) (by linarith) (by linarith)
    rw [show 1 - (w + w * t) + (2 * w - 1) = w - w * t by ring] at e1
    have e2 := mul_le_mul_of_nonneg_left (e1.trans (add_le_add le_rfl h2w)) hr.le
    rw [h1p]
    nlinarith
  -- the value of `G` at `1 - L`
  have hG1 : G (1 - L) ≤ 1 - r := by
    have e1 : p * F (1 - L) ≤ p * (1 - r) := by
      rw [← hF.hom _ (by linarith), show w * (1 - L) = 2 * w - 1 by linear_combination -h.wL]
      linarith
    have e2 := le_of_mul_le_mul_left e1 hp
    have e3 := hE L hL.le hL1 (by nlinarith)
    have e4 : w * (1 - L * L) = 1 - L := by linear_combination (1 - L) * h.wL
    rw [← e4, hG.hom _ (by nlinarith)]
    have e5 : G (1 - L * L) ≤ (1 - r) * (1 + r) := by
      rw [h1p] at e3
      nlinarith
    have := mul_le_mul_of_nonneg_left e5 hp.le
    calc p * G (1 - L * L) ≤ p * ((1 - r) * (1 + r)) := this
      _ = 1 - r := by linear_combination (1 - r) * hp1
  have hS' : SubAdd G := by
    refine subAdd_next h hG hN (fun u hu => (hR u hu).trans (hle _ (by positivity)))
      (fun u v a1 a2 a3 a4 a5 => ?_) hS
    have e1 := hR ((u + v - 1) / L) (div_nonneg (by linarith) hL.le)
    rw [mul_div_cancel₀ _ hL.ne'] at e1
    linarith [hA u v a1 a2.le a3 a4.le a5, hle u a1, hle v a3]
  -- `(A)`, by induction on the size of `u + v - 1`
  have key : ∀ j : ℕ, ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → w ^ j ≤ u + v - 1 →
      1 + G (u + v - 1) ≤ G u + G v := by
    intro j
    induction j with
    | zero =>
      intro u v a1 a2 a3 a4 a5
      rw [pow_zero] at a5
      obtain rfl : u = 1 := by linarith
      obtain rfl : v = 1 := by linarith
      simp [hG.one]
    | succ j ih =>
      have hwj : 0 < w ^ j := by positivity
      have main : ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ u → w ^ (j + 1) ≤ u + v - 1 →
          1 + G (u + v - 1) ≤ G u + G v := by
        intro u v a1 a2 a3 a4 a5
        rw [pow_succ'] at a5
        have a6 : 1 ≤ u + v := by nlinarith
        rcases le_or_gt w v with hv | hv
        · exact above_high h hG hN hS hA hE (hv.trans a4) a2 hv (a4.trans a2) a6
        rcases le_or_gt w u with hu | hu
        · have := above_mixed h hG hN hE le_rfl hu a2 a3 hv.le a6
            fun u' v' b1 b2 b3 b4 _ b6 => by
              rw [← b6] at a5
              linarith [ih u' v' b1 b2 b3 b4 (le_of_mul_le_mul_left a5 hw)]
          linarith
        -- both chances are below `w`
        have c1 : u / w ≤ 1 := (div_le_one hw).2 hu.le
        have c2 : v / w ≤ 1 := (div_le_one hw).2 hv.le
        have c3 : 0 ≤ u / w := by positivity
        have c4 : 0 ≤ v / w := by positivity
        obtain ⟨s, hs⟩ : ∃ s, s = u / w + v / w - 1 := ⟨_, rfl⟩
        have e1 : w * (s - L) = u + v - 1 := by rw [hs]; field_simp; linear_combination -h.wL
        have hsj : w ^ j ≤ s - L := by
          rw [← e1] at a5; exact le_of_mul_le_mul_left a5 hw
        have i1 := ih (u / w) (v / w) c3 c1 c4 c2 (by rw [← hs]; linarith)
        have i2 := ih s (1 - L) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith)
        rw [← hs] at i1
        rw [show s + (1 - L) - 1 = s - L by ring] at i2
        rw [← e1, hG.hom _ (by linarith), hG.hom_div hw a1, hG.hom_div hw a3]
        have := mul_le_mul_of_nonneg_left (by linarith :
          (1 + r) + G (s - L) ≤ G (u / w) + G (v / w)) hp.le
        linarith
      intro u v a1 a2 a3 a4 a5
      rcases le_total v u with hvu | hvu
      · exact main u v a1 a2 a3 hvu a5
      · have := main v u a3 a4 a1 hvu (by linarith)
        rw [add_comm v u] at this
        linarith
  refine ⟨hS', fun u v a1 a2 a3 a4 a5 => ?_, split_next h hF hG hN hle hS hA hT⟩
  rcases a5.eq_or_lt with a6 | a6
  · have := hS' u v a1 a3
    rw [← a6, hG.one] at this
    rw [← a6, sub_self, hG.zero]
    linarith
  · obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (sub_pos.2 a6) h.w1
    exact key j u v a1 a2 a3 a4 hj.le

/-- **Dubins and Savage, `w ≥ 1 / 2`.** Without inflation there is a cost function with
the properties `SubAdd` and `Split`. -/
theorem classic (h : Par r p w L) (hp1 : p * (1 + r) = 1) (hw2 : 1 / 2 ≤ w) :
    ∃ D, Prof p w D ∧ Next r p L D D ∧ SubAdd D ∧ Split r L D := by
  obtain ⟨F, hF, hS, hA, hT, h0⟩ := exists_start h
  obtain ⟨C, hC, hCN, _, ht⟩ := exists_limit h hF h0
  have inv : ∀ n, SubAdd (iter r p w L F n) ∧ Above (iter r p w L F n) ∧
      Split r L (iter r p w L F n) := by
    intro n
    induction n with
    | zero => exact ⟨hS, hA, hT⟩
    | succ n ih =>
      exact classic_step h hp1 hw2 (iter_prof h hF n) (iter_prof h hF (n + 1)) (iter_next h hF n)
        (fun u hu => iter_le_succ h hF h0 n hu) ih.1 ih.2.1 ih.2.2
  exact ⟨C, hC, hCN, (limit_props (r := r) (L := L) ht).1 fun n => (inv n).1,
    (limit_props ht).2 h.L0.le fun n => (inv n).2.2⟩

end BoldPlay
