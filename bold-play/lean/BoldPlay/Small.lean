import BoldPlay.Common

/-!
# Win chance at most `1 / 2`

If `w ≤ 1 / 2` and `C (1 / L) ≤ 1 / r`, the inequality `Split` holds for the cost function
(Section 4 of the written proof).
-/

namespace BoldPlay

variable {r p w L : ℝ} {F G : ℝ → ℝ}

theorem small_step (h : Par r p w L) (hw2 : w ≤ 1 / 2) (hF : Prof p w F) (hG : Prof p w G)
    (hN : Next r p L F G) (hle : ∀ u, 0 ≤ u → F u ≤ G u) (hB : F (1 / L) ≤ 1 / r)
    (hS : SubAdd F) (hA : Above F) (hT : Split r L F) :
    SubAdd G ∧ Above G ∧ Split r L G := by
  have hL := h.L0
  have hw := h.w0
  have hr := h.r0
  have hp := h.p0
  have hL1 : 1 ≤ L := by
    have := h.q
    by_contra hc
    nlinarith [not_le.1 hc]
  have h1L : 0 ≤ 1 / L := by positivity
  have h1L1 : 1 / L ≤ 1 := by rw [div_le_one hL]; exact hL1
  have hrB : r * F (1 / L) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hB hr.le
    rwa [mul_one_div_cancel hr.ne'] at this
  have hp1 : p * (1 / p) = 1 := mul_one_div_cancel hp.ne'
  -- `(R)`
  have hR : ∀ u, 0 ≤ u → r * F u ≤ G (L * u) := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hu
    · simp [hF.zero, hG.zero]
    have := scale (α := -1) (β := -r) (γ := 0) (a := L * u) (b := u) (c := 0) hG hF hF hp hw h.w1
      (by positivity) hu.le le_rfl (fun t ht h1 h2 => by
        rw [h.L_eq] at h2
        have ex : t * (L * u) = 1 + L * (t * u - 1 / L) := by field_simp; ring
        have hx0 : 0 ≤ t * u - 1 / L := by
          rw [sub_nonneg, div_le_iff₀ hL]; linarith
        have hx1 : t * u - 1 / L ≤ 1 := by
          rw [ex] at h2
          exact le_of_mul_le_mul_left (by linarith) hL
        have b1 : r * F (t * u) ≤ 1 / p := by
          have e1 : t * u ≤ 1 / L / w := by
            rw [div_div, le_div_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_left h2 hw.le
            linarith [h.wL]
          have e2 := hF.mono _ _ (by positivity) e1
          have e3 := hF.hom_div hw h1L
          have e4 := mul_le_mul_of_nonneg_left e2 (mul_nonneg hp.le hr.le)
          rw [le_div_iff₀ hp]
          linarith [hrB, congrArg (fun z => r * z) e3]
        have b2 : r * F (t * u) ≤ 1 + r * F (t * u - 1 / L) := by
          have := mul_le_mul_of_nonneg_left (hS (1 / L) (t * u - 1 / L) h1L hx0) hr.le
          rw [add_sub_cancel] at this
          linarith
        have := le_min b1 b2
        rw [← hN _ hx0 hx1, ← ex] at this
        linarith)
    linarith
  -- `(E)`
  have hE : Edge r p L F G := by
    refine edge_next h hF hG hN hA fun t ht0 ht1 hl hl2 => ?_
    have hwt : 0 ≤ w * t := by positivity
    have hwt1 : w * t ≤ w := by nlinarith
    rcases le_or_gt (1 / 2) p with hp2 | hp2
    · have e1 := mul_le_mul_of_nonneg_left
        (hF.mono (w - w * t) (1 - (w + w * t)) (by linarith) (by linarith)) hr.le
      have e2 : 2 * p - 1 ≤ 2 - 1 / p := by
        rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hp]
        nlinarith [h.p1]
      linarith
    · have hwp := h.wp
      have e1 : F (2 * w) ≤ 2 * p := by
        have f1 := hN (1 / L) h1L h1L1
        rw [mul_one_div_cancel hL.ne'] at f1
        have f2 : G (1 + 1) ≤ 1 + r * F (1 / L) := by rw [f1]; exact min_le_right _ _
        have f3 := hle (1 + 1) (by norm_num)
        have f4 := hF.hom (1 + 1) (by norm_num)
        rw [show 2 * w = w * (1 + 1) by ring, f4]
        have f5 : F (1 + 1) ≤ 2 := f3.trans (f2.trans (by linarith))
        exact (mul_le_mul_of_nonneg_left f5 hp.le).trans (mul_comm p 2).le
      have e2 := hA (1 - (w + w * t)) (2 * w) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith)
      rw [show 1 - (w + w * t) + 2 * w - 1 = w - w * t by ring] at e2
      have e3 := mul_le_mul_of_nonneg_left e2 hr.le
      have e4 : (2 * p - 1) * (1 + r) ≤ 2 - 1 / p := by
        rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hp]
        nlinarith [h.pr]
      nlinarith
  -- `(A)`
  have hA' : Above G := by
    have key := contract
      (fun z : ℝ × ℝ => 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 ∧ 1 ≤ z.1 + z.2)
      (fun z => 1 + G (z.1 + z.2 - 1) - (G z.1 + G z.2)) p 2 hp.le h.p1
      (fun ⟨u, v⟩ ⟨a1, a2, a3, a4, a5⟩ => by
        simp only at a1 a2 a3 a4 a5 ⊢
        linarith [hG.nonneg a1, hG.nonneg a3, hG.le_one (u := u + v - 1) (by linarith)
          (by linarith)]) ?_
    · intro u v a1 a2 a3 a4 a5
      have := key (u, v) ⟨a1, a2, a3, a4, a5⟩
      simp only at this
      linarith
    intro K hK ih
    have ih' : ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 1 ≤ u + v →
        1 + G (u + v - 1) ≤ G u + G v + K := by
      intro u v a1 a2 a3 a4 a5
      have := ih (u, v) ⟨a1, a2, a3, a4, a5⟩
      simp only at this
      linarith
    have main : ∀ u v, u ≤ 1 → 0 ≤ v → v ≤ u → 1 ≤ u + v →
        1 + G (u + v - 1) ≤ G u + G v + p * K := by
      intro u v a2 a3 a4 a5
      rcases le_or_gt w v with hv | hv
      · have := above_high h hG hN hS hA hE (hv.trans a4) a2 hv (a4.trans a2) a5
        have := mul_nonneg hp.le hK
        linarith
      · exact above_mixed h hG hN hE hK (by linarith) a2 a3 hv.le a5
          fun u' v' b1 b2 b3 b4 b5 _ => ih' u' v' b1 b2 b3 b4 b5
    rintro ⟨u, v⟩ ⟨a1, a2, a3, a4, a5⟩
    simp only at a1 a2 a3 a4 a5 ⊢
    rcases le_total v u with hvu | hvu
    · linarith [main u v a2 a3 hvu a5]
    · have := main v u a4 a1 hvu (by linarith)
      rw [add_comm v u] at this
      linarith
  refine ⟨subAdd_next h hG hN hR (fun u v a1 a2 a3 a4 a5 => ?_) hS, hA',
    split_next h hF hG hN hle hS hA hT⟩
  have e1 := hR ((u + v - 1) / L) (div_nonneg (by linarith) hL.le)
  rw [mul_div_cancel₀ _ hL.ne'] at e1
  linarith [hA' u v a1 a2.le a3 a4.le a5]

/-- **`w ≤ 1 / 2`.** If every cost function satisfies `C (1 / L) ≤ 1 / r`, there is one
with the property `Split`. -/
theorem small_split (h : Par r p w L) (hw2 : w ≤ 1 / 2)
    (hB : ∀ C, Prof p w C → Next r p L C C → C (1 / L) ≤ 1 / r) :
    ∃ C, Prof p w C ∧ Next r p L C C ∧ Split r L C := by
  obtain ⟨F, hF, hS, hA, hT, h0⟩ := exists_start h
  obtain ⟨C, hC, hCN, hle, ht⟩ := exists_limit h hF h0
  have hL := h.L0
  have inv : ∀ n, SubAdd (iter r p w L F n) ∧ Above (iter r p w L F n) ∧
      Split r L (iter r p w L F n) := by
    intro n
    induction n with
    | zero => exact ⟨hS, hA, hT⟩
    | succ n ih =>
      exact small_step h hw2 (iter_prof h hF n) (iter_prof h hF (n + 1)) (iter_next h hF n)
        (fun u hu => iter_le_succ h hF h0 n hu)
        ((hle n _ (by positivity)).trans (hB C hC hCN)) ih.1 ih.2.1 ih.2.2
  exact ⟨C, hC, hCN, (limit_props ht).2 hL.le fun n => (inv n).2.2⟩

/-- Without inflation the condition of `small_split` holds by itself. -/
theorem small_split_of_eq (h : Par r p w L) (hp1 : p * (1 + r) = 1) (hw2 : w ≤ 1 / 2) :
    ∃ C, Prof p w C ∧ Next r p L C C ∧ Split r L C := by
  obtain ⟨F, hF, hS, hA, hT, h0⟩ := exists_start h
  obtain ⟨C, hC, hCN, hle, ht⟩ := exists_limit h hF h0
  have hL := h.L0
  have inv : ∀ n, SubAdd (iter r p w L F n) ∧ Above (iter r p w L F n) ∧
      Split r L (iter r p w L F n) := by
    intro n
    induction n with
    | zero => exact ⟨hS, hA, hT⟩
    | succ n ih =>
      have hn := iter_prof h hF n
      refine small_step h hw2 hn (iter_prof h hF (n + 1)) (iter_next h hF n)
        (fun u hu => iter_le_succ h hF h0 n hu) ?_ ih.1 ih.2.1 ih.2.2
      -- `(1 + r) * F (1 / L) = F (1 / L + 1) ≤ F (1 / L) + 1`
      have e1 := ih.1 (1 / L) 1 (by positivity) zero_le_one
      have e2 : 1 / L + 1 = 1 / L / w := by
        rw [div_eq_mul_one_div (1 / L) w, h.L_eq]; field_simp
      have e3 := hn.hom_div h.w0 (u := 1 / L) (by positivity)
      have e4 : iter r p w L F n (1 / L / w) = (1 + r) * iter r p w L F n (1 / L) := by
        rw [e3, ← mul_assoc, mul_comm (1 + r), hp1, one_mul]
      rw [e2, e4, hn.one] at e1
      rw [le_div_iff₀ h.r0]
      linarith
  exact ⟨C, hC, hCN, (limit_props ht).2 hL.le fun n => (inv n).2.2⟩

end BoldPlay
