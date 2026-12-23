import BoldPlay.Cost

/-!
# From one function of the sequence to the next

Here `G` is the next function after `F`, and `F ≤ G`. The lemmas carry the three inequalities
`SubAdd`, `Above`, `Split` from `F` to `G`.
-/

namespace BoldPlay

variable {r p w L : ℝ} {F G : ℝ → ℝ}

theorem min_add_le {a b c : ℝ} (hc : 0 ≤ c) : min a (b + c) ≤ min a b + c := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]; exact min_le_right _ _

/-- A chance between `w` and `1` is `w * (1 + L * x)` with `0 ≤ x ≤ 1`. -/
theorem exists_unit (h : Par r p w L) {u : ℝ} (h1 : w ≤ u) (h2 : u ≤ 1) :
    ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ u = w * (1 + L * x) := by
  have hL := h.L0
  have hw := h.w0
  refine ⟨(u - w) / (w * L), div_nonneg (by linarith) (by positivity), ?_, ?_⟩
  · rw [div_le_one (by positivity), h.q]; linarith
  · field_simp; ring

theorem next_unit (h : Par r p w L) (hG : Prof p w G) (hN : Next r p L F G) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x ≤ 1) : G (w * (1 + L * x)) = min 1 (p * (1 + r * F x)) := by
  have hL := h.L0
  rw [hG.hom _ (by positivity), hN x h0 h1, mul_min_of_nonneg _ _ h.p0.le,
    mul_one_div_cancel h.p0.ne']

theorem subAdd_next (h : Par r p w L) (hG : Prof p w G) (hN : Next r p L F G)
    (hR : ∀ u, 0 ≤ u → r * F u ≤ G (L * u))
    (hA : ∀ u v, 0 ≤ u → u < 1 → 0 ≤ v → v < 1 → 1 ≤ u + v →
      1 + r * F ((u + v - 1) / L) ≤ G u + G v)
    (hS : SubAdd F) : SubAdd G := by
  have hL := h.L0
  have aux : ∀ u v, 1 ≤ u → 0 ≤ v → u + v ≤ 1 / w → G (u + v) ≤ G u + G v := by
    intro u v hu hv huv
    rw [h.L_eq] at huv
    have hx0 : 0 ≤ (u - 1) / L := div_nonneg (by linarith) hL.le
    have hy0 : 0 ≤ v / L := div_nonneg hv hL.le
    have hxy : (u - 1) / L + v / L ≤ 1 := by rw [← add_div, div_le_one hL]; linarith
    have e1 : u + v = 1 + L * ((u - 1) / L + v / L) := by field_simp; ring
    have e2 : G u = min (1 / p) (1 + r * F ((u - 1) / L)) := by
      rw [← hN _ hx0 (by linarith)]; congr 1; field_simp; ring
    have e3 := hR (v / L) hy0
    rw [mul_div_cancel₀ _ hL.ne'] at e3
    rw [e1, hN _ (by linarith) hxy, e2]
    have e4 := mul_le_mul_of_nonneg_left (hS _ _ hx0 hy0) h.r0.le
    refine (min_le_min_left _ ?_).trans (min_add_le (hG.nonneg hv))
    linarith
  have mid : ∀ u v, 0 ≤ u → 0 ≤ v → 1 ≤ u + v → u + v ≤ 1 / w → G (u + v) ≤ G u + G v := by
    intro u v hu hv h1 h2
    rcases le_or_gt 1 u with hu1 | hu1
    · exact aux u v hu1 hv h2
    rcases le_or_gt 1 v with hv1 | hv1
    · have := aux v u hv1 hu (by linarith)
      rwa [add_comm v u, add_comm (G v)] at this
    refine le_trans ?_ (hA u v hu hu1 hv hv1 h1)
    rw [h.L_eq] at h2
    have e1 : u + v = 1 + L * ((u + v - 1) / L) := by field_simp; ring
    have := hN ((u + v - 1) / L) (div_nonneg (by linarith) hL.le)
      (by rw [div_le_one hL]; linarith)
    rw [← e1] at this
    rw [this]
    exact min_le_right _ _
  intro u v hu hv
  rcases (add_nonneg hu hv).eq_or_lt with h0 | h0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, hG.zero]
  have := scale (α := 1) (β := 1) (γ := 1) (a := u + v) (b := u) (c := v) hG hG hG h.p0 h.w0 h.w1
    h0 hu hv (fun t ht h1 h2 => by
      rw [mul_add] at h1 h2 ⊢
      linarith [mid (t * u) (t * v) (by positivity) (by positivity) h1 h2])
  linarith

theorem split_next (h : Par r p w L) (hF : Prof p w F) (hG : Prof p w G) (hN : Next r p L F G)
    (hle : ∀ u, 0 ≤ u → F u ≤ G u) (hS : SubAdd F) (hA : Above F) (hT : Split r L F) :
    Split r L G := by
  have hL := h.L0
  have hw := h.w0
  have hr := h.r0
  have hp := h.p0
  have mid : ∀ u v, 0 ≤ v → v ≤ u → 1 ≤ u + L * v → u + L * v ≤ 1 / w →
      G (u + L * v) ≤ G u + r * G v := by
    intro u v hv huv h1 h2
    have hu : 0 ≤ u := hv.trans huv
    have hGv := hG.nonneg hv
    rw [h.L_eq] at h2
    -- `X` is the rest after the bold first bet
    obtain ⟨X, hX⟩ : ∃ X, X = (u + L * v - 1) / L := ⟨_, rfl⟩
    have eX : u + L * v = 1 + L * X := by rw [hX]; field_simp; ring
    have hX0 : 0 ≤ X := by rw [hX]; exact div_nonneg (by linarith) hL.le
    have hX1 : X ≤ 1 := by rw [hX, div_le_one hL]; linarith
    rw [eX, hN X hX0 hX1]
    rcases le_or_gt 1 u with hu1 | hu1
    · have hx0 : 0 ≤ (u - 1) / L := div_nonneg (by linarith) hL.le
      have e1 : X = (u - 1) / L + v := by rw [hX]; field_simp; ring
      have hx1 : (u - 1) / L ≤ 1 := by linarith
      have e2 : G u = min (1 / p) (1 + r * F ((u - 1) / L)) := by
        rw [← hN _ hx0 hx1]; congr 1; field_simp; ring
      rw [e1, e2]
      refine (min_le_min_left _ ?_).trans (min_add_le (mul_nonneg hr.le hGv))
      have := mul_le_mul_of_nonneg_left ((hS _ _ hx0 hv).trans
        (add_le_add le_rfl (hle v hv))) hr.le
      linarith
    have hXv : X ≤ v := by
      by_contra hc
      have := mul_lt_mul_of_pos_left (not_le.1 hc) hL
      linarith
    refine (min_le_right _ _).trans ?_
    rcases le_or_gt 1 (G u) with hGu | hGu
    · have := mul_le_mul_of_nonneg_left ((hF.mono X v hX0 hXv).trans (hle v hv)) hr.le
      linarith
    -- now `w ≤ u < 1` and `G u < 1`
    have huw : w ≤ u := by
      have : 1 ≤ u * (1 + L) := by nlinarith
      have := mul_le_mul_of_nonneg_left this hw.le
      have e : w * (u * (1 + L)) = u := by linear_combination u * h.wL
      linarith
    obtain ⟨x, hx0, hx1, hux⟩ := exists_unit h huw hu1.le
    have hGu' : G u = p * (1 + r * F x) := by
      have := next_unit h hG hN hx0 hx1
      rw [← hux] at this
      rw [this] at hGu ⊢
      exact min_eq_right (by by_contra hc; rw [min_eq_left (not_le.1 hc).le] at hGu; linarith)
    have hXe : X = v - w * (1 - x) := by
      have : L * X = L * (v - w * (1 - x)) := by
        rw [hux] at eX
        linear_combination -eX + h.wL
      exact mul_left_cancel₀ hL.ne' this
    -- the inequality that is left
    have key : p * (1 - F x) ≤ G v - F X := by
      rcases le_or_gt v w with hvw | hvw
      · have hz1 : v / w ≤ 1 := (div_le_one hw).2 hvw
        have hz0 : 0 ≤ v / w := by positivity
        have eX2 : X = w * (v / w + x - 1) := by rw [hXe]; field_simp; ring
        have hz : 0 ≤ v / w + x - 1 := by
          by_contra hc
          have := mul_neg_of_pos_of_neg hw (not_le.1 hc)
          linarith
        have e1 := hA (v / w) x hz0 hz1 hx0 hx1 (by linarith)
        have e2 : F X = p * F (v / w + x - 1) := by rw [eX2, hF.hom _ hz]
        have e3 := hle v hv
        rw [hF.hom_div hw hv] at e3
        have := mul_le_mul_of_nonneg_left e1 hp.le
        linarith
      · obtain ⟨z, hz0, hz1, hvz⟩ := exists_unit h hvw.le (huv.trans hu1.le)
        have hzx : z ≤ x := by
          by_contra hc
          have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (not_le.1 hc) hL) hw
          rw [hux, hvz] at huv
          linarith
        have hGv' : G v = p * (1 + r * F z) := by
          have := next_unit h hG hN hz0 hz1
          rw [← hvz] at this
          rw [this]
          have h3 := mul_le_mul_of_nonneg_left (hF.mono z x hz0 hzx) (mul_nonneg hp.le hr.le)
          exact min_eq_right (by linarith)
        have eX2 : X = w * (x + L * z) := by rw [hXe, hvz]; ring
        have e1 := hT x z hz0 hzx
        have e2 : F X = p * F (x + L * z) := by rw [eX2, hF.hom _ (by positivity)]
        have := mul_le_mul_of_nonneg_left e1 hp.le
        rw [hGv', e2]
        linarith
    rw [hGu']
    have := mul_le_mul_of_nonneg_left key hr.le
    linarith [h.pr]
  intro u v hv huv
  have hu : 0 ≤ u := hv.trans huv
  have hLv : 0 ≤ L * v := by positivity
  rcases (add_nonneg hu hLv).eq_or_lt with h0 | h0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, hG.zero]
  have := scale (α := 1) (β := 1) (γ := r) (a := u + L * v) (b := u) (c := v) hG hG hG h.p0 h.w0
    h.w1 h0 hu hv (fun t ht h1 h2 => by
      have e : t * (u + L * v) = t * u + L * (t * v) := by ring
      rw [e] at h1 h2 ⊢
      linarith [mid (t * u) (t * v) (by positivity) (mul_le_mul_of_nonneg_left huv ht.le) h1 h2])
  linarith

/-- The auxiliary inequality `(E)` of the written proof. -/
def Edge (r p L : ℝ) (F G : ℝ → ℝ) : Prop :=
  ∀ l, 0 ≤ l → l ≤ 1 → L * l ≤ 1 → G (1 - L * l) ≤ 2 - 1 / p + r * F (1 - l)

theorem edge_next (h : Par r p w L) (hF : Prof p w F) (hG : Prof p w G) (hN : Next r p L F G)
    (hA : Above F)
    (hD : ∀ t, 0 ≤ t → t ≤ 1 → w + w * t ≤ 1 → L * (w + w * t) ≤ 1 →
      2 * p - 1 + r * F (w - w * t) ≤ 2 - 1 / p + r * F (1 - (w + w * t))) :
    Edge r p L F G := by
  have hL := h.L0
  have hw := h.w0
  have hr := h.r0
  have hp := h.p0
  have := contract (fun l : ℝ => 0 ≤ l ∧ l ≤ 1 ∧ L * l ≤ 1)
    (fun l => G (1 - L * l) - (2 - 1 / p + r * F (1 - l))) p (1 / p) hp.le h.p1
    (fun l ⟨h0, h1, h2⟩ => by
      have e1 := hG.le_one (u := 1 - L * l) (by linarith) (by nlinarith)
      have e2 := mul_nonneg hr.le (hF.nonneg (u := 1 - l) (by linarith))
      linarith) ?_
  · intro l h0 h1 h2
    linarith [this l ⟨h0, h1, h2⟩]
  rintro K hK ih l ⟨h0, h1, h2⟩
  rcases le_or_gt l w with hlw | hlw
  · -- the case without recursion
    have hz1 : l / w ≤ 1 := (div_le_one hw).2 hlw
    have hz0 : 0 ≤ l / w := by positivity
    have e1 : 1 - L * l = w * (1 + L * (1 - l / w)) := by
      field_simp; linear_combination -h.wL
    have e2 := next_unit h hG hN (x := 1 - l / w) (by linarith) (by linarith)
    rw [← e1] at e2
    have e3 : F (w - l) = p * F (1 - l / w) := by
      rw [← hF.hom _ (by linarith)]; congr 1; field_simp
    have e4 := hA (1 - l) w (by linarith) (by linarith) hw.le h.w1.le (by linarith)
    rw [hF.at_w, show 1 - l + w - 1 = w - l by ring] at e4
    have e5 : G (1 - L * l) ≤ p * (1 + r * F (1 - l / w)) := by rw [e2]; exact min_le_right _ _
    have e6 : p + r * (p - 1) ≤ 2 - 1 / p := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hp]
      nlinarith [h.pr, h.p1]
    have e7 := mul_le_mul_of_nonneg_left e4 hr.le
    have e8 : p * (r * F (1 - l / w)) = r * F (w - l) := by rw [e3]; ring
    have := mul_nonneg hp.le hK
    show G (1 - L * l) - (2 - 1 / p + r * F (1 - l)) ≤ p * K
    linarith
  · -- the case with recursion
    obtain ⟨t, ht⟩ : ∃ t, t = l / w - 1 := ⟨_, rfl⟩
    have hl : l = w + w * t := by rw [ht]; field_simp; ring
    have ht0 : 0 ≤ t := by rw [ht, sub_nonneg, le_div_iff₀ hw]; linarith
    have hLt : L * t ≤ 1 := by
      have : w * (L * t) ≤ w * 1 := by rw [hl] at h2; linarith [h.q]
      exact le_of_mul_le_mul_left this hw
    have ht1 : t ≤ 1 := by
      rcases le_total 1 L with hL1 | hL1
      · nlinarith
      · have : w * t ≤ w * L := by rw [h.q]; linarith
        linarith [le_of_mul_le_mul_left this hw]
    have e1 : 1 - L * l = w * (1 - L * t) := by rw [hl]; linear_combination -h.wL
    have e2 := ih t ⟨ht0, ht1, hLt⟩
    have e3 := hD t ht0 ht1 (by linarith) (by rw [← hl]; exact h2)
    have e4 : F (w - w * t) = p * F (1 - t) := by
      rw [← hF.hom _ (by linarith)]; congr 1; ring
    have e5 := mul_le_mul_of_nonneg_left e2 hp.le
    have e6 : p * (1 / p) = 1 := mul_one_div_cancel hp.ne'
    show G (1 - L * l) - (2 - 1 / p + r * F (1 - l)) ≤ p * K
    rw [e1, hG.hom _ (by linarith), hl]
    rw [e4] at e3
    linarith

theorem above_high (h : Par r p w L) (hG : Prof p w G) (hN : Next r p L F G)
    (hS : SubAdd F) (hA : Above F) (hE : Edge r p L F G) {u v : ℝ} (hu : w ≤ u) (hu1 : u ≤ 1)
    (hv : w ≤ v) (hv1 : v ≤ 1) (huv : 1 ≤ u + v) : 1 + G (u + v - 1) ≤ G u + G v := by
  have hL := h.L0
  have hw := h.w0
  have hr := h.r0
  have hp := h.p0
  have m1 := hG.mono (u + v - 1) v (by linarith) (by linarith)
  have m2 := hG.mono (u + v - 1) u (by linarith) (by linarith)
  obtain ⟨x, hx0, hx1, hux⟩ := exists_unit h hu hu1
  obtain ⟨y, hy0, hy1, hvy⟩ := exists_unit h hv hv1
  have eu := next_unit h hG hN hx0 hx1
  have ev := next_unit h hG hN hy0 hy1
  rw [← hux] at eu
  rw [← hvy] at ev
  rcases le_total 1 (p * (1 + r * F x)) with h1 | h1
  · rw [min_eq_left h1] at eu; linarith
  rcases le_total 1 (p * (1 + r * F y)) with h2 | h2
  · rw [min_eq_left h2] at ev; linarith
  rw [min_eq_right h1] at eu
  rw [min_eq_right h2] at ev
  have hpr : 0 ≤ p * r := by positivity
  rcases le_or_gt 1 (x + y) with hxy | hxy
  · have e1 : u + v - 1 = w * (1 + L * (x + y - 1)) := by
      rw [hux, hvy]; linear_combination h.wL
    have e2 := next_unit h hG hN (x := x + y - 1) (by linarith) (by linarith)
    rw [← e1] at e2
    have e3 : G (u + v - 1) ≤ p * (1 + r * F (x + y - 1)) := by rw [e2]; exact min_le_right _ _
    have e4 := mul_le_mul_of_nonneg_left (hA x y hx0 hx1 hy0 hy1 hxy) hpr
    rw [eu, ev]
    linarith [h.pr]
  · have e1 : u + v - 1 = w * (1 - L * (1 - (x + y))) := by
      rw [hux, hvy]; linear_combination h.wL
    have hl : L * (1 - (x + y)) ≤ 1 := by
      by_contra hc
      have := mul_neg_of_pos_of_neg hw (by linarith : 1 - L * (1 - (x + y)) < 0)
      linarith
    have e2 := hE (1 - (x + y)) (by linarith) (by linarith) hl
    rw [sub_sub_cancel] at e2
    have e3 := mul_le_mul_of_nonneg_left e2 hp.le
    have e4 := mul_le_mul_of_nonneg_left (hS x y hx0 hy0) hpr
    have e6 : p * (1 / p) = 1 := mul_one_div_cancel hp.ne'
    rw [e1, hG.hom _ (by linarith), eu, ev]
    linarith

theorem above_mixed (h : Par r p w L) (hG : Prof p w G) (hN : Next r p L F G)
    (hE : Edge r p L F G) {u v K : ℝ} (hK : 0 ≤ K) (hu : w ≤ u) (hu1 : u ≤ 1)
    (hv : 0 ≤ v) (hv1 : v ≤ w) (huv : 1 ≤ u + v)
    (H : ∀ u' v', 0 ≤ u' → u' ≤ 1 → 0 ≤ v' → v' ≤ 1 → 1 ≤ u' + v' →
      w * (u' + v' - 1) = u + v - 1 → 1 + G (u' + v' - 1) ≤ G u' + G v' + K) :
    1 + G (u + v - 1) ≤ G u + G v + p * K := by
  have hL := h.L0
  have hw := h.w0
  have hp := h.p0
  have hpK := mul_nonneg hp.le hK
  obtain ⟨x, hx0, hx1, hux⟩ := exists_unit h hu hu1
  have eu := next_unit h hG hN hx0 hx1
  rw [← hux] at eu
  rcases le_total 1 (p * (1 + r * F x)) with h1 | h1
  · rw [min_eq_left h1] at eu
    linarith [hG.mono (u + v - 1) v (by linarith) (by linarith)]
  rw [min_eq_right h1] at eu
  have hz1 : v / w ≤ 1 := (div_le_one hw).2 hv1
  have hz0 : 0 ≤ v / w := by positivity
  have e1 : w * (v / w + (1 - L * (1 - x)) - 1) = u + v - 1 := by
    rw [hux]; field_simp; linear_combination -h.wL
  have h2 : 0 ≤ v / w + (1 - L * (1 - x)) - 1 := by
    by_contra hc
    have := mul_neg_of_pos_of_neg hw (not_le.1 hc)
    linarith
  have h3 : 0 ≤ L * (1 - x) := mul_nonneg hL.le (by linarith)
  have e2 := H (v / w) (1 - L * (1 - x)) hz0 hz1 (by linarith) (by linarith) (by linarith) e1
  have e3 := hE (1 - x) (by linarith) (by linarith) (by linarith)
  rw [sub_sub_cancel] at e3
  have e4 := mul_le_mul_of_nonneg_left e2 hp.le
  have e5 := mul_le_mul_of_nonneg_left e3 hp.le
  have e6 : p * (1 / p) = 1 := mul_one_div_cancel hp.ne'
  rw [← e1, hG.hom _ h2, eu, hG.hom_div hw hv]
  linarith

end BoldPlay
