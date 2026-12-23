import BoldPlay.OnlyIf
import BoldPlay.Cost

/-!
# Value and cost are inverse to each other

`V g ≥ u` exactly when `C u ≤ g`. With this, the inequality `Split` for the cost function says that
no single stake is better than the bold one.
-/

namespace BoldPlay

variable {r a p w L : ℝ} {C V : ℝ → ℝ}

theorem Prof.hom_pow (hC : Prof p w C) (hp : 0 < p) (hw : 0 < w) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    C (w ^ n * u) = p ^ n * C u := by
  have := hC.hom_zpow hp hw n hu
  simpa only [zpow_natCast] using this

theorem cost_unit (h : Par r p w L) (hC : Prof p w C) (hN : Next r p L C C) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x ≤ 1) : C (w * (1 + L * x)) = min 1 (p * (1 + r * C x)) := by
  have hL := h.L0
  rw [hC.hom _ (by positivity), hN x h0 h1, mul_min_of_nonneg _ _ h.p0.le,
    mul_one_div_cancel h.p0.ne']

theorem cost_value_le (h : Par r p w L) (hpr : p * r < 1) (hC : Prof p w C) (hN : Next r p L C C)
    (hv : ValueEq r p w V) : ∀ g, 0 ≤ g → C (V g) ≤ g := by
  have hr := h.r0
  have hp := h.p0
  have key := contract (fun g : ℝ => 0 ≤ g) (fun g => C (V g) - g) (max p (p * r)) 1
    (le_max_of_le_left hp.le) (max_lt h.p1 hpr)
    (fun g hg => by linarith [hC.le_one (hv.nonneg g) (hv.le_one g)]) ?_
  · intro g hg; linarith [key g hg]
  intro K hK ih g hg
  have m1 := mul_le_mul_of_nonneg_right (le_max_left p (p * r)) hK
  have m2 := mul_le_mul_of_nonneg_right (le_max_right p (p * r)) hK
  have m3 := mul_nonneg hp.le hK
  show C (V g) - g ≤ max p (p * r) * K
  rcases le_or_gt 1 g with h1 | h1
  · rw [hv.one g h1, hC.one]; linarith
  rcases lt_or_ge g p with h2 | h2
  · have h3 : 0 ≤ g / p := by positivity
    have e1 := mul_le_mul_of_nonneg_left (ih (g / p) h3) hp.le
    have e2 : p * (g / p) = g := mul_div_cancel₀ _ hp.ne'
    rw [hv.low g hg h2, hC.hom _ (hv.nonneg _)]
    linarith
  · obtain ⟨x, hx⟩ : ∃ x, x = (g / p - 1) / r := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by
      rw [hx]; exact div_nonneg (by rw [sub_nonneg, le_div_iff₀ hp]; linarith) hr.le
    have eg : g = p * (1 + r * x) := by rw [hx]; field_simp; ring
    have e1 := mul_le_mul_of_nonneg_left (ih x hx0) (mul_nonneg hp.le hr.le)
    have e2 := cost_unit h hC hN (hv.nonneg x) (hv.le_one x)
    have e3 : w + (1 - w) * V x = w * (1 + L * V x) := by linear_combination -V x * h.q
    have e4 := min_le_right 1 (p * (1 + r * C (V x)))
    rw [hv.high g h2 h1, ← hx, e3, e2]
    linarith

theorem le_value (h : Par r p w L) (hC : Prof p w C) (hN : Next r p L C C)
    (hv : ValueEq r p w V) {u g : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hg : 0 ≤ g) (hug : C u ≤ g) :
    u ≤ V g := by
  have hr := h.r0
  have hp := h.p0
  have hw := h.w0
  have hq : 0 < 1 - w := by linarith [h.w1]
  have key := contract (fun z : ℝ × ℝ => 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ C z.1 ≤ z.2)
    (fun z => z.1 - V z.2) (max w (1 - w)) 1 (le_max_of_le_left hw.le)
    (max_lt h.w1 (by linarith))
    (fun z hz => by linarith [hv.nonneg z.2, hz.2.1]) ?_
  · linarith [key (u, g) ⟨hu, hu1, hg, hug⟩]
  rintro K hK ih ⟨u, g⟩ ⟨a1, a2, a3, a4⟩
  simp only at a1 a2 a3 a4 ⊢
  have m1 := mul_le_mul_of_nonneg_right (le_max_left w (1 - w)) hK
  have m2 := mul_le_mul_of_nonneg_right (le_max_right w (1 - w)) hK
  have m3 := mul_nonneg hw.le hK
  rcases le_or_gt 1 g with h1 | h1
  · rw [hv.one g h1]; linarith
  rcases lt_or_ge g p with h2 | h2
  · have huw : u < w := by
      by_contra hc
      have := hC.mono w u hw.le (not_lt.1 hc)
      rw [hC.at_w] at this
      linarith
    have e1 : C (u / w) ≤ g / p := by
      rw [le_div_iff₀ hp]; linarith [hC.hom_div hw a1]
    have e2 := ih (u / w, g / p) ⟨by positivity, (div_le_one hw).2 huw.le, by positivity, e1⟩
    simp only at e2
    have e3 := mul_le_mul_of_nonneg_left e2 hw.le
    have e4 : w * (u / w) = u := mul_div_cancel₀ _ hw.ne'
    rw [hv.low g a3 h2]
    linarith
  · rw [hv.high g h2 h1]
    rcases le_or_gt u w with huw | huw
    · linarith [mul_nonneg hq.le (hv.nonneg ((g / p - 1) / r))]
    obtain ⟨x, hx0, hx1, hux⟩ : ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ u = w * (1 + L * x) := by
      have hL := h.L0
      refine ⟨(u - w) / (w * L), div_nonneg (by linarith) (by positivity), ?_, ?_⟩
      · rw [div_le_one (by positivity), h.q]; linarith
      · field_simp; ring
    have e1 := cost_unit h hC hN hx0 hx1
    rw [← hux] at e1
    have e2 : p * (1 + r * C x) ≤ g := by
      rw [e1] at a4
      rcases min_le_iff.1 a4 with h3 | h3
      · linarith
      · exact h3
    have e3 : C x ≤ (g / p - 1) / r := by
      rw [le_div_iff₀ hr, le_sub_iff_add_le, le_div_iff₀ hp]; linarith
    have e4 := ih (x, (g / p - 1) / r) ⟨hx0, hx1, (hC.nonneg hx0).trans e3, e3⟩
    simp only at e4
    have e5 := mul_le_mul_of_nonneg_left e4 hq.le
    have e6 : u = w + (1 - w) * x := by rw [hux]; linear_combination x * h.q
    linarith

theorem value_mono (h : Par r p w L) (hpr : p * r < 1) (hC : Prof p w C) (hN : Next r p L C C)
    (hv : ValueEq r p w V) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : V x ≤ V y :=
  le_value h hC hN hv (hv.nonneg x) (hv.le_one x) (hx.trans hxy)
    ((cost_value_le h hpr hC hN hv x hx).trans hxy)

/-- The numbers of the game satisfy the assumptions on the parameters. -/
theorem par_game (hr : 0 < r) (ha : 0 ≤ a) (har : a < r) (hw : 0 < w) (hw1 : w * (1 + r) ≤ 1) :
    Par r (reach r a) w ((1 - w) / w) := by
  have hm := reach_mul (a := a) hr
  refine ⟨hr, reach_pos hr ha, reach_lt_one ha har, hw, by nlinarith, by field_simp; ring, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 1 + r)
    linarith
  · linarith

/-- `Split` for the cost function makes bold play optimal. -/
theorem optimal_of_split (hr : 0 < r) (ha : 0 ≤ a) (har : a < r) (hw : 0 < w)
    (hw1 : w * (1 + r) ≤ 1) (hpr : reach r a * r < 1) (hC : Prof (reach r a) w C)
    (hN : Next r (reach r a) ((1 - w) / w) C C) (hT : Split r ((1 - w) / w) C) :
    BoldIsOptimal r a w := by
  have h := par_game hr ha har hw hw1
  have hv := valueEq hr ha har hw.le h.w1.le
  have hp := h.p0
  have hq : 0 < 1 - w := by linarith [h.w1]
  have hA : (0 : ℝ) < 1 + a := by linarith
  have hm := reach_mul (a := a) hr
  rw [optimal_iff_excessive hr ha hw.le h.w1.le]
  intro f s hs hsf hf
  have hy : 0 ≤ afterLoss a f s := div_nonneg (by linarith) hA.le
  have hyx : afterLoss a f s ≤ afterWin r a f s :=
    div_le_div_of_nonneg_right (by nlinarith) hA.le
  have ef : f = reach r a * (afterWin r a f s + r * afterLoss a f s) := by
    rw [afterWin, afterLoss, reach]; field_simp; ring
  rcases le_or_gt (afterWin r a f s) 1 with h1 | h1
  · -- the stake is not larger than the bold one
    generalize afterWin r a f s = x at *
    generalize afterLoss a f s = y at *
    have hx : 0 ≤ x := hy.trans hyx
    have e1 := hT (boldV r a w x) (boldV r a w y) (hv.nonneg y) (value_mono h hpr hC hN hv hy hyx)
    have e2 := cost_value_le h hpr hC hN hv x hx
    have e3 := cost_value_le h hpr hC hN hv y hy
    have e4 : w * boldV r a w x + (1 - w) * boldV r a w y
        = w * (boldV r a w x + (1 - w) / w * boldV r a w y) := by field_simp
    have hL := h.L0
    have n1 := hv.nonneg x
    have n2 := hv.nonneg y
    have l1 := mul_le_mul_of_nonneg_left (hv.le_one x) hw.le
    have l2 := mul_le_mul_of_nonneg_left (hv.le_one y) hq.le
    refine le_value h hC hN hv (add_nonneg (mul_nonneg hw.le n1) (mul_nonneg hq.le n2))
      (by linarith) (by linarith) ?_
    rw [e4, hC.hom _ (add_nonneg n1 (mul_nonneg hL.le n2)), ef]
    have := mul_le_mul_of_nonneg_left e3 hr.le
    exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  · -- the stake is larger than needed
    have h2 : 1 + a < f + r * s := by rwa [afterWin, lt_div_iff₀ hA, one_mul] at h1
    have h3 : reach r a ≤ f := by
      refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 1 + r)
      nlinarith
    have h4 : afterLoss a f s ≤ (f / reach r a - 1) / r := by
      have e : (f / reach r a - 1) / r = (f * (1 + r) - (1 + a)) / r / (1 + a) := by
        rw [reach]; field_simp
      rw [e, afterLoss]
      refine div_le_div_of_nonneg_right ?_ hA.le
      rw [le_div_iff₀ hr]
      linarith
    have h5 := value_mono h hpr hC hN hv hy h4
    rw [hv.one _ h1.le, hv.high f h3 hf]
    have := mul_le_mul_of_nonneg_left h5 hq.le
    linarith

/-- The test implies `p * r < 1`. -/
theorem lt_of_test (hv : ValueEq r p w V) (hr : 0 < r) (hp : 0 < p) (hp1 : p < 1) (hw : 0 < w)
    (hw1 : w < 1) {k : ℕ} (ht : w * w ^ k ≤ (1 - w) * V (p ^ k / r)) :
    p * r < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have hr1 : 1 < r := by nlinarith
  have e := test_shift hv hr hp hp1 hw (k := 0) (by simpa using hr1) k
  rw [zero_add] at e
  have h0 := e.1 ht
  rw [pow_zero, pow_zero, mul_one] at h0
  have h1 : 1 / r ≤ p := by rw [div_le_iff₀ hr]; exact hc
  have h2 : V (1 / r) ≤ w := by
    rcases h1.eq_or_lt with h1 | h1
    · rw [h1, hv.at_p hr hp hp1]
    · rw [hv.low _ (by positivity) h1]
      exact mul_le_of_le_one_right hw.le (hv.le_one _)
  nlinarith

/-- The test in terms of the cost function. -/
theorem cost_of_test (h : Par r p w L) (hpr : p * r < 1) (hC : Prof p w C) (hN : Next r p L C C)
    (hv : ValueEq r p w V) {k : ℕ} (ht : w * w ^ k ≤ (1 - w) * V (p ^ k / r)) :
    C (1 / L) ≤ 1 / r := by
  have hr := h.r0
  have hp := h.p0
  have hw := h.w0
  have hL := h.L0
  have e1 : w ^ k * (1 / L) ≤ V (p ^ k / r) := by
    rw [mul_one_div, div_le_iff₀ hL]
    rw [← h.q] at ht
    refine le_of_mul_le_mul_left ?_ hw
    linarith
  have e2 := hC.mono _ _ (by positivity) e1
  have e3 := cost_value_le h hpr hC hN hv (p ^ k / r) (by positivity)
  rw [hC.hom_pow hp hw k (by positivity)] at e2
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < p ^ k)
  rw [mul_one_div]
  exact e2.trans e3

end BoldPlay
