import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Field
import Mathlib.Tactic.LinearCombination

/-!
# Concave profiles

A profile is a concave increasing function `G` on `[0, ∞)` with `G 0 = α > 0`, together with the area
`y(t) = ∫₀ᵗ 1 / G²` (described by its derivative from the right). For a profile put
`M(t) = (y(t) - t / G(t)²) / t²`. We show that `M` is strictly decreasing, and how areas compare.
-/

namespace Priority

open Set Filter Topology

/-- `G` is concave, nondecreasing, above its starting value `α > 0`; `y` is the area below `1 / G²`. -/
structure Prof (α : ℝ) (G y : ℝ → ℝ) : Prop where
  pos : 0 < α
  zero : G 0 = α
  conc : ConcaveOn ℝ (Ici 0) G
  mono : MonotoneOn G (Ici 0)
  inc : ∀ t, 0 < t → α < G t
  G_cont : ContinuousOn G (Ici 0)
  y_zero : y 0 = 0
  y_cont : ContinuousOn y (Ici 0)
  y_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt y (1 / G t ^ 2) (Ici t) t

/-- `M(t) = (y(t) - t / G(t)²) / t²`. For the mean wait `W = W₀ y(t) / t` this is `-W'(t) / W₀`. -/
noncomputable def M (G y : ℝ → ℝ) (t : ℝ) : ℝ := (y t - t * (1 / G t ^ 2)) / t ^ 2

/-- The graph of `x ↦ 1 / x²` lies above its tangents. -/
theorem tangent_le {X Z : ℝ} (hX : 0 < X) (hZ : 0 < Z) :
    1 / Z ^ 2 - 2 * (X - Z) / Z ^ 3 ≤ 1 / X ^ 2 := by
  have : 1 / X ^ 2 - (1 / Z ^ 2 - 2 * (X - Z) / Z ^ 3) = (X - Z) ^ 2 * (2 * X + Z) / (X ^ 2 * Z ^ 3) := by
    field_simp; ring
  have h2 : 0 ≤ (X - Z) ^ 2 * (2 * X + Z) / (X ^ 2 * Z ^ 3) := by positivity
  linarith

theorem tangent_lt {X Z : ℝ} (hX : 0 < X) (hZ : 0 < Z) (hne : X ≠ Z) :
    1 / Z ^ 2 - 2 * (X - Z) / Z ^ 3 < 1 / X ^ 2 := by
  have : 1 / X ^ 2 - (1 / Z ^ 2 - 2 * (X - Z) / Z ^ 3) = (X - Z) ^ 2 * (2 * X + Z) / (X ^ 2 * Z ^ 3) := by
    field_simp; ring
  have h1 : 0 < (X - Z) ^ 2 := by
    have := sub_ne_zero.2 hne
    positivity
  have h2 : 0 < (X - Z) ^ 2 * (2 * X + Z) / (X ^ 2 * Z ^ 3) := by positivity
  linarith

/-- A function on `[0, 1]` that starts at `0`, has nonnegative derivative from the right, positive at `0`,
is positive at `1`. -/
theorem pos_of_rightDeriv {F F' : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 1))
    (hd : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt F (F' x) (Ici x) x) (h0 : F 0 = 0)
    (hn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ F' x) (hp : 0 < F' 0) : 0 < F 1 := by
  have mono : ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc v 1, F v ≤ F w := by
    intro v hv
    refine image_le_of_deriv_right_le_deriv_boundary (f := fun _ => F v) (f' := fun _ => 0)
      continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) le_rfl
      (hc.mono (Icc_subset_Icc_left hv.1)) (B' := F') (fun x hx => hd x ⟨hv.1.trans hx.1, hx.2⟩)
      (fun x hx => hn x ⟨hv.1.trans hx.1, hx.2⟩)
  by_contra hneg
  have hz : ∀ v ∈ Icc (0 : ℝ) 1, F v = 0 := by
    intro v hv
    have h1 := mono v hv 1 ⟨hv.2, le_rfl⟩
    have h2 := mono 0 ⟨le_rfl, zero_le_one⟩ v hv
    linarith [not_lt.1 hneg]
  have hev : F =ᶠ[𝓝[Ici 0] 0] fun _ => 0 := by
    have : Icc (0 : ℝ) 1 ∈ 𝓝[Ici 0] (0 : ℝ) := Icc_mem_nhdsGE one_pos
    filter_upwards [this] with v hv using hz v hv
  have hd0 : HasDerivWithinAt F 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq hev h0
  have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hd 0 ⟨le_rfl, one_pos⟩) hd0
  linarith

namespace Prof

variable {α : ℝ} {G y : ℝ → ℝ}

theorem G_pos (h : Prof α G y) {t : ℝ} (ht : 0 ≤ t) : 0 < G t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [h.zero]; exact h.pos
  · exact h.pos.trans (h.inc t ht)

/-- `1 / G²` is convex. -/
theorem conv (h : Prof α G y) : ConvexOn ℝ (Ici 0) (fun t => 1 / G t ^ 2) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro a ha c hc p q hp hq hpq
  have hGa := h.G_pos ha
  have hGc := h.G_pos hc
  have hZ : 0 < p * G a + q * G c := by
    rcases hp.eq_or_lt with rfl | hp
    · have : q = 1 := by linarith
      subst this; simpa using hGc
    · have := mul_pos hp hGa
      have := mul_nonneg hq hGc.le
      linarith
  have hG : p * G a + q * G c ≤ G (p • a + q • c) := by simpa using h.conc.2 ha hc hp hq hpq
  have h1 : 1 / G (p • a + q • c) ^ 2 ≤ 1 / (p * G a + q * G c) ^ 2 := by gcongr
  have h2 := mul_le_mul_of_nonneg_left (tangent_le hGa hZ) hp
  have h3 := mul_le_mul_of_nonneg_left (tangent_le hGc hZ) hq
  have h4 : p * (1 / (p * G a + q * G c) ^ 2 - 2 * (G a - (p * G a + q * G c)) / (p * G a + q * G c) ^ 3)
      + q * (1 / (p * G a + q * G c) ^ 2 - 2 * (G c - (p * G a + q * G c)) / (p * G a + q * G c) ^ 3)
      = 1 / (p * G a + q * G c) ^ 2 := by
    have e : ∀ A C Z : ℝ, p * (1 / Z ^ 2 - 2 * (A - Z) / Z ^ 3) + q * (1 / Z ^ 2 - 2 * (C - Z) / Z ^ 3)
        = (p + q) * (1 / Z ^ 2) - 2 * ((p * A + q * C) - (p + q) * Z) / Z ^ 3 := by intros; ring
    rw [e, hpq]; ring
  simp only [smul_eq_mul] at *
  linarith

/-- For `0 < t < t'` the value of `1 / G²` at `t` is strictly below the chord from `0` to `t'`. -/
theorem chord_lt (h : Prof α G y) {t t' : ℝ} (ht : 0 < t) (htt : t < t') :
    0 < t' * (1 / G 0 ^ 2 - 1 / G t ^ 2) - t * (1 / G 0 ^ 2 - 1 / G t' ^ 2) := by
  have ht' : 0 < t' := ht.trans htt
  have h0 := h.G_pos le_rfl
  have h1 := h.G_pos ht'.le
  have hlt : G 0 < G t' := by rw [h.zero]; exact h.inc t' ht'
  set q := t / t' with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one ht']; exact htt
  have hqt : q * t' = t := by rw [hq]; field_simp
  set Z := (1 - q) * G 0 + q * G t' with hZd
  have hZ : 0 < Z := by
    have := mul_pos (sub_pos.2 hq1) h0
    have := mul_pos hq0 h1
    linarith
  have hZG : Z ≤ G t := by
    have := h.conc.2 (x := 0) (y := t') (mem_Ici.2 le_rfl) (mem_Ici.2 ht'.le) (sub_nonneg.2 hq1.le) hq0.le (by ring)
    simpa [hqt] using this
  have e1 : 1 / G t ^ 2 ≤ 1 / Z ^ 2 := by gcongr
  have hne : G 0 ≠ Z := by
    intro hh
    have : q * (G t' - G 0) = 0 := by rw [hZd] at hh; linarith
    have := mul_pos hq0 (sub_pos.2 hlt)
    linarith
  have e2 := mul_lt_mul_of_pos_left (tangent_lt h0 hZ hne) (sub_pos.2 hq1)
  have e3 := mul_le_mul_of_nonneg_left (tangent_le h1 hZ) hq0.le
  have e4 : (1 - q) * (1 / Z ^ 2 - 2 * (G 0 - Z) / Z ^ 3) + q * (1 / Z ^ 2 - 2 * (G t' - Z) / Z ^ 3)
      = 1 / Z ^ 2 := by
    have : (1 - q) * (1 / Z ^ 2 - 2 * (G 0 - Z) / Z ^ 3) + q * (1 / Z ^ 2 - 2 * (G t' - Z) / Z ^ 3)
      = 1 / Z ^ 2 - 2 * (((1 - q) * G 0 + q * G t') - Z) / Z ^ 3 := by ring
    rw [this, ← hZd]; ring
  have e5 : 0 < (1 - q) * (1 / G 0 ^ 2) + q * (1 / G t' ^ 2) - 1 / G t ^ 2 := by linarith
  have e6 := mul_pos ht' e5
  have e7 : t' * (1 / G 0 ^ 2 - 1 / G t ^ 2) - t * (1 / G 0 ^ 2 - 1 / G t' ^ 2)
      = t' * ((1 - q) * (1 / G 0 ^ 2) + q * (1 / G t' ^ 2) - 1 / G t ^ 2) := by
    rw [← hqt]; ring
  rw [e7]; exact e6

/-- Slopes of the convex function `1 / G²`: from `t v` to `t`, and from `t' v` to `t'`. -/
theorem secant (h : Prof α G y) {t t' v : ℝ} (ht : 0 < t) (htt : t < t') (hv0 : 0 ≤ v) (hv1 : v < 1) :
    0 ≤ t' * (1 / G (t * v) ^ 2 - 1 / G t ^ 2) - t * (1 / G (t' * v) ^ 2 - 1 / G t' ^ 2) := by
  have ht' : 0 < t' := ht.trans htt
  have a1 : t * v < t := by nlinarith
  have a2 : t' * v < t' := by nlinarith
  have a3 : t * v ≤ t' * v := by nlinarith
  have m1 : t * v ∈ Ici (0 : ℝ) := mem_Ici.2 (by positivity)
  have m2 : t' * v ∈ Ici (0 : ℝ) := mem_Ici.2 (by positivity)
  have m3 : t ∈ Ici (0 : ℝ) := ht.le
  have m4 : t' ∈ Ici (0 : ℝ) := ht'.le
  have s1 := h.conv.secant_mono m1 m3 m4 a1.ne' (a1.trans htt).ne' htt.le
  have s2 := h.conv.secant_mono m4 m1 m2 (a1.trans htt).ne a2.ne a3
  have s3 : (1 / G t' ^ 2 - 1 / G (t * v) ^ 2) / (t' - t * v)
      = (1 / G (t * v) ^ 2 - 1 / G t' ^ 2) / (t * v - t') := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  have s4 := (s1.trans_eq s3).trans s2
  have p1 : 0 < t - t * v := by linarith
  have p2 : 0 < t' - t' * v := by linarith
  have s5 : (1 / G (t' * v) ^ 2 - 1 / G t' ^ 2) / (t' * v - t')
      = (1 / G t' ^ 2 - 1 / G (t' * v) ^ 2) / (t' - t' * v) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [s5, div_le_div_iff₀ p1 p2] at s4
  have p3 : 0 < 1 - v := by linarith
  have : 0 ≤ (1 - v) * (t' * (1 / G (t * v) ^ 2 - 1 / G t ^ 2) - t * (1 / G (t' * v) ^ 2 - 1 / G t' ^ 2)) := by
    linarith
  exact nonneg_of_mul_nonneg_right this p3

theorem y_scaled (h : Prof α G y) {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    HasDerivWithinAt (fun v => y (t * v)) (t * (1 / G (t * x) ^ 2)) (Ici x) x := by
  have h1 := h.y_deriv (t * x) (by positivity)
  have h2 : HasDerivWithinAt (fun v => t * v) t (Ici x) x := by
    simpa using ((hasDerivAt_id x).const_mul t).hasDerivWithinAt
  have h3 : MapsTo (fun v => t * v) (Ici x) (Ici (t * x)) := fun v hv =>
    mul_le_mul_of_nonneg_left hv ht.le
  have h4 := h1.comp x h2 h3
  rw [mul_comm] at h4
  exact h4

theorem y_scaled_cont (h : Prof α G y) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun v => y (t * v)) (Ici 0) :=
  h.y_cont.comp (by fun_prop) fun v hv => mem_Ici.2 (mul_nonneg ht.le hv)

/-- **`M` is strictly decreasing.** -/
theorem M_strictAnti (h : Prof α G y) : StrictAntiOn (M G y) (Ioi 0) := by
  intro t ht t' ht' htt
  have ht : 0 < t := ht
  have ht' : 0 < t' := ht'
  have key : 0 < (fun v : ℝ => t' ^ 2 * (y (t * v) - v * (t * (1 / G t ^ 2)))
      - t ^ 2 * (y (t' * v) - v * (t' * (1 / G t' ^ 2)))) 1 := by
    refine pos_of_rightDeriv (F := fun v : ℝ => t' ^ 2 * (y (t * v) - v * (t * (1 / G t ^ 2)))
      - t ^ 2 * (y (t' * v) - v * (t' * (1 / G t' ^ 2)))) (F' := fun v => t' ^ 2 * (t * (1 / G (t * v) ^ 2) - t * (1 / G t ^ 2))
      - t ^ 2 * (t' * (1 / G (t' * v) ^ 2) - t' * (1 / G t' ^ 2))) ?_ ?_ ?_ ?_ ?_
    · have c1 := (h.y_scaled_cont ht).mono (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0)
      have c2 := (h.y_scaled_cont ht').mono (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0)
      have c3 : ∀ c : ℝ, ContinuousOn (fun v : ℝ => v * c) (Icc 0 1) := fun c =>
        (continuous_id.mul continuous_const).continuousOn
      exact (continuousOn_const.mul (c1.sub (c3 _))).sub (continuousOn_const.mul (c2.sub (c3 _)))
    · intro x hx
      have d1 := h.y_scaled ht hx.1
      have d2 := h.y_scaled ht' hx.1
      have d3 : ∀ c : ℝ, HasDerivWithinAt (fun v => v * c) c (Ici x) x := fun c => by
        simpa using ((hasDerivAt_id x).mul_const c).hasDerivWithinAt
      exact ((d1.sub (d3 _)).const_mul _).sub ((d2.sub (d3 _)).const_mul _)
    · simp [h.y_zero]
    · intro x hx
      have := mul_nonneg (mul_pos ht ht').le (h.secant ht htt hx.1 hx.2)
      show 0 ≤ _
      linarith
    · have := mul_pos (mul_pos ht ht') (h.chord_lt ht htt)
      show 0 < _
      simp only [mul_zero]
      linarith
  simp only [mul_one, one_mul] at key
  unfold M
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Comparison of areas: if `G u ≤ H (lam u)` for `u ≤ t`, the area up to `lam t` below `1 / H²` is at most
`lam` times the area up to `t` below `1 / G²`. -/
theorem area_le {β : ℝ} {H z : ℝ → ℝ} (h : Prof α G y) (h' : Prof β H z) {lam t : ℝ} (hl : 0 < lam)
    (ht : 0 ≤ t) (hGH : ∀ u, 0 ≤ u → u ≤ t → G u ≤ H (lam * u)) : z (lam * t) ≤ lam * y t := by
  have := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (f := fun v => z (lam * v)) (f' := fun v => lam * (1 / H (lam * v) ^ 2))
    (B := fun v => lam * y v) (B' := fun v => lam * (1 / G v ^ 2))
    ((h'.y_scaled_cont hl).mono Icc_subset_Ici_self) (fun x hx => h'.y_scaled hl hx.1)
    (by simp [h.y_zero, h'.y_zero]) ((h.y_cont.mono Icc_subset_Ici_self).const_smul lam |>.congr fun _ _ => rfl)
    (fun x hx => (h.y_deriv x hx.1).const_mul lam) (fun x hx => by
      have a1 := h.G_pos hx.1
      have a2 := hGH x hx.1 hx.2.le
      gcongr)
  exact this ⟨ht, le_rfl⟩

theorem y_le (h : Prof α G y) {t : ℝ} (ht : 0 ≤ t) : y t ≤ t * (1 / α ^ 2) := by
  have hc : ContinuousOn (fun v : ℝ => v * (1 / α ^ 2)) (Icc 0 t) := (continuous_mul_const _).continuousOn
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun v : ℝ => v * (1 / α ^ 2)) (1 / α ^ 2) (Ici x) x := fun x => by
    have := ((hasDerivAt_id x).mul_const (1 / α ^ 2)).hasDerivWithinAt (s := Ici x)
    rwa [one_mul] at this
  have hb : ∀ x, 0 ≤ x → 1 / G x ^ 2 ≤ 1 / α ^ 2 := by
    intro x hx
    have a1 := h.pos
    have a2 : α ≤ G x := by rw [← h.zero]; exact h.mono (mem_Ici.2 le_rfl) hx hx
    gcongr
  have h0 : y 0 ≤ 0 * (1 / α ^ 2) := by rw [h.y_zero, zero_mul]
  exact image_le_of_deriv_right_le_deriv_boundary (h.y_cont.mono Icc_subset_Ici_self)
    (fun x hx => h.y_deriv x hx.1) h0 hc (fun x _ => hd x) (fun x hx => hb x hx.1) ⟨ht, le_rfl⟩

theorem M_cont (h : Prof α G y) : ContinuousOn (M G y) (Ioi 0) := by
  have h1 : ContinuousOn y (Ioi 0) := h.y_cont.mono Ioi_subset_Ici_self
  have h2 : ContinuousOn G (Ioi 0) := h.G_cont.mono Ioi_subset_Ici_self
  have h3 : ContinuousOn (fun t : ℝ => t) (Ioi 0) := continuousOn_id
  have h4 : ContinuousOn (fun t => 1 / G t ^ 2) (Ioi 0) :=
    ContinuousOn.div continuousOn_const (h2.pow 2) fun t ht => pow_ne_zero 2 (h.G_pos (le_of_lt ht)).ne'
  have h5 : ContinuousOn (fun t : ℝ => t ^ 2) (Ioi 0) := h3.pow 2
  have h6 : ContinuousOn (fun t => y t - t * (1 / G t ^ 2)) (Ioi 0) := h1.sub (h3.mul h4)
  exact ContinuousOn.div h6 h5 fun t ht => pow_ne_zero 2 (ne_of_gt ht)

/-- `M` takes every value between `0` and any of its values. -/
theorem exists_root (h : Prof α G y) {p m : ℝ} (hp : 0 < p) (hm : 0 < m) (hpm : m ≤ M G y p) :
    ∃ t, 0 < t ∧ M G y t = m := by
  have hα := h.pos
  set T := max p (1 / (α ^ 2 * m)) with hT
  have hT0 : 0 < T := hp.trans_le (le_max_left _ _)
  have hTm : M G y T ≤ m := by
    have h1 := h.y_le hT0.le
    have h2 := h.G_pos hT0.le
    have h3 : 1 / (α ^ 2 * m) ≤ T := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at h3
    unfold M
    rw [div_le_iff₀ (by positivity)]
    have h4 : 0 ≤ T * (1 / G T ^ 2) := by positivity
    have h5 : T * (1 / α ^ 2) ≤ m * T ^ 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨t, ⟨ht1, -⟩, ht⟩ := intermediate_value_Icc' (le_max_left p _)
    (h.M_cont.mono fun x hx => mem_Ioi.2 (hp.trans_le hx.1)) ⟨hTm, hpm⟩
  exact ⟨t, hp.trans_le ht1, ht⟩

/-- The area is determined by `G`. -/
theorem area_unique {z : ℝ → ℝ} {t : ℝ} (h : Prof α G y) {H : ℝ → ℝ} (h' : Prof α H z)
    (ht : 0 ≤ t) (hGH : ∀ u, 0 ≤ u → u ≤ t → G u = H u) : y t = z t := by
  refine eq_of_has_deriv_right_eq (a := 0) (b := t) (f' := fun x => 1 / G x ^ 2)
    (fun x hx => h.y_deriv x hx.1) (fun x hx => ?_)
    (h.y_cont.mono Icc_subset_Ici_self) (h'.y_cont.mono Icc_subset_Ici_self)
    (by rw [h.y_zero, h'.y_zero]) t ⟨ht, le_rfl⟩
  rw [hGH x hx.1 hx.2.le]
  exact h'.y_deriv x hx.1

end Prof

end Priority
