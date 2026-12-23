import BoldPlay.Common

/-!
# Win chance above `1 / 2`

Here `r < 1`. The cost function `C` with inflation (`p = A * p₀`, `A = 1 + a`) is compared with the
cost function `D` without inflation (`p₀ = 1 / (1 + r)`): `min 1 (A * D) ≤ C ≤ A * D + a / r`.
-/

namespace BoldPlay

open Filter Topology

variable {r p₀ w L A : ℝ} {C D : ℝ → ℝ}

/-- The assumptions of this file. -/
structure Pair (r p₀ w L A : ℝ) (C D : ℝ → ℝ) : Prop where
  h : Par r (A * p₀) w L
  h₀ : Par r p₀ w L
  fair : p₀ * (1 + r) = 1
  A1 : 1 ≤ A
  Ar : A ≤ 1 + r
  r1 : r < 1
  L1 : L ≤ 1
  hC : Prof (A * p₀) w C
  hCN : Next r (A * p₀) L C C
  hD : Prof p₀ w D
  hDN : Next r p₀ L D D
  sub : SubAdd D
  split : Split r L D

namespace Pair

theorem D_mid (H : Pair r p₀ w L A C D) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    D (1 + L * x) = 1 + r * D x := by
  rw [H.hDN x h0 h1, min_eq_right]
  have e : 1 / p₀ = 1 + r := by rw [div_eq_iff H.h₀.p0.ne']; linarith [H.fair]
  rw [e]
  have := mul_le_mul_of_nonneg_left (H.hD.le_one h0 h1) H.h.r0.le
  linarith

theorem D_unit (H : Pair r p₀ w L A C D) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    D (w * (1 + L * x)) = p₀ * (1 + r * D x) := by
  have hL := H.h.L0
  rw [H.hD.hom _ (by positivity), H.D_mid h0 h1]

theorem C_unit (H : Pair r p₀ w L A C D) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    C (w * (1 + L * x)) = min 1 (A * p₀ * (1 + r * C x)) :=
  next_unit H.h H.hC H.hCN h0 h1

/-- Upper bound `(U)`. -/
theorem upper (H : Pair r p₀ w L A C D) :
    ∀ z, 0 ≤ z → z ≤ 1 → C z ≤ A * D z + (A - 1) / r := by
  have hr := H.h.r0
  have hw := H.h.w0
  have hp₀ := H.h₀.p0
  have hA : 0 < A := by linarith [H.A1]
  have hb : 0 ≤ (A - 1) / r := div_nonneg (by linarith [H.A1]) hr.le
  have hbr : (A - 1) / r * r = A - 1 := div_mul_cancel₀ _ hr.ne'
  have hb2 : A - 1 ≤ (A - 1) / r := by
    rw [le_div_iff₀ hr]; nlinarith [H.A1, H.r1]
  have key := contract (fun z : ℝ => 0 ≤ z ∧ z ≤ 1) (fun z => C z - (A * D z + (A - 1) / r)) p₀ 1
    hp₀.le H.h₀.p1 (fun z hz => by
      linarith [H.hC.le_one hz.1 hz.2, mul_nonneg hA.le (H.hD.nonneg hz.1)]) ?_
  · intro z h0 h1; linarith [key z ⟨h0, h1⟩]
  rintro K hK ih z ⟨h0, h1⟩
  -- the main point: `A * (C y - D y) ≤ (A - 1) + (A - 1) / r + K`
  have main : ∀ y, 0 ≤ y → y ≤ 1 → A * (C y - D y) ≤ (A - 1) + (A - 1) / r + K := by
    intro y h0 h1
    have e1 := ih y ⟨h0, h1⟩
    have e2 := mul_le_mul_of_nonneg_left (H.hC.le_one h0 h1) (by linarith [H.A1] : 0 ≤ A - 1)
    linarith
  have e0 : p₀ * ((A - 1) + (A - 1) / r) = (A - 1) / r := by
    linear_combination (A - 1) / r * H.fair - p₀ * hbr
  show C z - (A * D z + (A - 1) / r) ≤ p₀ * K
  rcases le_or_gt z w with hz | hz
  · have e1 := mul_le_mul_of_nonneg_left (main (z / w) (by positivity) ((div_le_one hw).2 hz))
      hp₀.le
    rw [H.hC.hom_div hw h0, H.hD.hom_div hw h0]
    linarith
  · obtain ⟨x, hx0, hx1, rfl⟩ := exists_unit H.h hz.le h1
    have e1 := mul_le_mul_of_nonneg_left (main x hx0 hx1) (mul_nonneg hp₀.le hr.le)
    have e2 : C (w * (1 + L * x)) ≤ A * p₀ * (1 + r * C x) := by
      rw [H.C_unit hx0 hx1]; exact min_le_right _ _
    rw [H.D_unit hx0 hx1]
    have e3 : p₀ * r * ((A - 1) + (A - 1) / r + K) = A - 1 + p₀ * r * K := by
      linear_combination r * e0 + hbr
    have e4 : p₀ * r * K ≤ p₀ * K :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp₀.le H.r1.le) hK
    linarith

theorem D_le_C (H : Pair r p₀ w L A C D) : ∀ z, 0 ≤ z → z ≤ 1 → D z ≤ C z := by
  have hr := H.h.r0
  have hw := H.h.w0
  have hp₀ := H.h₀.p0
  have hp := H.h.p0
  have hpp : p₀ ≤ A * p₀ := le_mul_of_one_le_left hp₀.le H.A1
  have key := contract (fun z : ℝ => 0 ≤ z ∧ z ≤ 1) (fun z => D z - C z) (A * p₀) 1
    hp.le H.h.p1 (fun z hz => by
      linarith [H.hD.le_one hz.1 hz.2, H.hC.nonneg hz.1]) ?_
  · intro z h0 h1; linarith [key z ⟨h0, h1⟩]
  rintro K hK ih z ⟨h0, h1⟩
  show D z - C z ≤ A * p₀ * K
  have hpK := mul_nonneg hp.le hK
  rcases le_or_gt z w with hz | hz
  · have hy0 : 0 ≤ z / w := by positivity
    have e1 := mul_le_mul_of_nonneg_left (ih (z / w) ⟨hy0, (div_le_one hw).2 hz⟩) hp.le
    have e2 := mul_le_mul_of_nonneg_right hpp (H.hD.nonneg hy0)
    rw [H.hC.hom_div hw h0, H.hD.hom_div hw h0]
    linarith
  · have hD1 := H.hD.le_one h0 h1
    obtain ⟨x, hx0, hx1, rfl⟩ := exists_unit H.h hz.le h1
    have e1 := mul_le_mul_of_nonneg_left (ih x ⟨hx0, hx1⟩) (mul_nonneg hp.le hr.le)
    have e2 := mul_le_mul_of_nonneg_right hpp
      (add_nonneg zero_le_one (mul_nonneg hr.le (H.hD.nonneg hx0)))
    have e4 : A * p₀ * r * K ≤ A * p₀ * K :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le H.r1.le) hK
    rw [H.D_unit hx0 hx1] at hD1 ⊢
    rw [H.C_unit hx0 hx1, sub_le_iff_le_add, ← sub_le_iff_le_add']
    exact le_min (by linarith) (by linarith)

/-- Lower bound `(L)`. -/
theorem lower (H : Pair r p₀ w L A C D) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    min 1 (A * D z) ≤ C z := by
  have hr := H.h.r0
  have hw := H.h.w0
  have hp := H.h.p0
  rcases le_or_gt z w with hz | hz
  · have e := mul_le_mul_of_nonneg_left
      (H.D_le_C (z / w) (by positivity) ((div_le_one hw).2 hz)) hp.le
    rw [H.hC.hom_div hw h0, H.hD.hom_div hw h0]
    exact (min_le_right _ _).trans (by linarith)
  · obtain ⟨x, hx0, hx1, rfl⟩ := exists_unit H.h hz.le h1
    have e := mul_le_mul_of_nonneg_left (H.D_le_C x hx0 hx1) (mul_nonneg hp.le hr.le)
    rw [H.C_unit hx0 hx1, H.D_unit hx0 hx1]
    exact min_le_min_left _ (by linarith)

theorem lower' (H : Pair r p₀ w L A C D) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) (hz : C z < 1) :
    A * D z ≤ C z := by
  rcases min_le_iff.1 (H.lower h0 h1) with h | h
  · linarith
  · exact h

/-- What is left after a bold loss is overpriced by at most `A * D`. -/
theorem rest (H : Pair r p₀ w L A C D) {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1) :
    1 + r * C X ≤ A * D (1 + L * X) := by
  have hr := H.h.r0
  have e1 := mul_le_mul_of_nonneg_left (H.upper X h0 h1) hr.le
  have hbr : r * ((A - 1) / r) = A - 1 := mul_div_cancel₀ _ hr.ne'
  rw [H.D_mid h0 h1]
  linarith

/-- `(R)` for `D`. -/
theorem D_ratio (H : Pair r p₀ w L A C D) {u : ℝ} (hu : 0 ≤ u) : r * D u ≤ D (L * u) := by
  have hL := H.h.L0
  have e1 := H.sub u (L * u) hu (by positivity)
  have e2 : u + L * u = u / w := by rw [div_eq_mul_one_div, H.h.L_eq]; ring
  have e3 := H.hD.hom_div H.h.w0 hu
  have e4 : D (u / w) = (1 + r) * D u := by
    rw [e3, ← mul_assoc, mul_comm (1 + r), H.fair, one_mul]
  rw [e2, e4] at e1
  linarith

/-- If `p ≥ r`, the test is passed. -/
theorem test_of_ge (H : Pair r p₀ w L A C D) (hpr : r ≤ A * p₀) : C (1 / L) ≤ 1 / r := by
  have hr := H.h.r0
  have hw := H.h.w0
  have hL := H.h.L0
  have hp := H.h.p0
  have hp₀ := H.h₀.p0
  have hA : 0 < A := by linarith [H.A1]
  rcases le_or_gt (1 / L) (1 / w) with h1 | h1
  · have := H.hC.mono _ _ (by positivity) h1
    rw [H.hC.at_inv hp hw] at this
    exact this.trans (one_div_le_one_div_of_le hr hpr)
  · have hu : 0 < 1 / L := by positivity
    obtain ⟨k, k1, k2⟩ := exists_scale hw H.h.w1 hu
    have hk : 1 ≤ k := by
      by_contra hc
      have : 1 ≤ w ^ k := by
        have := zpow_le_zpow_right_of_le_one₀ hw H.h.w1.le (by omega : k ≤ 0)
        simpa using this
      have := mul_le_mul_of_nonneg_right this hu.le
      linarith
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    have eC := H.hC.hom_zpow hp hw (n + 1 : ℕ) hu.le
    have eD := H.hD.hom_zpow hp₀ hw (n + 1 : ℕ) hu.le
    rw [zpow_natCast] at eC eD k1 k2
    rw [zpow_natCast] at eC eD
    rw [H.h.L_eq] at k2
    -- compare at the scaled point
    obtain ⟨x, hx⟩ : ∃ x, x = (w ^ (n + 1) * (1 / L) - 1) / L := ⟨_, rfl⟩
    have ex : w ^ (n + 1) * (1 / L) = 1 + L * x := by rw [hx, mul_div_cancel₀ _ hL.ne']; ring
    have hx0 : 0 ≤ x := by rw [hx]; exact div_nonneg (by linarith) hL.le
    have hx1 : x ≤ 1 := by rw [hx, div_le_one hL]; linarith
    have e1 := H.rest hx0 hx1
    have e2 : C (1 + L * x) ≤ 1 + r * C x := by
      rw [H.hCN x hx0 hx1]; exact min_le_right _ _
    rw [← ex, eD] at e1
    rw [← ex, eC] at e2
    have hCn := H.hC.nonneg hu.le
    have e3 : C (1 / L) ≤ D (1 / L) := by
      have hpn : 0 < A * p₀ ^ (n + 1) := by positivity
      refine le_of_mul_le_mul_left ?_ hpn
      have e4 : (A * p₀) ^ (n + 1) = A ^ n * (A * p₀ ^ (n + 1)) := by ring
      have e5 : A * p₀ ^ (n + 1) * C (1 / L) ≤ A ^ n * (A * p₀ ^ (n + 1) * C (1 / L)) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ H.A1)
      rw [e4] at e2
      linarith
    have e6 := H.D_ratio hu.le
    rw [mul_one_div_cancel hL.ne', H.hD.one] at e6
    rw [le_div_iff₀ hr]
    have := mul_le_mul_of_nonneg_left e3 hr.le
    linarith

/-- One improvement step for the subadditivity of `C`. -/
theorem sub_step (H : Pair r p₀ w L A C D) (hB : C (1 / L) ≤ 1 / r) {K : ℝ} (hK : 0 ≤ K)
    (hK1 : K ≤ 1) (hS : ∀ u v, 0 ≤ u → 0 ≤ v → (1 - K) * C (u + v) ≤ C u + C v) :
    ∀ u v, 0 ≤ u → 0 ≤ v → (1 - 2 * r / (1 + r) * K) * C (u + v) ≤ C u + C v := by
  have h := H.h
  have hr := h.r0
  have hw := h.w0
  have hL := h.L0
  have hp := h.p0
  have hC := H.hC
  have hK' : 0 ≤ 1 - K := by linarith
  have h1L : 0 ≤ 1 / L := by positivity
  have hrB : r * C (1 / L) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hB hr.le
    rwa [mul_one_div_cancel hr.ne'] at this
  have hinv : 1 / (A * p₀) ≤ 1 + r := by rw [div_le_iff₀ hp]; linarith [h.pr]
  -- `(R)` with an error
  have hR : ∀ u, 0 ≤ u → r * (1 - K) * C u ≤ C (L * u) := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hu
    · simp [hC.zero]
    have := scale (α := -1) (β := -(r * (1 - K))) (γ := 0) (a := L * u) (b := u) (c := 0) hC hC hC
      hp hw h.w1 (by positivity) hu.le le_rfl (fun t ht h1 h2 => by
        rw [h.L_eq] at h2
        have ex : t * (L * u) = 1 + L * (t * u - 1 / L) := by field_simp; ring
        have hx0 : 0 ≤ t * u - 1 / L := by
          rw [sub_nonneg, div_le_iff₀ hL]; linarith
        have hx1 : t * u - 1 / L ≤ 1 := by
          rw [ex] at h2
          exact le_of_mul_le_mul_left (by linarith) hL
        have hn : 0 ≤ C (t * u) := hC.nonneg (by positivity)
        have b1 : r * (1 - K) * C (t * u) ≤ 1 / (A * p₀) := by
          have e1 : t * u ≤ 1 / L / w := by
            rw [div_div, le_div_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_left h2 hw.le
            linarith [h.wL]
          have e2 := hC.mono _ _ (by positivity) e1
          have e3 := hC.hom_div hw h1L
          have e4 : r * (A * p₀ * C (t * u)) ≤ 1 := by
            refine le_trans ?_ hrB
            rw [e3]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hp.le) hr.le
          have e5 : 0 ≤ K * (r * (A * p₀ * C (t * u))) := by positivity
          rw [le_div_iff₀ hp]
          linarith
        have b2 : r * (1 - K) * C (t * u) ≤ 1 + r * C (t * u - 1 / L) := by
          have := mul_le_mul_of_nonneg_left (hS (1 / L) (t * u - 1 / L) h1L hx0) hr.le
          rw [add_sub_cancel] at this
          linarith
        have := le_min b1 b2
        rw [← H.hCN _ hx0 hx1, ← ex] at this
        linarith)
    linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 2 * r / (1 + r) := ⟨_, rfl⟩
  have hθ1 : θ * (1 + r) = 2 * r := by rw [hθ]; field_simp
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθK : 0 ≤ θ * K := mul_nonneg hθ0 hK
  rw [← hθ]
  -- how the improvement comes about
  have fin : ∀ c Y S, 1 ≤ c → c ≤ 1 + r → c ≤ 1 + Y → 1 + (1 - K) ^ 2 * Y ≤ S →
      (1 - θ * K) * c ≤ S := by
    intro c Y S c1 c2 c3 c4
    have e1 : (1 - K) ^ 2 * (c - 1) ≤ (1 - K) ^ 2 * Y :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 0 ≤ K * ((2 - θ) * (1 + r - c)) := by
      have : 0 ≤ 2 - θ := by
        by_contra hc
        nlinarith [not_le.1 hc]
      exact mul_nonneg hK (mul_nonneg this (by linarith))
    have e3 : 0 ≤ K ^ 2 * (c - 1) := mul_nonneg (by positivity) (by linarith)
    have e4 : K * ((2 - θ) * (1 + r - c)) = K * (θ * c - 2 * (c - 1)) := by
      linear_combination -K * hθ1
    rw [e4] at e2
    linarith
  have aux : ∀ u v, 0 ≤ u → 0 ≤ v → 1 ≤ u + v → u + v ≤ 1 / w → (1 ≤ u ∨ u < 1 ∧ 1 ≤ C u) →
      (1 - θ * K) * C (u + v) ≤ C u + C v := by
    intro u v hu hv h1 h2 hcase
    rw [h.L_eq] at h2
    have hCv := hC.nonneg hv
    obtain ⟨X, hX⟩ : ∃ X, X = (u + v - 1) / L := ⟨_, rfl⟩
    have eX : u + v = 1 + L * X := by rw [hX, mul_div_cancel₀ _ hL.ne']; ring
    have hX0 : 0 ≤ X := by rw [hX]; exact div_nonneg (by linarith) hL.le
    have hX1 : X ≤ 1 := by rw [hX, div_le_one hL]; linarith
    have ec := H.hCN X hX0 hX1
    rw [← eX] at ec
    have c1 : 1 ≤ C (u + v) := by rw [← hC.one]; exact hC.mono _ _ zero_le_one h1
    have c2 : C (u + v) ≤ 1 / (A * p₀) := by rw [ec]; exact min_le_left _ _
    have c3 : C (u + v) ≤ 1 + r * C X := by rw [ec]; exact min_le_right _ _
    have hy0 : 0 ≤ v / L := div_nonneg hv hL.le
    have e3 := hR (v / L) hy0
    rw [mul_div_cancel₀ _ hL.ne'] at e3
    rcases hcase with hu1 | ⟨hu1, hCu⟩
    · have hx0 : 0 ≤ (u - 1) / L := div_nonneg (by linarith) hL.le
      have eX2 : X = (u - 1) / L + v / L := by rw [hX]; field_simp; ring
      have e2 : C u = min (1 / (A * p₀)) (1 + r * C ((u - 1) / L)) := by
        rw [← H.hCN _ hx0 (by linarith)]; congr 1; field_simp; ring
      rcases min_choice (1 / (A * p₀)) (1 + r * C ((u - 1) / L)) with hm | hm
      · rw [hm] at e2
        have : 0 ≤ θ * K * C (u + v) := mul_nonneg hθK (by linarith)
        linarith
      · rw [hm] at e2
        refine fin _ (r * C X) _ c1 (c2.trans hinv) c3 ?_
        have i1 := mul_le_mul_of_nonneg_left (hS _ _ hx0 hy0) (mul_nonneg hr.le hK')
        rw [← eX2] at i1
        have i2 : 0 ≤ K * (r * C ((u - 1) / L)) :=
          mul_nonneg hK (mul_nonneg hr.le (hC.nonneg hx0))
        have i3 : (1 - K) ^ 2 * (r * C X) = r * (1 - K) * ((1 - K) * C X) := by ring
        rw [i3, e2]
        linarith
    · refine fin _ (r * C X) _ c1 (c2.trans hinv) c3 ?_
      have hXv : X ≤ v / L := by rw [hX]; exact div_le_div_of_nonneg_right (by linarith) hL.le
      have i1 := mul_le_mul_of_nonneg_left (hC.mono X _ hX0 hXv) (mul_nonneg hr.le hK')
      have i2 : 0 ≤ K * (1 - K) * (r * C X) :=
        mul_nonneg (mul_nonneg hK hK') (mul_nonneg hr.le (hC.nonneg hX0))
      have i3 : (1 - K) ^ 2 * (r * C X) = r * (1 - K) * C X - K * (1 - K) * (r * C X) := by ring
      rw [i3]
      linarith
  have mid : ∀ u v, 0 ≤ u → 0 ≤ v → 1 ≤ u + v → u + v ≤ 1 / w →
      (1 - θ * K) * C (u + v) ≤ C u + C v := by
    intro u v hu hv h1 h2
    by_cases cu : 1 ≤ u ∨ u < 1 ∧ 1 ≤ C u
    · exact aux u v hu hv h1 h2 cu
    by_cases cv : 1 ≤ v ∨ v < 1 ∧ 1 ≤ C v
    · have := aux v u hv hu (by linarith) (by linarith) cv
      rwa [add_comm v u, add_comm (C v)] at this
    -- both chances and both costs are below `1`
    have hu1 : u < 1 := by by_contra hc; exact cu (Or.inl (not_lt.1 hc))
    have hv1 : v < 1 := by by_contra hc; exact cv (Or.inl (not_lt.1 hc))
    have hCu : C u < 1 := by by_contra hc; exact cu (Or.inr ⟨hu1, not_lt.1 hc⟩)
    have hCv : C v < 1 := by by_contra hc; exact cv (Or.inr ⟨hv1, not_lt.1 hc⟩)
    rw [h.L_eq] at h2
    obtain ⟨X, hX⟩ : ∃ X, X = (u + v - 1) / L := ⟨_, rfl⟩
    have eX : u + v = 1 + L * X := by rw [hX, mul_div_cancel₀ _ hL.ne']; ring
    have hX0 : 0 ≤ X := by rw [hX]; exact div_nonneg (by linarith) hL.le
    have hX1 : X ≤ 1 := by rw [hX, div_le_one hL]; linarith
    have e1 := H.lower' hu hu1.le hCu
    have e2 := H.lower' hv hv1.le hCv
    have e3 := mul_le_mul_of_nonneg_left (H.sub u v hu hv) (by linarith [H.A1] : 0 ≤ A)
    have e4 := H.rest hX0 hX1
    have e5 : C (u + v) ≤ 1 + r * C X := by rw [eX, H.hCN X hX0 hX1]; exact min_le_right _ _
    rw [← eX] at e4
    have : 0 ≤ θ * K * C (u + v) := mul_nonneg hθK (hC.nonneg (by linarith))
    linarith
  intro u v hu hv
  rcases (add_nonneg hu hv).eq_or_lt with h0 | h0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, hC.zero]
  have := scale (α := 1 - θ * K) (β := 1) (γ := 1) (a := u + v) (b := u) (c := v) hC hC hC hp hw
    h.w1 h0 hu hv (fun t ht h1 h2 => by
      rw [mul_add] at h1 h2 ⊢
      linarith [mid (t * u) (t * v) (by positivity) (by positivity) h1 h2])
  linarith

/-- `(S)`: the test implies that `C` is subadditive. -/
theorem subAdd (H : Pair r p₀ w L A C D) (hB : C (1 / L) ≤ 1 / r) : SubAdd C := by
  have hr := H.h.r0
  have h0 : 0 ≤ 2 * r / (1 + r) := by positivity
  have h1 : 2 * r / (1 + r) < 1 := by rw [div_lt_one (by linarith)]; linarith [H.r1]
  have key : ∀ n : ℕ, ∀ u v, 0 ≤ u → 0 ≤ v →
      (1 - (2 * r / (1 + r)) ^ n) * C (u + v) ≤ C u + C v := by
    intro n
    induction n with
    | zero =>
      intro u v hu hv
      simpa using add_nonneg (H.hC.nonneg hu) (H.hC.nonneg hv)
    | succ n ih =>
      rw [pow_succ']
      exact H.sub_step hB (by positivity) (pow_le_one₀ h0 h1.le) ih
  intro u v hu hv
  have hl : Tendsto (fun n : ℕ => (1 - (2 * r / (1 + r)) ^ n) * C (u + v)) atTop
      (𝓝 ((1 - 0) * C (u + v))) :=
    ((tendsto_const_nhds).sub (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)).mul_const _
  rw [sub_zero, one_mul] at hl
  exact le_of_tendsto' hl fun n => key n u v hu hv

/-- `(T)`: the test implies `Split`. -/
theorem split_of_test (H : Pair r p₀ w L A C D) (hB : C (1 / L) ≤ 1 / r) : Split r L C := by
  have hS := H.subAdd hB
  have h := H.h
  have hr := h.r0
  have hL := h.L0
  have hC := H.hC
  have mid : ∀ u v, 0 ≤ v → v ≤ u → 1 ≤ u + L * v → u + L * v ≤ 1 / w →
      C (u + L * v) ≤ C u + r * C v := by
    intro u v hv huv h1 h2
    have hu : 0 ≤ u := hv.trans huv
    rw [h.L_eq] at h2
    obtain ⟨X, hX⟩ : ∃ X, X = (u + L * v - 1) / L := ⟨_, rfl⟩
    have eX : u + L * v = 1 + L * X := by rw [hX, mul_div_cancel₀ _ hL.ne']; ring
    have hX0 : 0 ≤ X := by rw [hX]; exact div_nonneg (by linarith) hL.le
    have hX1 : X ≤ 1 := by rw [hX, div_le_one hL]; linarith
    rcases le_or_gt 1 u with hu1 | hu1
    · have hx0 : 0 ≤ (u - 1) / L := div_nonneg (by linarith) hL.le
      have e1 : X = (u - 1) / L + v := by rw [hX]; field_simp; ring
      have e2 : C u = min (1 / (A * p₀)) (1 + r * C ((u - 1) / L)) := by
        rw [← H.hCN _ hx0 (by linarith)]; congr 1; field_simp; ring
      rw [eX, H.hCN X hX0 hX1, e1, e2]
      refine (min_le_min_left _ ?_).trans (min_add_le (mul_nonneg hr.le (hC.nonneg hv)))
      have := mul_le_mul_of_nonneg_left (hS _ _ hx0 hv) hr.le
      linarith
    have e5 : C (u + L * v) ≤ 1 + r * C X := by rw [eX, H.hCN X hX0 hX1]; exact min_le_right _ _
    rcases le_or_gt 1 (C u) with hCu | hCu
    · have hXv : X ≤ v := by
        by_contra hc
        have := mul_lt_mul_of_pos_left (not_le.1 hc) hL
        linarith
      have := mul_le_mul_of_nonneg_left (hC.mono X v hX0 hXv) hr.le
      linarith
    have hCv := (hC.mono v u hv huv).trans_lt hCu
    have hA : 0 ≤ A := by linarith [H.A1]
    have e1 := H.lower' hu hu1.le hCu
    have e2 := mul_le_mul_of_nonneg_left (H.lower' hv (huv.trans hu1.le) hCv) hr.le
    have e3 := mul_le_mul_of_nonneg_left (H.split u v hv huv) hA
    have e4 := H.rest hX0 hX1
    rw [← eX] at e4
    linarith
  intro u v hv huv
  have hu : 0 ≤ u := hv.trans huv
  have hLv : 0 ≤ L * v := by positivity
  rcases (add_nonneg hu hLv).eq_or_lt with h0 | h0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, hC.zero]
  have := scale (α := 1) (β := 1) (γ := r) (a := u + L * v) (b := u) (c := v) hC hC hC h.p0 h.w0
    h.w1 h0 hu hv (fun t ht h1 h2 => by
      have e : t * (u + L * v) = t * u + L * (t * v) := by ring
      rw [e] at h1 h2 ⊢
      linarith [mid (t * u) (t * v) (by positivity) (mul_le_mul_of_nonneg_left huv ht.le) h1 h2])
  linarith

end Pair

end BoldPlay
