import Priority.Wait
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The queue gives a concave profile; the first-order condition

`b` is an equilibrium if and only if `M(b_i) = 1 / (C_i W₀)` for every class `i`.
-/

namespace Priority

open Finset Filter Topology

variable {N : ℕ} {Q : Queue N} {b : Fin N → ℝ}

theorem L_le_one (hb : ∀ i, 0 < b i) (t : ℝ) : L Q b t ≤ 1 := by
  rw [L_eq hb, sub_le_self_iff]
  exact sum_nonneg fun k _ => mul_nonneg (Q.load_pos k).le (le_max_right _ _)

theorem L_eq_one (hb : ∀ i, 0 < b i) {t : ℝ} (h : ∀ k, b k ≤ t) : L Q b t = 1 := by
  rw [L_eq hb, sub_eq_self]
  refine sum_eq_zero fun k _ => ?_
  rw [max_eq_right, mul_zero]
  rw [sub_nonpos, one_le_div (hb k)]; exact h k

theorem L_mono (hb : ∀ i, 0 < b i) : Monotone (L Q b) := by
  intro u t hut
  rw [L_eq hb, L_eq hb]
  refine sub_le_sub_left (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (Q.load_pos k).le) _
  have := div_le_div_of_nonneg_right hut (hb k).le
  exact max_le_max (by linarith) le_rfl

/-- `L` is strictly increasing up to the highest rate. -/
theorem L_lt (hb : ∀ i, 0 < b i) {u t : ℝ} (hut : u < t) {k : Fin N} (hk : t ≤ b k) : L Q b u < L Q b t := by
  rw [L_eq hb, L_eq hb]
  refine sub_lt_sub_left (sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (Q.load_pos j).le)
    ⟨k, mem_univ _, mul_lt_mul_of_pos_left ?_ (Q.load_pos k)⟩) _
  · have := div_le_div_of_nonneg_right hut.le (hb j).le
    exact max_le_max (by linarith) le_rfl
  · have h1 := div_lt_div_of_pos_right hut (hb k)
    have h2 : t / b k ≤ 1 := (div_le_one (hb k)).2 hk
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith

theorem L_concave (hb : ∀ i, 0 < b i) : ConcaveOn ℝ (Set.Ici 0) (L Q b) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x _ z _ p q hp hq hpq
  simp only [smul_eq_mul]
  rw [L_eq hb, L_eq hb, L_eq hb]
  have : ∑ k, Q.load k * max (1 - (p * x + q * z) / b k) 0
      ≤ ∑ k, (p * (Q.load k * max (1 - x / b k) 0) + q * (Q.load k * max (1 - z / b k) 0)) := by
    refine sum_le_sum fun k _ => ?_
    have h1 : max (1 - (p * x + q * z) / b k) 0 ≤ p * max (1 - x / b k) 0 + q * max (1 - z / b k) 0 := by
      refine max_le ?_ ?_
      · have e : 1 - (p * x + q * z) / b k = p * (1 - x / b k) + q * (1 - z / b k) := by
          rw [add_div, mul_div_assoc, mul_div_assoc]; linear_combination -hpq
        rw [e]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hq)
      · exact add_nonneg (mul_nonneg hp (le_max_right _ _)) (mul_nonneg hq (le_max_right _ _))
    have := mul_le_mul_of_nonneg_left h1 (Q.load_pos k).le
    linarith
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at this
  linear_combination this + hpq

theorem L_inc [Nonempty (Fin N)] (hb : ∀ i, 0 < b i) {t : ℝ} (ht : 0 < t) :
    1 - ∑ k, Q.load k < L Q b t := by
  obtain ⟨k⟩ := ‹Nonempty (Fin N)›
  rw [← L_zero hb]
  exact (L_lt hb (lt_min ht (hb k)) (min_le_right _ _)).trans_le (L_mono hb (min_le_left _ _))

/-- `y(a) = a W(a) / W₀`. -/
noncomputable def area (Q : Queue N) (W : ℝ → ℝ) (a : ℝ) : ℝ := a * W a / Q.W0

theorem queue_prof [Nonempty (Fin N)] (hb : ∀ i, 0 < b i) {W : ℝ → ℝ} (hW : IsWait Q b W) :
    Prof (1 - ∑ k, Q.load k) (L Q b) (area Q W) := by
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (area Q W) (1 / L Q b t ^ 2) (Set.Ici 0) t := by
    intro t ht
    have h1 := (Y_deriv hb hW ht).div_const Q.W0
    have h2 : Q.W0 / L Q b t ^ 2 / Q.W0 = 1 / L Q b t ^ 2 := by
      have := Q.W0_pos.ne'
      field_simp
    rw [h2] at h1
    exact h1
  exact {
    pos := alpha_pos Q
    zero := L_zero hb
    conc := L_concave hb
    mono := (L_mono hb).monotoneOn _
    inc := fun t ht => L_inc hb ht
    G_cont := (L_continuous hb).continuousOn
    y_zero := by simp [area]
    y_cont := fun t ht => (hd t ht).continuousWithinAt
    y_deriv := fun t ht => (hd t ht).mono (Set.Ici_subset_Ici.2 ht) }

theorem W_deriv (hb : ∀ i, 0 < b i) {W : ℝ → ℝ} (hW : IsWait Q b W) {a : ℝ} (ha : 0 < a) :
    HasDerivAt W (-(Q.W0 * M (L Q b) (area Q W) a)) a := by
  have h1 := (Y_hasDerivAt hb hW ha).div (hasDerivAt_id a) ha.ne'
  have h2 : W =ᶠ[𝓝 a] (fun t => t * W t) / id := by
    filter_upwards [lt_mem_nhds ha] with t ht
    simp only [Pi.div_apply, id]
    field_simp
  have h3 := h1.congr_of_eventuallyEq h2
  convert h3 using 1
  have := Q.W0_pos.ne'
  have := (L_pos (Q := Q) hb ha.le).ne'
  simp only [M, area, id]
  field_simp
  ring

/-- In an equilibrium `M(b_i) = 1 / (C_i W₀)`. -/
theorem first_order (hb : ∀ i, 0 < b i) {W : ℝ → ℝ} (hW : IsWait Q b W) {i : Fin N}
    (h : ∀ a, 0 < a → Q.cost i * W (b i) + b i ≤ Q.cost i * W a + a) :
    M (L Q b) (area Q W) (b i) = 1 / (Q.cost i * Q.W0) := by
  have hmin : IsLocalMin (fun a => Q.cost i * W a + a) (b i) := by
    filter_upwards [lt_mem_nhds (hb i)] with a ha using h a ha
  have hd := ((W_deriv hb hW (hb i)).const_mul (Q.cost i)).add (hasDerivAt_id (b i))
  have h0 := hmin.hasDerivAt_eq_zero hd
  have h1 := (Q.cost_pos i).ne'
  have h2 := Q.W0_pos.ne'
  rw [eq_div_iff (mul_ne_zero h1 h2)]
  linear_combination -h0

/-- Conversely the first-order condition suffices, since `M` is decreasing. -/
theorem of_first_order [Nonempty (Fin N)] (hb : ∀ i, 0 < b i) {W : ℝ → ℝ} (hW : IsWait Q b W) {i : Fin N}
    (h : M (L Q b) (area Q W) (b i) = 1 / (Q.cost i * Q.W0)) :
    ∀ a, 0 < a → Q.cost i * W (b i) + b i ≤ Q.cost i * W a + a := by
  intro a ha
  have hp := mul_pos (Q.cost_pos i) Q.W0_pos
  have h1 : Q.cost i * Q.W0 * M (L Q b) (area Q W) (b i) = 1 := by
    rw [h, mul_one_div_cancel hp.ne']
  have hanti := (queue_prof hb hW).M_strictAnti
  have hd : ∀ x, 0 < x → HasDerivAt (fun a => Q.cost i * W a + a)
      (1 - Q.cost i * Q.W0 * M (L Q b) (area Q W) x) x := by
    intro x hx
    have h2 : HasDerivAt (fun a => Q.cost i * W a + a) (Q.cost i * -(Q.W0 * M (L Q b) (area Q W) x) + 1) x :=
      ((W_deriv hb hW hx).const_mul (Q.cost i)).add (hasDerivAt_id x)
    have h3 : 1 - Q.cost i * Q.W0 * M (L Q b) (area Q W) x
        = Q.cost i * -(Q.W0 * M (L Q b) (area Q W) x) + 1 := by ring
    rw [h3]; exact h2
  rcases lt_trichotomy a (b i) with hlt | heq | hgt
  · have : AntitoneOn (fun a => Q.cost i * W a + a) (Set.Icc a (b i)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx => (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        exact (hd x (ha.trans hx.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        rw [(hd x (ha.trans hx.1)).deriv]
        have := mul_lt_mul_of_pos_left (hanti (Set.mem_Ioi.2 (ha.trans hx.1)) (Set.mem_Ioi.2 (hb i)) hx.2) hp
        linarith
    exact this ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  · rw [heq]
  · have : MonotoneOn (fun a => Q.cost i * W a + a) (Set.Icc (b i) a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx => (hd x ((hb i).trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        exact (hd x ((hb i).trans hx.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        rw [(hd x ((hb i).trans hx.1)).deriv]
        have := mul_lt_mul_of_pos_left (hanti (Set.mem_Ioi.2 (hb i)) (Set.mem_Ioi.2 ((hb i).trans hx.1)) hx.1) hp
        linarith
    exact this ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le

end Priority
