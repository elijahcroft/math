import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Cost functions

`C u` is the fortune needed to reach the goal with chance `u` by bold play. It satisfies
`C (w * u) = p * C u` and `C (1 + L * x) = min (1 / p) (1 + r * C x)` for `0 ≤ x ≤ 1`, where
`L = (1 - w) / w`. This file builds such functions as limits of a sequence.
-/

namespace BoldPlay

open Filter Topology

/-- If a bounded quantity `φ` that is at most `K` everywhere is then even at most `ρ * K` everywhere
(`ρ < 1`), it is at most `0`. -/
theorem contract {ι : Type*} (P : ι → Prop) (φ : ι → ℝ) (ρ B : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hB : ∀ i, P i → φ i ≤ B)
    (hs : ∀ K, 0 ≤ K → (∀ i, P i → φ i ≤ K) → ∀ i, P i → φ i ≤ ρ * K) :
    ∀ i, P i → φ i ≤ 0 := by
  have key : ∀ n : ℕ, ∀ i, P i → φ i ≤ ρ ^ n * max B 0 := by
    intro n
    induction n with
    | zero => intro i hi; simpa using Or.inl (hB i hi)
    | succ n ih =>
      intro i hi
      have := hs _ (by positivity) ih i hi
      calc φ i ≤ ρ * (ρ ^ n * max B 0) := this
        _ = ρ ^ (n + 1) * max B 0 := by ring
  intro i hi
  have hl : Tendsto (fun n : ℕ => ρ ^ n * max B 0) atTop (𝓝 (0 * max B 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const _
  rw [zero_mul] at hl
  exact ge_of_tendsto' hl fun n => key n i hi

/-- The assumptions on the numbers. `L = (1 - w) / w`. -/
structure Par (r p w L : ℝ) : Prop where
  r0 : 0 < r
  p0 : 0 < p
  p1 : p < 1
  w0 : 0 < w
  w1 : w < 1
  wL : w * (1 + L) = 1
  wp : w ≤ p
  pr : 1 ≤ p * (1 + r)

/-- A nondecreasing function on `[0, ∞)` with `C 0 = 0`, `C 1 = 1`, `C (w * u) = p * C u`. -/
structure Prof (p w : ℝ) (C : ℝ → ℝ) : Prop where
  zero : C 0 = 0
  one : C 1 = 1
  hom : ∀ u, 0 ≤ u → C (w * u) = p * C u
  mono : ∀ u v, 0 ≤ u → u ≤ v → C u ≤ C v

/-- `G` is the next function after `F`. -/
def Next (r p L : ℝ) (F G : ℝ → ℝ) : Prop :=
  ∀ x, 0 ≤ x → x ≤ 1 → G (1 + L * x) = min (1 / p) (1 + r * F x)

variable {r p w L : ℝ} {F G H C : ℝ → ℝ}

theorem Par.L0 (h : Par r p w L) : 0 < L := by
  have := h.wL; have := h.w0; have := h.w1
  by_contra hc
  nlinarith [not_lt.1 hc]

theorem Par.L_eq (h : Par r p w L) : 1 / w = 1 + L := by
  rw [div_eq_iff h.w0.ne']; linear_combination -h.wL

theorem Par.q (h : Par r p w L) : w * L = 1 - w := by linear_combination h.wL

namespace Prof

theorem nonneg (hF : Prof p w F) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ F u := by
  rw [← hF.zero]; exact hF.mono 0 u le_rfl hu

theorem le_one (hF : Prof p w F) {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1) : F u ≤ 1 := by
  rw [← hF.one]; exact hF.mono u 1 hu h1

theorem at_w (hF : Prof p w F) : F w = p := by
  have := hF.hom 1 zero_le_one
  rwa [mul_one, hF.one, mul_one] at this

theorem hom_div (hF : Prof p w F) (hw : 0 < w) {u : ℝ} (hu : 0 ≤ u) : F u = p * F (u / w) := by
  rw [← hF.hom _ (by positivity), mul_div_cancel₀ _ hw.ne']

theorem hom_zpow (hF : Prof p w F) (hp : 0 < p) (hw : 0 < w) (k : ℤ) {u : ℝ} (hu : 0 ≤ u) :
    F (w ^ k * u) = p ^ k * F u := by
  have hn : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → F (w ^ n * u) = p ^ n * F u := by
    intro n
    induction n with
    | zero => intro u _; simp
    | succ n ih =>
      intro u hu
      rw [pow_succ', mul_assoc, hF.hom _ (by positivity), ih u hu]; ring
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using hn n u hu
  · have := hn n (w ^ (-(n : ℤ)) * u) (by positivity)
    rw [← mul_assoc] at this
    simp only [zpow_neg, zpow_natCast] at this ⊢
    rw [mul_inv_cancel₀ (by positivity), one_mul] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem at_inv (hF : Prof p w F) (hp : 0 < p) (hw : 0 < w) : F (1 / w) = 1 / p := by
  have := hF.hom (1 / w) (by positivity)
  rw [mul_one_div_cancel hw.ne', hF.one] at this
  rw [eq_div_iff hp.ne']; linarith

end Prof

/-- Every positive number can be brought into `[1, 1 / w)` by a power of `w`. -/
theorem exists_scale (hw : 0 < w) (hw1 : w < 1) {u : ℝ} (hu : 0 < u) :
    ∃ k : ℤ, 1 ≤ w ^ k * u ∧ w ^ k * u < 1 / w := by
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow hu ((one_lt_inv₀ hw).2 hw1)
  have hn : 0 < w ^ n := zpow_pos hw n
  refine ⟨n, ?_, ?_⟩
  · rw [inv_zpow] at h1
    calc (1 : ℝ) = w ^ n * (w ^ n)⁻¹ := (mul_inv_cancel₀ hn.ne').symm
      _ ≤ w ^ n * u := mul_le_mul_of_nonneg_left h1 hn.le
  · rw [inv_zpow, zpow_add_one₀ hw.ne', mul_inv] at h2
    calc w ^ n * u < w ^ n * ((w ^ n)⁻¹ * w⁻¹) := mul_lt_mul_of_pos_left h2 hn
      _ = 1 / w := by rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, one_div]

/-- To prove a linear inequality it is enough to look at `a` between `1` and `1 / w`. -/
theorem scale (hF : Prof p w F) (hG : Prof p w G) (hH : Prof p w H) (hp : 0 < p) (hw : 0 < w)
    (hw1 : w < 1) {α β γ a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t, 0 < t → 1 ≤ t * a → t * a ≤ 1 / w →
      α * F (t * a) ≤ β * G (t * b) + γ * H (t * c)) :
    α * F a ≤ β * G b + γ * H c := by
  obtain ⟨k, h1, h2⟩ := exists_scale hw hw1 ha
  have := h (w ^ k) (zpow_pos hw k) h1 h2.le
  rw [hF.hom_zpow hp hw k ha.le, hG.hom_zpow hp hw k hb, hH.hom_zpow hp hw k hc] at this
  refine le_of_mul_le_mul_left ?_ (zpow_pos hp k)
  linarith

/-! ## The next function -/

/-- The power of `w` that brings `u` into `[1, 1 / w)`. -/
noncomputable def idx (w u : ℝ) : ℤ :=
  Classical.epsilon fun k : ℤ => 1 ≤ w ^ k * u ∧ w ^ k * u < 1 / w

theorem idx_spec (hw : 0 < w) (hw1 : w < 1) {u : ℝ} (hu : 0 < u) :
    1 ≤ w ^ idx w u * u ∧ w ^ idx w u * u < 1 / w :=
  Classical.epsilon_spec (exists_scale hw hw1 hu)

theorem idx_le (hw : 0 < w) (hw1 : w < 1) {u v : ℝ} {k j : ℤ} (hu : 0 < u) (huv : u ≤ v)
    (h1 : 1 ≤ w ^ k * u) (h2 : w ^ j * v < 1 / w) : k ≤ j := by
  by_contra hc
  have h3 : w ^ k ≤ w ^ (j + 1) := zpow_le_zpow_right_of_le_one₀ hw hw1.le (by omega)
  rw [zpow_add_one₀ hw.ne'] at h3
  rw [lt_div_iff₀ hw] at h2
  have h4 : w ^ k * u ≤ w ^ j * w * v :=
    mul_le_mul h3 huv hu.le (by positivity)
  linarith

theorem idx_eq (hw : 0 < w) (hw1 : w < 1) {u : ℝ} {k : ℤ} (hu : 0 < u)
    (h1 : 1 ≤ w ^ k * u) (h2 : w ^ k * u < 1 / w) : idx w u = k :=
  le_antisymm (idx_le hw hw1 hu le_rfl (idx_spec hw hw1 hu).1 h2)
    (idx_le hw hw1 hu le_rfl h1 (idx_spec hw hw1 hu).2)

/-- The next function after `F`. -/
noncomputable def step (r p w L : ℝ) (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else p ^ (-idx w u) * min (1 / p) (1 + r * F ((w ^ idx w u * u - 1) / L))

theorem step_mid (h : Par r p w L) (F : ℝ → ℝ) {y : ℝ} (h1 : 1 ≤ y) (h2 : y < 1 / w) :
    step r p w L F y = min (1 / p) (1 + r * F ((y - 1) / L)) := by
  have : idx w y = 0 := idx_eq h.w0 h.w1 (by linarith) (by simpa using h1) (by simpa using h2)
  rw [step, ite_eq_right (by linarith), this]
  simp

theorem step_hom (h : Par r p w L) (F : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    step r p w L F (w * u) = p * step r p w L F u := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [step]
  have hw := h.w0
  have hwu : 0 < w * u := by positivity
  obtain ⟨h1, h2⟩ := idx_spec h.w0 h.w1 hu
  have e : w ^ (idx w u - 1) * (w * u) = w ^ idx w u * u := by
    rw [zpow_sub_one₀ hw.ne']; field_simp
  have : idx w (w * u) = idx w u - 1 :=
    idx_eq h.w0 h.w1 hwu (by rwa [e]) (by rwa [e])
  rw [step, step, ite_eq_right (by linarith), ite_eq_right (by linarith), this, e, neg_sub, sub_eq_neg_add,
    zpow_add_one₀ h.p0.ne']
  ring

theorem step_prof (h : Par r p w L) (hF : Prof p w F) : Prof p w (step r p w L F) := by
  have hL := h.L0
  have h1w : 1 < 1 / w := by rw [h.L_eq]; linarith
  have hp1 : 1 ≤ 1 / p := by rw [le_div_iff₀ h.p0]; linarith [h.p1]
  -- the mantissa lies between `1` and `1 / p`
  have hx : ∀ y, 1 ≤ y → y < 1 / w → 0 ≤ (y - 1) / L ∧ (y - 1) / L ≤ 1 := by
    intro y h1 h2
    rw [h.L_eq] at h2
    exact ⟨div_nonneg (by linarith) hL.le, by rw [div_le_one hL]; linarith⟩
  have hm : ∀ u, 0 < u → 1 ≤ min (1 / p) (1 + r * F ((w ^ idx w u * u - 1) / L)) := by
    intro u hu
    obtain ⟨h1, h2⟩ := idx_spec h.w0 h.w1 hu
    have := mul_nonneg h.r0.le (hF.nonneg (hx _ h1 h2).1)
    exact le_min hp1 (by linarith)
  refine ⟨by simp [step], ?_, fun u hu => step_hom h F hu, ?_⟩
  · rw [step_mid h F le_rfl h1w, sub_self, zero_div, hF.zero, mul_zero, add_zero,
      min_eq_right hp1]
  · intro u v hu huv
    have hnn : ∀ v, 0 ≤ step r p w L F v := by
      intro v
      rcases le_or_gt v 0 with hv | hv
      · simp [step, hv]
      · rw [step, ite_eq_right (by linarith)]
        exact mul_nonneg (zpow_pos h.p0 _).le (by linarith [hm v hv])
    rcases hu.eq_or_lt with rfl | hu
    · have : step r p w L F 0 = 0 := by simp [step]
      rw [this]; exact hnn v
    have hv : 0 < v := by linarith
    obtain ⟨h1, h2⟩ := idx_spec h.w0 h.w1 hu
    obtain ⟨h3, h4⟩ := idx_spec h.w0 h.w1 hv
    have hk : idx w u ≤ idx w v := idx_le h.w0 h.w1 hu huv h1 h4
    have hmu := hm u hu
    have hmv := hm v hv
    rw [step, step, ite_eq_right (by linarith), ite_eq_right (by linarith)]
    rcases hk.eq_or_lt with hk | hk
    · rw [hk] at h1 h2 ⊢
      refine mul_le_mul_of_nonneg_left (min_le_min_left _ ?_) (zpow_pos h.p0 _).le
      have := hF.mono ((w ^ idx w v * u - 1) / L) ((w ^ idx w v * v - 1) / L) (hx _ h1 h2).1
        (by
          have := mul_le_mul_of_nonneg_left huv (zpow_pos h.w0 (idx w v)).le
          exact div_le_div_of_nonneg_right (by linarith) hL.le)
      have := mul_le_mul_of_nonneg_left this h.r0.le
      linarith
    · have e1 : p ^ (-idx w u) * (1 / p) = p ^ (-(idx w u + 1)) := by
        rw [neg_add, ← sub_eq_add_neg, zpow_sub_one₀ h.p0.ne', one_div]
      have e2 : p ^ (-(idx w u + 1)) ≤ p ^ (-idx w v) :=
        zpow_le_zpow_right_of_le_one₀ h.p0 h.p1.le (by omega)
      calc _ ≤ p ^ (-idx w u) * (1 / p) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (zpow_pos h.p0 _).le
        _ ≤ p ^ (-idx w v) := by rw [e1]; exact e2
        _ ≤ _ := le_mul_of_one_le_right (zpow_pos h.p0 _).le hmv

theorem step_next (h : Par r p w L) (hF : Prof p w F) : Next r p L F (step r p w L F) := by
  intro x h0 h1
  have hL := h.L0
  rcases h1.eq_or_lt with rfl | h1
  · have := (step_prof h hF).at_inv h.p0 h.w0
    rw [mul_one, ← h.L_eq, this, hF.one, mul_one, min_eq_left]
    rw [div_le_iff₀ h.p0]; linarith [h.pr]
  · rw [step_mid h F (by nlinarith) (by rw [h.L_eq]; nlinarith), add_sub_cancel_left,
      mul_div_cancel_left₀ _ hL.ne']

/-- Comparison on `[1, 1 / w]` is enough. -/
theorem le_of_mid (h : Par r p w L) (hF : Prof p w F) (hG : Prof p w G)
    (H : ∀ x, 0 ≤ x → x ≤ 1 → F (1 + L * x) ≤ G (1 + L * x)) {u : ℝ} (hu : 0 ≤ u) : F u ≤ G u := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [hF.zero, hG.zero]
  have := scale (α := 1) (β := 1) (γ := 0) (a := u) (b := u) (c := 0) hF hG hG h.p0 h.w0 h.w1
    hu hu.le le_rfl (fun t _ h1 h2 => by
      rw [h.L_eq] at h2
      have e : t * u = 1 + L * ((t * u - 1) / L) := by
        rw [mul_div_cancel₀ _ h.L0.ne']; ring
      have := H ((t * u - 1) / L) (div_nonneg (by linarith) h.L0.le)
        (by rw [div_le_one h.L0]; linarith)
      rw [← e] at this
      linarith)
  linarith

/-- The sequence of functions that starts with `F`. -/
noncomputable def iter (r p w L : ℝ) (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => F
  | n + 1 => step r p w L (iter r p w L F n)

theorem iter_prof (h : Par r p w L) (hF : Prof p w F) (n : ℕ) : Prof p w (iter r p w L F n) := by
  induction n with
  | zero => exact hF
  | succ n ih => exact step_prof h ih

theorem iter_next (h : Par r p w L) (hF : Prof p w F) (n : ℕ) :
    Next r p L (iter r p w L F n) (iter r p w L F (n + 1)) :=
  step_next h (iter_prof h hF n)

theorem iter_le_succ (h : Par r p w L) (hF : Prof p w F)
    (h0 : ∀ x, 0 ≤ x → x ≤ 1 → F (1 + L * x) ≤ min (1 / p) (1 + r * F x)) (n : ℕ) {u : ℝ}
    (hu : 0 ≤ u) : iter r p w L F n u ≤ iter r p w L F (n + 1) u := by
  induction n generalizing u with
  | zero =>
    refine le_of_mid h hF (iter_prof h hF 1) (fun x hx hx1 => ?_) hu
    rw [iter_next h hF 0 x hx hx1]
    exact h0 x hx hx1
  | succ n ih =>
    refine le_of_mid h (iter_prof h hF _) (iter_prof h hF _) (fun x hx hx1 => ?_) hu
    rw [iter_next h hF (n + 1) x hx hx1, iter_next h hF n x hx hx1]
    have := mul_le_mul_of_nonneg_left (ih hx) h.r0.le
    exact min_le_min_left _ (by linarith)

/-- The limit of the sequence exists and is a cost function. -/
theorem exists_limit (h : Par r p w L) (hF : Prof p w F)
    (h0 : ∀ x, 0 ≤ x → x ≤ 1 → F (1 + L * x) ≤ min (1 / p) (1 + r * F x)) :
    ∃ C, Prof p w C ∧ Next r p L C C ∧ (∀ n u, 0 ≤ u → iter r p w L F n u ≤ C u) ∧
      ∀ u, 0 ≤ u → Tendsto (fun n => iter r p w L F n u) atTop (𝓝 (C u)) := by
  have hbd : ∀ u, 0 ≤ u → BddAbove (Set.range fun n => iter r p w L F n u) := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hu
    · exact ⟨0, by rintro _ ⟨n, rfl⟩; exact (iter_prof h hF n).zero.le⟩
    obtain ⟨k, _, h2⟩ := exists_scale h.w0 h.w1 hu
    refine ⟨(p ^ k)⁻¹ * (1 / p), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn := iter_prof h hF n
    have e := hn.hom_zpow h.p0 h.w0 k hu.le
    have h3 := hn.mono _ _ (mul_nonneg (zpow_pos h.w0 k).le hu.le) h2.le
    rw [e, hn.at_inv h.p0 h.w0] at h3
    show iter r p w L F n u ≤ _
    rw [inv_mul_eq_div, le_div_iff₀ (zpow_pos h.p0 k)]
    linarith
  have ht : ∀ u, 0 ≤ u →
      Tendsto (fun n => iter r p w L F n u) atTop (𝓝 (⨆ n, iter r p w L F n u)) := fun u hu =>
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => iter_le_succ h hF h0 n hu) (hbd u hu)
  have hL := h.L0
  refine ⟨fun u => ⨆ n, iter r p w L F n u, ⟨?_, ?_, fun u hu => ?_, fun u v hu huv => ?_⟩,
    fun x hx hx1 => ?_, fun n u hu => le_ciSup (hbd u hu) n, ht⟩
  · simp [(iter_prof h hF _).zero]
  · simp [(iter_prof h hF _).one]
  · refine tendsto_nhds_unique (ht (w * u) (mul_nonneg h.w0.le hu)) ?_
    exact ((ht u hu).const_mul p).congr fun n => ((iter_prof h hF n).hom u hu).symm
  · exact le_of_tendsto_of_tendsto' (ht u hu) (ht v (hu.trans huv))
      fun n => (iter_prof h hF n).mono u v hu huv
  · have h1 := (tendsto_add_atTop_iff_nat 1).2 (ht (1 + L * x) (by positivity))
    refine tendsto_nhds_unique h1 ?_
    have h2 := (tendsto_const_nhds (x := 1 / p)).min
      ((tendsto_const_nhds (x := (1 : ℝ))).add ((ht x hx).const_mul r))
    exact h2.congr fun n => (iter_next h hF n x hx hx1).symm

/-! ## The starting function `u ^ κ` -/

/-- `C (u + v) ≤ C u + C v`. -/
def SubAdd (F : ℝ → ℝ) : Prop := ∀ u v, 0 ≤ u → 0 ≤ v → F (u + v) ≤ F u + F v

/-- `1 + C (u + v - 1) ≤ C u + C v` for chances `u`, `v` with `u + v ≥ 1`. -/
def Above (F : ℝ → ℝ) : Prop :=
  ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 1 ≤ u + v → 1 + F (u + v - 1) ≤ F u + F v

/-- `C (u + L * v) ≤ C u + r * C v` for `0 ≤ v ≤ u`. This is what makes bold play optimal. -/
def Split (r L : ℝ) (F : ℝ → ℝ) : Prop := ∀ u v, 0 ≤ v → v ≤ u → F (u + L * v) ≤ F u + r * F v

/-- The three inequalities pass to the limit of the sequence. -/
theorem limit_props {f : ℕ → ℝ → ℝ} (ht : ∀ u, 0 ≤ u → Tendsto (fun n => f n u) atTop (𝓝 (C u))) :
    ((∀ n, SubAdd (f n)) → SubAdd C) ∧ (0 ≤ L → (∀ n, Split r L (f n)) → Split r L C) :=
  ⟨fun H u v hu hv => le_of_tendsto_of_tendsto' (ht _ (add_nonneg hu hv))
      ((ht u hu).add (ht v hv)) fun n => H n u v hu hv,
    fun hL H u v hv huv => le_of_tendsto_of_tendsto'
      (ht _ (add_nonneg (hv.trans huv) (mul_nonneg hL hv)))
      ((ht u (hv.trans huv)).add ((ht v hv).const_mul r)) fun n => H n u v hv huv⟩

theorem rpow_concave {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1) {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s * a ^ κ + t * b ^ κ ≤ (s * a + t * b) ^ κ := by
  have hm : 1 ≤ κ⁻¹ := (one_le_inv₀ h0).2 h1
  have h2 := (convexOn_rpow hm).2 (x := a ^ κ) (y := b ^ κ) (Set.mem_Ici.2 (by positivity))
    (Set.mem_Ici.2 (by positivity)) hs ht hst
  simp only [smul_eq_mul] at h2
  rw [← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_inv_cancel₀ h0.ne', Real.rpow_one,
    Real.rpow_one] at h2
  have h3 := Real.rpow_le_rpow (by positivity) h2 h0.le
  rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h0.ne', Real.rpow_one] at h3

/-- Moving two numbers towards each other increases the sum of their `κ`-th powers. -/
theorem rpow_four {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1) {m x M : ℝ} (hm : 0 ≤ m) (hx : m ≤ x)
    (hM : x ≤ M) : m ^ κ + M ^ κ ≤ x ^ κ + (m + M - x) ^ κ := by
  rcases (hx.trans hM).eq_or_lt with h | h
  · obtain rfl : m = x := le_antisymm hx (by linarith)
    simp
  have hd : 0 < M - m := by linarith
  have hs : 0 ≤ (M - x) / (M - m) := div_nonneg (by linarith) hd.le
  have ht : 0 ≤ (x - m) / (M - m) := div_nonneg (by linarith) hd.le
  have hst : (M - x) / (M - m) + (x - m) / (M - m) = 1 := by field_simp; ring
  have e1 := rpow_concave h0 h1 hm (by linarith : 0 ≤ M) hs ht hst
  have e2 := rpow_concave h0 h1 hm (by linarith : 0 ≤ M) ht hs (by linarith)
  have f1 : (M - x) / (M - m) * m + (x - m) / (M - m) * M = x := by field_simp; ring
  have f2 : (x - m) / (M - m) * m + (M - x) / (M - m) * M = m + M - x := by field_simp; ring
  rw [f1] at e1
  rw [f2] at e2
  have e3 : ((M - x) / (M - m) + (x - m) / (M - m)) * (m ^ κ + M ^ κ) = m ^ κ + M ^ κ := by
    rw [hst, one_mul]
  linarith

theorem exists_start (h : Par r p w L) :
    ∃ F, Prof p w F ∧ SubAdd F ∧ Above F ∧ Split r L F ∧
      ∀ x, 0 ≤ x → x ≤ 1 → F (1 + L * x) ≤ min (1 / p) (1 + r * F x) := by
  have hlw : Real.log w < 0 := Real.log_neg h.w0 h.w1
  have hlp : Real.log p < 0 := Real.log_neg h.p0 h.p1
  have hle : Real.log w ≤ Real.log p := Real.log_le_log h.w0 h.wp
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Real.log p / Real.log w := ⟨_, rfl⟩
  have h0 : 0 < κ := by rw [hκ]; exact div_pos_of_neg_of_neg hlp hlw
  have h1 : κ ≤ 1 := by rw [hκ, div_le_one_of_neg hlw]; exact hle
  have hwk : w ^ κ = p := by
    rw [Real.rpow_def_of_pos h.w0, hκ, mul_div_cancel₀ _ hlw.ne, Real.exp_log h.p0]
  have hL := h.L0
  have hprof : Prof p w (fun u => u ^ κ) := by
    refine ⟨Real.zero_rpow h0.ne', Real.one_rpow κ, fun u hu => ?_, fun u v hu huv => ?_⟩
    · show (w * u) ^ κ = p * u ^ κ
      rw [Real.mul_rpow h.w0.le hu, hwk]
    · exact Real.rpow_le_rpow hu huv h0.le
  have hsplit : Split r L (fun u => u ^ κ) := by
    intro u v hv huv
    show (u + L * v) ^ κ ≤ u ^ κ + r * v ^ κ
    have hLv : 0 ≤ L * v := by positivity
    have e := rpow_four h0 h1 (m := v) (x := u) (M := u + L * v) hv huv (by linarith)
    have e1 : v + (u + L * v) - u = v / w := by
      rw [div_eq_mul_one_div, h.L_eq]; ring
    have e2 : (v / w) ^ κ = v ^ κ / p := by rw [Real.div_rpow hv h.w0.le, hwk]
    rw [e1, e2] at e
    have e3 : v ^ κ / p ≤ (1 + r) * v ^ κ := by
      rw [div_le_iff₀ h.p0]
      have := Real.rpow_nonneg hv κ
      nlinarith [h.pr]
    linarith
  refine ⟨fun u => u ^ κ, hprof, fun u v hu hv => ?_, fun u v hu hu1 hv hv1 huv => ?_, hsplit,
    fun x hx hx1 => le_min ?_ ?_⟩
  · have := rpow_four h0 h1 (m := 0) (x := u) (M := u + v) le_rfl hu (by linarith)
    rw [Real.zero_rpow h0.ne', zero_add, zero_add, add_sub_cancel_left] at this
    exact this
  · have := rpow_four h0 h1 (m := u + v - 1) (x := u) (M := 1) (by linarith) (by linarith) hu1
    rw [Real.one_rpow] at this
    have e : u + v - 1 + 1 - u = v := by ring
    rw [e] at this
    show 1 + (u + v - 1) ^ κ ≤ u ^ κ + v ^ κ
    linarith
  · rw [← hprof.at_inv h.p0 h.w0]
    exact hprof.mono _ _ (by positivity) (by rw [h.L_eq]; nlinarith)
  · have := hsplit 1 x hx hx1
    simpa using this

end BoldPlay
