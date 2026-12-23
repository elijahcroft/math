import Priority.Shape
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.Order.Field

/-!
# Shooting: a profile with prescribed values of `M` at its corners

Start with a straight line of slope `s` through `(0, α)`. At the point where `M` has fallen to `m 0` lower the slope
by `r 0 / (that point)`, go on until `M` has fallen to `m 1`, and so on. A slope is never lowered below `0`
(`min` in `St.next`); this keeps the construction defined for every `s`. By continuity in `s` some `s` is used up exactly.
-/

namespace Priority

open Set Filter Topology

theorem contOn_min {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {A : Set X} (hf : ContinuousOn f A)
    (hg : ContinuousOn g A) : ContinuousOn (fun x => min (f x) (g x)) A :=
  continuous_min.comp_continuousOn (hf.prodMk hg)

theorem contOn_max {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {A : Set X} (hf : ContinuousOn f A)
    (hg : ContinuousOn g A) : ContinuousOn (fun x => max (f x) (g x)) A :=
  continuous_max.comp_continuousOn (hf.prodMk hg)

/-- Lower the slope of `G` by `δ` after the point `β`. -/
noncomputable def bendG (G : ℝ → ℝ) (β δ t : ℝ) : ℝ := G t - δ * max (t - β) 0

/-- The area that belongs to `bendG`. -/
noncomputable def bendY (G y : ℝ → ℝ) (β δ t : ℝ) : ℝ := y (min t β) + max (t - β) 0 / (G β * bendG G β δ t)

theorem bendG_left (G : ℝ → ℝ) {β δ t : ℝ} (h : t ≤ β) : bendG G β δ t = G t := by
  unfold bendG; rw [max_eq_right (by linarith)]; ring

theorem bendY_left (G y : ℝ → ℝ) {β δ t : ℝ} (h : t ≤ β) : bendY G y β δ t = y t := by
  unfold bendY; rw [max_eq_right (by linarith), min_eq_left h]; ring

/-- What is known at each stage: a profile whose slope is `σ ≥ 0` from the point `p` on, and at least `σ` before,
and where `M` is still at least `m` at `p`. -/
structure Stage (α : ℝ) (G y : ℝ → ℝ) (σ p m : ℝ) : Prop where
  prof : Prof α G y
  slope_nonneg : 0 ≤ σ
  slope : MonotoneOn (fun t => G t - σ * t) (Ici 0)
  p_pos : 0 < p
  line : ∀ t, p ≤ t → G t = G p + σ * (t - p)
  high : m ≤ M G y p

theorem Stage.line' {α σ p m : ℝ} {G y : ℝ → ℝ} (h : Stage α G y σ p m) {β t : ℝ} (hp : p ≤ β) (ht : β ≤ t) :
    G t = G β + σ * (t - β) := by
  rw [h.line t (hp.trans ht), h.line β hp]; ring

theorem Stage.next {α σ p m : ℝ} {G y : ℝ → ℝ} (h : Stage α G y σ p m) {β δ m' : ℝ} (hp : p ≤ β)
    (hβ : M G y β = m) (hm : m' ≤ m) (hδ0 : 0 ≤ δ) (hδ : δ ≤ σ) :
    Stage α (bendG G β δ) (bendY G y β δ) (σ - δ) β m' := by
  have hβ0 : 0 < β := h.p_pos.trans_le hp
  have hGβ : 0 < G β := h.prof.G_pos hβ0.le
  have hsl : MonotoneOn (fun t => bendG G β δ t - (σ - δ) * t) (Ici 0) := by
    intro a ha c hc hac
    have h1 := h.slope ha hc hac
    have h2 : a - max (a - β) 0 ≤ c - max (c - β) 0 := by
      have h3 : ∀ x : ℝ, x - max (x - β) 0 = min x β := by
        intro x
        rcases le_total x β with hx | hx
        · rw [min_eq_left hx, max_eq_right (by linarith)]; ring
        · rw [min_eq_right hx, max_eq_left (by linarith)]; ring
      rw [h3, h3]; exact min_le_min_right _ hac
    have h3 := mul_le_mul_of_nonneg_left h2 hδ0
    simp only [bendG] at h1 ⊢
    linarith
  have hmono : MonotoneOn (bendG G β δ) (Ici 0) := by
    intro a ha c hc hac
    have h1 := hsl ha hc hac
    have h2 := mul_le_mul_of_nonneg_left hac (sub_nonneg.2 hδ)
    simp only at h1
    linarith
  have hleft : ∀ t, t ≤ β → bendG G β δ t = G t := fun t => bendG_left G
  have hline : ∀ t, β ≤ t → bendG G β δ t = bendG G β δ β + (σ - δ) * (t - β) := by
    intro t ht
    rw [hleft β le_rfl]
    unfold bendG
    rw [h.line' hp ht, max_eq_left (by linarith)]; ring
  have hpos : ∀ t, 0 ≤ t → 0 < bendG G β δ t := by
    intro t ht
    have h1 := hmono (mem_Ici.2 le_rfl) ht ht
    rw [hleft 0 hβ0.le, h.prof.zero] at h1
    exact h.prof.pos.trans_le h1
  have hGc : ContinuousOn (bendG G β δ) (Ici 0) :=
    h.prof.G_cont.sub (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).continuousOn
  refine ⟨?_, sub_nonneg.2 hδ, hsl, hβ0, hline, ?_⟩
  · refine {
      pos := h.prof.pos
      zero := by rw [hleft 0 hβ0.le, h.prof.zero]
      conc := ⟨convex_Ici 0, ?_⟩
      mono := hmono
      inc := ?_
      G_cont := hGc
      y_zero := by rw [bendY_left G y hβ0.le, h.prof.y_zero]
      y_cont := ?_
      y_deriv := ?_ }
    · intro a ha c hc p' q hp' hq hpq
      have h1 := h.prof.conc.2 ha hc hp' hq hpq
      have h2 : max (p' * a + q * c - β) 0 ≤ p' * max (a - β) 0 + q * max (c - β) 0 := by
        refine max_le ?_ (add_nonneg (mul_nonneg hp' (le_max_right _ _)) (mul_nonneg hq (le_max_right _ _)))
        have e : p' * a + q * c - β = p' * (a - β) + q * (c - β) := by linear_combination β * hpq
        rw [e]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp')
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hq)
      have h3 := mul_le_mul_of_nonneg_left h2 hδ0
      simp only [bendG, smul_eq_mul] at h1 ⊢
      linarith
    · intro t ht
      rcases le_total t β with h1 | h1
      · rw [hleft t h1]; exact h.prof.inc t ht
      · refine lt_of_lt_of_le ?_ (hmono hβ0.le ht.le h1)
        rw [hleft β le_rfl]; exact h.prof.inc β hβ0
    · refine (h.prof.y_cont.comp (continuous_id.min continuous_const).continuousOn
        fun t ht => mem_Ici.2 (le_min ht hβ0.le)).add ?_
      refine ((continuous_id.sub continuous_const).max continuous_const).continuousOn.div
        (continuousOn_const.mul hGc) fun t ht => ?_
      exact mul_ne_zero hGβ.ne' (hpos t ht).ne'
    · intro t ht
      rcases lt_or_ge t β with h1 | h1
      · rw [hleft t h1.le]
        refine (h.prof.y_deriv t ht).congr_of_eventuallyEq ?_ (bendY_left G y h1.le)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h1)] with u hu using bendY_left G y (le_of_lt hu)
      · have hev : ∀ u ∈ Ici t, bendY G y β δ u = y β + (u - β) / (G β * (G β + (σ - δ) * (u - β))) := by
          intro u hu
          have h2 : β ≤ u := h1.trans hu
          unfold bendY
          rw [hline u h2, hleft β le_rfl, min_eq_right h2, max_eq_left (by linarith)]
        refine HasDerivWithinAt.congr ?_ hev (hev t (mem_Ici.2 le_rfl))
        have hGt := hpos t ht
        rw [hline t h1, hleft β le_rfl] at hGt ⊢
        have d1 : HasDerivAt (fun u => u - β) 1 t := (hasDerivAt_id t).sub_const β
        have d2 : HasDerivAt (fun u => G β * (G β + (σ - δ) * (u - β))) (G β * ((σ - δ) * 1)) t :=
          ((d1.const_mul (σ - δ)).const_add (G β)).const_mul (G β)
        have d3 := ((d1.div d2 (mul_ne_zero hGβ.ne' hGt.ne')).const_add (y β)).hasDerivWithinAt (s := Ici t)
        refine d3.congr_deriv ?_
        field_simp
        ring
  · refine hm.trans_eq ?_
    rw [← hβ]
    unfold M
    rw [bendY_left G y le_rfl, hleft β le_rfl]

/-- The point where `M` takes the value `m`. -/
noncomputable def root (G y : ℝ → ℝ) (m : ℝ) : ℝ :=
  open Classical in if h : ∃ t, 0 < t ∧ M G y t = m then h.choose else 1

theorem Stage.root_spec {α σ p m : ℝ} {G y : ℝ → ℝ} (h : Stage α G y σ p m) (hm : 0 < m) :
    0 < root G y m ∧ M G y (root G y m) = m ∧ p ≤ root G y m := by
  have hex := h.prof.exists_root h.p_pos hm h.high
  have h1 : 0 < root G y m ∧ M G y (root G y m) = m := by
    unfold root; rw [dite_eq_left hex]; exact hex.choose_spec
  refine ⟨h1.1, h1.2, not_lt.1 fun hlt => ?_⟩
  have h2 := h.prof.M_strictAnti (mem_Ioi.2 h1.1) (mem_Ioi.2 h.p_pos) hlt
  have h3 := h.high
  rw [h1.2] at h2
  linarith

/-- The state of the construction: the profile, its area, and the slope that is left. -/
structure St where
  G : ℝ → ℝ
  y : ℝ → ℝ
  σ : ℝ

/-- One step: find the point where `M = m`; lower the slope there by `r / (that point)`, but not below `0`. -/
noncomputable def St.next (S : St) (r m : ℝ) : St :=
  ⟨bendG S.G (root S.G S.y m) (min (r / root S.G S.y m) S.σ),
    bendY S.G S.y (root S.G S.y m) (min (r / root S.G S.y m) S.σ), S.σ - min (r / root S.G S.y m) S.σ⟩

/-- The state after `n` steps, starting with slope `s`. -/
noncomputable def st (α : ℝ) (r m : ℕ → ℝ) (s : ℝ) : ℕ → St
  | 0 => ⟨fun t => α + s * t, fun t => t / (α * (α + s * t)), s⟩
  | n + 1 => (st α r m s n).next (r n) (m n)

/-- The `n`-th corner. -/
noncomputable def corner (α : ℝ) (r m : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  root (st α r m s n).G (st α r m s n).y (m n)

section
variable {α : ℝ} {r m : ℕ → ℝ}

theorem prof_line (hα : 0 < α) {s : ℝ} (hs : 0 < s) :
    Prof α (fun t => α + s * t) (fun t => t / (α * (α + s * t))) := by
  have hpos : ∀ t, 0 ≤ t → 0 < α + s * t := fun t ht => add_pos_of_pos_of_nonneg hα (mul_nonneg hs.le ht)
  have hc : Continuous fun t : ℝ => α + s * t := continuous_const.add (continuous_const.mul continuous_id)
  exact {
    pos := hα
    zero := by simp
    conc := ⟨convex_Ici 0, fun a _ c _ p q _ _ hpq => by
      simp only [smul_eq_mul]
      refine le_of_eq ?_
      linear_combination α * hpq⟩
    mono := fun a _ c _ hac => add_le_add le_rfl (mul_le_mul_of_nonneg_left hac hs.le)
    inc := fun t ht => lt_add_of_pos_right _ (mul_pos hs ht)
    G_cont := hc.continuousOn
    y_zero := by simp
    y_cont := continuousOn_id.div (continuous_const.mul hc).continuousOn fun t ht =>
      mul_ne_zero hα.ne' (hpos t ht).ne'
    y_deriv := fun t ht => by
      have hp := hpos t ht
      have d1 : HasDerivAt (fun u => α * (α + s * u)) (α * (s * 1)) t :=
        (((hasDerivAt_id t).const_mul s).const_add α).const_mul α
      have d2 := ((hasDerivAt_id t).div d1 (mul_ne_zero hα.ne' hp.ne')).hasDerivWithinAt (s := Ici t)
      refine d2.congr_deriv ?_
      simp only [id]
      field_simp
      ring }

theorem M_line (hα : 0 < α) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    M (fun t => α + s * t) (fun t => t / (α * (α + s * t))) t = s / (α * (α + s * t) ^ 2) := by
  have hp : 0 < α + s * t := by positivity
  unfold M
  field_simp
  ring

/-- The lowest starting slope that we use. -/
noncomputable def sLow (α : ℝ) (r m : ℕ → ℝ) : ℝ := α * m 0 * (α + r 0) ^ 2

theorem sLow_pos (hα : 0 < α) (hr : ∀ k, 0 < r k) (hm : ∀ k, 0 < m k) : 0 < sLow α r m := by
  have := hr 0; have := hm 0
  unfold sLow; positivity

theorem stage_zero (hα : 0 < α) (hr : ∀ k, 0 < r k) (hm : ∀ k, 0 < m k) {s : ℝ} (hs : sLow α r m ≤ s) :
    Stage α (st α r m s 0).G (st α r m s 0).y (st α r m s 0).σ (r 0 / s) (m 0) := by
  have hs0 : 0 < s := (sLow_pos hα hr hm).trans_le hs
  have hr0 := hr 0
  have hp : 0 < r 0 / s := div_pos hr0 hs0
  refine ⟨prof_line hα hs0, hs0.le, ?_, hp, fun t _ => ?_, ?_⟩
  · intro a _ c _ _
    simp [st]
  · simp only [st]; ring
  · simp only [st]
    rw [M_line hα hs0 hp, mul_div_cancel₀ _ hs0.ne', le_div_iff₀ (by positivity)]
    unfold sLow at hs
    linarith

theorem stage_all (hα : 0 < α) (hr : ∀ k, 0 < r k) (hm : ∀ k, 0 < m k) (hanti : Antitone m) {s : ℝ}
    (hs : sLow α r m ≤ s) (n : ℕ) :
    ∃ p, Stage α (st α r m s n).G (st α r m s n).y (st α r m s n).σ p (m n) ∧
      (∀ k, k < n → corner α r m s k ≤ p) := by
  induction n with
  | zero => exact ⟨_, stage_zero hα hr hm hs, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨p, hp, hk⟩ := ih
    obtain ⟨h1, h2, h3⟩ := hp.root_spec (hm n)
    refine ⟨corner α r m s n, hp.next h3 h2 (hanti n.le_succ) (le_min (div_pos (hr n) h1).le hp.slope_nonneg)
      (min_le_right _ _), fun k hkn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hkn with h | rfl
    · exact (hk k h).trans h3
    · exact le_rfl

variable (hα : 0 < α) (hr : ∀ k, 0 < r k) (hm : ∀ k, 0 < m k) (hanti : Antitone m)
include hα hr hm hanti

theorem corner_pos {s : ℝ} (hs : sLow α r m ≤ s) (n : ℕ) : 0 < corner α r m s n := by
  obtain ⟨p, hp, -⟩ := stage_all hα hr hm hanti hs n
  exact (hp.root_spec (hm n)).1

theorem corner_mono {s : ℝ} (hs : sLow α r m ≤ s) {k n : ℕ} (hkn : k ≤ n) :
    corner α r m s k ≤ corner α r m s n := by
  rcases hkn.lt_or_eq with h | rfl
  · obtain ⟨p, hp, hk⟩ := stage_all hα hr hm hanti hs n
    exact (hk k h).trans (hp.root_spec (hm n)).2.2
  · exact le_rfl

omit hα hr hm hanti in
theorem G_succ_left {s t : ℝ} {n : ℕ} (h : t ≤ corner α r m s n) :
    (st α r m s (n + 1)).G t = (st α r m s n).G t := bendG_left _ h

omit hα hr hm hanti in
theorem y_succ_left {s t : ℝ} {n : ℕ} (h : t ≤ corner α r m s n) :
    (st α r m s (n + 1)).y t = (st α r m s n).y t := bendY_left _ _ h

/-- `M` keeps the value `m k` at the corner `k` in all later stages. -/
theorem M_corner {s : ℝ} (hs : sLow α r m ≤ s) (k d : ℕ) :
    M (st α r m s (k + d)).G (st α r m s (k + d)).y (corner α r m s k) = m k := by
  induction d with
  | zero =>
    obtain ⟨p, hp, -⟩ := stage_all hα hr hm hanti hs k
    exact (hp.root_spec (hm k)).2.1
  | succ d ih =>
    have h := corner_mono hα hr hm hanti hs (Nat.le_add_right k d)
    rw [← ih]
    unfold M
    rw [← add_assoc, G_succ_left h, y_succ_left h]

/-- If the slope is never used up, no step was cut off, and the profile has the expected form. -/
theorem st_formula {s : ℝ} (hs : sLow α r m ≤ s) (n : ℕ)
    (hsum : ∑ k ∈ Finset.range n, r k / corner α r m s k ≤ s) :
    (st α r m s n).σ = s - ∑ k ∈ Finset.range n, r k / corner α r m s k ∧
    ∀ t, (st α r m s n).G t
      = α + s * t - ∑ k ∈ Finset.range n, r k / corner α r m s k * max (t - corner α r m s k) 0 := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    rw [Finset.sum_range_succ] at hsum
    have hc := div_pos (hr n) (corner_pos hα hr hm hanti hs n)
    obtain ⟨h1, h2⟩ := ih (by linarith)
    have hmin : min (r n / corner α r m s n) (st α r m s n).σ = r n / corner α r m s n :=
      min_eq_left (by rw [h1]; linarith)
    constructor
    · rw [Finset.sum_range_succ]
      show (st α r m s n).σ - min (r n / corner α r m s n) (st α r m s n).σ = _
      rw [hmin, h1]; ring
    · intro t
      rw [Finset.sum_range_succ]
      show bendG (st α r m s n).G (corner α r m s n) (min (r n / corner α r m s n) (st α r m s n).σ) t = _
      rw [hmin]; unfold bendG; rw [h2]; ring

/-! ### Continuity in the starting slope -/

omit hα hr hm hanti in
theorem root_continuousOn {I : Set ℝ} {Φ : ℝ → ℝ → ℝ} {β : ℝ → ℝ} {c : ℝ} (hβ : ∀ s ∈ I, 0 < β s)
    (hΦ : ∀ s ∈ I, Φ s (β s) = c) (hant : ∀ s ∈ I, StrictAntiOn (Φ s) (Ioi 0))
    (hcont : ∀ t, 0 < t → ContinuousOn (fun s => Φ s t) I) : ContinuousOn β I := by
  intro s₀ hs₀
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases le_or_gt a 0 with h0 | h0
    · filter_upwards [self_mem_nhdsWithin] with s hs using h0.trans_lt (hβ s hs)
    · have h1 : c < Φ s₀ a := by rw [← hΦ s₀ hs₀]; exact hant s₀ hs₀ h0 (hβ s₀ hs₀) ha
      filter_upwards [(hcont a h0 s₀ hs₀).eventually (lt_mem_nhds h1), self_mem_nhdsWithin] with s h2 hs
      by_contra h3
      have h4 := (hant s hs).antitoneOn (hβ s hs) h0 (not_lt.1 h3)
      rw [hΦ s hs] at h4
      exact absurd h2 (not_lt.2 h4)
  · have h0 : 0 < a := (hβ s₀ hs₀).trans ha
    have h1 : Φ s₀ a < c := by rw [← hΦ s₀ hs₀]; exact hant s₀ hs₀ (hβ s₀ hs₀) h0 ha
    filter_upwards [(hcont a h0 s₀ hs₀).eventually (gt_mem_nhds h1), self_mem_nhdsWithin] with s h2 hs
    by_contra h3
    have h4 := (hant s hs).antitoneOn h0 (hβ s hs) (not_lt.1 h3)
    rw [hΦ s hs] at h4
    exact absurd h2 (not_lt.2 h4)

theorem G_pos' {s t : ℝ} (hs : sLow α r m ≤ s) (n : ℕ) (ht : 0 ≤ t) : 0 < (st α r m s n).G t := by
  obtain ⟨p, hp, -⟩ := stage_all hα hr hm hanti hs n
  exact hp.prof.G_pos ht

theorem corner_continuousOn_of (n : ℕ)
    (hG : ContinuousOn (fun q : ℝ × ℝ => (st α r m q.1 n).G q.2) (Ici (sLow α r m) ×ˢ Ici 0))
    (hy : ContinuousOn (fun q : ℝ × ℝ => (st α r m q.1 n).y q.2) (Ici (sLow α r m) ×ˢ Ici 0)) :
    ContinuousOn (fun s => corner α r m s n) (Ici (sLow α r m)) := by
  refine root_continuousOn (Φ := fun s => M (st α r m s n).G (st α r m s n).y) (c := m n)
    (fun s hs => corner_pos hα hr hm hanti hs n) (fun s hs => M_corner hα hr hm hanti hs n 0) (fun s hs => ?_)
    fun t ht => ?_
  · obtain ⟨p, hp, -⟩ := stage_all hα hr hm hanti hs n
    exact hp.prof.M_strictAnti
  · have hmap : ContinuousOn (fun s : ℝ => (s, t)) (Ici (sLow α r m)) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hmt : MapsTo (fun s : ℝ => (s, t)) (Ici (sLow α r m)) (Ici (sLow α r m) ×ˢ Ici 0) :=
      fun s hs => ⟨hs, ht.le⟩
    have h1 : ContinuousOn (fun s => (st α r m s n).G t) (Ici (sLow α r m)) := hG.comp hmap hmt
    have h2 : ContinuousOn (fun s => (st α r m s n).y t) (Ici (sLow α r m)) := hy.comp hmap hmt
    have h3 : ContinuousOn (fun s => 1 / (st α r m s n).G t ^ 2) (Ici (sLow α r m)) :=
      ContinuousOn.div continuousOn_const (h1.pow 2) fun s hs =>
        pow_ne_zero 2 (G_pos' hα hr hm hanti hs n ht.le).ne'
    exact (h2.sub (continuousOn_const.mul h3)).div_const _

theorem st_continuousOn (n : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ => (st α r m q.1 n).G q.2) (Ici (sLow α r m) ×ˢ Ici 0) ∧
    ContinuousOn (fun q : ℝ × ℝ => (st α r m q.1 n).y q.2) (Ici (sLow α r m) ×ˢ Ici 0) ∧
    ContinuousOn (fun s => (st α r m s n).σ) (Ici (sLow α r m)) := by
  induction n with
  | zero =>
    have h1 : Continuous fun q : ℝ × ℝ => α + q.1 * q.2 :=
      continuous_const.add (continuous_fst.mul continuous_snd)
    refine ⟨h1.continuousOn, ?_, continuousOn_id⟩
    refine ContinuousOn.div continuous_snd.continuousOn (continuous_const.mul h1).continuousOn fun q hq => ?_
    exact mul_ne_zero hα.ne' (G_pos' hα hr hm hanti hq.1 0 hq.2).ne'
  | succ n ih =>
    obtain ⟨hG, hy, hσ⟩ := ih
    have hc := corner_continuousOn_of hα hr hm hanti n hG hy
    have hcp : ∀ s ∈ Ici (sLow α r m), 0 < corner α r m s n := fun s hs => corner_pos hα hr hm hanti hs n
    have hδ : ContinuousOn (fun s => min (r n / corner α r m s n) (st α r m s n).σ) (Ici (sLow α r m)) :=
      contOn_min (continuousOn_const.div hc fun s hs => (hcp s hs).ne') hσ
    have hfst : ContinuousOn (fun q : ℝ × ℝ => q.1) (Ici (sLow α r m) ×ˢ Ici (0 : ℝ)) := continuous_fst.continuousOn
    have hsnd : ContinuousOn (fun q : ℝ × ℝ => q.2) (Ici (sLow α r m) ×ˢ Ici (0 : ℝ)) := continuous_snd.continuousOn
    have hm1 : MapsTo (fun q : ℝ × ℝ => q.1) (Ici (sLow α r m) ×ˢ Ici (0 : ℝ)) (Ici (sLow α r m)) := fun q hq => hq.1
    have hc' : ContinuousOn (fun q : ℝ × ℝ => corner α r m q.1 n) (Ici (sLow α r m) ×ˢ Ici (0 : ℝ)) := hc.comp hfst hm1
    have hδ' : ContinuousOn (fun q : ℝ × ℝ => min (r n / corner α r m q.1 n) (st α r m q.1 n).σ)
      (Ici (sLow α r m) ×ˢ Ici (0 : ℝ)) := hδ.comp hfst hm1
    have hmax : ContinuousOn (fun q : ℝ × ℝ => max (q.2 - corner α r m q.1 n) 0)
      (Ici (sLow α r m) ×ˢ Ici (0 : ℝ)) := contOn_max (hsnd.sub hc') continuousOn_const
    have hG' : ContinuousOn (fun q : ℝ × ℝ => (st α r m q.1 (n + 1)).G q.2) (Ici (sLow α r m) ×ˢ Ici 0) :=
      hG.sub (hδ'.mul hmax)
    refine ⟨hG', ?_, hσ.sub hδ⟩
    have h1 : ContinuousOn (fun q : ℝ × ℝ => (st α r m q.1 n).y (min q.2 (corner α r m q.1 n)))
        (Ici (sLow α r m) ×ˢ Ici (0 : ℝ)) :=
      hy.comp (f := fun q : ℝ × ℝ => (q.1, min q.2 (corner α r m q.1 n))) (hfst.prodMk (contOn_min hsnd hc'))
        fun q hq => ⟨hq.1, le_min hq.2 (hcp q.1 hq.1).le⟩
    have h2 : ContinuousOn (fun q : ℝ × ℝ => (st α r m q.1 n).G (corner α r m q.1 n))
        (Ici (sLow α r m) ×ˢ Ici (0 : ℝ)) :=
      hG.comp (f := fun q : ℝ × ℝ => (q.1, corner α r m q.1 n)) (hfst.prodMk hc')
        fun q hq => ⟨hq.1, (hcp q.1 hq.1).le⟩
    exact h1.add (hmax.div (h2.mul hG') fun q hq => mul_ne_zero
      (G_pos' hα hr hm hanti hq.1 n (hcp q.1 hq.1).le).ne' (G_pos' hα hr hm hanti hq.1 (n + 1) hq.2).ne')

theorem corner_continuousOn (n : ℕ) : ContinuousOn (fun s => corner α r m s n) (Ici (sLow α r m)) :=
  corner_continuousOn_of hα hr hm hanti n (st_continuousOn hα hr hm hanti n).1 (st_continuousOn hα hr hm hanti n).2.1

/-! ### A starting slope that is used up exactly -/

/-- If `α + s c = α + a` with `a > 0` and `s = α m₀ (α + a)²`, then the first corner is `a / s`. -/
theorem corner_zero {s a : ℝ} (ha : 0 < a) (hs : s = α * m 0 * (α + a) ^ 2) (hs' : sLow α r m ≤ s) :
    corner α r m s 0 = a / s := by
  have hs0 : 0 < s := (sLow_pos hα hr hm).trans_le hs'
  have hp : 0 < a / s := div_pos ha hs0
  have h1 : M (st α r m s 0).G (st α r m s 0).y (a / s) = m 0 := by
    simp only [st]
    rw [M_line hα hs0 hp, mul_div_cancel₀ _ hs0.ne', hs]
    have : α + a ≠ 0 := by positivity
    have := hα.ne'
    field_simp
  have h2 : M (st α r m s 0).G (st α r m s 0).y (corner α r m s 0) = m 0 := M_corner hα hr hm hanti hs' 0 0
  exact (prof_line hα hs0).M_strictAnti.injOn (mem_Ioi.2 (corner_pos hα hr hm hanti hs' 0)) (mem_Ioi.2 hp)
    (h2.trans h1.symm)

theorem exists_slope {n : ℕ} (hsum : ∑ k ∈ Finset.range (n + 1), r k ≤ 1) :
    ∃ s, sLow α r m ≤ s ∧ s - ∑ k ∈ Finset.range (n + 1), r k / corner α r m s k = 0 := by
  set s₁ := α * m 0 * (α + 1) ^ 2 with hs₁
  have hr0 := hr 0
  have hm0 := hm 0
  have h01 : r 0 ≤ 1 := le_trans (Finset.single_le_sum (f := r) (fun k _ => (hr k).le) (Finset.mem_range.2 n.succ_pos)) hsum
  have hle : sLow α r m ≤ s₁ := by unfold sLow; rw [hs₁]; gcongr
  have hc : ContinuousOn (fun s => s - ∑ k ∈ Finset.range (n + 1), r k / corner α r m s k) (Icc (sLow α r m) s₁) := by
    have h1 : ∀ k ∈ Finset.range (n + 1), ContinuousOn (fun s => r k / corner α r m s k) (Icc (sLow α r m) s₁) :=
      fun k _ => ContinuousOn.div continuousOn_const
        ((corner_continuousOn hα hr hm hanti k).mono Icc_subset_Ici_self)
        fun s hs => (corner_pos hα hr hm hanti hs.1 k).ne'
    have h2 : ContinuousOn (fun s : ℝ => s) (Icc (sLow α r m) s₁) := continuousOn_id
    exact h2.sub (continuousOn_finsetSum _ h1)
  have hlow : sLow α r m - ∑ k ∈ Finset.range (n + 1), r k / corner α r m (sLow α r m) k ≤ 0 := by
    have h1 := corner_zero hα hr hm hanti hr0 (s := sLow α r m) rfl le_rfl
    have h2 : r 0 / corner α r m (sLow α r m) 0 = sLow α r m := by
      rw [h1]; have := (sLow_pos hα hr hm).ne'; field_simp
    have h3 := Finset.single_le_sum (f := fun k => r k / corner α r m (sLow α r m) k)
      (fun k _ => (div_pos (hr k) (corner_pos hα hr hm hanti le_rfl k)).le) (Finset.mem_range.2 n.succ_pos)
    linarith
  have hhigh : 0 ≤ s₁ - ∑ k ∈ Finset.range (n + 1), r k / corner α r m s₁ k := by
    have h1 := corner_zero hα hr hm hanti one_pos (s := s₁) hs₁ hle
    have hs0 : 0 < s₁ := (sLow_pos hα hr hm).trans_le hle
    have h2 : ∑ k ∈ Finset.range (n + 1), r k / corner α r m s₁ k ≤ ∑ k ∈ Finset.range (n + 1), r k * s₁ := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h3 := corner_mono hα hr hm hanti hle (Nat.zero_le k)
      rw [h1] at h3
      rw [div_le_iff₀ (corner_pos hα hr hm hanti hle k), mul_assoc]
      have h4 : 1 ≤ s₁ * corner α r m s₁ k := by
        rw [div_le_iff₀ hs0] at h3; linarith
      exact le_mul_of_one_le_right (hr k).le h4
    rw [← Finset.sum_mul] at h2
    have h5 := mul_le_mul_of_nonneg_right hsum hs0.le
    linarith
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hle hc ⟨hlow, hhigh⟩
  exact ⟨s, hs.1, hs'⟩

/-- **The result of the construction.** -/
theorem shoot {n : ℕ} (hsum : ∑ k ∈ Finset.range (n + 1), r k ≤ 1) :
    ∃ (β : ℕ → ℝ) (G y : ℝ → ℝ), (∀ k, 0 < β k) ∧ Prof α G y ∧ (∀ k, k < n + 1 → M G y (β k) = m k) ∧
      ∀ t, G t = α + ∑ k ∈ Finset.range (n + 1), (r k / β k * t - r k / β k * max (t - β k) 0) := by
  obtain ⟨s, hs, hs0⟩ := exists_slope hα hr hm hanti hsum
  obtain ⟨p, hp, -⟩ := stage_all hα hr hm hanti hs (n + 1)
  refine ⟨corner α r m s, _, _, corner_pos hα hr hm hanti hs, hp.prof, fun k hk => ?_, fun t => ?_⟩
  · have := M_corner hα hr hm hanti hs k (n + 1 - k)
    rwa [Nat.add_sub_cancel' hk.le] at this
  · rw [(st_formula hα hr hm hanti hs (n + 1) (by linarith)).2 t, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have : s = ∑ k ∈ Finset.range (n + 1), r k / corner α r m s k := by linarith
    rw [← this]; ring

end

end Priority
