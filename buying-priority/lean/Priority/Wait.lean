import Priority.Statement
import Priority.Shape
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.BigOperators.Field

/-!
# The mean wait: existence, uniqueness, closed form

From the recursion alone: `Y(a) = a W(a)` satisfies `Y(t) - Y(u) = W₀ (t - u) / (L(u) L(t))` whenever no rate lies
strictly between `u` and `t`; so its derivative is `W₀ / L²`.
-/

namespace Priority

open Finset Filter Topology

variable {N : ℕ} {Q : Queue N} {b : Fin N → ℝ}

theorem alpha_pos (Q : Queue N) : 0 < 1 - ∑ k, Q.load k := sub_pos.2 Q.load_lt_one

/-- `L` with positive parts instead of a restricted sum. -/
theorem L_eq (hb : ∀ i, 0 < b i) (t : ℝ) : L Q b t = 1 - ∑ k, Q.load k * max (1 - t / b k) 0 := by
  unfold L
  rw [sum_filter]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [max_eq_left]
    rw [sub_nonneg, div_le_one (hb k)]; exact h.le
  · rw [max_eq_right, mul_zero]
    rw [sub_nonpos, one_le_div (hb k)]; exact not_lt.1 h

theorem L_ge (hb : ∀ i, 0 < b i) {t : ℝ} (ht : 0 ≤ t) : 1 - ∑ k, Q.load k ≤ L Q b t := by
  rw [L_eq hb]
  have : ∑ k, Q.load k * max (1 - t / b k) 0 ≤ ∑ k, Q.load k := by
    refine sum_le_sum fun k _ => ?_
    have h1 : 0 ≤ t / b k := div_nonneg ht (hb k).le
    have h2 : max (1 - t / b k) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have := mul_le_mul_of_nonneg_left h2 (Q.load_pos k).le
    linarith
  linarith

theorem L_pos (hb : ∀ i, 0 < b i) {t : ℝ} (ht : 0 ≤ t) : 0 < L Q b t :=
  (alpha_pos Q).trans_le (L_ge hb ht)

theorem L_zero (hb : ∀ i, 0 < b i) : L Q b 0 = 1 - ∑ k, Q.load k := by
  rw [L_eq hb]; simp

theorem L_continuous (hb : ∀ i, 0 < b i) : Continuous (L Q b) := by
  have : L Q b = fun t => 1 - ∑ k, Q.load k * max (1 - t / b k) 0 := funext (L_eq hb)
  rw [this]
  have h : ∀ k ∈ (univ : Finset (Fin N)), Continuous fun t : ℝ => Q.load k * max (1 - t / b k) 0 := fun k _ =>
    continuous_const.mul ((continuous_const.sub (continuous_id.div_const _)).max continuous_const)
  exact continuous_const.sub (continuous_finsetSum _ h)

theorem filter_ssubset {a : ℝ} {k : Fin N} (hk : b k < a) :
    ({j | b j < b k} : Finset (Fin N)) ⊂ ({j | b j < a} : Finset (Fin N)) := by
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨k, by simpa using hk, by simp⟩
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact hj.trans hk

/-- A solution of the recursion, computed from the lowest rate upwards. -/
noncomputable def waitSol (Q : Queue N) (b : Fin N → ℝ) (a : ℝ) : ℝ :=
  (Q.W0 / (1 - ∑ k, Q.load k) -
    ∑ k ∈ ({k | b k < a} : Finset (Fin N)).attach, Q.load k.1 * waitSol Q b (b k.1) * (1 - b k.1 / a)) /
      (1 - ∑ k with a < b k, Q.load k * (1 - a / b k))
termination_by #{k | b k < a}
decreasing_by exact card_lt_card (filter_ssubset (mem_filter.1 k.2).2)

theorem waitSol_isWait : IsWait Q b (waitSol Q b) := by
  intro a _
  rw [waitSol]
  congr 2
  exact sum_attach ({k | b k < a} : Finset (Fin N)) fun k => Q.load k * waitSol Q b (b k) * (1 - b k / a)

theorem isWait_unique (hb : ∀ i, 0 < b i) {W W' : ℝ → ℝ} (h : IsWait Q b W) (h' : IsWait Q b W') :
    ∀ n : ℕ, ∀ a, 0 < a → #{k | b k < a} = n → W a = W' a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha hn
    rw [h a ha, h' a ha]
    congr 2
    refine sum_congr rfl fun k hk => ?_
    have hk := (mem_filter.1 hk).2
    rw [ih _ (hn ▸ card_lt_card (filter_ssubset hk)) (b k) (hb k) rfl]

theorem wait_exists_unique : WaitExistsUnique := fun _ _ _ hb =>
  ⟨⟨_, waitSol_isWait⟩, fun _ _ h h' a ha => isWait_unique hb h h' _ a ha rfl⟩

/-! ### The stretch formula -/

section
variable {W : ℝ → ℝ}

/-- The recursion for `Y(a) = a W(a)`, with the sum over the rates below any `t` such that no rate lies strictly
between `u` and `t`. -/
theorem Y_mul_L (hb : ∀ i, 0 < b i) (hW : IsWait Q b W) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t)
    (hno : ∀ k, b k < t → b k ≤ u) :
    u * W u * L Q b u = (∑ k with b k < t, Q.load k * (b k * W (b k)))
      + u * (Q.W0 / (1 - ∑ k, Q.load k) - ∑ k with b k < t, Q.load k / b k * (b k * W (b k))) := by
  rcases hu.eq_or_lt with rfl | hu
  · have : ({k | b k < t} : Finset (Fin N)) = ∅ := by
      ext k
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hk
      exact absurd (hno k hk) (not_le.2 (hb k))
    simp [this]
  have h1 : W u * L Q b u = Q.W0 / (1 - ∑ k, Q.load k)
      - ∑ k with b k < u, Q.load k * W (b k) * (1 - b k / u) := by
    have hL := (L_pos (Q := Q) hb hu.le).ne'
    rw [hW u hu]
    exact div_mul_cancel₀ _ hL
  have h2 : ∑ k with b k < u, Q.load k * W (b k) * (1 - b k / u)
      = ∑ k with b k < t, Q.load k * W (b k) * (1 - b k / u) := by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases h3 : b k < u
    · rw [ite_eq_left h3, ite_eq_left (h3.trans_le hut)]
    · rw [ite_eq_right h3]
      split_ifs with h4
      · have : b k = u := le_antisymm (hno k h4) (not_lt.1 h3)
        rw [this, div_self hu.ne']; ring
      · rfl
  rw [mul_assoc, h1, h2, mul_sub, mul_sub, mul_sum, mul_sum]
  rw [add_sub_left_comm, sub_eq_add_neg, ← sum_neg_distrib, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have := (hb k).ne'
  field_simp
  ring

theorem L_stretch (hb : ∀ i, 0 < b i) {u t : ℝ} (hut : u ≤ t) (hno : ∀ k, b k < t → b k ≤ u) :
    L Q b u = (1 - ∑ k, Q.load k + ∑ k with b k < t, Q.load k)
      + u * (∑ k, Q.load k / b k - ∑ k with b k < t, Q.load k / b k) := by
  rw [L_eq hb, sum_filter, sum_filter, ← sum_sub_distrib, mul_sum, sub_add, sub_add, ← sum_sub_distrib,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have hk := hb k
  split_ifs with h
  · rw [max_eq_right]
    · ring
    · rw [sub_nonpos, one_le_div hk]; exact hno k h
  · rw [max_eq_left]
    · field_simp; ring
    · rw [sub_nonneg, div_le_one hk]; exact hut.trans (not_lt.1 h)

/-- On every stretch `q c - p σ = W₀`. -/
theorem wronskian (hb : ∀ i, 0 < b i) (hW : IsWait Q b W) :
    ∀ n : ℕ, ∀ t, 0 < t → #{k | b k < t} = n →
    (Q.W0 / (1 - ∑ k, Q.load k) - ∑ k with b k < t, Q.load k / b k * (b k * W (b k)))
        * (1 - ∑ k, Q.load k + ∑ k with b k < t, Q.load k)
      - (∑ k with b k < t, Q.load k * (b k * W (b k)))
        * (∑ k, Q.load k / b k - ∑ k with b k < t, Q.load k / b k) = Q.W0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hn
    rcases ({k | b k < t} : Finset (Fin N)).eq_empty_or_nonempty with he | hne
    · rw [he]
      have := (alpha_pos Q).ne'
      simp only [sum_empty, sub_zero, add_zero, zero_mul]
      exact div_mul_cancel₀ _ this
    · obtain ⟨j, hj, hmax⟩ := exists_max_image _ b hne
      have hj := (mem_filter.1 hj).2
      have hsplit : ∀ g : Fin N → ℝ, ∑ k with b k < t, g k = ∑ k with b k < b j, g k + ∑ k with b k = b j, g k := by
        intro g
        rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        by_cases h1 : b k < t
        · rcases (hmax k (by simpa using h1)).lt_or_eq with h2 | h2
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h2.ne, add_zero]
          · rw [ite_eq_left h1, ite_eq_right h2.not_lt, ite_eq_left h2, zero_add]
        · have h2 : b j < b k := hj.trans_le (not_lt.1 h1)
          rw [ite_eq_right h1, ite_eq_right h2.not_gt, ite_eq_right h2.ne', add_zero]
      have hIH := ih _ (hn ▸ card_lt_card (filter_ssubset hj)) (b j) (hb j) rfl
      have hY := Y_mul_L hb hW (hb j).le le_rfl (u := b j) (t := b j) fun k hk => hk.le
      rw [L_stretch hb le_rfl (u := b j) (t := b j) fun k hk => hk.le] at hY
      have e1 : ∑ k with b k = b j, Q.load k / b k = (∑ k with b k = b j, Q.load k) / b j := by
        rw [sum_div]
        exact sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]
      have e2 : ∑ k with b k = b j, Q.load k * (b k * W (b k))
          = (∑ k with b k = b j, Q.load k) * (b j * W (b j)) := by
        rw [sum_mul]
        exact sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]
      have e3 : ∑ k with b k = b j, Q.load k / b k * (b k * W (b k))
          = (∑ k with b k = b j, Q.load k) / b j * (b j * W (b j)) := by
        rw [sum_div, sum_mul]
        exact sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]
      simp only [hsplit, e1, e2, e3]
      have hbj := (hb j).ne'
      generalize hR : (∑ k with b k = b j, Q.load k) / b j = R
      have hR' : ∑ k with b k = b j, Q.load k = R * b j := by rw [← hR]; field_simp
      rw [hR']
      generalize b j * W (b j) = Y at *
      linear_combination hIH - R * hY

/-- The stretch formula. -/
theorem stretch (hb : ∀ i, 0 < b i) (hW : IsWait Q b W) {u t : ℝ} (hu : 0 ≤ u) (hut : u < t)
    (hno : ∀ k, b k < t → b k ≤ u) :
    t * W t - u * W u = Q.W0 * (t - u) / (L Q b u * L Q b t) := by
  have ht : 0 < t := hu.trans_lt hut
  have h1 := Y_mul_L hb hW hu hut.le hno
  have h2 := Y_mul_L hb hW ht.le le_rfl (u := t) (t := t) fun k hk => hk.le
  have h3 := L_stretch (Q := Q) hb hut.le hno
  have h4 := L_stretch (Q := Q) hb (le_refl t) fun k hk => hk.le
  have h5 := wronskian hb hW _ t ht rfl
  have p1 := L_pos (Q := Q) hb hu
  have p2 := L_pos (Q := Q) hb ht.le
  rw [eq_div_iff (mul_pos p1 p2).ne']
  have : (t * W t - u * W u) * (L Q b u * L Q b t)
      = (t * W t * L Q b t) * L Q b u - (u * W u * L Q b u) * L Q b t := by ring
  rw [this, h1, h2, h3, h4]
  linear_combination (t - u) * h5

/-- `Y(a) = a W(a)` has derivative `W₀ / L(a)²` on `[0, ∞)`. -/
theorem Y_deriv (hb : ∀ i, 0 < b i) (hW : IsWait Q b W) {a : ℝ} (ha : 0 ≤ a) :
    HasDerivWithinAt (fun t => t * W t) (Q.W0 / L Q b a ^ 2) (Set.Ici 0) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h1 : ∀ᶠ u in 𝓝 a, ∀ k, (b k < a → b k < u) ∧ (a < b k → u < b k) := by
    rw [eventually_all]
    intro k
    rcases lt_trichotomy (b k) a with h | h | h
    · filter_upwards [lt_mem_nhds h] with u hu
      exact ⟨fun _ => hu, fun h' => absurd h h'.not_gt⟩
    · exact Eventually.of_forall fun u => ⟨fun h' => absurd h h'.ne, fun h' => absurd h h'.ne'⟩
    · filter_upwards [gt_mem_nhds h] with u hu
      exact ⟨fun h' => absurd h h'.not_gt, fun _ => hu⟩
  have h2 : (fun u => Q.W0 / (L Q b a * L Q b u)) =ᶠ[𝓝[Set.Ici 0 \ {a}] a] slope (fun t => t * W t) a := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with u hu hu'
    have hu0 : 0 ≤ u := hu'.1
    have hne : u ≠ a := hu'.2
    have p1 := (L_pos (Q := Q) hb ha).ne'
    have p2 := (L_pos (Q := Q) hb hu0).ne'
    rw [slope_def_field, eq_div_iff (sub_ne_zero.2 hne)]
    rcases lt_or_gt_of_ne hne with h | h
    · have := stretch hb hW hu0 h fun k hk => ((hu k).1 hk).le
      rw [← neg_sub (a * W a), this]; ring
    · have := stretch hb hW ha h fun k hk => not_lt.1 fun h' => absurd ((hu k).2 h') hk.not_gt
      rw [this]; ring
  refine Tendsto.congr' h2 ?_
  have p1 := (L_pos (Q := Q) hb ha).ne'
  have hc : ContinuousAt (fun u => Q.W0 / (L Q b a * L Q b u)) a :=
    continuousAt_const.div (continuousAt_const.mul (L_continuous hb).continuousAt) (mul_ne_zero p1 p1)
  rw [pow_two]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

theorem Y_hasDerivAt (hb : ∀ i, 0 < b i) (hW : IsWait Q b W) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t => t * W t) (Q.W0 / L Q b a ^ 2) a :=
  (Y_deriv hb hW ha.le).hasDerivAt (Ici_mem_nhds ha)

theorem closed_form : ClosedForm := by
  intro N Q b hb W hW
  refine ⟨?_, fun a ha => Y_hasDerivAt hb hW ha, fun u t hu hut hno => ?_, fun t ht hno => ?_⟩
  · have := (Y_deriv hb hW le_rfl).continuousWithinAt.tendsto
    simp only [zero_mul] at this
    exact this.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  · exact stretch hb hW hu.le hut fun k hk => not_lt.1 fun h => hno k ⟨h, hk⟩
  · have := stretch hb hW le_rfl ht fun k hk => absurd hk (hno k)
    rw [L_zero hb] at this
    simpa using this

end

end Priority
