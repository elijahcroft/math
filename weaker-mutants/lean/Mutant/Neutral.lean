import Mutant.Solution
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Theorem D: equal fitness

For `r = 1` the chance of taking over from a set is the sum of the chances from its places, and the chances `x v` satisfy
`∑ y, w v y * x y = T v * x v`. Then `gap = ∑ w v y (x v - x y) ≥ ∑ w v y (x y (log x v - log x y)) = 0`.
-/

namespace Mutant

open Finset

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

/-- There are weights of the places, not all zero, with `∑ y, w v y * p y = T v * p v`. -/
lemma exists_weights [Nonempty V] (w : V → V → ℝ) :
    ∃ p : V → ℝ, p ≠ 0 ∧ ∀ v, ∑ y, w v y * p y = temperature w v * p v := by
  let M : Matrix V V ℝ := fun v y => w v y - if v = y then temperature w v else 0
  have h1 : ∃ q : V → ℝ, q ≠ 0 ∧ Matrix.vecMul q M = 0 := by
    refine ⟨fun _ => 1, fun h => ?_, ?_⟩
    · exact one_ne_zero (congrFun h (Classical.arbitrary V))
    · funext y
      simp [Matrix.vecMul, dotProduct, M, sum_sub_distrib, temperature]
  obtain ⟨p, hp, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (Matrix.exists_vecMul_eq_zero_iff.1 h1)
  refine ⟨p, hp, fun v => ?_⟩
  have := congrFun h v
  simp only [Matrix.mulVec, dotProduct, M, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
    Pi.zero_apply] at this
  linarith

/-- For equal fitness the sum of such weights over the set of mutants does not change on average. -/
lemma stepSum_weights {w : V → V → ℝ} {p : V → ℝ} (hp : ∀ v, ∑ y, w v y * p y = temperature w v * p v)
    (A : Finset V) : stepSum w 1 (fun B => ∑ v ∈ B, p v) A = 0 := by
  have h1 : ∑ x ∈ A, ∑ y ∈ Aᶜ, 1 * w x y * (∑ v ∈ insert y A, p v - ∑ v ∈ A, p v) = ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y * p y :=
    sum_congr rfl fun x _ => sum_congr rfl fun y hy => by rw [sum_insert (mem_compl.1 hy)]; ring
  have h2 : ∑ x ∈ Aᶜ, ∑ y ∈ A, w x y * (∑ v ∈ A.erase y, p v - ∑ v ∈ A, p v) = - ∑ x ∈ Aᶜ, ∑ y ∈ A, w x y * p y := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun y hy => by rw [← add_sum_erase A p hy]; ring
  have h3 : ∑ x ∈ A, ∑ y ∈ A, w x y * p y + ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y * p y = ∑ x ∈ A, temperature w x * p x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [sum_add_sum_compl, hp]
  have h4 : ∑ x ∈ A, ∑ y ∈ A, w x y * p y + ∑ x ∈ Aᶜ, ∑ y ∈ A, w x y * p y = ∑ x ∈ A, temperature w x * p x := by
    rw [sum_add_sum_compl, sum_comm]
    exact sum_congr rfl fun y _ => by rw [temperature, sum_mul]
  unfold stepSum
  rw [h1, h2]
  linarith

section

variable [Nonempty V] {w : V → V → ℝ}

/-- For equal fitness the chances `x v` sum to `1` and satisfy `∑ y, w v y * x y = T v * x v`. -/
lemma neutral_chances (hw : IsNetwork w) : (∑ v, fixationFrom w 1 v = 1) ∧
    ∀ v, ∑ y, w v y * fixationFrom w 1 y = temperature w v * fixationFrom w 1 v := by
  obtain ⟨p, hp0, hp⟩ := exists_weights w
  have hs : ∑ v, p v ≠ 0 := by
    intro h
    refine hp0 (funext fun v => ?_)
    have := eq_zero_of_stepSum hw one_pos (h := fun B => ∑ v ∈ B, p v) (by simp) h
      (fun A _ _ => stepSum_weights hp A) {v}
    simpa using this
  have hsol : IsSolution w 1 fun B => (∑ v, p v)⁻¹ * ∑ v ∈ B, p v := by
    refine ⟨by simp, inv_mul_cancel₀ hs, fun A _ _ => ?_⟩
    have h := stepSum_mul w 1 (∑ v, p v)⁻¹ (fun B => ∑ v ∈ B, p v) A
    rwa [stepSum_weights hp, mul_zero] at h
  have hx : ∀ v, fixationFrom w 1 v = (∑ v, p v)⁻¹ * p v := fun v => by
    rw [fixationFrom, ← (solution_theorem V w 1 hw one_pos _).1 hsol]
    beta_reduce
    rw [sum_singleton]
  constructor
  · simp only [hx]
    rw [← mul_sum, inv_mul_cancel₀ hs]
  · intro v
    simp only [hx]
    have := hp v
    calc ∑ y, w v y * ((∑ v, p v)⁻¹ * p y) = (∑ v, p v)⁻¹ * ∑ y, w v y * p y := by
          rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      _ = _ := by rw [this]; ring

lemma neutral_pos (hw : IsNetwork w) (v : V) : 0 < fixationFrom w 1 v := by
  obtain ⟨hsum, heq⟩ := neutral_chances hw
  have h0 : ∀ u, 0 ≤ fixationFrom w 1 u := fun u => fixation_nonneg hw one_pos _
  refine lt_of_le_of_ne (h0 v) fun hv => ?_
  have hall : ∀ u, Relation.ReflTransGen (fun a b => 0 < w a b) v u → fixationFrom w 1 u = 0 := by
    intro u hu
    induction hu with
    | refl => exact hv.symm
    | @tail b c _ hbc ih =>
      have h := heq b
      rw [ih, mul_zero] at h
      have := (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hw.nonneg b y) (h0 y)).1 h c (mem_univ c)
      exact (mul_eq_zero.1 this).resolve_left hbc.ne'
  rw [sum_eq_zero fun u _ => hall u (hw.connected v u)] at hsum
  exact zero_ne_one hsum

/-- `b (log a - log b) ≤ a - b` for positive `a, b`, with equality only for `a = b`. -/
lemma log_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a - b - b * (Real.log a - Real.log b) ∧ (a - b - b * (Real.log a - Real.log b) = 0 → a = b) := by
  have h1 : a - b - b * (Real.log a - Real.log b) = b * (a / b - 1 - Real.log (a / b)) := by
    rw [Real.log_div ha.ne' hb.ne']
    field_simp
  rw [h1]
  constructor
  · exact mul_nonneg hb.le (by linarith [Real.log_le_sub_one_of_pos (div_pos ha hb)])
  · intro h
    by_contra hne
    have h2 : a / b ≠ 1 := fun h => hne ((div_eq_one_iff_eq hb.ne').1 h)
    have := Real.log_lt_sub_one_of_pos (div_pos ha hb) h2
    rcases mul_eq_zero.1 h with h | h <;> linarith

lemma neutral_gap (hw : IsNetwork w) : gap w 1 = ∑ v, ∑ y, w v y * (fixationFrom w 1 v - fixationFrom w 1 y
    - fixationFrom w 1 y * (Real.log (fixationFrom w 1 v) - Real.log (fixationFrom w 1 y))) := by
  obtain ⟨-, heq⟩ := neutral_chances hw
  set x := fixationFrom w 1 with hx
  have e1 : ∑ v, ∑ y, w v y * x v = ∑ v, x v :=
    sum_congr rfl fun v _ => by rw [← sum_mul, hw.row_sum, one_mul]
  have e2 : ∑ v, ∑ y, w v y * x y = ∑ v, temperature w v * x v := sum_congr rfl fun v _ => heq v
  have e3 : ∑ v, ∑ y, w v y * x y * Real.log (x v) = ∑ v, temperature w v * x v * Real.log (x v) :=
    sum_congr rfl fun v _ => by rw [← sum_mul, heq]
  have e4 : ∑ v, ∑ y, w v y * x y * Real.log (x y) = ∑ v, temperature w v * x v * Real.log (x v) := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [← sum_mul, ← sum_mul]; rfl
  have e5 : ∑ v, ∑ y, w v y * (x v - x y - x y * (Real.log (x v) - Real.log (x y)))
      = ∑ v, ∑ y, w v y * x v - ∑ v, ∑ y, w v y * x y
        - (∑ v, ∑ y, w v y * x y * Real.log (x v) - ∑ v, ∑ y, w v y * x y * Real.log (x y)) := by
    simp only [← sum_sub_distrib]
    exact sum_congr rfl fun v _ => sum_congr rfl fun y _ => by ring
  rw [e5, e1, e2, e3, e4, sub_self, sub_zero, ← sum_sub_distrib]
  exact sum_congr rfl fun v _ => by rw [sub_mul, one_mul]

end

theorem theorem_D : TheoremD := by
  intro V _ _ _ w hw
  have hx := neutral_pos hw
  have hterm : ∀ v y, 0 ≤ w v y * (fixationFrom w 1 v - fixationFrom w 1 y
      - fixationFrom w 1 y * (Real.log (fixationFrom w 1 v) - Real.log (fixationFrom w 1 y))) :=
    fun v y => mul_nonneg (hw.nonneg v y) (log_bound (hx v) (hx y)).1
  have hrow : ∀ v ∈ univ, 0 ≤ ∑ y, w v y * (fixationFrom w 1 v - fixationFrom w 1 y
      - fixationFrom w 1 y * (Real.log (fixationFrom w 1 v) - Real.log (fixationFrom w 1 y))) :=
    fun v _ => sum_nonneg fun y _ => hterm v y
  have hg : 0 ≤ gap w 1 := by rw [neutral_gap hw]; exact sum_nonneg hrow
  constructor
  · by_contra h
    exact absurd ((gap_neg_iff hw 1).2 (not_le.1 h)) (not_lt.2 hg)
  · constructor
    · intro h
      have h0 : gap w 1 = 0 := by rw [gap_eq hw, h, sub_self, mul_zero]
      rw [neutral_gap hw] at h0
      have harrow : ∀ v y, 0 < w v y → fixationFrom w 1 v = fixationFrom w 1 y := by
        intro v y hvy
        have h1 := (sum_eq_zero_iff_of_nonneg hrow).1 h0 v (mem_univ v)
        have h2 := (sum_eq_zero_iff_of_nonneg fun y _ => hterm v y).1 h1 y (mem_univ y)
        exact (log_bound (hx v) (hx y)).2 ((mul_eq_zero.1 h2).resolve_left hvy.ne')
      have hconst : ∀ v y, fixationFrom w 1 v = fixationFrom w 1 y := by
        intro v y
        induction hw.connected v y with
        | refl => rfl
        | tail _ h ih => exact ih.trans (harrow _ _ h)
      intro v
      have h1 := (neutral_chances hw).2 v
      rw [sum_congr rfl fun y _ => by rw [hconst y v], ← sum_mul, hw.row_sum] at h1
      exact (mul_right_cancel₀ (hx v).ne' h1).symm
    · intro h
      have h0 : gap w 1 = 0 := by simp [gap, h]
      rw [gap_eq hw] at h0
      have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      linarith [(mul_eq_zero.1 h0).resolve_left hc]

end Mutant
