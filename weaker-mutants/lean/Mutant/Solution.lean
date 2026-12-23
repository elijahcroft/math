import Mutant.Statement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The first-step equations have exactly one solution, the chance of taking over

Uniqueness: maximum principle. Existence: the limit of `allMutants`, which grows with the number of steps.
-/

namespace Mutant

open Finset Filter Topology

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The left side of the first-step equation at `A`. -/
def stepSum (w : V → V → ℝ) (r : ℝ) (f : Finset V → ℝ) (A : Finset V) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ Aᶜ, r * w x y * (f (insert y A) - f A)
    + ∑ x ∈ Aᶜ, ∑ y ∈ A, w x y * (f (A.erase y) - f A)

/-! ## Uniqueness -/

/-- In a strongly connected network an arrow leads out of every set that is neither empty nor everything. -/
lemma exists_arrow {w : V → V → ℝ} (hw : IsNetwork w) {A : Finset V} (h0 : A.Nonempty) (h1 : A ≠ univ) :
    ∃ x ∈ A, ∃ y ∉ A, 0 < w x y := by
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ : ∃ b, b ∉ A := by
    by_contra h
    push Not at h
    exact h1 (eq_univ_iff_forall.2 h)
  by_contra hcon
  push Not at hcon
  have key : ∀ c, Relation.ReflTransGen (fun a b => 0 < w a b) a c → c ∈ A := by
    intro c hc
    induction hc with
    | refl => exact ha
    | tail _ h ih =>
      by_contra hn
      exact absurd h (not_lt.2 (hcon _ ih _ hn))
  exact hb (key b (hw.connected a b))

lemma stepSum_neg (w : V → V → ℝ) (r : ℝ) (h : Finset V → ℝ) (A : Finset V) :
    stepSum w r (fun B => - h B) A = - stepSum w r h A := by
  unfold stepSum
  rw [neg_add, ← sum_neg_distrib, ← sum_neg_distrib]
  congr 1 <;> refine sum_congr rfl fun x _ => ?_ <;> rw [← sum_neg_distrib] <;>
    exact sum_congr rfl fun y _ => by ring

lemma le_zero_of_stepSum {w : V → V → ℝ} (hw : IsNetwork w) {r : ℝ} (hr : 0 < r) {h : Finset V → ℝ}
    (h0 : h ∅ = 0) (h1 : h univ = 0) (hs : ∀ A : Finset V, A.Nonempty → A ≠ univ → stepSum w r h A = 0)
    (A : Finset V) : h A ≤ 0 := by
  obtain ⟨M, -, hM⟩ := exists_max_image (univ : Finset (Finset V)) h ⟨∅, mem_univ _⟩
  have hMs : (univ.filter fun B : Finset V => h B = h M).Nonempty := ⟨M, by simp⟩
  obtain ⟨B, hB, hBmax⟩ := exists_max_image _ card hMs
  have hBM : h B = h M := (mem_filter.1 hB).2
  have hmax : ∀ C, h C ≤ h B := fun C => by rw [hBM]; exact hM C (mem_univ _)
  refine (hmax A).trans ?_
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact h0.le
  by_cases hu : B = univ
  · rw [hu, h1]
  exfalso
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_arrow hw hne hu
  have hstep := hs B hne hu
  unfold stepSum at hstep
  have t1 : ∀ x ∈ B, ∑ y ∈ Bᶜ, r * w x y * (h (insert y B) - h B) ≤ 0 := fun x _ =>
    sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr.le (hw.nonneg _ _))
      (sub_nonpos.2 (hmax _))
  have t2 : ∑ x ∈ Bᶜ, ∑ y ∈ B, w x y * (h (B.erase y) - h B) ≤ 0 :=
    sum_nonpos fun x _ => sum_nonpos fun y _ =>
      mul_nonpos_of_nonneg_of_nonpos (hw.nonneg _ _) (sub_nonpos.2 (hmax _))
  have s1 : ∑ x ∈ B, ∑ y ∈ Bᶜ, r * w x y * (h (insert y B) - h B) = 0 :=
    le_antisymm (sum_nonpos t1) (by linarith)
  have s2 := (sum_eq_zero_iff_of_nonpos t1).1 s1 x hx
  have s3 := (sum_eq_zero_iff_of_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hr.le (hw.nonneg x y)) (sub_nonpos.2 (hmax (insert y B)))).1 s2 y (mem_compl.2 hy)
  have s4 : h (insert y B) = h B := by
    rcases mul_eq_zero.1 s3 with h' | h'
    · exact absurd h' (mul_pos hr hxy).ne'
    · linarith
  have := hBmax (insert y B) (mem_filter.2 ⟨mem_univ _, by rw [s4, hBM]⟩)
  rw [card_insert_of_notMem hy] at this
  omega

/-- Maximum principle: a function that is `0` at the empty and at the full set and satisfies all first-step equations
is `0` everywhere. -/
lemma eq_zero_of_stepSum {w : V → V → ℝ} (hw : IsNetwork w) {r : ℝ} (hr : 0 < r) {h : Finset V → ℝ}
    (h0 : h ∅ = 0) (h1 : h univ = 0) (hs : ∀ A : Finset V, A.Nonempty → A ≠ univ → stepSum w r h A = 0)
    (A : Finset V) : h A = 0 := by
  refine le_antisymm (le_zero_of_stepSum hw hr h0 h1 hs A) ?_
  have := le_zero_of_stepSum hw hr (h := fun B => - h B) (by simp [h0]) (by simp [h1])
    (fun B hB hB' => by rw [stepSum_neg, hs B hB hB', neg_zero]) A
  linarith

lemma stepSum_sub (w : V → V → ℝ) (r : ℝ) (f g : Finset V → ℝ) (A : Finset V) :
    stepSum w r (fun B => f B - g B) A = stepSum w r f A - stepSum w r g A := by
  unfold stepSum
  rw [add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib]
  congr 1 <;> refine sum_congr rfl fun x _ => ?_ <;> rw [← sum_sub_distrib] <;>
    exact sum_congr rfl fun y _ => by ring

lemma stepSum_mul (w : V → V → ℝ) (r c : ℝ) (f : Finset V → ℝ) (A : Finset V) :
    stepSum w r (fun B => c * f B) A = c * stepSum w r f A := by
  unfold stepSum
  rw [mul_add, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun x _ => ?_ <;> rw [mul_sum] <;>
    exact sum_congr rfl fun y _ => by ring

lemma IsSolution.unique {w : V → V → ℝ} (hw : IsNetwork w) {r : ℝ} (hr : 0 < r) {f g : Finset V → ℝ}
    (hf : IsSolution w r f) (hg : IsSolution w r g) : f = g := by
  funext A
  refine sub_eq_zero.1 (eq_zero_of_stepSum hw hr (h := fun B => f B - g B) ?_ ?_ ?_ A)
  · simp [hf.empty, hg.empty]
  · simp [hf.full, hg.full]
  · intro B hB hB'
    rw [stepSum_sub]
    exact sub_eq_zero.2 ((hf.step B hB hB').trans (hg.step B hB hB').symm)

/-! ## One step -/

section Step

variable {w : V → V → ℝ} {r : ℝ}

lemma fitness_pos (hr : 0 < r) (A : Finset V) (x : V) : 0 < fitness r A x := by
  unfold fitness; split_ifs <;> linarith

lemma total_pos [Nonempty V] (hr : 0 < r) (A : Finset V) : 0 < ∑ z, fitness r A z :=
  sum_pos (fun x _ => fitness_pos hr A x) univ_nonempty

lemma stepChance_nonneg (hw : IsNetwork w) (hr : 0 < r) (A : Finset V) (x y : V) : 0 ≤ stepChance w r A x y :=
  mul_nonneg (div_nonneg (fitness_pos hr A x).le (sum_nonneg fun z _ => (fitness_pos hr A z).le)) (hw.nonneg x y)

/-- The chances of all possible steps sum to `1`. -/
lemma stepChance_sum [Nonempty V] (hw : IsNetwork w) (hr : 0 < r) (A : Finset V) :
    ∑ x, ∑ y, stepChance w r A x y = 1 := by
  unfold stepChance
  simp_rw [← mul_sum, hw.row_sum, mul_one, ← sum_div]
  exact div_self (total_pos hr A).ne'

/-- One step of the process and the first-step equation: the mean of `f` after one step, minus `f A`, is the left side of
the equation divided by the total fitness. -/
lemma mean_after [Nonempty V] (hw : IsNetwork w) (hr : 0 < r) (f : Finset V → ℝ) (A : Finset V) :
    ∑ x, ∑ y, stepChance w r A x y * f (after A x y) - f A = stepSum w r f A / ∑ z, fitness r A z := by
  have h1 : ∑ x, ∑ y, stepChance w r A x y * f (after A x y) - f A
      = ∑ x, ∑ y, stepChance w r A x y * (f (after A x y) - f A) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [stepChance_sum hw hr, one_mul]
  rw [h1, ← sum_add_sum_compl A, stepSum, add_div, sum_div, sum_div]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    rw [← sum_add_sum_compl A, sum_eq_zero, zero_add, sum_div]
    · refine sum_congr rfl fun y _ => ?_
      simp only [stepChance, fitness, after, hx, ite_true]
      ring
    · intro y hy
      simp [after, hx, insert_eq_self.2 hy]
  · refine sum_congr rfl fun x hx => ?_
    have hx' : x ∉ A := mem_compl.1 hx
    rw [← sum_add_sum_compl A, add_comm, sum_eq_zero, zero_add, sum_div]
    · refine sum_congr rfl fun y _ => ?_
      simp only [stepChance, fitness, after, hx', ite_false]
      ring
    · intro y hy
      simp [after, hx', erase_eq_self.2 (mem_compl.1 hy)]

/-! ## The limit exists and solves the equations -/

lemma after_univ (x y : V) : after (univ : Finset V) x y = univ := by simp [after]

lemma after_empty (x y : V) : after (∅ : Finset V) x y = ∅ := by simp [after]

lemma allMutants_nonneg (hw : IsNetwork w) (hr : 0 < r) (n : ℕ) (A : Finset V) : 0 ≤ allMutants w r n A := by
  induction n generalizing A with
  | zero => unfold allMutants; split_ifs <;> norm_num
  | succ n ih =>
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (stepChance_nonneg hw hr A x y) (ih _)

lemma allMutants_le_one [Nonempty V] (hw : IsNetwork w) (hr : 0 < r) (n : ℕ) (A : Finset V) :
    allMutants w r n A ≤ 1 := by
  induction n generalizing A with
  | zero => unfold allMutants; split_ifs <;> norm_num
  | succ n ih =>
    rw [← stepChance_sum hw hr A]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_of_le_one_right (stepChance_nonneg hw hr A x y) (ih _)

lemma allMutants_univ [Nonempty V] (hw : IsNetwork w) (hr : 0 < r) (n : ℕ) : allMutants w r n univ = 1 := by
  induction n with
  | zero => simp [allMutants]
  | succ n ih => simp only [allMutants, after_univ, ih, mul_one]; exact stepChance_sum hw hr univ

lemma allMutants_empty [Nonempty V] (n : ℕ) : allMutants w r n ∅ = 0 := by
  induction n with
  | zero => simp [allMutants, univ_nonempty.ne_empty.symm]
  | succ n ih => simp [allMutants, after_empty, ih]

lemma allMutants_mono [Nonempty V] (hw : IsNetwork w) (hr : 0 < r) (A : Finset V) :
    Monotone fun n => allMutants w r n A := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n generalizing A with
  | zero =>
    by_cases hA : A = univ
    · rw [hA, allMutants_univ hw hr, allMutants_univ hw hr]
    · simp only [allMutants, hA, ite_false]
      exact allMutants_nonneg hw hr 1 A
  | succ n ih =>
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (ih _) (stepChance_nonneg hw hr A x y)

/-- The chance that all are mutants after `n` steps converges to `fixation`. -/
theorem allMutants_tendsto [Nonempty V] (hw : IsNetwork w) (hr : 0 < r) (A : Finset V) :
    Tendsto (fun n => allMutants w r n A) atTop (𝓝 (fixation w r A)) :=
  tendsto_atTop_ciSup (allMutants_mono hw hr A)
    ⟨1, by rintro _ ⟨n, rfl⟩; exact allMutants_le_one hw hr n A⟩

lemma fixation_nonneg [Nonempty V] (hw : IsNetwork w) (hr : 0 < r) (A : Finset V) : 0 ≤ fixation w r A :=
  ge_of_tendsto' (allMutants_tendsto hw hr A) fun n => allMutants_nonneg hw hr n A

lemma fixation_le_one [Nonempty V] (hw : IsNetwork w) (hr : 0 < r) (A : Finset V) : fixation w r A ≤ 1 :=
  le_of_tendsto' (allMutants_tendsto hw hr A) fun n => allMutants_le_one hw hr n A

/-- `fixation` is the mean of `fixation` after one step. -/
lemma fixation_mean [Nonempty V] (hw : IsNetwork w) (hr : 0 < r) (A : Finset V) :
    fixation w r A = ∑ x, ∑ y, stepChance w r A x y * fixation w r (after A x y) := by
  refine tendsto_nhds_unique ((allMutants_tendsto hw hr A).comp (tendsto_add_atTop_nat 1)) ?_
  exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
    (allMutants_tendsto hw hr _).const_mul _

lemma fixation_isSolution [Nonempty V] (hw : IsNetwork w) (hr : 0 < r) : IsSolution w r (fixation w r) where
  empty := tendsto_nhds_unique (allMutants_tendsto hw hr ∅) (by simp only [allMutants_empty]; exact tendsto_const_nhds)
  full := tendsto_nhds_unique (allMutants_tendsto hw hr univ)
    (by simp only [allMutants_univ hw hr]; exact tendsto_const_nhds)
  step := fun A _ _ => by
    have h := mean_after hw hr (fixation w r) A
    rw [← fixation_mean hw hr A, sub_self] at h
    exact (div_eq_zero_iff.1 h.symm).resolve_right (total_pos hr A).ne'

end Step

theorem solution_theorem : SolutionTheorem := by
  intro V _ _ _ w r hw hr f
  constructor
  · exact fun hf => hf.unique hw hr (fixation_isSolution hw hr)
  · rintro rfl
    exact fixation_isSolution hw hr

/-! ## The two starts and the sum `gap` -/

lemma temperature_sum {w : V → V → ℝ} (hw : IsNetwork w) : ∑ v, temperature w v = Fintype.card V := by
  unfold temperature
  rw [sum_comm]
  simp [hw.row_sum]

lemma gap_eq [Nonempty V] {w : V → V → ℝ} (hw : IsNetwork w) (r : ℝ) :
    gap w r = Fintype.card V * (randomStart w r - temperatureStart w r) := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold gap randomStart temperatureStart
  rw [temperature_sum hw, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  field_simp

lemma gap_neg_iff [Nonempty V] {w : V → V → ℝ} (hw : IsNetwork w) (r : ℝ) :
    gap w r < 0 ↔ randomStart w r < temperatureStart w r := by
  have hc : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  rw [gap_eq hw]
  refine ⟨fun h => ?_, fun h => mul_neg_of_pos_of_neg hc (sub_neg.2 h)⟩
  by_contra h'
  exact absurd h (not_lt.2 (mul_nonneg hc.le (sub_nonneg.2 (not_lt.1 h'))))

lemma gap_pos_iff [Nonempty V] {w : V → V → ℝ} (hw : IsNetwork w) (r : ℝ) :
    0 < gap w r ↔ temperatureStart w r < randomStart w r := by
  have hc : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  rw [gap_eq hw, mul_pos_iff_of_pos_left hc, sub_pos]

end Mutant
