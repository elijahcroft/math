import Leximin.Sorting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# The exchange property (Step 1 of the written proof)

`exchange`: let `p` be leximin-optimal and let `B` be an allocation that is drawn with positive
probability and does not serve agent `i`. Then no allocation serves `i` and all agents which `B`
serves and whose utility is at most that of `i`. (Otherwise one could move a little probability to
that allocation.) This is the only property of leximin that the bound needs.
-/

namespace Leximin
open Finset

variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] {S : Setting N M}
  {p : (N → Option M) → ℝ}

theorem served_nonneg (hp : S.IsLottery p) (i : N) : 0 ≤ served p i :=
  sum_nonneg fun A _ => hp.nonneg A

theorem served_le_one (hp : S.IsLottery p) (i : N) : served p i ≤ 1 := by
  rw [← hp.sum_one]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => hp.nonneg A

omit [DecidableEq M] in
theorem served_eq (p : (N → Option M) → ℝ) (i : N) :
    served p i = ∑ A, p A * (if (A i).isSome then 1 else 0) := by
  simp [served, sum_filter]

/-- The probability that `i` is not served. -/
theorem one_sub_served (hp : S.IsLottery p) (i : N) :
    1 - served p i = ∑ A, p A * (if (A i).isSome then 0 else 1) := by
  have h : served p i + ∑ A, p A * (if (A i).isSome then 0 else 1) = 1 := by
    rw [served_eq, ← sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun A _ => ?_) hp.sum_one
    split_ifs <;> ring
  linarith

omit [DecidableEq M] in
/-- The expected number of units is the sum of demand times utility. -/
theorem expectedUnits_eq (p : (N → Option M) → ℝ) :
    S.expectedUnits p = ∑ i, (S.demand i : ℝ) * served p i := by
  simp only [Setting.expectedUnits, Setting.units, served_eq, mul_sum, Nat.cast_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun A _ => ?_
  split_ifs <;> simp [mul_comm]

/-- The lottery `p` after moving the probability `δ` from `B` to `C`. -/
def move (p : (N → Option M) → ℝ) (B C : N → Option M) (δ : ℝ) (A : N → Option M) : ℝ :=
  p A + (if A = C then δ else 0) - (if A = B then δ else 0)

theorem move_isLottery (hp : S.IsLottery p) {B C : N → Option M} {δ : ℝ} (h0 : 0 ≤ δ)
    (hδ : δ ≤ p B) (hC : S.IsAllocation C) : S.IsLottery (move p B C δ) where
  nonneg A := by
    have h1 : (0 : ℝ) ≤ if A = C then δ else 0 := by split_ifs <;> simp [h0]
    have h2 := hp.nonneg A
    unfold move
    by_cases hA : A = B
    · subst hA; simp only [ite_true]; linarith
    · simp only [hA, ite_false]; linarith
  sum_one := by
    simp [move, sum_sub_distrib, sum_add_distrib, hp.sum_one]
  feasible A hA := by
    by_cases h : p A = 0
    · by_cases hAC : A = C
      · exact hAC ▸ hC
      · exfalso; apply hA
        by_cases hAB : A = B
        · subst hAB
          have : δ = 0 := le_antisymm (hδ.trans h.le) h0
          simp [move, h, this]
        · simp [move, h, hAC, hAB]
    · exact hp.feasible A h

theorem served_move (B C : N → Option M) (δ : ℝ) (i : N) :
    served (move p B C δ) i =
      served p i + (if (C i).isSome then δ else 0) - (if (B i).isSome then δ else 0) := by
  simp [served, move, sum_sub_distrib, sum_add_distrib, sum_ite_eq']

omit [DecidableEq N] in
/-- A small step size: `δ > 0`, at most `b`, and too small to bring any value above `t` down to `t`. -/
theorem exists_small (u : N → ℝ) (t b : ℝ) (hb : 0 < b) :
    ∃ δ, 0 < δ ∧ δ ≤ b ∧ ∀ j, t < u j → t + δ < u j := by
  let T : Finset ℝ := insert b ((univ.filter fun j => t < u j).image fun j => (u j - t) / 2)
  have hne : T.Nonempty := insert_nonempty _ _
  refine ⟨T.min' hne, ?_, min'_le _ b (mem_insert_self _ _), fun j hj => ?_⟩
  · rw [lt_min'_iff]
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact hb
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      have := (mem_filter.1 hj).2
      linarith
  · have hm : (u j - t) / 2 ∈ T :=
      mem_insert_of_mem (mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ j, hj⟩, rfl⟩)
    have h := min'_le T _ hm
    linarith

/-- **Exchange property.** -/
theorem exchange (hp : S.IsLeximin p) {B C : N → Option M} {i : N} (hB : p B ≠ 0)
    (hi : ¬ (B i).isSome) (hC : S.IsAllocation C) (hCi : (C i).isSome) :
    ∃ j, served p j ≤ served p i ∧ (B j).isSome ∧ ¬ (C j).isSome := by
  by_contra hcon
  push Not at hcon
  have hpB : 0 < p B := lt_of_le_of_ne (hp.1.nonneg B) (Ne.symm hB)
  obtain ⟨δ, h0, hδ, hsmall⟩ := exists_small (served p) (served p i) (p B) hpB
  apply hp.2 _ (move_isLottery hp.1 h0.le hδ hC)
  apply lexLess_of_raise i
  · rw [served_move, ite_eq_left hCi, ite_eq_right hi]; linarith
  · intro j hj
    rw [served_move]
    by_cases h : (B j).isSome
    · rw [ite_eq_left h, ite_eq_left (hcon j hj h)]; linarith
    · rw [ite_eq_right h]; split_ifs <;> linarith
  · intro j hj
    have := hsmall j hj
    rw [served_move]
    split_ifs <;> linarith

end Leximin
