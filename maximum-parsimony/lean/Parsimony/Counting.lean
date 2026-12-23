import Parsimony.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# The two counting arguments

`X` and `Y` are the scores on two trees `T` and `T'`. Everything that the proofs of Theorems 1
and 2 use about scores is collected in the structure `Nice` (each item is proved for real trees
in the other files) and in `SameDist` (Steel: equally many characters for every score).
-/

set_option linter.unusedSectionVars false

namespace Parsimony

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The properties of a parsimony score that the counting arguments use. -/
structure Nice (X : (α → Bool) → ℕ) : Prop where
  /-- changing one leaf changes the score by at most one -/
  flip_le : ∀ v f, X (flip v f) ≤ X f + 1
  /-- score zero means constant -/
  zero_iff : ∀ f, X f = 0 ↔ ∀ a b, f a = f b
  /-- Lemma 1(a) -/
  sum_le : ∀ f, ∑ v, (1 - ((X (flip v f) : ℤ) - X f)) ≤ 4 * X f
  /-- Lemma 1(c) -/
  sum_lt : ∀ f, 1 ≤ X f → 4 * X f + 1 ≤ Fintype.card α →
    ∑ v, (1 - ((X (flip v f) : ℤ) - X f)) ≤ 4 * X f - 1
  /-- the score is at most the number of leaves with a given state -/
  le_card : ∀ f s, X f ≤ #{a | f a = s}
  /-- at least `2 X - 1` lowering leaves force a state that occurs on at most `X` leaves -/
  few : ∀ f, 1 ≤ X f → 2 * X f ≤ #{v | X (flip v f) + 1 = X f} + 1 → ∃ s, #{a | f a = s} ≤ X f

/-- Equally many characters for every score. -/
def SameDist (X Y : (α → Bool) → ℕ) : Prop :=
  ∀ j, #{f | X f = j} = #{f | Y f = j}

variable {X Y : (α → Bool) → ℕ}

theorem SameDist.sum_eq (h : SameDist X Y) (φ : ℕ → ℤ) : ∑ f, φ (X f) = ∑ f, φ (Y f) := by
  have hm : (univ : Finset (α → Bool)).val.map X = (univ : Finset (α → Bool)).val.map Y := by
    ext j
    have := h j
    rw [Multiset.count_map, Multiset.count_map]
    simp only [Finset.card_def, Finset.filter_val] at this
    simpa only [eq_comm] using this
  have h2 := congrArg (fun m => (Multiset.map φ m).sum) hm
  simp only [Multiset.map_map, Function.comp_def] at h2
  exact h2

theorem Nice.le_flip (hX : Nice X) (v : α) (f : α → Bool) : X f ≤ X (flip v f) + 1 := by
  simpa using hX.flip_le v (flip v f)

theorem Nice.sum_diff_ge (hX : Nice X) (f : α → Bool) :
    (Fintype.card α : ℤ) - 4 * X f ≤ ∑ v, ((X (flip v f) : ℤ) - X f) := by
  have := hX.sum_le f
  rw [Finset.sum_sub_distrib] at this
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
  linarith

theorem Nice.sum_diff_gt (hX : Nice X) (f : α → Bool) (h1 : 1 ≤ X f)
    (h2 : 4 * X f + 1 ≤ Fintype.card α) :
    (Fintype.card α : ℤ) - 4 * X f + 1 ≤ ∑ v, ((X (flip v f) : ℤ) - X f) := by
  have := hX.sum_lt f h1 h2
  rw [Finset.sum_sub_distrib] at this
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
  linarith

/-- If there are more than `4 X` leaves, some leaf raises the score. -/
theorem Nice.exists_raise (hX : Nice X) (f : α → Bool) (h : 4 * X f < Fintype.card α) :
    ∃ v, X (flip v f) = X f + 1 := by
  by_contra hc
  push Not at hc
  have h1 := hX.sum_diff_ge f
  have h2 : ∑ v, ((X (flip v f) : ℤ) - X f) ≤ ∑ _v : α, (0 : ℤ) := by
    apply Finset.sum_le_sum
    intro v _
    have := hc v
    have := hX.flip_le v f
    omega
  simp only [sum_const_zero] at h2
  omega

theorem Nice.eq_zero_of (hX : Nice X) (hY : Nice Y) {f : α → Bool} (h : X f = 0) : Y f = 0 :=
  (hY.zero_iff f).2 ((hX.zero_iff f).1 h)

/-! ### Theorem 1: at most `k` changes -/

theorem exists_cross (hX : Nice X) (hY : Nice Y) (h0 : ∃ f, X f ≤ 1 ∧ 2 ≤ Y f) (k : ℕ)
    (hk : 1 ≤ k) (hn : 4 * k + 1 ≤ Fintype.card α) : ∃ f, X f ≤ k ∧ k < Y f := by
  induction k, hk using Nat.le_induction with
  | base => obtain ⟨f, h1, h2⟩ := h0; exact ⟨f, h1, h2⟩
  | succ k hk ih =>
    obtain ⟨f, h1, h2⟩ := ih (by omega)
    by_cases h3 : k + 1 < Y f
    · exact ⟨f, by omega, h3⟩
    · obtain ⟨v, hv⟩ := hY.exists_raise f (by omega)
      have := hX.flip_le v f
      exact ⟨flip v f, by omega, by omega⟩

/-- **Theorem 1**, abstract form. -/
theorem sum_atMost_lt (hX : Nice X) (hY : Nice Y) (hXY : SameDist X Y)
    (h0 : ∃ f, X f ≤ 1 ∧ 2 ≤ Y f) (k : ℕ) (hk : 1 ≤ k) (hn : 4 * k + 1 ≤ Fintype.card α) :
    ∑ f with X f ≤ k, X f < ∑ f with X f ≤ k, Y f := by
  obtain ⟨f0, h1, h2⟩ := exists_cross hX hY h0 k hk hn
  have e1 : ∑ f, (if X f ≤ k then (X f : ℤ) - k else 0) =
      ∑ f, (if Y f ≤ k then (Y f : ℤ) - k else 0) :=
    hXY.sum_eq fun j => if j ≤ k then (j : ℤ) - k else 0
  have e2 : ∑ f, (if Y f ≤ k then (Y f : ℤ) - k else 0) <
      ∑ f, (if X f ≤ k then (Y f : ℤ) - k else 0) := by
    apply Finset.sum_lt_sum
    · intro f _; split_ifs <;> omega
    · exact ⟨f0, mem_univ _, by split_ifs <;> omega⟩
  rw [← e1, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib] at e2
  have e3 : ∑ f with X f ≤ k, (X f : ℤ) < ∑ f with X f ≤ k, (Y f : ℤ) := by linarith
  exact_mod_cast e3

/-! ### Theorem 2: exactly `k` changes -/

/-- The purely numerical inequality behind the double counting. -/
theorem pair_ineq (x y k a b : ℤ) (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) :
    (if x < y ∧ x + 1 ≤ k then (min y k - x) * b + max (y - k) 0 * a else 0) +
    (if x + a < y + b ∧ x + a + 1 ≤ k then
      (min (y + b) k - (x + a)) * (-b) + max (y + b - k) 0 * (-a) else 0) ≤
    (if x + 1 = k ∧ x + a = k then max (y + b - k) 0 else 0) +
    (if x + a + 1 = k ∧ x = k then max (y - k) 0 else 0) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp only [neg_neg, neg_zero, mul_zero, mul_one, mul_neg] <;>
    split_ifs <;> omega

/-- The weight `q(f, v)` of the written proof, put to zero outside `R`. -/
def W (X Y : (α → Bool) → ℕ) (k : ℕ) (f : α → Bool) (v : α) : ℤ :=
  if (X f : ℤ) < Y f ∧ (X f : ℤ) + 1 ≤ k then
    (min (Y f : ℤ) k - X f) * ((Y (flip v f) : ℤ) - Y f) +
      max ((Y f : ℤ) - k) 0 * ((X (flip v f) : ℤ) - X f)
  else 0

/-- What a step from score `k - 1` to score `k` is charged with. -/
def H (X Y : (α → Bool) → ℕ) (k : ℕ) (f : α → Bool) (v : α) : ℤ :=
  if (X f : ℤ) + 1 = k ∧ (X (flip v f) : ℤ) = k then max ((Y (flip v f) : ℤ) - k) 0 else 0

theorem W_pair (hX : Nice X) (hY : Nice Y) (k : ℕ) (f : α → Bool) (v : α) :
    W X Y k f v + W X Y k (flip v f) v ≤ H X Y k f v + H X Y k (flip v f) v := by
  have h1 := hX.flip_le v f
  have h2 := hX.le_flip v f
  have h3 := hY.flip_le v f
  have h4 := hY.le_flip v f
  have := pair_ineq (X f) (Y f) k ((X (flip v f) : ℤ) - X f) ((Y (flip v f) : ℤ) - Y f)
    (by omega) (by omega)
  simpa only [W, H, flip_flip, add_sub_cancel, neg_sub] using this

theorem sum_flip (v : α) (g : (α → Bool) → ℤ) : ∑ f, g (flip v f) = ∑ f, g f :=
  Equiv.sum_comp (Function.Involutive.toPerm (flip v) (flip_flip v)) g

theorem sum_W_le (hX : Nice X) (hY : Nice Y) (k : ℕ) (v : α) :
    ∑ f, W X Y k f v ≤ ∑ f, H X Y k (flip v f) v := by
  have h := Finset.sum_le_sum fun f (_ : f ∈ (univ : Finset (α → Bool))) => W_pair hX hY k f v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_flip v fun f => W X Y k f v,
    sum_flip v fun f => H X Y k f v] at h
  rw [sum_flip v fun f => H X Y k f v]
  linarith

/-- Step 2 of the written proof, with a general bound `l` for the number of lowering leaves. -/
theorem sum_sum_W_le (hX : Nice X) (hY : Nice Y) (k l : ℕ)
    (hlow : ∀ f, X f = k → k < Y f → #{v | X (flip v f) + 1 = k} ≤ l) :
    ∑ f, ∑ v, W X Y k f v ≤ l * ∑ f, (if X f = k then max ((Y f : ℤ) - k) 0 else 0) := by
  calc ∑ f, ∑ v, W X Y k f v = ∑ v, ∑ f, W X Y k f v := Finset.sum_comm
    _ ≤ ∑ v, ∑ f, H X Y k (flip v f) v := Finset.sum_le_sum fun v _ => sum_W_le hX hY k v
    _ = ∑ f, ∑ v, H X Y k (flip v f) v := Finset.sum_comm
    _ ≤ ∑ f, (l : ℤ) * (if X f = k then max ((Y f : ℤ) - k) 0 else 0) := by
        apply Finset.sum_le_sum
        intro f _
        by_cases h1 : X f = k
        · have e : ∀ v, H X Y k (flip v f) v =
              if X (flip v f) + 1 = k then max ((Y f : ℤ) - k) 0 else 0 := by
            intro v
            simp only [H, flip_flip, h1, and_true]
            norm_cast
          simp only [e, h1, ite_true]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          by_cases h2 : k < Y f
          · have := hlow f h1 h2
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (le_max_right _ _)
          · rw [max_eq_right (by omega)]; simp
        · have e : ∀ v, H X Y k (flip v f) v = 0 := by
            intro v
            simp only [H, flip_flip]
            rw [ite_eq_right]; rintro ⟨-, h⟩; exact h1 (by exact_mod_cast h)
          simp [e, h1]
    _ = _ := by rw [Finset.mul_sum]

/-- Step 1 of the written proof for one character `f` of `R`. -/
theorem le_sum_W (hX : Nice X) (hY : Nice Y) (k l : ℕ) (hl2 : 2 ≤ l) (hlk : k ≤ l)
    (hn : 4 * k + l ≤ Fintype.card α + 1) (f : α → Bool) (h1 : X f < Y f) (h2 : X f + 1 ≤ k) :
    (l : ℤ) * (min (Y f : ℤ) k - X f) ≤ ∑ v, W X Y k f v ∧
    (Y f ≠ k ∨ 4 * k + l ≤ Fintype.card α →
      (l : ℤ) * (min (Y f : ℤ) k - X f) < ∑ v, W X Y k f v) := by
  have hX1 : 1 ≤ X f := by
    by_contra h
    have := hX.eq_zero_of hY (f := f) (by omega)
    omega
  have e : ∑ v, W X Y k f v =
      (min (Y f : ℤ) k - X f) * ∑ v, ((Y (flip v f) : ℤ) - Y f) +
      max ((Y f : ℤ) - k) 0 * ∑ v, ((X (flip v f) : ℤ) - X f) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [W, ite_eq_left ⟨by omega, by omega⟩]
  rw [e]
  have hsX := hX.sum_diff_gt f hX1 (by omega)
  generalize ∑ v, ((X (flip v f) : ℤ) - X f) = sX at *
  by_cases hYk : Y f ≤ k
  · have hsY := hY.sum_diff_gt f (by omega) (by omega)
    generalize ∑ v, ((Y (flip v f) : ℤ) - Y f) = sY at *
    rw [max_eq_right (by omega), min_eq_left (by omega), zero_mul, add_zero, mul_comm]
    have hpos : (0 : ℤ) < (Y f : ℤ) - X f := by omega
    refine ⟨mul_le_mul_of_nonneg_left (by omega) hpos.le, fun h => ?_⟩
    exact mul_lt_mul_of_pos_left (by omega) hpos
  · have hsY := hY.sum_diff_ge f
    generalize ∑ v, ((Y (flip v f) : ℤ) - Y f) = sY at *
    rw [max_eq_left (by omega), min_eq_right (by omega)]
    obtain ⟨u, hu⟩ : ∃ u : ℕ, Y f = k + u := ⟨Y f - k, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d : ℕ, k = X f + d := ⟨k - X f, by omega⟩
    have hu1 : 1 ≤ u := by omega
    have hd1 : 1 ≤ d := by omega
    have a1 : ((k : ℤ) - X f) = d := by omega
    have a2 : ((Y f : ℤ) - k) = u := by omega
    rw [a1, a2]
    have b1 : ((l : ℤ) - 1 - 4 * u) ≤ sY := by omega
    have b2 : ((l : ℤ) + 4 * d) ≤ sX := by omega
    have c1 := mul_le_mul_of_nonneg_left b1 (by omega : (0 : ℤ) ≤ d)
    have c2 := mul_le_mul_of_nonneg_left b2 (by omega : (0 : ℤ) ≤ u)
    have hld : (d : ℤ) + 1 ≤ l := by omega
    have c3 : (l : ℤ) * 1 ≤ l * u := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have key : (l : ℤ) * d < d * sY + u * sX := by nlinarith
    exact ⟨key.le, fun _ => key⟩

/-- Theorem 2, abstract form, with a general bound `l` for the number of lowering leaves. -/
theorem sum_exact_lt_of (hX : Nice X) (hY : Nice Y) (hXY : SameDist X Y) (k l : ℕ)
    (hl2 : 2 ≤ l) (hlk : k ≤ l) (hn : 4 * k + l ≤ Fintype.card α + 1)
    (hlow : ∀ f, X f = k → k < Y f → #{v | X (flip v f) + 1 = k} ≤ l)
    (h0 : ∃ f, X f < Y f ∧ X f + 1 ≤ k ∧ (Y f ≠ k ∨ 4 * k + l ≤ Fintype.card α)) :
    ∑ f with X f = k, X f < ∑ f with X f = k, Y f := by
  -- `r` is the function `y` of the written proof, put to zero outside `R`
  let r : (α → Bool) → ℤ := fun f =>
    if (X f : ℤ) < Y f ∧ (X f : ℤ) + 1 ≤ k then min (Y f : ℤ) k - X f else 0
  have s1 : ∑ f, (l : ℤ) * r f < ∑ f, ∑ v, W X Y k f v := by
    apply Finset.sum_lt_sum
    · intro f _
      by_cases h : (X f : ℤ) < Y f ∧ (X f : ℤ) + 1 ≤ k
      · simp only [r, ite_eq_left h]
        exact (le_sum_W hX hY k l hl2 hlk hn f (by omega) (by omega)).1
      · simp only [r, W, ite_eq_right h, mul_zero, Finset.sum_const_zero, le_refl]
    · obtain ⟨f, h1, h2, h3⟩ := h0
      refine ⟨f, mem_univ _, ?_⟩
      have h : (X f : ℤ) < Y f ∧ (X f : ℤ) + 1 ≤ k := by omega
      simp only [r, ite_eq_left h]
      exact (le_sum_W hX hY k l hl2 hlk hn f h1 h2).2 h3
  have s2 := sum_sum_W_le hX hY k l hlow
  rw [← Finset.mul_sum] at s1
  have s3 : ∑ f, r f < ∑ f, (if X f = k then max ((Y f : ℤ) - k) 0 else 0) :=
    lt_of_mul_lt_mul_left (lt_of_lt_of_le s1 s2) (by omega)
  -- step 3
  have s4 : ∑ f, (if X f = k then max ((k : ℤ) - Y f) 0 else 0) ≤
      ∑ f, (r f - (min (Y f : ℤ) k - min (X f : ℤ) k)) := by
    apply Finset.sum_le_sum
    intro f _
    simp only [r]
    split_ifs <;> omega
  have s5 : ∑ f, min (X f : ℤ) k = ∑ f, min (Y f : ℤ) k := hXY.sum_eq fun j => min (j : ℤ) k
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, s5, sub_self, sub_zero] at s4
  have s6 : ∑ f, (if X f = k then (Y f : ℤ) - X f else 0) =
      ∑ f, (if X f = k then max ((Y f : ℤ) - k) 0 else 0) -
      ∑ f, (if X f = k then max ((k : ℤ) - Y f) 0 else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> omega
  have s7 : 0 < ∑ f, (if X f = k then (Y f : ℤ) - X f else 0) := by linarith
  rw [← Finset.sum_filter, Finset.sum_sub_distrib] at s7
  have s8 : ∑ f with X f = k, (X f : ℤ) < ∑ f with X f = k, (Y f : ℤ) := by linarith
  exact_mod_cast s8

/-- Lemma 1(c): at most `2 X - 1` leaves are lowering. -/
theorem Nice.card_lower (hX : Nice X) (f : α → Bool) (h1 : 1 ≤ X f)
    (h2 : 4 * X f + 1 ≤ Fintype.card α) : #{v | X (flip v f) + 1 = X f} ≤ 2 * X f - 1 := by
  have h := hX.sum_lt f h1 h2
  have h3 : ∑ v, (if X (flip v f) + 1 = X f then (2 : ℤ) else 0) ≤
      ∑ v, (1 - ((X (flip v f) : ℤ) - X f)) := by
    apply Finset.sum_le_sum
    intro v _
    have := hX.flip_le v f
    split_ifs <;> omega
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h3
  omega

/-- A character of score `k ≥ 1` on `T` that has a higher score on some other tree has at most
`2k - 2` lowering leaves (the written proof uses `2k - 1`). -/
theorem Nice.card_lower_of_lt (hX : Nice X) (hY : Nice Y) (f : α → Bool) (h1 : 1 ≤ X f)
    (h2 : X f < Y f) : #{v | X (flip v f) + 1 = X f} ≤ 2 * X f - 2 := by
  by_contra h
  obtain ⟨s, hs⟩ := hX.few f h1 (by omega)
  have := hY.le_card f s
  omega

/-- **Theorem 2**, abstract form, for every `k ≥ 1`. The bound is `n ≥ 6k - 3`, one better than
in the written proof, except for `k = 2`, where `n ≥ 10` is needed. -/
theorem sum_exact_lt (hX : Nice X) (hY : Nice Y) (hXY : SameDist X Y)
    (h0 : ∃ f, X f ≤ 1 ∧ 2 ≤ Y f) (k : ℕ) (hk : 1 ≤ k) (hn : 6 * k ≤ Fintype.card α + 3)
    (hn2 : k = 2 → 10 ≤ Fintype.card α) :
    ∑ f with X f = k, X f < ∑ f with X f = k, Y f := by
  obtain ⟨f0, h1, h2⟩ := h0
  have hX1 : X f0 = 1 := by
    by_contra h
    have := hX.eq_zero_of hY (f := f0) (by omega)
    omega
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | h3
  · apply Finset.sum_lt_sum
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf
      by_contra h
      have := hY.eq_zero_of hX (f := f) (by omega)
      omega
    · exact ⟨f0, by simpa using hX1, by omega⟩
  · refine sum_exact_lt_of hX hY hXY k (2 * k - 2) (by omega) (by omega) (by omega) ?_ ?_
    · intro f hf hlt
      have := hX.card_lower_of_lt hY f (by omega) (by omega)
      rwa [hf] at this
    · by_cases h5 : k = 2
      · have := hn2 h5
        exact ⟨f0, by omega, by omega, Or.inr (by omega)⟩
      · by_cases h4 : Y f0 = k
        · obtain ⟨v, hv⟩ := hY.exists_raise f0 (by omega)
          have := hX.flip_le v f0
          exact ⟨flip v f0, by omega, by omega, Or.inl (by omega)⟩
        · exact ⟨f0, by omega, by omega, Or.inl h4⟩

end Parsimony
