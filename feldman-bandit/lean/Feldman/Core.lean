import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Monotone.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The heart of the proof

Here the problem is a recursion on weights. The weight `w h` stands for "prior chance of `h` times
the chance of the results so far if `h` is special". The final reward is `φ (number of wins)` for a
nondecreasing `φ`; for the conjecture `φ` is `1` from `k` on and `0` below.

`best n φ w` is the largest value with `n` games left, `first n φ i w` the largest value with `n + 1`
games left if the first of them is on arm `i`.
-/

namespace Feldman
open Finset

variable {Arm : Type} [Fintype Arm] [DecidableEq Arm]

/-- The chance of the result `b` on arm `i` if `h` is the special arm. -/
def pr (α β : ℝ) (h i : Arm) (b : Bool) : ℝ :=
  if b then (if i = h then α else β) else 1 - (if i = h then α else β)

/-- The weights after the result `b` on arm `i`. -/
def upd (α β : ℝ) (i : Arm) (b : Bool) (w : Arm → ℝ) : Arm → ℝ := fun h => w h * pr α β h i b

/-- The weights `w` with `d` added to the weight of arm `j`. -/
def raise (w : Arm → ℝ) (j : Arm) (d : ℝ) : Arm → ℝ := fun h => w h + if h = j then d else 0

/-- Arm `M` is a best arm for the weights `w`: heaviest if `α > β`, lightest if `α < β`. -/
def Top (α β : ℝ) (w : Arm → ℝ) (M : Arm) : Prop := ∀ i, (α - β) * w i ≤ (α - β) * w M

/-- Arm `M` is a best arm among all arms other than `j`. -/
def TopBut (α β : ℝ) (w : Arm → ℝ) (j M : Arm) : Prop :=
  M ≠ j ∧ ∀ i, i ≠ j → (α - β) * w i ≤ (α - β) * w M

variable (α β : ℝ)

section
variable [Nonempty Arm]

/-- The largest value with `n` games left. -/
noncomputable def best : ℕ → (ℕ → ℝ) → (Arm → ℝ) → ℝ
  | 0, φ, w => φ 0 * ∑ h, w h
  | n + 1, φ, w => univ.sup' univ_nonempty fun i =>
      best n (fun k => φ (k + 1)) (upd α β i true w) + best n φ (upd α β i false w)

/-- The largest value with `n + 1` games left if the next game is on arm `i`. -/
noncomputable def first (n : ℕ) (φ : ℕ → ℝ) (i : Arm) (w : Arm → ℝ) : ℝ :=
  best α β n (fun k => φ (k + 1)) (upd α β i true w) + best α β n φ (upd α β i false w)

variable {α β}

lemma first_le_best (n : ℕ) (φ : ℕ → ℝ) (i : Arm) (w : Arm → ℝ) :
    first α β n φ i w ≤ best α β (n + 1) φ w :=
  le_sup' (fun i => first α β n φ i w) (mem_univ i)

lemma best_le (n : ℕ) (φ : ℕ → ℝ) (w : Arm → ℝ) {c : ℝ} (h : ∀ i, first α β n φ i w ≤ c) :
    best α β (n + 1) φ w ≤ c :=
  sup'_le univ_nonempty (fun i => first α β n φ i w) fun i _ => h i

/-! ### Simple facts -/

omit [Fintype Arm] [Nonempty Arm] in
lemma upd_raise (w : Arm → ℝ) (i j : Arm) (b : Bool) (d : ℝ) :
    upd α β i b (raise w j d) = raise (upd α β i b w) j (d * pr α β j i b) := by
  funext h
  by_cases hj : h = j
  · subst hj; simp only [upd, raise, ite_true]; ring
  · simp only [upd, raise, ite_eq_right hj]; ring

omit [Fintype Arm] [Nonempty Arm] in
lemma upd_comm (w : Arm → ℝ) (i j : Arm) (b c : Bool) :
    upd α β i b (upd α β j c w) = upd α β j c (upd α β i b w) := by
  funext h; simp only [upd]; ring

omit [Fintype Arm] [Nonempty Arm] in
lemma pr_nonneg (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1) (h i : Arm) (b : Bool) :
    0 ≤ pr α β h i b := by
  unfold pr; split_ifs <;> linarith [hα.1, hα.2, hβ.1, hβ.2]

omit [Fintype Arm] [Nonempty Arm] in
/-- After a result on arm `j` the best arm among the others is still the best one among the others,
because all their weights are multiplied by the same number. -/
lemma TopBut.upd (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1) {w : Arm → ℝ} {j M : Arm}
    (h : TopBut α β w j M) (b : Bool) : TopBut α β (upd α β j b w) j M := by
  refine ⟨h.1, fun i hi => ?_⟩
  have e : pr α β i j b = pr α β M j b := by simp only [pr, ite_eq_right hi.symm, ite_eq_right h.1.symm]
  have := mul_le_mul_of_nonneg_right (h.2 i hi) (pr_nonneg hα hβ M j b)
  simp only [Feldman.upd, e]
  linarith

omit [Fintype Arm] [Nonempty Arm] in
lemma TopBut.raise {w : Arm → ℝ} {j M : Arm} (h : TopBut α β w j M) (d : ℝ) :
    TopBut α β (raise w j d) j M := by
  refine ⟨h.1, fun i hi => ?_⟩
  simpa only [Feldman.raise, ite_eq_right hi, ite_eq_right h.1, add_zero] using h.2 i hi

omit [Nonempty Arm] in
/-- If there is an arm other than `j`, there is a best one among these. -/
lemma exists_topBut (w : Arm → ℝ) {j M : Arm} (h : M ≠ j) : ∃ M', TopBut α β w j M' := by
  obtain ⟨M', h1, h2⟩ := exists_max_image (univ.erase j) (fun i => (α - β) * w i)
    ⟨M, mem_erase.2 ⟨h, mem_univ _⟩⟩
  exact ⟨M', (mem_erase.1 h1).1, fun i hi => h2 i (mem_erase.2 ⟨hi, mem_univ _⟩)⟩

omit [Fintype Arm] [Nonempty Arm] in
lemma upd_perm (e : Equiv.Perm Arm) (w : Arm → ℝ) (i : Arm) (b : Bool) :
    upd α β i b (w ∘ e) = upd α β (e i) b w ∘ e := by
  funext h
  simp only [upd, pr, Function.comp, e.injective.eq_iff]

/-- The names of the arms do not matter. -/
lemma best_perm (e : Equiv.Perm Arm) (n : ℕ) :
    ∀ (φ : ℕ → ℝ) (w : Arm → ℝ), best α β n φ (w ∘ e) = best α β n φ w := by
  induction n with
  | zero => intro φ w; simp only [best]; rw [← Equiv.sum_comp e w]; rfl
  | succ n ih =>
    intro φ w
    have key : ∀ i, first α β n φ i (w ∘ e) = first α β n φ (e i) w := by
      intro i; simp only [first, upd_perm, ih]
    apply le_antisymm
    · exact best_le n φ _ fun i => key i ▸ first_le_best n φ (e i) w
    · refine best_le n φ _ fun i => ?_
      have := key (e.symm i)
      rw [Equiv.apply_symm_apply] at this
      exact this ▸ first_le_best n φ (e.symm i) (w ∘ e)

lemma first_perm (e : Equiv.Perm Arm) (n : ℕ) (φ : ℕ → ℝ) (i : Arm) (w : Arm → ℝ) :
    first α β n φ i (w ∘ e) = first α β n φ (e i) w := by
  simp only [first, upd_perm, best_perm]

/-! ### The two claims, proved together by induction -/

/-- **Increment claim** for `n + 1` games. Let `M` be a best arm among the arms other than `j`. If the
weight of `j` is changed by `d` in the direction that makes `j` better, then "first `j`" gains at
least as much as "first `M`". -/
def Increment (α β : ℝ) (Arm : Type) [Fintype Arm] [DecidableEq Arm] [Nonempty Arm] (n : ℕ) :
    Prop :=
  ∀ (φ : ℕ → ℝ), Monotone φ → ∀ (w : Arm → ℝ) (j M : Arm) (d : ℝ), TopBut α β w j M →
    0 ≤ (α - β) * d →
    first α β n φ M (raise w j d) - first α β n φ M w ≤
      first α β n φ j (raise w j d) - first α β n φ j w

/-- The increment claim implies that playing a best arm first is optimal: change the weight of
another arm `j` until it is equal to the weight of `M`; there both choices have the same value. -/
lemma top_optimal {n : ℕ} (hI : Increment α β Arm n) {φ : ℕ → ℝ} (hφ : Monotone φ) {w : Arm → ℝ}
    {M : Arm} (hM : Top α β w M) (j : Arm) : first α β n φ j w ≤ first α β n φ M w := by
  by_cases hj : M = j
  · rw [hj]
  have h1 := hI φ hφ w j M (w M - w j) ⟨hj, fun i _ => hM i⟩ (by linarith [hM j])
  have h2 : raise w j (w M - w j) ∘ Equiv.swap M j = raise w j (w M - w j) := by
    funext h
    simp only [raise, Function.comp]
    by_cases a : h = M
    · subst a; rw [Equiv.swap_apply_left, ite_eq_left rfl, ite_eq_right hj]; ring
    · by_cases b : h = j
      · subst b; rw [Equiv.swap_apply_right, ite_eq_left rfl, ite_eq_right hj]; ring
      · rw [Equiv.swap_apply_of_ne_of_ne a b]
  have h3 := first_perm (α := α) (β := β) (Equiv.swap M j) n φ j (raise w j (w M - w j))
  rw [h2, Equiv.swap_apply_right] at h3
  linarith

lemma best_eq_first {n : ℕ} (hI : Increment α β Arm n) {φ : ℕ → ℝ} (hφ : Monotone φ) {w : Arm → ℝ}
    {M : Arm} (hM : Top α β w M) : best α β (n + 1) φ w = first α β n φ M w :=
  le_antisymm (best_le n φ w fun i => top_optimal hI hφ hM i) (first_le_best n φ M w)

/-- The best value is reached by `j` or by the best arm among the others. -/
lemma best_eq_or {n : ℕ} (hI : Increment α β Arm n) {φ : ℕ → ℝ} (hφ : Monotone φ) {w : Arm → ℝ}
    {j M : Arm} (hM : TopBut α β w j M) :
    best α β (n + 1) φ w = first α β n φ j w ∨ best α β (n + 1) φ w = first α β n φ M w := by
  rcases le_total ((α - β) * w M) ((α - β) * w j) with h | h
  · left
    refine best_eq_first hI hφ fun i => ?_
    by_cases hi : i = j
    · rw [hi]
    · exact (hM.2 i hi).trans h
  · right
    refine best_eq_first hI hφ fun i => ?_
    by_cases hi : i = j
    · rw [hi]; exact h
    · exact hM.2 i hi

/-- The increment of the best value lies between the increments of "first `M`" and "first `j`". -/
lemma best_between {n : ℕ} (hI : Increment α β Arm n) {φ : ℕ → ℝ} (hφ : Monotone φ) {w : Arm → ℝ}
    {j M : Arm} {d : ℝ} (hM : TopBut α β w j M) (hd : 0 ≤ (α - β) * d) :
    first α β n φ M (raise w j d) - first α β n φ M w ≤
        best α β (n + 1) φ (raise w j d) - best α β (n + 1) φ w ∧
      best α β (n + 1) φ (raise w j d) - best α β (n + 1) φ w ≤
        first α β n φ j (raise w j d) - first α β n φ j w := by
  have h0 := hI φ hφ w j M d hM hd
  have a1 := first_le_best (α := α) (β := β) n φ j w
  have a2 := first_le_best (α := α) (β := β) n φ M w
  have a3 := first_le_best (α := α) (β := β) n φ j (raise w j d)
  have a4 := first_le_best (α := α) (β := β) n φ M (raise w j d)
  rcases best_eq_or hI hφ hM with h | h <;>
    rcases best_eq_or hI hφ (hM.raise d) with h' | h' <;> constructor <;> linarith

/-- The increment claim holds for every number of games. -/
theorem increment (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1) (n : ℕ) : Increment α β Arm n := by
  induction n with
  | zero =>
    intro φ hφ w j M d hM hd
    have key : ∀ i : Arm, first α β 0 φ i (raise w j d) - first α β 0 φ i w =
        d * (φ 0 + (φ 1 - φ 0) * (if i = j then α else β)) := by
      intro i
      have e : ∀ b, ∑ h, upd α β i b (raise w j d) h = ∑ h, upd α β i b w h + d * pr α β j i b := by
        intro b
        rw [upd_raise]
        simp only [raise, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      simp only [first, best, e, pr]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      ring
    rw [key, key, ite_eq_right hM.1, ite_eq_left rfl]
    nlinarith [mul_nonneg hd (sub_nonneg.2 (hφ (Nat.zero_le 1)))]
  | succ n ih =>
    intro φ hφ w j M d hM hd
    have hφ' : Monotone fun k => φ (k + 1) := fun a b h => hφ (Nat.succ_le_succ h)
    -- the changed weight stays changed in the good direction after any result
    have hd' : ∀ i b, 0 ≤ (α - β) * (d * pr α β j i b) := fun i b => by
      rw [← mul_assoc]; exact mul_nonneg hd (pr_nonneg hα hβ j i b)
    -- (a) after a game on `M`, going on with `j` gains at least as much as going on optimally
    have a : ∀ (b : Bool) (ψ : ℕ → ℝ), Monotone ψ →
        best α β (n + 1) ψ (upd α β M b (raise w j d)) - best α β (n + 1) ψ (upd α β M b w) ≤
          first α β n ψ j (upd α β M b (raise w j d)) - first α β n ψ j (upd α β M b w) := by
      intro b ψ hψ
      obtain ⟨M', hM'⟩ := exists_topBut (α := α) (β := β) (upd α β M b w) hM.1
      rw [upd_raise]
      exact (best_between ih hψ hM' (hd' M b)).2
    -- (c) after a game on `j`, going on optimally gains at least as much as going on with `M`
    have c : ∀ (b : Bool) (ψ : ℕ → ℝ), Monotone ψ →
        first α β n ψ M (upd α β j b (raise w j d)) - first α β n ψ M (upd α β j b w) ≤
          best α β (n + 1) ψ (upd α β j b (raise w j d)) - best α β (n + 1) ψ (upd α β j b w) := by
      intro b ψ hψ
      rw [upd_raise]
      exact (best_between ih hψ (hM.upd hα hβ b) (hd' j b)).1
    -- (b) "first `M`, then `j`" and "first `j`, then `M`" are the same
    have b : ∀ v : Arm → ℝ,
        first α β n (fun k => φ (k + 1)) j (upd α β M true v) + first α β n φ j (upd α β M false v) =
        first α β n (fun k => φ (k + 1)) M (upd α β j true v) + first α β n φ M (upd α β j false v) := by
      intro v
      simp only [first, upd_comm v j M]
      ring
    have b1 := b w
    have b2 := b (raise w j d)
    have a1 := a true _ hφ'
    have a2 := a false _ hφ
    have c1 := c true _ hφ'
    have c2 := c false _ hφ
    have e : ∀ (i : Arm) (v : Arm → ℝ), first α β (n + 1) φ i v = best α β (n + 1) (fun k => φ (k + 1)) (upd α β i true v)
        + best α β (n + 1) φ (upd α β i false v) := fun _ _ => rfl
    rw [e, e, e, e]
    linarith

end

end Feldman
