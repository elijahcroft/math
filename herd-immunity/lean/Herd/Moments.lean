import Herd.Statement
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Means over the infectious period, and means over independent members

With `r = exp (-λ_L T)`, the only thing the proof uses of the law of `T` is the linear map
`L p = E[p(r)]` on polynomials `p`. `phi L k = E[r^k]`.
-/

set_option linter.unusedSectionVars false

namespace Herd
open Finset Polynomial

/-- `L` behaves like the mean `p ↦ E[p(r)]` for a random number `0 ≤ r ≤ 1`, not always 1, not always 0. -/
structure Mom (L : ℝ[X] →ₗ[ℝ] ℝ) : Prop where
  one : L 1 = 1
  nonneg : ∀ p : ℝ[X], (∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ p.eval x) → 0 ≤ L p
  lt_one : L X < 1
  pos : 0 < L X

/-- `phi L k = E[r^k]` -/
noncomputable def phi (L : ℝ[X] →ₗ[ℝ] ℝ) (k : ℕ) : ℝ := L (X ^ k)

section Phi
variable {L : ℝ[X] →ₗ[ℝ] ℝ} (hL : Mom L)
include hL

theorem phi_zero : phi L 0 = 1 := by simp [phi, hL.one]

theorem phi_succ_le (k : ℕ) : phi L (k + 1) ≤ phi L k := by
  have h := hL.nonneg (X ^ k - X ^ (k + 1)) (fun x h0 h1 => by
    simp only [eval_sub, eval_pow, eval_X]
    have := pow_le_pow_of_le_one h0 h1 (Nat.le_succ k)
    simpa using this)
  rw [map_sub] at h
  simpa [phi] using h

theorem phi_logconvex (k : ℕ) (c : ℝ) :
    0 ≤ phi L (k + 2) - 2 * c * phi L (k + 1) + c ^ 2 * phi L k := by
  have h := hL.nonneg (X ^ (k + 2) - (2 * c) • X ^ (k + 1) + (c ^ 2) • X ^ k) (fun x h0 h1 => by
    simp only [eval_sub, eval_add, eval_smul, eval_pow, eval_X, smul_eq_mul]
    have : 0 ≤ x ^ k * (x - c) ^ 2 := by positivity
    calc _ ≤ _ := this
      _ = _ := by ring)
  simpa [phi, map_sub, map_add, map_smul] using h

theorem phi_pos_aux (k : ℕ) : 0 < phi L k ∧ 0 < phi L (k + 1) := by
  induction k with
  | zero => exact ⟨by rw [phi_zero hL]; norm_num, by simpa [phi] using hL.pos⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h := phi_logconvex hL k (phi L (k + 1) / phi L k)
    have hk := ih.1
    have e : phi L (k + 2) - 2 * (phi L (k + 1) / phi L k) * phi L (k + 1) +
        (phi L (k + 1) / phi L k) ^ 2 * phi L k = phi L (k + 2) - phi L (k + 1) ^ 2 / phi L k := by
      field_simp; ring
    rw [e] at h
    have : 0 < phi L (k + 1) ^ 2 / phi L k := div_pos (pow_pos ih.2 2) hk
    show 0 < phi L (k + 2)
    linarith

theorem phi_pos (k : ℕ) : 0 < phi L k := (phi_pos_aux hL k).1

theorem phi_sq_le (k : ℕ) : phi L (k + 1) ^ 2 ≤ phi L k * phi L (k + 2) := by
  have h := phi_logconvex hL k (phi L (k + 1) / phi L k)
  have hk := phi_pos hL k
  have e : phi L (k + 2) - 2 * (phi L (k + 1) / phi L k) * phi L (k + 1) +
      (phi L (k + 1) / phi L k) ^ 2 * phi L k = (phi L k * phi L (k + 2) - phi L (k + 1) ^ 2) / phi L k := by
    field_simp; ring
  rw [e] at h
  have := (le_div_iff₀ hk).1 h
  linarith

theorem phi_le_one (k : ℕ) : phi L k ≤ 1 := by
  induction k with
  | zero => rw [phi_zero hL]
  | succ k ih => exact (phi_succ_le hL k).trans ih

theorem phi_lt_one {k : ℕ} (hk : 1 ≤ k) : phi L k < 1 := by
  induction k, hk using Nat.le_induction with
  | base => simpa [phi] using hL.lt_one
  | succ k _ ih => exact (phi_succ_le hL k).trans_lt ih

/-- Jensen's inequality: `E[r^(k+1)] ≥ E[r^k]^((k+1)/k)`, written without roots. -/
theorem phi_jensen (k : ℕ) : phi L k ^ (k + 1) ≤ phi L (k + 1) ^ k := by
  induction k with
  | zero => simp [phi_zero hL]
  | succ k ih =>
    have p0 := phi_pos hL k
    have p1 := phi_pos hL (k + 1)
    have p2 := phi_pos hL (k + 2)
    have h1 : (phi L (k + 1) ^ 2) ^ (k + 1) ≤ (phi L k * phi L (k + 2)) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) (phi_sq_le hL k) _
    have h2 : phi L (k + 1) ^ k * phi L (k + 1) ^ (k + 1 + 1) ≤
        phi L (k + 1) ^ k * phi L (k + 1 + 1) ^ (k + 1) := by
      calc _ = (phi L (k + 1) ^ 2) ^ (k + 1) := by ring
        _ ≤ _ := h1
        _ = phi L k ^ (k + 1) * phi L (k + 2) ^ (k + 1) := by rw [mul_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by positivity)
    exact le_of_mul_le_mul_left h2 (by positivity)

end Phi

/-! ### Subsets chosen by independent decisions -/

section Subsets
variable {V : Type} [Fintype V] [DecidableEq V]

theorem sum_subsets {R : Type} [CommRing R] (f g : V → R) :
    ∑ O : Finset V, ∏ j, (if j ∈ O then f j else g j) = ∏ j, (f j + g j) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [Finset.prod_ite]
  congr 1
  · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

/-- The chance that a random subset (each member taken with probability `s`) lies between `B` and `K`-like
conditions: sum with a restriction "no member of `C` is taken". -/
theorem sum_subsets_avoid {R : Type} [CommRing R] (f g : V → R) (C : Finset V) :
    ∑ O : Finset V, (if Disjoint O C then ∏ j, (if j ∈ O then f j else g j) else 0) =
      ∏ j, (if j ∈ C then g j else f j + g j) := by
  have h : ∀ O : Finset V, (if Disjoint O C then ∏ j, (if j ∈ O then f j else g j) else 0) =
      ∏ j, (if j ∈ O then (if j ∈ C then 0 else f j) else g j) := by
    intro O
    split_ifs with hd
    · refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ O
      · have : j ∉ C := Finset.disjoint_left.1 hd hj
        simp [hj, this]
      · simp [hj]
    · obtain ⟨j, hjO, hjC⟩ := Finset.not_disjoint_iff.1 hd
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjO, hjC])).symm
  rw [Finset.sum_congr rfl fun O _ => h O, sum_subsets]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem prod_ite_const (O : Finset V) (a b : ℝ) :
    ∏ j, (if j ∈ O then a else b) = a ^ #O * b ^ (Fintype.card V - #O) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · congr 1; ext; simp
  · rw [← Finset.card_compl]; congr 1; ext; simp

end Subsets

/-! ### Means over independent members -/

section Ex
variable {V α : Type} [Fintype V] [DecidableEq V] [Fintype α]

/-- The mean of `F G` when the values `G i` are independent and `G i = O` has probability `w i O`. -/
def Ex (w : V → α → ℝ) (F : (V → α) → ℝ) : ℝ := ∑ G, (∏ i, w i (G i)) * F G

variable (w : V → α → ℝ)

theorem Ex_congr {F F' : (V → α) → ℝ} (h : ∀ G, F G = F' G) : Ex w F = Ex w F' := by
  simp only [Ex, h]

theorem Ex_sum {ι : Type} (s : Finset ι) (F : ι → (V → α) → ℝ) :
    Ex w (fun G => ∑ x ∈ s, F x G) = ∑ x ∈ s, Ex w (F x) := by
  simp only [Ex, Finset.mul_sum]
  exact Finset.sum_comm

theorem Ex_mul_left (c : ℝ) (F : (V → α) → ℝ) : Ex w (fun G => c * F G) = c * Ex w F := by
  simp only [Ex, Finset.mul_sum]
  exact Finset.sum_congr rfl fun G _ => by ring

theorem Ex_nonneg (hw : ∀ i O, 0 ≤ w i O) {F : (V → α) → ℝ} (h : ∀ G, 0 ≤ F G) : 0 ≤ Ex w F :=
  Finset.sum_nonneg fun G _ => mul_nonneg (Finset.prod_nonneg fun i _ => hw i _) (h G)

theorem Ex_mono (hw : ∀ i O, 0 ≤ w i O) {F F' : (V → α) → ℝ} (h : ∀ G, F G ≤ F' G) :
    Ex w F ≤ Ex w F' :=
  Finset.sum_le_sum fun G _ =>
    mul_le_mul_of_nonneg_left (h G) (Finset.prod_nonneg fun i _ => hw i _)

theorem Ex_prod (c : V → α → ℝ) :
    Ex w (fun G => ∏ i, c i (G i)) = ∏ i, ∑ O, w i O * c i O := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Ex]
  exact Finset.sum_congr rfl fun G _ => by rw [Finset.prod_mul_distrib]

variable {w}

theorem Ex_const (hw : ∀ i, ∑ O, w i O = 1) (c : ℝ) : Ex w (fun _ => c) = c := by
  have h := Ex_prod w (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one, hw] at h
  calc Ex w (fun _ => c) = c * Ex w (fun _ => 1) := by rw [← Ex_mul_left]; simp
    _ = c := by rw [h, mul_one]

/-- Independence: if `f` depends only on the members in `B` and `g` only on the others, then the mean of the
product is the product of the means. -/
theorem Ex_indep (hw : ∀ i, ∑ O, w i O = 1) (B : Finset V) (f g : (V → α) → ℝ)
    (hf : ∀ G G', (∀ i ∈ B, G i = G' i) → f G = f G')
    (hg : ∀ G G', (∀ i ∉ B, G i = G' i) → g G = g G') :
    Ex w (fun G => f G * g G) = Ex w f * Ex w g := by
  let swap : (V → α) × (V → α) → (V → α) × (V → α) :=
    fun p => (B.piecewise p.1 p.2, B.piecewise p.2 p.1)
  have hswap : Function.Involutive swap := by
    rintro ⟨G, G'⟩
    simp only [swap, Prod.mk.injEq]
    constructor <;> funext i <;> by_cases hi : i ∈ B <;> simp [hi]
  let W : (V → α) → ℝ := fun G => ∏ i, w i (G i)
  have hW : ∀ G G', W (B.piecewise G G') * W (B.piecewise G' G) = W G * W G' := by
    intro G G'
    simp only [W, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B
    · simp [hi]
    · simp [hi, mul_comm]
  have h1 : Ex w f * Ex w g = ∑ p : (V → α) × (V → α), W p.1 * W p.2 * (f p.1 * g p.2) := by
    rw [Fintype.sum_prod_type, Ex, Ex, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun G' _ => ?_
    simp only [W]; ring
  have h2 : Ex w (fun G => f G * g G) * Ex w (fun _ => 1) =
      ∑ p : (V → α) × (V → α), W p.1 * W p.2 * (f p.1 * g p.1) := by
    rw [Fintype.sum_prod_type, Ex, Ex, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun G' _ => ?_
    simp only [W]; ring
  rw [Ex_const hw, mul_one] at h2
  rw [h2, h1, ← Equiv.sum_comp hswap.toPerm]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨G, G'⟩ := p
  show W (B.piecewise G G') * W (B.piecewise G' G) *
    (f (B.piecewise G G') * g (B.piecewise G G')) = _
  rw [hW, hf (B.piecewise G G') G (fun i hi => by simp [hi]),
    hg (B.piecewise G G') G' (fun i hi => by simp [hi])]

end Ex

/-! ### The law of the contacts of one member -/

section Contacts
variable {V : Type} [Fintype V] [DecidableEq V] (L : ℝ[X] →ₗ[ℝ] ℝ)

/-- The chance that `i` contacts exactly the members in `O`, as a mean of a polynomial in `r`. -/
noncomputable def wt (i : V) (O : Finset V) : ℝ :=
  L (∏ j, if j ∈ O then (if i = j then 0 else 1 - X) else (if i = j then 1 else X))

variable {L} (hL : Mom L)
include hL

theorem wt_nonneg (i : V) (O : Finset V) : 0 ≤ wt L i O := by
  refine hL.nonneg _ fun x h0 h1 => ?_
  rw [eval_prod]
  refine Finset.prod_nonneg fun j _ => ?_
  split_ifs <;> simp [h0, h1]

theorem wt_sum (i : V) : ∑ O, wt L i O = 1 := by
  simp only [wt]
  rw [← map_sum, sum_subsets, ← hL.one]
  congr 1
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> simp

/-- The chance that `i` has no contact with the set `B` is `phi #B`. -/
theorem wt_avoid (i : V) (B : Finset V) (hi : i ∉ B) :
    ∑ O, wt L i O * (if Disjoint O B then 1 else 0) = phi L #B := by
  have h : ∀ O : Finset V, wt L i O * (if Disjoint O B then 1 else 0) =
      L (if Disjoint O B then ∏ j, (if j ∈ O then (if i = j then 0 else 1 - X)
        else (if i = j then 1 else X)) else 0) := by
    intro O; split_ifs <;> simp [wt]
  rw [Finset.sum_congr rfl fun O _ => h O, ← map_sum, sum_subsets_avoid, phi]
  congr 1
  rw [← Finset.prod_const, ← Finset.prod_subset (Finset.subset_univ B)]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have : i ≠ j := fun h => hi (h ▸ hj)
    simp [hj, this]
  · intro j _ hj
    simp only [hj, ite_false]
    split_ifs <;> simp

end Contacts

end Herd
