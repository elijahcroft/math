import LaplacianEnergy.Basic

/-!
# Two more general tools

* `sum_abs_eigenvalues_sub_le_add`: the bound of `Basic.lean`, allowing an arbitrary leftover
  matrix `E`, which costs `∑ |E x y|`.
* `laplacianEnergy_le_of_decomp`: a bound on the Laplacian energy from a decomposition of `L - c`
  where `c` need not be the average degree.
-/

open Matrix Finset

namespace LaplacianEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real Laplacian matrix is the integer one, cast. -/
theorem lapMatrix_intCast (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    G.lapMatrix ℝ x y = ((G.lapMatrix ℤ x y : ℤ) : ℝ) := by
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- If `A - c` is a weighted sum of rank-one pieces plus a leftover matrix `E`, then the distances
of the eigenvalues of `A` from `c` add up to at most `∑ |w a| ‖v a‖² + ∑ |E x y|`. -/
theorem sum_abs_eigenvalues_sub_le_add {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ)
    {κ : Type*} [Fintype κ] (w : κ → ℝ) (v : κ → V → ℝ) (E : V → V → ℝ)
    (h : ∀ x y, A x y - (if x = y then c else 0) = ∑ a, w a * (v a x * v a y) + E x y) :
    ∑ i, |hA.eigenvalues i - c| ≤ ∑ a, |w a| * ∑ x, v a x ^ 2 + ∑ x, ∑ y, |E x y| := by
  classical
  have hE : ∀ x y, E x y = E y x := by
    intro x y
    have h1 := h x y
    have h2 := h y x
    have h3 : A x y = A y x := by
      have := hA.apply y x
      simpa using this
    have h4 : (if x = y then c else 0) = (if y = x then c else 0) := by
      simp only [eq_comm]
    have h5 : ∑ a, w a * (v a x * v a y) = ∑ a, w a * (v a y * v a x) :=
      Finset.sum_congr rfl fun a _ => by ring
    linarith
  let w' : κ ⊕ ((V × V) ⊕ (V × V)) → ℝ :=
    Sum.elim w (Sum.elim (fun p => E p.1 p.2 / 4) (fun p => -(E p.1 p.2) / 4))
  let v' : κ ⊕ ((V × V) ⊕ (V × V)) → V → ℝ :=
    Sum.elim v (Sum.elim
      (fun p x => (if x = p.1 then 1 else 0) + (if x = p.2 then 1 else 0))
      (fun p x => (if x = p.1 then 1 else 0) - (if x = p.2 then 1 else 0)))
  refine (sum_abs_eigenvalues_sub_le hA c w' v' ?_).trans (le_of_eq ?_)
  · intro x y
    rw [h x y]
    simp only [w', v', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    congr 1
    rw [← Finset.sum_add_distrib]
    have key : ∀ p : V × V,
        E p.1 p.2 / 4 * (((if x = p.1 then (1:ℝ) else 0) + (if x = p.2 then 1 else 0)) *
          ((if y = p.1 then 1 else 0) + (if y = p.2 then 1 else 0))) +
        -(E p.1 p.2) / 4 * (((if x = p.1 then (1:ℝ) else 0) - (if x = p.2 then 1 else 0)) *
          ((if y = p.1 then 1 else 0) - (if y = p.2 then 1 else 0)))
        = (if x = p.1 then (if y = p.2 then E p.1 p.2 / 2 else 0) else 0) +
          (if x = p.2 then (if y = p.1 then E p.1 p.2 / 2 else 0) else 0) := by
      intro p
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun p _ => key p, Finset.sum_add_distrib, Fintype.sum_prod_type,
      Fintype.sum_prod_type_right]
    simp [Finset.sum_ite_eq]
    rw [hE y x]; ring
  · simp only [w', v', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    congr 1
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have h1 : ∀ x : V, ((if x = p then (1:ℝ) else 0) + (if x = q then 1 else 0)) ^ 2 +
        ((if x = p then (1:ℝ) else 0) - (if x = q then 1 else 0)) ^ 2
        = 2 * (if x = p then 1 else 0) + 2 * (if x = q then 1 else 0) := by
      intro x; split_ifs <;> ring
    have h2 : ∑ x : V, (((if x = p then (1:ℝ) else 0) + (if x = q then 1 else 0)) ^ 2 +
        ((if x = p then (1:ℝ) else 0) - (if x = q then 1 else 0)) ^ 2) = 4 := by
      rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    rw [Finset.sum_add_distrib] at h2
    have h3 : |(-(E p q) / 4)| = |E p q| / 4 := by
      rw [neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have h4 : |E p q / 4| = |E p q| / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    rw [h3, h4]
    linear_combination (|E p q| / 4) * h2

/-- If `L - c` is a weighted sum of rank-one pieces, for any number `c` (not necessarily the
average degree), then `LE(G) ≤ ∑ |w a| ‖v a‖² + |∑ w a ‖v a‖²|`. The second term pays for moving
from `c` to the true average degree `2m/n`. -/
theorem laplacianEnergy_le_of_decomp [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ)
    {κ : Type*} [Fintype κ] (w : κ → ℝ) (v : κ → V → ℝ)
    (h : ∀ x y, G.lapMatrix ℝ x y - (if x = y then c else 0) = ∑ a, w a * (v a x * v a y)) :
    laplacianEnergy G ≤ ∑ a, |w a| * ∑ x, v a x ^ 2 + |∑ a, w a * ∑ x, v a x ^ 2| := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hdeg : ∀ x, G.lapMatrix ℝ x x = (G.degree x : ℝ) := by
    intro x
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  have hE : (2 * (#G.edgeFinset : ℝ)) = ∑ x, (G.degree x : ℝ) := by
    have := G.sum_degrees_eq_twice_card_edges
    exact_mod_cast this.symm
  have hS : ∑ x, (G.degree x : ℝ) = Fintype.card V * c + ∑ a, w a * ∑ x, v a x ^ 2 := by
    have h1 : ∀ x, (G.degree x : ℝ) = c + ∑ a, w a * v a x ^ 2 := by
      intro x
      have := h x x
      rw [hdeg] at this
      simp only [ite_true] at this
      rw [Finset.sum_congr rfl fun a _ => by rw [sq]]
      linarith
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, Finset.sum_comm]
    simp [Finset.mul_sum]
  set S := ∑ a, w a * ∑ x, v a x ^ 2 with hSdef
  have hd : 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) = c + S / Fintype.card V := by
    rw [hE, hS]; field_simp
  unfold laplacianEnergy
  rw [hd]
  calc ∑ i, |(lap_isHermitian G).eigenvalues i - (c + S / Fintype.card V)|
      ≤ ∑ i : V, (|(lap_isHermitian G).eigenvalues i - c| + |S| / Fintype.card V) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have : (lap_isHermitian G).eigenvalues i - (c + S / Fintype.card V)
            = ((lap_isHermitian G).eigenvalues i - c) - S / Fintype.card V := by ring
        rw [this]
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_div, abs_of_pos hn]
    _ = ∑ i, |(lap_isHermitian G).eigenvalues i - c| + |S| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
    _ ≤ _ := by
        have := sum_abs_eigenvalues_sub_le (lap_isHermitian G) c w v h
        linarith

end LaplacianEnergy
