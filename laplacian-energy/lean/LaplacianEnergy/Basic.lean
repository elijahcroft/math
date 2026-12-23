import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Laplacian energy, and a way to bound it from above without computing eigenvalues
-/

open Matrix Finset

namespace LaplacianEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Laplacian matrix of a graph is symmetric, so its eigenvalues are real. -/
theorem lap_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).IsHermitian := (G.posSemidef_lapMatrix ℝ).isHermitian

/-- The Laplacian energy `LE(G) = ∑ |μᵢ - 2m/n|`: `μᵢ` are the eigenvalues of the Laplacian matrix
(with multiplicity), `m` is the number of edges and `n` the number of vertices. -/
noncomputable def laplacianEnergy (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ i, |(lap_isHermitian G).eigenvalues i - 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)|

/-- If `A - c` is a weighted sum of rank-one pieces `w a • v a (v a)ᵀ`, then the distances of the
eigenvalues of `A` from `c` add up to at most `∑ |w a| ‖v a‖²`. -/
theorem sum_abs_eigenvalues_sub_le {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ)
    {κ : Type*} [Fintype κ] (w : κ → ℝ) (v : κ → V → ℝ)
    (h : ∀ x y, A x y - (if x = y then c else 0) = ∑ a, w a * (v a x * v a y)) :
    ∑ i, |hA.eigenvalues i - c| ≤ ∑ a, |w a| * ∑ x, v a x ^ 2 := by
  classical
  let b := hA.eigenvectorBasis
  let u : V → V → ℝ := fun i x => b i x
  -- the eigenvectors have length one
  have hu : ∀ i, ∑ x, u i x * u i x = 1 := by
    intro i
    have h2 : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa [u, sq] using h2
  have hAu : ∀ i x, ∑ y, A x y * u i y = hA.eigenvalues i * u i x := by
    intro i x
    have := congrFun (hA.mulVec_eigenvectorBasis i) x
    simpa [Matrix.mulVec, dotProduct, u, b] using this
  -- each `μᵢ - c` is a weighted sum of squares
  have hq : ∀ i, hA.eigenvalues i - c = ∑ a, w a * (∑ x, u i x * v a x) ^ 2 := by
    intro i
    have h1 : ∀ x, ∑ y, (A x y - if x = y then c else 0) * u i y
        = (hA.eigenvalues i - c) * u i x := by
      intro x
      simp [sub_mul, Finset.sum_sub_distrib, hAu, ite_mul]
    calc hA.eigenvalues i - c
        = (hA.eigenvalues i - c) * ∑ x, u i x * u i x := by rw [hu, mul_one]
      _ = ∑ x, u i x * ∑ y, (A x y - if x = y then c else 0) * u i y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [h1]; ring
      _ = ∑ x, ∑ y, ∑ a, w a * ((u i x * v a x) * (u i y * v a y)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [h, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a, ∑ x, ∑ y, w a * ((u i x * v a x) * (u i y * v a y)) := by
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
          exact Finset.sum_comm
      _ = ∑ a, w a * (∑ x, u i x * v a x) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
  -- Parseval: over all eigenvectors, the squares add up to the squared length of `v a`
  have hP : ∀ a, ∑ i, (∑ x, u i x * v a x) ^ 2 = ∑ x, v a x ^ 2 := by
    intro a
    have := b.sum_sq_norm_inner_right (WithLp.toLp 2 (v a))
    rw [EuclideanSpace.norm_sq_eq] at this
    simpa [u, PiLp.inner_apply, mul_comm] using this
  calc ∑ i, |hA.eigenvalues i - c|
      ≤ ∑ i, ∑ a, |w a| * (∑ x, u i x * v a x) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hq i]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg (∑ x, u i x * v a x))]
    _ = ∑ a, |w a| * ∑ x, v a x ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, hP]

end LaplacianEnergy
