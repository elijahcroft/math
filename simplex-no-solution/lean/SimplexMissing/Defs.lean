import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

/-!
# Definitions: the simplex, IDP, reflexive

These follow Section 1.1 of Braun, Davis, Hanely, Lane, Solus, Integers 24 (2024), #A60.
Points of `ℝ^n` are functions `Fin n → ℝ`; points of `ℤ^n` are functions `Fin n → ℤ`.
-/

open scoped Pointwise NNReal

namespace SimplexMissing

variable {n : ℕ}

/-- A lattice point, seen as a real point. -/
def toReal (x : Fin n → ℤ) : Fin n → ℝ := fun i => (x i : ℝ)

/-- The vertices of `Δ_(1,q)`: the point `-q = -∑ q_i e_i` and the standard basis `e_1, …, e_n`. -/
def vertices (q : Fin n → ℕ) : Set (Fin n → ℝ) :=
  insert (fun i => -(q i : ℝ)) (Set.range fun i => Pi.single i (1 : ℝ))

/-- The simplex `Δ_(1,q) = conv(e_1, …, e_n, -∑ q_i e_i)` in `ℝ^n`. -/
def simplex (q : Fin n → ℕ) : Set (Fin n → ℝ) := convexHull ℝ (vertices q)

/-- The integer decomposition property: for every `k ≥ 1`, every lattice point of the dilate `k P`
is a sum of `k` lattice points of `P`. -/
def IDP (P : Set (Fin n → ℝ)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ w : Fin n → ℤ, toReal w ∈ (k : ℝ) • P →
    ∃ v : Fin k → Fin n → ℤ, (∀ j, toReal (v j) ∈ P) ∧ ∑ j, v j = w

/-- `cone(P)`: all nonnegative combinations of the vectors `(1, v)` with `v ∈ P`. -/
def cone (P : Set (Fin n → ℝ)) : Set (ℝ × (Fin n → ℝ)) :=
  (Submodule.span ℝ≥0 ((fun v => ((1 : ℝ), v)) '' P) : Set (ℝ × (Fin n → ℝ)))

/-- The lattice points `S ∩ ℤ^(n+1)` of a set `S` in `ℝ × ℝ^n`. -/
def latticePoints (S : Set (ℝ × (Fin n → ℝ))) : Set (ℤ × (Fin n → ℤ)) :=
  {p | ((p.1 : ℝ), toReal p.2) ∈ S}

/-- `P` is reflexive if there is an integer vector `c` with
`(1,c) + cone(P) ∩ ℤ^(n+1) = interior(cone(P)) ∩ ℤ^(n+1)`. This is the paper's definition. -/
def Reflexive (P : Set (Fin n → ℝ)) : Prop :=
  ∃ c : Fin n → ℤ, (fun p => ((1 : ℤ), c) + p) '' latticePoints (cone P) =
    latticePoints (interior (cone P))

end SimplexMissing
