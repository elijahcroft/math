import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Searching on two rays: definitions and statements

An object is hidden at one of finitely many places on two rays (arcs) that start at the same point, the centre. We know the
probability of every place. A searcher starts at the centre and walks with speed `1`. When may he finish one ray and then the
other, without turning round early?
-/

namespace Search

open Finset

/-- The two rays. -/
inductive Ray
  | right
  | left
  deriving DecidableEq

/-- The other ray. -/
def Ray.other : Ray → Ray
  | .right => .left
  | .left => .right

/-- A hiding distribution with `n` places: place `i` is on the ray `ray i` at distance `dist i > 0` from the centre and holds the
object with probability `prob i`; `len j` is the length of ray `j`, and no place is beyond the end. -/
structure Hiding (n : ℕ) where
  ray : Fin n → Ray
  dist : Fin n → ℝ
  prob : Fin n → ℝ
  len : Ray → ℝ
  len_pos : ∀ j, 0 < len j
  dist_pos : ∀ i, 0 < dist i
  dist_le : ∀ i, dist i ≤ len (ray i)
  prob_nonneg : ∀ i, 0 ≤ prob i
  prob_sum : ∑ i, prob i = 1

variable {n : ℕ}

/-- `F_j(x)`: the probability that the object is on ray `j` at distance at most `x`. -/
noncomputable def Hiding.F (h : Hiding n) (j : Ray) (x : ℝ) : ℝ := ∑ i, if h.ray i = j ∧ h.dist i ≤ x then h.prob i else 0

/-- `p_j`: the probability that the object is on ray `j`. -/
noncomputable def Hiding.p (h : Hiding n) (j : Ray) : ℝ := ∑ i, if h.ray i = j then h.prob i else 0

/-! ## Searches -/

/-- A leg `(j, x)`: walk from the centre to the point at distance `x` on ray `j` and back. -/
abbrev Leg := Ray × ℝ

/-- Where the searcher is at time `t ≥ 0` (ray and distance from the centre), if he walks the legs of the list one after the
other with speed `1` and then stays at the centre. -/
noncomputable def position : List Leg → ℝ → Ray × ℝ
  | [], _ => (.right, 0)
  | (j, x) :: legs, t =>
      if t ≤ x then (j, t)
      else if t ≤ 2 * x then (j, 2 * x - t)
      else position legs (t - 2 * x)

/-- The time at which the searcher first comes to the point at distance `d` on ray `j`: the full length `2 x` of every leg
before, and then `d`. (`firstTime_isLeast` proves that this is the first time `t` with `position legs t = (j, d)`. The
value `0` for the empty list is never used for a search that visits the point.) -/
noncomputable def firstTime (j : Ray) (d : ℝ) : List Leg → ℝ
  | [] => 0
  | (k, x) :: legs => if k = j ∧ d ≤ x then d else 2 * x + firstTime j d legs

/-- A search: a finite list of legs of length `≥ 0` that visits every place of positive probability. (Without the second
condition the object might never be found.) -/
structure IsSearch (h : Hiding n) (legs : List Leg) : Prop where
  nonneg : ∀ l ∈ legs, 0 ≤ l.2
  visits : ∀ i, 0 < h.prob i → ∃ l ∈ legs, l.1 = h.ray i ∧ h.dist i ≤ l.2

/-- The expected time until the object is found. -/
noncomputable def meanTime (h : Hiding n) (legs : List Leg) : ℝ :=
  ∑ i, h.prob i * firstTime (h.ray i) (h.dist i) legs

/-- No search has a smaller expected time. -/
def Optimal (h : Hiding n) (legs : List Leg) : Prop :=
  IsSearch h legs ∧ ∀ legs', IsSearch h legs' → meanTime h legs ≤ meanTime h legs'

/-- Finish ray `j`, then the other ray: the search without early turning that starts on ray `j`. -/
def finishFirst (h : Hiding n) (j : Ray) : List Leg := [(j, h.len j), (j.other, h.len j.other)]

/-- One of the two searches without early turning is optimal ("simply searchable"). -/
def SimplySearchable (h : Hiding n) : Prop := ∃ j, Optimal h (finishFirst h j)

/-! ## The published condition and the corrected one -/

/-- The bound in the published condition, `m = b_1 + b_2`: `(x + max (p_j m - b_j) 0) / (x + m - b_j)`. -/
noncomputable def bound (h : Hiding n) (j : Ray) (x : ℝ) : ℝ :=
  (x + max (h.p j * (h.len .right + h.len .left) - h.len j) 0) / (x + (h.len .right + h.len .left) - h.len j)

/-- "Forward biased" (S. Alpern, T. Lidbetter, EJOR 285 (2020), Definition 7, condition (10)). -/
def ForwardBiased (h : Hiding n) : Prop := ∀ j x, 0 ≤ x → x ≤ h.len j → h.F j x ≤ bound h j x

/-- The corrected condition for finishing ray `j` first: with `b` the length of ray `j` and `b'` that of the other ray,
`(x + y) (1 - F_j(x)) ≥ (b + y) F_other(y)` for all `0 ≤ x < b` and `0 < y ≤ b'`. -/
def Criterion (h : Hiding n) (j : Ray) : Prop :=
  ∀ x y, 0 ≤ x → x < h.len j → 0 < y → y ≤ h.len j.other →
    (h.len j + y) * h.F j.other y ≤ (x + y) * (1 - h.F j x)

/-! ## The statements -/

/-- The example: both rays have length `1`; right: probability `11/20` at `1/2` and `7/60` at `1`; left: `3/10` at `9/20` and
`1/30` at `1`. -/
noncomputable def exampleHiding : Hiding 4 where
  ray := ![.right, .right, .left, .left]
  dist := ![1 / 2, 1, 9 / 20, 1]
  prob := ![11 / 20, 7 / 60, 3 / 10, 1 / 30]
  len := fun _ => 1
  len_pos := by intro j; norm_num
  dist_pos := by intro i; fin_cases i <;> norm_num
  dist_le := by intro i; fin_cases i <;> norm_num
  prob_nonneg := by intro i; fin_cases i <;> norm_num
  prob_sum := by norm_num [Fin.sum_univ_four]

/-- The better search: `1/2` to the right, `9/20` to the left, then the right ray to its end, then the left ray. -/
noncomputable def exampleSearch : List Leg := [(.right, 1 / 2), (.left, 9 / 20), (.right, 1), (.left, 1)]

/-- Theorem E: the example is forward biased (with strict inequality between the centre and the ends), but the search above is
strictly better than both searches without early turning. So "forward biased" does not imply "simply searchable". -/
def TheoremE : Prop :=
  ForwardBiased exampleHiding ∧
  (∀ j x, 0 < x → x < exampleHiding.len j → exampleHiding.F j x < bound exampleHiding j x) ∧
  IsSearch exampleHiding exampleSearch ∧
  (∀ j, meanTime exampleHiding exampleSearch < meanTime exampleHiding (finishFirst exampleHiding j)) ∧
  ¬ SimplySearchable exampleHiding

/-- Theorem F: finishing ray `j` first is optimal among all searches with finitely many legs if and only if the corrected condition
holds. If ray `j` has the larger ratio of probability to length, this also decides whether any search without early turning
is optimal. -/
def TheoremF : Prop :=
  ∀ (n : ℕ) (h : Hiding n) (j : Ray),
    (Optimal h (finishFirst h j) ↔ Criterion h j) ∧
    (h.p j.other / h.len j.other ≤ h.p j / h.len j → (SimplySearchable h ↔ Criterion h j))

/-- The published condition is the corrected one on two edges only, `x = 0` and `y = b'` (ray `j` has the larger ratio). So
its "only if" half is right: simply searchable implies forward biased. -/
def TheoremG : Prop :=
  ∀ (n : ℕ) (h : Hiding n),
    (∀ j, h.p j.other / h.len j.other ≤ h.p j / h.len j →
      (ForwardBiased h ↔
        (∀ y, 0 < y → y ≤ h.len j.other → (h.len j + y) * h.F j.other y ≤ y) ∧
        (∀ x, 0 ≤ x → x < h.len j → (h.len j + h.len j.other) * h.p j.other ≤ (x + h.len j.other) * (1 - h.F j x)))) ∧
    (SimplySearchable h → ForwardBiased h)

end Search
