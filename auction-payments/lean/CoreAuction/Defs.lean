import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Core-selecting auctions with single-minded buyers

Definitions from Section II of V. Abhishek and B. Hajek, *On the Incentive to Deviate in Core
Selecting Combinatorial Auctions*, arXiv:1209.2131.

* `M` is the finite set of items, `N` the finite set of buyers.
* Buyer `j` bids the single number `b j` for the bundle `S j`.
-/

open Finset

namespace CoreAuction

section Definitions

variable {M N : Type} [DecidableEq M] [Fintype N] [DecidableEq N]

/-- A coalition is feasible if the bundles of its members are mutually disjoint. -/
def Feasible (S : N → Finset M) (T : Finset N) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i) (S j)

instance (S : N → Finset M) (T : Finset N) : Decidable (Feasible S T) := by
  unfold Feasible; infer_instance

/-- Equation (1): `W` is feasible and its total bid is the largest among feasible coalitions. -/
def Efficient (S : N → Finset M) (b : N → ℝ) (W : Finset N) : Prop :=
  Feasible S W ∧ ∀ T, Feasible S T → ∑ j ∈ T, b j ≤ ∑ j ∈ W, b j

omit [Fintype N] [DecidableEq M] [DecidableEq N] in
theorem feasible_empty (S : N → Finset M) : Feasible S ∅ := by
  intro i hi; simp at hi

/-- The feasible coalitions that do not contain buyer `j`. -/
def feasibleWithout (S : N → Finset M) (j : N) : Finset (Finset N) :=
  univ.filter fun T => Feasible S T ∧ j ∉ T

theorem feasibleWithout_nonempty (S : N → Finset M) (j : N) : (feasibleWithout S j).Nonempty :=
  ⟨∅, by simp [feasibleWithout, feasible_empty]⟩

/-- Equation (2), the Vickrey price of the winner `j`:
`v_j = max { ∑_{i ∈ T} b_i : T feasible, j ∉ T } - ∑_{i ∈ W - j} b_i`. -/
noncomputable def vickrey (S : N → Finset M) (b : N → ℝ) (W : Finset N) (j : W) : ℝ :=
  (feasibleWithout S j).sup' (feasibleWithout_nonempty S j) (fun T => ∑ i ∈ T, b i)
    - ∑ i ∈ W.erase j, b i

/-- The outcome `(W, p)` is blocked by the feasible coalition `C` if
`∑_{i ∈ W} p_i < ∑_{i ∈ C} (b_i 1{i ∉ W} + p_i 1{i ∈ W})`.
A price vector is a real vector indexed by the winners. -/
def Blocks (S : N → Finset M) (b : N → ℝ) (W : Finset N) (p : W → ℝ) (C : Finset N) : Prop :=
  Feasible S C ∧ ∑ i : W, p i < ∑ i ∈ C, if h : i ∈ W then p ⟨i, h⟩ else b i

/-- The core region: no blocking coalition, and nobody pays more than his bid. -/
def InCore (S : N → Finset M) (b : N → ℝ) (W : Finset N) (p : W → ℝ) : Prop :=
  (∀ C, ¬ Blocks S b W p C) ∧ ∀ j : W, p j ≤ b j

/-- `QUADRATIC` with reference vector `r`: `p` is in the core, and no core vector has a smaller
value of `(q - r)ᵀ (q - r)`. -/
def IsClosestCorePoint (S : N → Finset M) (b : N → ℝ) (W : Finset N) (r p : W → ℝ) : Prop :=
  InCore S b W p ∧
    ∀ q : W → ℝ, InCore S b W q → ∑ j, (p j - r j) ^ 2 ≤ ∑ j, (q j - r j) ^ 2

open Classical in
/-- The quadratic payment rule with the Vickrey vector as reference: the core vector closest to
the Vickrey vector. `payment_spec` and `payment_unique` in `General.lean` show that for an
efficient `W` this vector exists and is the only one. (If there were none, the value is `0`.) -/
noncomputable def payment (S : N → Finset M) (b : N → ℝ) (W : Finset N) : W → ℝ :=
  if h : ∃ p, IsClosestCorePoint S b W (vickrey S b W) p then h.choose else 0

end Definitions

/-- **The conjecture, increment form** ("the price paid by a winning buyer increases no faster than
the bid"). For all finite sets of items and buyers, all bundles and all nonnegative bids: if the
winner `j` raises his bid from `b j` to `x`, the other bids stay, and `W` is the winning coalition
before and after, then his payment rises by at most `x - b j`. -/
def PaymentRisesNoFasterThanBid : Prop :=
  ∀ (M N : Type) [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (S : N → Finset M) (b : N → ℝ) (W : Finset N) (j : W) (x : ℝ),
    (∀ i, 0 ≤ b i) → b j < x →
    Efficient S b W → Efficient S (Function.update b j x) W →
    payment S (Function.update b j x) W j - payment S b W j ≤ x - b j

/-- **The conjecture, derivative form** ("the marginal incentive to deviate is at most one").
Whenever the payment of the winner `j`, as a function of his own bid with the other bids fixed, has
a right-hand derivative `m` at his present bid, `m ≤ 1`. -/
def MarginalIncentiveAtMostOne : Prop :=
  ∀ (M N : Type) [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (S : N → Finset M) (b : N → ℝ) (W : Finset N) (j : W) (m : ℝ),
    (∀ i, 0 ≤ b i) → Efficient S b W →
    HasDerivWithinAt (fun x => payment S (Function.update b j x) W j) m (Set.Ici (b j)) (b j) →
    m ≤ 1

end CoreAuction
