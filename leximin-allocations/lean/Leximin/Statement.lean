import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Multiset.Sort
import Mathlib.Basic.Real.Basic

/-!
# The leximin mechanism: definitions and statements

Source: D. Kurokawa, A. D. Procaccia, N. Shah, "Leximin allocations in the real world",
ACM Transactions on Economics and Computation 6 (2018), Article 11, Section 2 and Conjecture 13.

This file contains definitions and statements only. The statements are proved in
`Leximin/Main.lean`; read this file first.

How to read the formulas: `N` is a finite set of agents, `M` a finite set of facilities. `Option M`
is `M` together with one extra value `none`, which stands for "nowhere". `(A i).isSome` says that
`A i` is a facility and not `none`. `∑ i with P i, x i` is the sum of `x i` over all `i` with the
property `P i`.
-/

namespace Leximin
open Finset

/-- An instance of the allocation problem. Agent `i` needs `demand i` units, all at one facility,
and accepts only the facilities in `acceptable i`. Facility `f` has `capacity f` units.

The paper also assumes that every agent accepts some facility which is large enough for it. That
assumption is not needed for any result here, so it is left out. -/
structure Setting (N M : Type) where
  demand : N → ℕ
  demand_pos : ∀ i, 0 < demand i
  capacity : M → ℕ
  acceptable : N → Finset M

section
variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] (S : Setting N M)

/-! ## Deterministic allocations -/

/-- The number of units used at facility `f` if agent `i` is put at `A i`. -/
def Setting.load (A : N → Option M) (f : M) : ℕ := ∑ i with A i = some f, S.demand i

/-- `A` is a (non-wasteful, deterministic) allocation: every agent is put at a facility it accepts
or nowhere, and no facility is overfull. -/
structure Setting.IsAllocation (A : N → Option M) : Prop where
  accepted : ∀ i f, A i = some f → f ∈ S.acceptable i
  fits : ∀ f, S.load A f ≤ S.capacity f

/-- The number of units allocated by `A`: the total demand of the agents that are served. -/
def Setting.units (A : N → Option M) : ℕ := ∑ i with (A i).isSome, S.demand i

/-- The largest number of units that one allocation can allocate. -/
def Setting.maxUnits [DecidablePred S.IsAllocation] : ℕ :=
  (univ.filter S.IsAllocation).sup S.units

/-! ## Lotteries (randomized allocations) -/

/-- `p` is a lottery: it gives every map `A` a probability `p A`, and only allocations have a
positive probability. -/
structure Setting.IsLottery (p : (N → Option M) → ℝ) : Prop where
  nonneg : ∀ A, 0 ≤ p A
  sum_one : ∑ A, p A = 1
  feasible : ∀ A, p A ≠ 0 → S.IsAllocation A

/-- The utility of agent `i` under the lottery `p`: the probability that `i` is served. -/
def served (p : (N → Option M) → ℝ) (i : N) : ℝ := ∑ A with (A i).isSome, p A

/-- The expected number of units allocated by the lottery `p`. -/
def Setting.expectedUnits (p : (N → Option M) → ℝ) : ℝ := ∑ A, p A * S.units A

/-! ## Leximin -/

/-- The values `u i` of all agents, sorted from the smallest to the largest (with repetitions). -/
noncomputable def sortedValues (u : N → ℝ) : List ℝ := (univ.val.map u).sort (· ≤ ·)

/-- `v` is lexicographically smaller than `w`: at some position `k` (counted from 0) `v` has a
smaller entry than `w`, and at all earlier positions the entries are equal.
(`v.getD k 0` is the entry of the list `v` at position `k`.) -/
def LexLess (v w : List ℝ) : Prop :=
  ∃ k < v.length, (∀ j < k, v.getD j 0 = w.getD j 0) ∧ v.getD k 0 < w.getD k 0

/-- `p` is a leximin-optimal lottery: no lottery has a lexicographically larger sorted vector of
utilities. In other words `p` maximizes the smallest utility, then the second smallest, and so on. -/
def Setting.IsLeximin (p : (N → Option M) → ℝ) : Prop :=
  S.IsLottery p ∧
    ∀ q, S.IsLottery q → ¬ LexLess (sortedValues (served p)) (sortedValues (served q))

end

/-! ## The statements -/

/-- **Conjecture 13 of the paper.** Every leximin-optimal lottery allocates in expectation at least
half of the largest number of units that one allocation can allocate. -/
def Conjecture13 : Prop :=
  ∀ (N M : Type) [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] (S : Setting N M)
    [DecidablePred S.IsAllocation] (p : (N → Option M) → ℝ), S.IsLeximin p →
    (S.maxUnits : ℝ) / 2 ≤ S.expectedUnits p

/-- The stronger form that is proved: compared with any allocation `A` that allocates `D ≥ 1` units,
a leximin-optimal lottery allocates in expectation at least `(D + 1) / 2` units. -/
def HalfPlus : Prop :=
  ∀ (N M : Type) [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] (S : Setting N M)
    (p : (N → Option M) → ℝ), S.IsLeximin p →
    ∀ A, S.IsAllocation A → 1 ≤ S.units A → ((S.units A : ℝ) + 1) / 2 ≤ S.expectedUnits p

/-- A leximin-optimal lottery always exists, so the statements above are not empty. -/
def LeximinExists : Prop :=
  ∀ (N M : Type) [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] (S : Setting N M),
    ∃ p, S.IsLeximin p

/-- All leximin-optimal lotteries give every agent the same utility (Theorem 8 of the paper), and
so they allocate the same expected number of units. -/
def LeximinUnique : Prop :=
  ∀ (N M : Type) [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] (S : Setting N M)
    (p q : (N → Option M) → ℝ), S.IsLeximin p → S.IsLeximin q →
    (∀ i, served p i = served q i) ∧ S.expectedUnits p = S.expectedUnits q

/-- The bound `(D + 1) / 2` is best possible for every odd `D = 2 h - 1`: for every `ε > 0` there is
an instance with one facility and maximum `D` in which every leximin-optimal lottery allocates less
than `(D + 1) / 2 + ε` units in expectation. -/
def HalfPlusSharp : Prop :=
  ∀ (h : ℕ) (ε : ℝ), 1 ≤ h → 0 < ε →
    ∃ (K : ℕ) (S : Setting (Option (Fin K)) Unit) (_ : DecidablePred S.IsAllocation),
      S.maxUnits = 2 * h - 1 ∧
      ∀ p, S.IsLeximin p → S.expectedUnits p < ((S.maxUnits : ℝ) + 1) / 2 + ε

/-- The factor `1 / 2` in Conjecture 13 cannot be replaced by a larger number. -/
def FactorSharp : Prop :=
  ∀ r : ℝ, 1 / 2 < r →
    ∃ (K : ℕ) (S : Setting (Option (Fin K)) Unit) (_ : DecidablePred S.IsAllocation),
      ∀ p, S.IsLeximin p → S.expectedUnits p < r * S.maxUnits

end Leximin
