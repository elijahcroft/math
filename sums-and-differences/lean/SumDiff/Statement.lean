import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Sum index and difference index of a graph: the statement

Give every vertex of a finite graph its own integer. Write on every edge the sum of the two numbers at
its ends, and count the different sums. The least possible number is the sum index. With the distance
of the two numbers instead of the sum we get the difference index.
-/

namespace SumDiff

variable {V : Type} (G : SimpleGraph V) (f : V → ℤ)

/-- The sums that occur on the edges, if vertex `v` carries the number `f v`. -/
def sums : Set ℤ := {s | ∃ u v, G.Adj u v ∧ s = f u + f v}

/-- The differences (larger minus smaller number) that occur on the edges. -/
def differences : Set ℤ := {s | ∃ u v, G.Adj u v ∧ s = |f u - f v|}

/-- The sum index: the least number of different sums over all ways to give the vertices different
integers. (`Set.ncard` is the number of elements of a finite set.) -/
noncomputable def sumIndex : ℕ :=
  sInf {m | ∃ f : V → ℤ, Function.Injective f ∧ (sums G f).ncard = m}

/-- The difference index: the same with differences. -/
noncomputable def diffIndex : ℕ :=
  sInf {m | ∃ f : V → ℤ, Function.Injective f ∧ (differences G f).ncard = m}

/-- The least numbers in these definitions are really attained, and the sets that are counted are
finite. So the two indices are what the words say. -/
def IndicesAreAttained : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    (∀ f : V → ℤ, (sums G f).Finite ∧ (differences G f).Finite) ∧
    (∃ f : V → ℤ, Function.Injective f ∧ (sums G f).ncard = sumIndex G) ∧
    (∃ f : V → ℤ, Function.Injective f ∧ (differences G f).ncard = diffIndex G) ∧
    ∀ f : V → ℤ, Function.Injective f →
      sumIndex G ≤ (sums G f).ncard ∧ diffIndex G ≤ (differences G f).ncard

/-- **Main theorem.** For every `k ≥ 4` there is a finite connected graph with sum index `k` and
difference index at least `k + 1`. -/
def MainTheorem : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    G.Connected ∧ sumIndex G = k ∧ k + 1 ≤ diffIndex G

/-- The conjecture: the difference index of a finite graph is never larger than its sum index. -/
def Conjecture : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), diffIndex G ≤ sumIndex G

end SumDiff
