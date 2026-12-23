import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat

/-!
# The definitions that the final theorems are about

Nothing in this file is special to our proof: these are the textbook notions, written with
Mathlib's graphs. A reader who wants to know what has been proved only has to read this file
and the statements in `Main.lean`.
-/

namespace Parsimony

/-- A binary phylogenetic tree with `n` leaves: a finite connected graph without cycles, whose
vertices of degree 1 are labelled `0, …, n - 1` (each label used exactly once), and in which
every other vertex has degree 3. It has no root.

(`connected` and `acyclic` together are Mathlib's `SimpleGraph.IsTree`.) -/
structure PhyloTree (n : ℕ) where
  /-- the vertices -/
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  /-- the edges -/
  G : SimpleGraph V
  [decAdj : DecidableRel G.Adj]
  connected : G.Connected
  acyclic : ∀ (v : V) (c : G.Walk v v), ¬ c.IsCycle
  /-- the vertex that carries the label `i` -/
  leaf : Fin n → V
  leaf_injective : Function.Injective leaf
  degree_leaf : ∀ i, G.degree (leaf i) = 1
  degree_inner : ∀ v, (∀ i, v ≠ leaf i) → G.degree v = 3

attribute [instance] PhyloTree.fintypeV PhyloTree.decEqV PhyloTree.decAdj

namespace PhyloTree

variable {n : ℕ}

/-- The number of changes when every vertex `v` has the state `g v`: the number of edges whose
two ends have different states. -/
def changes (T : PhyloTree n) (g : T.V → Bool) : ℕ :=
  (T.G.edgeFinset.filter fun e => ¬ (e.map g).IsDiag).card

/-- The parsimony score of a two-state character `f` (one state for every leaf): the least number
of changes over all ways to give states to all vertices that agree with `f` on the leaves. -/
noncomputable def score (T : PhyloTree n) (f : Fin n → Bool) : ℕ :=
  sInf {c | ∃ g : T.V → Bool, (∀ i, g (T.leaf i) = f i) ∧ T.changes g = c}

/-- Two trees are the same phylogenetic tree if some isomorphism of graphs respects the labels. -/
def Iso (T T' : PhyloTree n) : Prop :=
  ∃ φ : T.G ≃g T'.G, ∀ i, φ (T.leaf i) = T'.leaf i

end PhyloTree

end Parsimony
