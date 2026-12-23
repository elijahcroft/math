import LaplacianEnergy.Main

/-!
# The independence number of the 48-vertex graph is exactly 9

`Graph.lean` proves `G.indepNum ≤ 9`. Here is an independent set with nine vertices: the six pairs
containing `0`, and the vertex number `1` of each of the three complete graphs.
-/

open Finset

namespace LaplacianEnergy

/-- Nine pairwise unjoined vertices. -/
def indep9 : Vert → Prop
  | .inl s => (0 : Fin 7) ∈ s.1
  | .inr p => p.2 = 1

instance : DecidablePred indep9 := fun x => by
  rcases x with s | p <;> unfold indep9 <;> infer_instance

theorem indep9_indep : ∀ x y : Vert, indep9 x → indep9 y → ¬ G.Adj x y := by decide +kernel

theorem indep9_card : #(univ.filter indep9) = 9 := by decide +kernel

theorem indep9_isIndepSet : G.IsIndepSet (univ.filter indep9 : Finset Vert) := by
  intro x hx y hy _
  exact indep9_indep x y (by simpa using hx) (by simpa using hy)

theorem nine_le_indepNum : 9 ≤ G.indepNum := by
  rw [← indep9_card]
  exact indep9_isIndepSet.card_le_indepNum

/-- **The independence number of the 48-vertex graph is 9.** -/
theorem indepNum_eq : G.indepNum = 9 := le_antisymm indepNum_le nine_le_indepNum

/-- So the conjectured lower bound for this graph is exactly `2(48 - 9) = 78`, while `LE(G) ≤ 72`. -/
theorem floor_eq : 2 * ((Fintype.card Vert : ℝ) - (G.indepNum : ℝ)) = 78 := by
  rw [card_vert, indepNum_eq]; norm_num

end LaplacianEnergy

#print axioms LaplacianEnergy.indepNum_eq
#print axioms LaplacianEnergy.floor_eq
