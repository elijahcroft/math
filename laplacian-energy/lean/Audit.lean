import LaplacianEnergy
open LaplacianEnergy
#print axioms counterexample
#print axioms conjecture_false
#check @conjecture_false
#print laplacianEnergy
#print SimpleGraph.indepNum
def lbl : Vert → Finset (Fin 7) × Nat × Nat | .inl s => (s.1, 9, 9) | .inr p => (∅, p.1.1, p.2.1)
def verts : List Vert :=
  ((List.finRange 7).flatMap fun a => (List.finRange 7).filterMap fun b =>
    if h : a < b then some (Sum.inl ⟨{a, b}, Finset.card_pair (ne_of_lt h)⟩) else none) ++
  ((List.finRange 3).flatMap fun k => (List.finRange 9).map fun i => Sum.inr (k, i))
#eval verts.length
#eval IO.println ("EDGES " ++ toString ((List.range 48).flatMap fun i => (List.range 48).filterMap fun j =>
  if i < j then (match verts[i]?, verts[j]? with
    | some x, some y => if G.Adj x y then some (i*100+j) else none
    | _, _ => none) else none))
