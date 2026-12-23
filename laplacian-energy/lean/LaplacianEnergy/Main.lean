import LaplacianEnergy.Graph

/-!
# The bound `LE(G) ≥ 2(n - α(G))` is false

"N2b", row 40 of Table 1 in T. Cazenave, *Lemmas and Conjectures in Spectral Graph Theory*,
arXiv:2611.03879v2, says `LE(G) ≥ 2(n - α(G))` for every connected graph `G`.
-/

open Finset

namespace LaplacianEnergy

/-- Labels for the 14 rank-one pieces. -/
abbrev Piece := (Fin 7 ⊕ Fin 3) ⊕ (Unit ⊕ Fin 3)

/-- The weights (all multiplied by 49, to stay in the integers). -/
def wt : Piece → ℤ
  | .inl (.inl _) => 1
  | .inl (.inr _) => 49
  | .inr (.inl _) => -21
  | .inr (.inr _) => -49

/-- The vectors. -/
def vec : Piece → Vert → ℤ
  | .inl (.inl a), .inl s => if a ∈ s.1 then 5 else -2
  | .inl (.inl _), .inr _ => 0
  | .inl (.inr k), .inl s => if s.1 = anchor k then 1 else 0
  | .inl (.inr k), .inr p => if p = (k, 0) then -1 else 0
  | .inr (.inl _), .inl _ => 1
  | .inr (.inl _), .inr _ => 0
  | .inr (.inr _), .inl _ => 0
  | .inr (.inr k), .inr p => if p.1 = k then 1 else 0

/-- `49 (L - 9)` is the weighted sum of the 14 rank-one pieces, checked entry by entry. -/
theorem identity_int : ∀ x y : Vert, 49 * (G.lapMatrix ℤ x y - if x = y then 9 else 0)
    = ∑ a, wt a * (vec a x * vec a y) := by decide +kernel

/-- The total weight of the pieces is `49 * 72`. -/
theorem weight_int : ∑ a, |wt a| * ∑ x, vec a x ^ 2 = 49 * 72 := by decide +kernel

theorem lap_cast (x y : Vert) : G.lapMatrix ℝ x y = ((G.lapMatrix ℤ x y : ℤ) : ℝ) := by
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- The Laplacian energy of the graph is at most 72. -/
theorem energy_le : laplacianEnergy G ≤ 72 := by
  have hc : 2 * (#G.edgeFinset : ℝ) / (Fintype.card Vert : ℝ) = 9 := by
    rw [card_edges, card_vert]; norm_num
  unfold laplacianEnergy
  rw [hc]
  refine (sum_abs_eigenvalues_sub_le (lap_isHermitian G) 9
    (fun a => (wt a : ℝ) / 49) (fun a x => (vec a x : ℝ)) ?_).trans (le_of_eq ?_)
  · intro x y
    have h := congrArg (Int.cast : ℤ → ℝ) (identity_int x y)
    push_cast at h
    rw [lap_cast]
    have h2 : ∑ a, (wt a : ℝ) / 49 * ((vec a x : ℝ) * (vec a y : ℝ))
        = (∑ a, (wt a : ℝ) * ((vec a x : ℝ) * (vec a y : ℝ))) / 49 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h2, ← h]
    split_ifs <;> ring
  · have h := congrArg (Int.cast : ℤ → ℝ) weight_int
    push_cast at h
    have h2 : ∑ a, |(wt a : ℝ) / 49| * ∑ x, (vec a x : ℝ) ^ 2
        = (∑ a, |(wt a : ℝ)| * ∑ x, (vec a x : ℝ) ^ 2) / 49 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 49)]; ring
    rw [h2, h]; norm_num

/-- The conjectured floor is at least 78 for this graph. -/
theorem floor_ge : (78 : ℝ) ≤ 2 * ((Fintype.card Vert : ℝ) - (G.indepNum : ℝ)) := by
  have h : (G.indepNum : ℝ) ≤ 9 := by exact_mod_cast indepNum_le
  rw [card_vert]; push_cast; linarith

/-- **The counterexample**: a connected graph on 48 vertices with `LE(G) ≤ 72 < 78 ≤ 2(n - α(G))`. -/
theorem counterexample : G.Connected ∧ Fintype.card Vert = 48 ∧ laplacianEnergy G ≤ 72 ∧
    (78 : ℝ) ≤ 2 * ((Fintype.card Vert : ℝ) - (G.indepNum : ℝ)) :=
  ⟨connected, card_vert, energy_le, floor_ge⟩

/-- **The conjecture N2b is false.** -/
theorem conjecture_false :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → 2 * ((Fintype.card V : ℝ) - (H.indepNum : ℝ)) ≤ laplacianEnergy H := by
  intro h
  have := h Vert G connected
  linarith [energy_le, floor_ge]

end LaplacianEnergy
