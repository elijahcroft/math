import Parsimony.Main

/-!
# The definitions are not empty

A small check of the definitions: two concrete trees with four leaves, `01|23` and `02|13`. They
are different, the character with state 1 exactly on the leaves 0 and 1 has score 1 on the first
tree, and Theorems 1 and 2 apply to such trees. A tree with ten leaves shows that the
hypotheses of Theorem 2 can also be met for `k = 2`.
-/

namespace Parsimony
namespace Examples

/-- A graph in which every edge joins a vertex to its parent, one level higher, has no cycle. -/
theorem acyclic_of_parent {V : Type} [DecidableEq V] {G : SimpleGraph V} (par : V → V) (d : V → ℕ)
    (h : ∀ a b, G.Adj a b → (d b = d a + 1 ∧ par b = a) ∨ (d a = d b + 1 ∧ par a = b)) :
    ∀ (v : V) (c : G.Walk v v), ¬ c.IsCycle := by
  intro v c hc
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image c.support.toFinset d
    ⟨v, List.mem_toFinset.2 c.start_mem_support⟩
  have hw' := List.mem_toFinset.1 hw
  have hr := hc.rotate hw'
  have key : ∀ x, G.Adj w x → x ∈ (c.rotate w hw').support → par w = x := by
    intro x hx hx'
    have hx2 : x ∈ c.support := (c.mem_support_rotate_iff w hw').1 hx'
    have : d x ≤ d w := hmax x (List.mem_toFinset.2 hx2)
    rcases h w x hx with h1 | h1
    · omega
    · exact h1.2
  have h1 := key _ ((c.rotate w hw').adj_snd hr.not_nil) ((c.rotate w hw').getVert_mem_support _)
  have h2 := key _ ((c.rotate w hw').adj_penultimate hr.not_nil).symm
    ((c.rotate w hw').getVert_mem_support _)
  exact hr.snd_ne_penultimate (h1.symm.trans h2)

/-- If parents lead down to `r`, the graph is connected. -/
theorem connected_of_parent {V : Type} {G : SimpleGraph V} (r : V) (par : V → V) (d : V → ℕ)
    (h : ∀ v, v ≠ r → G.Adj v (par v) ∧ d (par v) < d v) : G.Connected := by
  have key : ∀ m v, d v ≤ m → G.Reachable v r := by
    intro m
    induction m with
    | zero =>
      intro v hv
      by_cases e : v = r
      · rw [e]
      · have := (h v e).2; omega
    | succ m ih =>
      intro v hv
      by_cases e : v = r
      · rw [e]
      · obtain ⟨h1, h2⟩ := h v e
        exact h1.reachable.trans (ih _ (by omega))
  have : Nonempty V := ⟨r⟩
  exact ⟨fun a b => (key _ a le_rfl).trans (key _ b le_rfl).symm⟩

/-- parents in the tree with leaves 0, 1, 2, 3 and inner vertices 4, 5 -/
def par4 : Fin 6 → Fin 6 := ![0, 4, 5, 5, 0, 4]
/-- levels -/
def lev4 : Fin 6 → ℕ := ![0, 2, 3, 3, 1, 2]

/-- the graph: every vertex except 0 is joined to its parent -/
def g4 : SimpleGraph (Fin 6) where
  Adj a b := (a ≠ 0 ∧ par4 a = b) ∨ (b ≠ 0 ∧ par4 b = a)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel g4.Adj := fun a b =>
  inferInstanceAs (Decidable ((a ≠ 0 ∧ par4 a = b) ∨ (b ≠ 0 ∧ par4 b = a)))

/-- the tree `01|23` -/
def quartet : PhyloTree 4 where
  V := Fin 6
  G := g4
  connected := connected_of_parent 0 par4 lev4 (by decide)
  acyclic := acyclic_of_parent par4 lev4 (by decide)
  leaf := ![0, 1, 2, 3]
  leaf_injective := by decide
  degree_leaf := by decide
  degree_inner := by decide

/-- the tree `02|13`: the same graph with the labels 1 and 2 exchanged -/
def quartet' : PhyloTree 4 where
  V := Fin 6
  G := g4
  connected := connected_of_parent 0 par4 lev4 (by decide)
  acyclic := acyclic_of_parent par4 lev4 (by decide)
  leaf := ![0, 2, 1, 3]
  leaf_injective := by decide
  degree_leaf := by decide
  degree_inner := by decide

/-- They are different trees: leaves 0 and 1 have a common neighbour only in the first. -/
theorem quartet_ne : ¬ quartet.Iso quartet' := by
  rintro ⟨φ, hφ⟩
  have h1 : g4.Adj (φ (4 : Fin 6)) (φ (0 : Fin 6)) := φ.map_adj_iff.2 (by decide : g4.Adj 4 0)
  have h2 : g4.Adj (φ (4 : Fin 6)) (φ (1 : Fin 6)) := φ.map_adj_iff.2 (by decide : g4.Adj 4 1)
  have e0 : φ (0 : Fin 6) = (0 : Fin 6) := hφ 0
  have e1 : φ (1 : Fin 6) = (2 : Fin 6) := hφ 1
  rw [e0] at h1
  rw [e1] at h2
  have : ∀ x : Fin 6, g4.Adj x 0 → g4.Adj x 2 → False := by decide
  exact this _ h1 h2

/-- The split `01|23` has score 1 on the first tree. -/
theorem quartet_score : quartet.score ![true, true, false, false] = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨(![true, true, false, false, true, false] : Fin 6 → Bool), by decide,
      by decide⟩
  · have h := (quartet.exists_drawing).some.full.nice.zero_iff ![true, true, false, false]
    rw [← (quartet.exists_drawing).some.score_eq] at h
    by_contra hc
    have := h.1 (by omega) 0 2
    exact absurd this (by decide)

/-- Theorem 2 with `k = 1` applied to the two trees. -/
example : ∑ f with quartet.score f = 1, quartet.score f <
    ∑ f with quartet.score f = 1, quartet'.score f :=
  exact_unique 1 le_rfl (by omega) quartet quartet' quartet_ne

/-- parents in a caterpillar with ten leaves `0, …, 9` and inner vertices `10, …, 17` -/
def par10 : Fin 18 → Fin 18 := ![0, 10, 11, 12, 13, 14, 15, 16, 17, 17, 0, 10, 11, 12, 13, 14, 15, 16]
/-- levels -/
def lev10 : Fin 18 → ℕ := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 9, 1, 2, 3, 4, 5, 6, 7, 8]

/-- the graph of the caterpillar -/
def g10 : SimpleGraph (Fin 18) where
  Adj a b := (a ≠ 0 ∧ par10 a = b) ∨ (b ≠ 0 ∧ par10 b = a)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel g10.Adj := fun a b =>
  inferInstanceAs (Decidable ((a ≠ 0 ∧ par10 a = b) ∨ (b ≠ 0 ∧ par10 b = a)))

/-- a caterpillar with ten leaves -/
def caterpillar10 : PhyloTree 10 where
  V := Fin 18
  G := g10
  connected := connected_of_parent 0 par10 lev10 (by decide)
  acyclic := acyclic_of_parent par10 lev10 (by decide)
  leaf := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  leaf_injective := by decide
  degree_leaf := by decide
  degree_inner := by decide

/-- Theorem 2 with `k = 2`, `n = 10`, the case for which the written proof cites the literature. -/
example (T' : PhyloTree 10) (h : ¬ caterpillar10.Iso T') :
    ∑ f with caterpillar10.score f = 2, caterpillar10.score f <
      ∑ f with caterpillar10.score f = 2, T'.score f :=
  exact_unique 2 (by omega) (by omega) caterpillar10 T' h

end Examples
end Parsimony
