import LaplacianEnergy.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# The 48-vertex graph

The Kneser graph `K(7,2)` (the 21 pairs from a 7-element set, joined when disjoint) together with
three copies of the complete graph `K₉`. The copy number `k` is attached by a single edge, from its
vertex `0` to the pair `{0, k+1}`.
-/

open Finset

namespace LaplacianEnergy

/-- The 21 two-element subsets of a 7-element set. -/
abbrev Pair := {s : Finset (Fin 7) // s.card = 2}

/-- 21 pairs, and three groups of nine. -/
abbrev Vert := Pair ⊕ (Fin 3 × Fin 9)

/-- The pair to which the `k`-th complete graph is attached. -/
def anchor (k : Fin 3) : Finset (Fin 7) := {0, ⟨k.1 + 1, by omega⟩}

/-- When two vertices are joined. -/
def adj : Vert → Vert → Prop
  | .inl s, .inl t => Disjoint s.1 t.1
  | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
  | .inl s, .inr q => q.2 = 0 ∧ s.1 = anchor q.1
  | .inr p, .inl t => p.2 = 0 ∧ t.1 = anchor p.1

instance : DecidableRel adj := fun x y => by
  rcases x with s | p <;> rcases y with t | q <;> unfold adj <;> infer_instance

/-- The counterexample. -/
def G : SimpleGraph Vert where
  Adj := adj
  symm := ⟨by
    rintro (s | p) (t | q) h
    · exact Disjoint.symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (s | p) h
    · have h0 : s.1 = ∅ := disjoint_self.1 h
      have := s.2
      simp [h0] at this
    · exact h.2 rfl⟩

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel adj)

theorem card_vert : Fintype.card Vert = 48 := by decide +kernel

theorem sum_degrees : ∑ x, G.degree x = 432 := by decide +kernel

theorem card_edges : #G.edgeFinset = 216 := by
  have := G.sum_degrees_eq_twice_card_edges
  rw [sum_degrees] at this
  omega

/-! ### No ten vertices are pairwise unjoined -/

theorem card_le_nine {t : Finset Vert} (ht : G.IsIndepSet t) : #t ≤ 9 := by
  have hL : #t.toLeft ≤ 6 := by
    have h := Finset.erdos_ko_rado (n := 7) (r := 2)
      (𝒜 := t.toLeft.map (Function.Embedding.subtype _)) ?_ ?_ (by norm_num)
    · simpa using h
    · intro a ha b hb hab
      simp only [coe_map, Set.mem_image, mem_coe, mem_toLeft] at ha hb
      obtain ⟨s, hs, rfl⟩ := ha
      obtain ⟨s', hs', rfl⟩ := hb
      by_cases hss : s = s'
      · subst hss
        have h0 : s.1 = ∅ := disjoint_self.1 hab
        have := s.2
        simp [h0] at this
      · exact ht hs hs' (fun h => hss (Sum.inl.inj h)) hab
    · intro a ha
      simp only [coe_map, Set.mem_image, mem_coe] at ha
      obtain ⟨s, -, rfl⟩ := ha
      exact s.2
  have hR : #t.toRight ≤ 3 := by
    have h := Finset.card_le_card_of_injOn (s := t.toRight) (t := (univ : Finset (Fin 3)))
      Prod.fst (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    · simpa using h
    · intro p hp q hq hpq
      by_contra hne
      refine ht (mem_toRight.1 (mem_coe.1 hp)) (mem_toRight.1 (mem_coe.1 hq))
        (fun h => hne (Sum.inr.inj h)) ⟨hpq, fun h2 => hne (Prod.ext hpq h2)⟩
  have := t.card_toLeft_add_card_toRight
  omega

theorem indepNum_le : G.indepNum ≤ 9 := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  exact card_le_nine hs.isIndepSet

/-! ### The graph is connected -/

theorem pair_step : ∀ s t : Pair, s = t ∨ Disjoint s.1 t.1 ∨
    ∃ u : Pair, Disjoint s.1 u.1 ∧ Disjoint u.1 t.1 := by decide +kernel

theorem anchor_card : ∀ k, (anchor k).card = 2 := by decide

theorem reach_pair (s t : Pair) : G.Reachable (.inl s) (.inl t) := by
  rcases pair_step s t with rfl | h | ⟨u, h1, h2⟩
  · exact .refl _
  · exact SimpleGraph.Adj.reachable (G := G) (u := .inl s) (v := .inl t) h
  · exact (SimpleGraph.Adj.reachable (G := G) (u := .inl s) (v := .inl u) h1).trans
      (SimpleGraph.Adj.reachable (G := G) (u := .inl u) (v := .inl t) h2)

theorem connected : G.Connected := by
  let r : Pair := ⟨anchor 0, anchor_card 0⟩
  have hub : ∀ k : Fin 3, G.Reachable (.inr (k, 0)) (.inl r) := fun k =>
    (SimpleGraph.Adj.reachable (G := G) (u := .inr (k, 0))
      (v := .inl ⟨anchor k, anchor_card k⟩) ⟨rfl, rfl⟩).trans (reach_pair _ _)
  have h : ∀ x, G.Reachable x (.inl r) := by
    rintro (s | ⟨k, i⟩)
    · exact reach_pair _ _
    · by_cases hi : i = 0
      · subst hi; exact hub k
      · exact (SimpleGraph.Adj.reachable (G := G) (u := .inr (k, i)) (v := .inr (k, 0))
          ⟨rfl, hi⟩).trans (hub k)
  have : Nonempty Vert := ⟨.inl r⟩
  exact ⟨fun x y => (h x).trans (h y).symm⟩

end LaplacianEnergy
