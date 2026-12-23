import Parsimony.Steel
import Parsimony.Bridge

/-!
# The final theorems

`T` and `T'` are binary phylogenetic trees with the same `n` leaf labels, and `¬ T.Iso T'` says
that they are different trees. All definitions are in `Statement.lean`.
-/

namespace Parsimony

open Finset

variable {n : ℕ}

namespace PhyloTree

/-- **Lemma 1(a), (c)** for real trees. For every leaf `v`, `1 - (score after changing v - score)`
is 0, 1 or 2 for a raising, neutral or lowering leaf. -/
theorem lemma1 [NeZero n] (T : PhyloTree n) (f : Fin n → Bool) :
    ∑ v, (1 - ((T.score (flip v f) : ℤ) - T.score f)) ≤ 4 * T.score f ∧
    (1 ≤ T.score f → 4 * T.score f + 1 ≤ n →
      ∑ v, (1 - ((T.score (flip v f) : ℤ) - T.score f)) ≤ 4 * T.score f - 1) := by
  obtain ⟨D⟩ := T.exists_drawing
  have h := D.full.nice
  simp only [D.score_eq]
  exact ⟨h.sum_le f, fun h1 h2 => h.sum_lt f h1 (by simpa using h2)⟩

/-- At most `2k - 1` leaves lower a character of score `k`, if `n ≥ 4k + 1`; and at most `2k - 2`
if some other tree gives the character a higher score. -/
theorem lowering [NeZero n] (T : PhyloTree n) (f : Fin n → Bool) (h1 : 1 ≤ T.score f)
    (h2 : 4 * T.score f + 1 ≤ n) :
    #{v | T.score (flip v f) + 1 = T.score f} ≤ 2 * T.score f - 1 ∧
    ∀ T' : PhyloTree n, T.score f < T'.score f →
      #{v | T.score (flip v f) + 1 = T.score f} ≤ 2 * T.score f - 2 := by
  obtain ⟨D⟩ := T.exists_drawing
  have h := D.full.nice
  have e : T.score = RTree.score 0 D.s.forget := funext D.score_eq
  rw [e] at h1 h2 ⊢
  refine ⟨h.card_lower f h1 (by simpa using h2), fun T' h3 => ?_⟩
  obtain ⟨D'⟩ := T'.exists_drawing
  rw [D'.score_eq] at h3
  exact h.card_lower_of_lt D'.full.nice f h1 h3

/-- **Steel's fact**: the number of characters with score `j` depends only on `n`. -/
theorem card_score_eq [NeZero n] (T T' : PhyloTree n) (j : ℕ) :
    #{f | T.score f = j} = #{f | T'.score f = j} := by
  obtain ⟨D⟩ := T.exists_drawing
  obtain ⟨D'⟩ := T'.exists_drawing
  simp only [D.score_eq, D'.score_eq, RTree.score_eq_cost]
  exact RTree.card_cost_eq (.node (.leaf 0) D.s.forget) (.node (.leaf 0) D'.s.forget)
    D.full.1 D'.full.1 (by rw [D.full.length, D'.full.length]) j

theorem changes_iso {T T' : PhyloTree n} (φ : T.G ≃g T'.G) (g : T'.V → Bool) :
    T.changes (fun v => g (φ v)) = T'.changes g := by
  unfold changes
  refine Finset.card_bij (fun e _ => e.map φ) ?_ ?_ ?_
  · intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h1
      refine Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 ?_, h2⟩
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
      exact φ.map_adj_iff.2 h1
  · intro e _ e' _ h
    exact Sym2.map.injective φ.injective h
  · intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h1
      refine ⟨s(φ.symm a, φ.symm b), Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 ?_, ?_⟩, ?_⟩
      · rw [SimpleGraph.mem_edgeSet]; exact φ.symm.map_adj_iff.2 h1
      · simpa using h2
      · simp

/-- The same tree gives the same scores. -/
theorem Iso.score_eq {T T' : PhyloTree n} (h : T.Iso T') (f : Fin n → Bool) :
    T.score f = T'.score f := by
  obtain ⟨φ, hφ⟩ := h
  unfold score
  congr 1
  ext c
  constructor
  · rintro ⟨g, hg, hc⟩
    refine ⟨fun v => g (φ.symm v), fun i => ?_, ?_⟩
    · rw [← hφ i]; simpa using hg i
    · rw [← changes_iso φ, ← hc]; simp
  · rintro ⟨g, hg, hc⟩
    exact ⟨fun v => g (φ v), fun i => by simp only [hφ, hg], by rw [changes_iso φ, hc]⟩

/-- All facts needed by the counting arguments, for two different trees. -/
theorem facts [NeZero n] (T T' : PhyloTree n) (hne : ¬ T.Iso T') :
    Nice T.score ∧ Nice T'.score ∧ SameDist T.score T'.score ∧
      ∃ f, T.score f ≤ 1 ∧ 2 ≤ T'.score f := by
  obtain ⟨D⟩ := T.exists_drawing
  obtain ⟨D'⟩ := T'.exists_drawing
  have e : T.score = RTree.score 0 D.s.forget := funext D.score_eq
  have e' : T'.score = RTree.score 0 D'.s.forget := funext D'.score_eq
  refine ⟨e ▸ D.full.nice, e' ▸ D'.full.nice, card_score_eq T T', ?_⟩
  rw [e, e']
  exact RTree.exists_split D.full D'.full fun h => hne (D.iso_of_same D' h)

end PhyloTree

/-- **Theorem 1 (at most `k` changes).** Let `k ≥ 1` and `n ≥ 4k + 1`. Take all characters with
score at most `k` on `T`. Their total score on any other tree `T'` is larger than on `T`. -/
theorem atMost_unique (k : ℕ) (hk : 1 ≤ k) (hn : 4 * k + 1 ≤ n) (T T' : PhyloTree n)
    (hne : ¬ T.Iso T') :
    ∑ f with T.score f ≤ k, T.score f < ∑ f with T.score f ≤ k, T'.score f := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨h1, h2, h3, h4⟩ := T.facts T' hne
  exact sum_atMost_lt h1 h2 h3 h4 k hk (by simpa using hn)

/-- **Theorem 2 (exactly `k` changes).** Let `k ≥ 1` and `n ≥ 6k - 2`. Take all characters with
score exactly `k` on `T`. Their total score on any other tree `T'` is larger than on `T`. -/
theorem exact_unique (k : ℕ) (hk : 1 ≤ k) (hn : 6 * k ≤ n + 2) (T T' : PhyloTree n)
    (hne : ¬ T.Iso T') :
    ∑ f with T.score f = k, T.score f < ∑ f with T.score f = k, T'.score f := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨h1, h2, h3, h4⟩ := T.facts T' hne
  exact sum_exact_lt h1 h2 h3 h4 k hk (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega)

/-- **Theorem 2, one step further than the written proof.** For `k ≥ 3` the bound `n ≥ 6k - 3`
is enough. The first new case is `k = 3`, `n = 15`. -/
theorem exact_unique_sharper (k : ℕ) (hk : 3 ≤ k) (hn : 6 * k ≤ n + 3) (T T' : PhyloTree n)
    (hne : ¬ T.Iso T') :
    ∑ f with T.score f = k, T.score f < ∑ f with T.score f = k, T'.score f := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨h1, h2, h3, h4⟩ := T.facts T' hne
  exact sum_exact_lt h1 h2 h3 h4 k (by omega) (by rw [Fintype.card_fin]; omega) (by omega)

/-- Theorem 1 as a statement about most parsimonious trees: a tree `T'` is at least as good as `T`
for the characters of score at most `k` on `T` if and only if it is `T`. -/
theorem atMost_unique_iff (k : ℕ) (hk : 1 ≤ k) (hn : 4 * k + 1 ≤ n) (T T' : PhyloTree n) :
    ∑ f with T.score f ≤ k, T'.score f ≤ ∑ f with T.score f ≤ k, T.score f ↔ T.Iso T' := by
  constructor
  · intro h; by_contra hne
    exact absurd (atMost_unique k hk hn T T' hne) (not_lt.2 h)
  · intro h; exact le_of_eq (Finset.sum_congr rfl fun f _ => (h.score_eq f).symm)

/-- Theorem 2 as a statement about most parsimonious trees: a tree `T'` is at least as good as `T`
for the characters of score exactly `k` on `T` if and only if it is `T`. -/
theorem exact_unique_iff (k : ℕ) (hk : 1 ≤ k) (hn : 6 * k ≤ n + 2 ∨ 3 ≤ k ∧ 6 * k ≤ n + 3)
    (T T' : PhyloTree n) :
    ∑ f with T.score f = k, T'.score f ≤ ∑ f with T.score f = k, T.score f ↔ T.Iso T' := by
  constructor
  · intro h; by_contra hne
    rcases hn with hn | ⟨h3, hn⟩
    · exact absurd (exact_unique k hk hn T T' hne) (not_lt.2 h)
    · exact absurd (exact_unique_sharper k h3 hn T T' hne) (not_lt.2 h)
  · intro h; exact le_of_eq (Finset.sum_congr rfl fun f _ => (h.score_eq f).symm)

end Parsimony
