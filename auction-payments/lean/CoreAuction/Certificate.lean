import CoreAuction.General

/-!
# Tools for checking one auction

A feasible coalition is a feasible set `L` of losers together with some winners who do not conflict
with `L`. So it is enough to look at the feasible sets of losers.
-/

open Finset

set_option linter.unusedSectionVars false

namespace CoreAuction

variable {M N : Type} [DecidableEq M] [Fintype N] [DecidableEq N]
  {S : N → Finset M} {b : N → ℝ} {W : Finset N}

/-- Every vector on the winners is the restriction of a vector on all buyers. -/
theorem exists_ext (q : W → ℝ) : ∃ q' : N → ℝ, q = fun i : W => q' i :=
  ⟨fun i => if h : i ∈ W then q ⟨i, h⟩ else 0, by funext i; simp⟩

theorem sum_subtype_not_mem (f : N → ℝ) (C : Finset N) :
    ∑ i ∈ univ.filter (fun i : W => (i : N) ∉ C), f i = ∑ i ∈ W \ C, f i := by
  rw [Finset.sum_filter, Finset.sdiff_eq_filter, Finset.sum_filter]
  exact Finset.sum_coe_sort W fun i => if i ∉ C then f i else 0

/-- The coalition `L` together with all members of `W` who do not conflict with `L`. -/
def fill (S : N → Finset M) (W L : Finset N) : Finset N :=
  L ∪ W.filter fun i => ∀ k ∈ L, Disjoint (S i) (S k)

theorem subset_fill {T : Finset N} (hT : Feasible S T) : T ⊆ fill S W (T \ W) := by
  intro i hi
  unfold fill
  by_cases h : i ∈ W
  · refine mem_union_right _ (mem_filter.2 ⟨h, fun k hk => ?_⟩)
    rw [mem_sdiff] at hk
    exact hT i hi k hk.1 fun e => hk.2 (e ▸ h)
  · exact mem_union_left _ (mem_sdiff.2 ⟨hi, h⟩)

/-- To be in the core it is enough to satisfy one constraint for each feasible set of losers. -/
theorem inCore_of_losers {p : N → ℝ} (h0 : ∀ i ∈ W, 0 ≤ p i) (hcap : ∀ i ∈ W, p i ≤ b i)
    (h : ∀ L, Feasible S L → Disjoint L W → ∑ i ∈ L, b i ≤ ∑ i ∈ W \ fill S W L, p i) :
    InCore S b W fun i => p i := by
  rw [inCore_iff]
  refine ⟨fun C hC => ?_, fun j => hcap j j.2⟩
  rw [sum_subtype_not_mem p C]
  refine (h (C \ W) (hC.subset sdiff_subset) sdiff_disjoint).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff le_rfl (subset_fill hC))
    fun i hi _ => h0 i (mem_sdiff.1 hi).1

/-- `W` is the only efficient coalition if every nonempty feasible set of losers, filled up with
non-conflicting winners, bids less than `W`. -/
theorem efficient_iff_of (hW : Feasible S W) (hb : ∀ i, 0 < b i)
    (h : ∀ L, Feasible S L → Disjoint L W → L ≠ ∅ → ∑ i ∈ fill S W L, b i < ∑ i ∈ W, b i)
    (T : Finset N) : Efficient S b T ↔ T = W := by
  have key : ∀ T, Feasible S T → T ≠ W → ∑ i ∈ T, b i < ∑ i ∈ W, b i := by
    intro T hT hne
    by_cases hL : T \ W = ∅
    · have hs := Finset.sdiff_eq_empty_iff_subset.1 hL
      obtain ⟨i, hi, hiT⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hs hne)
      exact Finset.sum_lt_sum_of_subset hs hi hiT (hb i) fun j _ _ => (hb j).le
    · refine lt_of_le_of_lt ?_ (h (T \ W) (hT.subset sdiff_subset) sdiff_disjoint hL)
      exact Finset.sum_le_sum_of_subset_of_nonneg (subset_fill hT) fun i _ _ => (hb i).le
  constructor
  · intro hT
    by_contra hne
    exact absurd (hT.2 W hW) (not_le.2 (key T hT.1 hne))
  · rintro rfl
    refine ⟨hW, fun T' hT' => ?_⟩
    by_cases hne : T' = T
    · rw [hne]
    · exact (key T' hT' hne).le

/-- How to compute a Vickrey price: a bound `B` on the coalitions without `j`, and one coalition
that attains it. -/
theorem vickrey_eq_of {j : W} {B : ℝ} (hb : ∀ i, 0 ≤ b i)
    (hle : ∀ L, Feasible S L → Disjoint L W → ∑ i ∈ (fill S W L).erase j, b i ≤ B)
    {T : Finset N} (hT : Feasible S T) (hj : (j : N) ∉ T) (hB : ∑ i ∈ T, b i = B) :
    vickrey S b W j = B - ∑ i ∈ W.erase j, b i := by
  refine (vickrey_isGreatest j).unique ⟨⟨T, hT, hj, by rw [hB]⟩, ?_⟩
  rintro x ⟨T', hT', hj', rfl⟩
  have h1 : ∑ i ∈ T', b i ≤ ∑ i ∈ (fill S W (T' \ W)).erase j, b i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_erase.2 ⟨fun e => hj' (e ▸ hi), subset_fill hT' hi⟩) fun i _ _ => hb i
  linarith [hle (T' \ W) (hT'.subset sdiff_subset) sdiff_disjoint]

/-- Pythagoras: if `(p - r) · (q - p) ≥ 0` then `p` is at least as close to `r` as `q`. -/
theorem dist_le_of_inner {r p q : W → ℝ} (h : 0 ≤ ∑ j, (p j - r j) * (q j - p j)) :
    ∑ j, (p j - r j) ^ 2 ≤ ∑ j, (q j - r j) ^ 2 := by
  have h1 : ∑ j, (q j - r j) ^ 2 = ∑ j, (p j - r j) ^ 2 + ∑ j, (q j - p j) ^ 2
      + 2 * ∑ j, (p j - r j) * (q j - p j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have h2 : 0 ≤ ∑ j, (q j - p j) ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  linarith

end CoreAuction
