import CoreAuction.MinRevenue

/-!
# An example with ten winners and six losers (minimum-revenue variant)

Ten items `0..9` and sixteen buyers `0..15`.

* Buyer `j ≤ 9` wants the single item `j`. Buyer `0` bids `t`, buyers `1..9` bid `4`.
* The buyers `10..15` want `{0,1,2,3,4}`, `{0,3,4,5,6}`, `{0,1,2,5,6}`, `{5,6,7,8,9}`, `{1,2,7,8,9}`,
  `{3,4,7,8,9}` and bid `16` each.

For `3 ≤ t ≤ 4` the winners are the buyers `0..9` and buyer `0` pays `(36 t - 32) / 35`.
-/

open Finset

namespace CoreAuction.Ten

def S : Fin 16 → Finset (Fin 10) :=
  ![{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {9}, {0, 1, 2, 3, 4}, {0, 3, 4, 5, 6},
    {0, 1, 2, 5, 6}, {5, 6, 7, 8, 9}, {1, 2, 7, 8, 9}, {3, 4, 7, 8, 9}]

def bids (t : ℝ) : Fin 16 → ℝ := ![t, 4, 4, 4, 4, 4, 4, 4, 4, 4, 16, 16, 16, 16, 16, 16]

def W : Finset (Fin 16) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}

def buyer0 : W := ⟨0, by decide⟩

/-- The bids other than that of buyer `0`, as natural numbers. -/
def c : Fin 16 → ℕ := ![0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 16, 16, 16, 16, 16, 16]

/-- The only loser who does not conflict with a given loser. -/
def partner : Fin 16 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 10, 11, 12]

/-- A loser with all winners who do not conflict with him (`fill_single`). -/
def F : Fin 16 → Finset (Fin 16) :=
  ![∅, ∅, ∅, ∅, ∅, ∅, ∅, ∅, ∅, ∅, {10, 5, 6, 7, 8, 9}, {11, 1, 2, 7, 8, 9}, {12, 3, 4, 7, 8, 9},
    {13, 0, 1, 2, 3, 4}, {14, 0, 3, 4, 5, 6}, {15, 0, 1, 2, 5, 6}]

theorem fill_single : ∀ k, k ∉ W → fill S W {k} = F k := by
  intro k hk
  fin_cases k <;> first | exact absurd (by decide) hk | decide +kernel

/-- Two compatible losers conflict with every winner. -/
theorem fill_pair : ∀ k, k ∉ W → fill S W {k, partner k} = {k, partner k} := by
  intro k hk
  fin_cases k <;> first | exact absurd (by decide) hk | decide +kernel

theorem partner_eq : ∀ k, k ∉ W → ∀ i, i ∉ W → i ≠ k → Disjoint (S i) (S k) → i = partner k := by
  intro k hk
  fin_cases k <;> first | exact absurd (by decide) hk | decide +kernel

/-- The losers in a feasible coalition: nobody, one loser, or a loser and his partner. -/
theorem loser_cases {L : Finset (Fin 16)} (hL : Feasible S L) (hd : Disjoint L W) :
    L = ∅ ∨ ∃ k, k ∉ W ∧ (fill S W L = F k ∨ fill S W L = {k, partner k}) := by
  rcases L.eq_empty_or_nonempty with h | ⟨k, hk⟩
  · exact Or.inl h
  · have hkW : k ∉ W := Finset.disjoint_left.1 hd hk
    refine Or.inr ⟨k, hkW, ?_⟩
    have hsub : ∀ i ∈ L, i = k ∨ i = partner k := fun i hi => by
      by_cases hik : i = k
      · exact Or.inl hik
      · exact Or.inr (partner_eq k hkW i (Finset.disjoint_left.1 hd hi) hik (hL i hi k hk hik))
    by_cases hp : partner k ∈ L
    · right
      rw [← fill_pair k hkW]
      congr 1
      ext i
      rw [mem_insert, mem_singleton]
      exact ⟨hsub i, by rintro (rfl | rfl) <;> assumption⟩
    · left
      rw [← fill_single k hkW]
      congr 1
      ext i
      rw [mem_singleton]
      exact ⟨fun hi => (hsub i hi).resolve_right fun e => hp (e ▸ hi), by rintro rfl; exact hk⟩

theorem bids_eq (t : ℝ) (i : Fin 16) : bids t i = (c i : ℝ) + if i = 0 then t else 0 := by
  fin_cases i <;> simp [bids, c]

theorem bids_pos {t : ℝ} (ht : 0 < t) (i : Fin 16) : 0 < bids t i := by
  fin_cases i <;> simp [bids, ht]

theorem sum_bids (t : ℝ) (T : Finset (Fin 16)) :
    ∑ i ∈ T, bids t i = ((∑ i ∈ T, c i : ℕ) : ℝ) + if (0 : Fin 16) ∈ T then t else 0 := by
  simp only [bids_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Nat.cast_sum]

theorem update_bids (t x : ℝ) : Function.update (bids t) (buyer0 : Fin 16) x = bids x := by
  funext i
  fin_cases i <;> simp [bids, buyer0, Function.update]

/-- Every coalition with a loser bids at most `36`, and at most `32` besides the bid of buyer `0` if
it contains him. -/
theorem fill_bound {L : Finset (Fin 16)} (hL : Feasible S L) (hd : Disjoint L W) (hne : L ≠ ∅) :
    ∑ i ∈ fill S W L, c i + (if 0 ∈ fill S W L then 4 else 0) ≤ 36 := by
  have h1 : ∀ k, k ∉ W → ∑ i ∈ F k, c i + (if 0 ∈ F k then 4 else 0) ≤ 36 := by decide +kernel
  have h2 : ∀ k, k ∉ W → ∑ i ∈ ({k, partner k} : Finset (Fin 16)), c i +
      (if 0 ∈ ({k, partner k} : Finset (Fin 16)) then 4 else 0) ≤ 36 := by decide +kernel
  rcases loser_cases hL hd with h | ⟨k, hk, h | h⟩
  · exact absurd h hne
  · rw [h]; exact h1 k hk
  · rw [h]; exact h2 k hk

theorem efficient_iff {t : ℝ} (ht : 0 < t) (T : Finset (Fin 16)) :
    Efficient S (bids t) T ↔ T = W := by
  refine efficient_iff_of (by decide +kernel) (bids_pos ht) (fun L hL hd hne => ?_) T
  have h1 := fill_bound hL hd hne
  have h3 : ∑ i ∈ W, c i = 36 ∧ 0 ∈ W := by decide +kernel
  rw [sum_bids, sum_bids, ite_eq_left h3.2, h3.1]
  split_ifs at h1 ⊢ <;>
  · have h4 := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h4 ⊢
    linarith

theorem fill_empty : fill S W ∅ = W := by decide +kernel

/-- Buyers `0`, `7`, `8`, `9`: the best coalition without `j` is `W - j`. -/
theorem vickrey_zero {t : ℝ} (h0 : 0 < t) (j : W)
    (hj : (j : Fin 16) ∈ ({0, 7, 8, 9} : Finset (Fin 16))) : vickrey S (bids t) W j = 0 := by
  have hW : Feasible S W := by decide +kernel
  have h1 : ∀ k, k ∉ W → ∀ j ∈ ({0, 7, 8, 9} : Finset (Fin 16)),
      ∑ i ∈ (F k).erase j, c i ≤ ∑ i ∈ W.erase j, c i ∧ (0 ∈ (F k).erase j → 0 ∈ W.erase j) := by
    decide +kernel
  have h2 : ∀ k, k ∉ W → ∀ j ∈ ({0, 7, 8, 9} : Finset (Fin 16)),
      ∑ i ∈ ({k, partner k} : Finset (Fin 16)).erase j, c i ≤ ∑ i ∈ W.erase j, c i ∧
        (0 ∈ ({k, partner k} : Finset (Fin 16)).erase j → 0 ∈ W.erase j) := by
    decide +kernel
  have hle : ∀ L, Feasible S L → Disjoint L W →
      ∑ i ∈ (fill S W L).erase (j : Fin 16), bids t i ≤ ∑ i ∈ W.erase (j : Fin 16), bids t i := by
    intro L hL hd
    have h3 : ∑ i ∈ (fill S W L).erase (j : Fin 16), c i ≤ ∑ i ∈ W.erase (j : Fin 16), c i ∧
        (0 ∈ (fill S W L).erase (j : Fin 16) → 0 ∈ W.erase (j : Fin 16)) := by
      rcases loser_cases hL hd with h | ⟨k, hk, h | h⟩
      · rw [h, fill_empty]; exact ⟨le_rfl, id⟩
      · rw [h]; exact h1 k hk j hj
      · rw [h]; exact h2 k hk j hj
    have h4 := (Nat.cast_le (α := ℝ)).2 h3.1
    rw [sum_bids, sum_bids]
    split_ifs with h5 h6 h6
    · linarith
    · exact absurd (h3.2 h5) h6
    · linarith
    · linarith
  rw [vickrey_eq_of (fun i => (bids_pos h0 i).le) hle (hW.subset (Finset.erase_subset _ _))
    (Finset.notMem_erase _ _) rfl, sub_self]

/-- Buyers `1` to `6`: the best coalition without `j` contains one of the buyers `10`, `11`, `12`. -/
theorem vickrey_other {t : ℝ} (h0 : 0 < t) (h4 : t ≤ 4) (j : W)
    (hj : (j : Fin 16) ∉ ({0, 7, 8, 9} : Finset (Fin 16))) :
    vickrey S (bids t) W j = 4 - t := by
  have key : ∀ j ∈ W, j ∉ ({0, 7, 8, 9} : Finset (Fin 16)) →
      ∃ k, k ∉ W ∧ j ∉ F k ∧ 0 ∉ F k ∧ ∑ i ∈ F k, c i = 36 := by decide +kernel
  have hF : ∀ k, k ∉ W → Feasible S (F k) := by
    intro k hk
    fin_cases k <;> first | exact absurd (by decide) hk | decide +kernel
  obtain ⟨k, hk, h2, h3, h4'⟩ := key j j.2 hj
  have h5 : ∀ j ∈ W, j ∉ ({0, 7, 8, 9} : Finset (Fin 16)) →
      ∑ i ∈ W.erase j, c i = 32 ∧ 0 ∈ W.erase j := by decide +kernel
  obtain ⟨h6, h7⟩ := h5 j j.2 hj
  have hle : ∀ L, Feasible S L → Disjoint L W →
      ∑ i ∈ (fill S W L).erase (j : Fin 16), bids t i ≤ 36 := by
    intro L hL hd
    by_cases hne : L = ∅
    · rw [hne, fill_empty, sum_bids, h6, ite_eq_left h7]; push_cast; linarith
    · have h8 := (Nat.cast_le (α := ℝ)).2 (fill_bound hL hd hne)
      have h9 : ∑ i ∈ (fill S W L).erase (j : Fin 16), bids t i ≤ ∑ i ∈ fill S W L, bids t i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun i _ _ => (bids_pos h0 i).le
      refine h9.trans ?_
      rw [sum_bids]
      split_ifs at h8 ⊢ <;> push_cast at h8 ⊢ <;> linarith
  rw [vickrey_eq_of (fun i => (bids_pos h0 i).le) hle (hF k hk) h2
    (by rw [sum_bids, h4', ite_eq_right h3]; norm_num), sum_bids, h6, ite_eq_left h7]
  push_cast; ring

theorem vickrey_eq {t : ℝ} (h0 : 0 < t) (h4 : t ≤ 4) (j : W) :
    vickrey S (bids t) W j = if (j : Fin 16) ∈ ({0, 7, 8, 9} : Finset (Fin 16)) then 0
      else 4 - t := by
  split_ifs with hj
  · exact vickrey_zero h0 j hj
  · exact vickrey_other h0 h4 j hj

/-- The claimed prices. -/
noncomputable def price (t : ℝ) : Fin 16 → ℝ :=
  ![(36 * t - 32) / 35, (148 - 9 * t) / 35, (148 - 9 * t) / 35, (148 - 9 * t) / 35,
    (148 - 9 * t) / 35, (148 - 9 * t) / 35, (148 - 9 * t) / 35, (6 * t + 88) / 35,
    (6 * t + 88) / 35, (6 * t + 88) / 35, 0, 0, 0, 0, 0, 0]

theorem price_inCore {t : ℝ} (h3 : 3 ≤ t) (h4 : t ≤ 4) :
    InCore S (bids t) W (fun i => price t i) := by
  have hnn : ∀ i, 0 ≤ price t i := by
    intro i; fin_cases i <;> simp [price] <;> linarith
  refine inCore_of_losers (fun i _ => hnn i) (fun i hi => ?_) fun L hL hd => ?_
  · revert hi
    fin_cases i <;> simp [price, bids, W] <;> linarith
  · -- one constraint for each loser, and one for each pair of partners
    have hsingle : ∀ k, k ∉ W → bids t k ≤ ∑ i ∈ W \ fill S W {k}, price t i := by
      intro k hk
      rw [fill_single k hk]
      fin_cases k
      all_goals try exact absurd (by decide) hk
      · show bids t 10 ≤ ∑ i ∈ W \ F 10, price t i
        rw [show W \ F 10 = {0, 1, 2, 3, 4} by decide +kernel]; simp [price, bids]; linarith
      · show bids t 11 ≤ ∑ i ∈ W \ F 11, price t i
        rw [show W \ F 11 = {0, 3, 4, 5, 6} by decide +kernel]; simp [price, bids]; linarith
      · show bids t 12 ≤ ∑ i ∈ W \ F 12, price t i
        rw [show W \ F 12 = {0, 1, 2, 5, 6} by decide +kernel]; simp [price, bids]; linarith
      · show bids t 13 ≤ ∑ i ∈ W \ F 13, price t i
        rw [show W \ F 13 = {5, 6, 7, 8, 9} by decide +kernel]; simp [price, bids]; linarith
      · show bids t 14 ≤ ∑ i ∈ W \ F 14, price t i
        rw [show W \ F 14 = {1, 2, 7, 8, 9} by decide +kernel]; simp [price, bids]; linarith
      · show bids t 15 ≤ ∑ i ∈ W \ F 15, price t i
        rw [show W \ F 15 = {3, 4, 7, 8, 9} by decide +kernel]; simp [price, bids]; linarith
    by_cases hne : L = ∅
    · rw [hne, sum_empty]; exact sum_nonneg fun i _ => hnn i
    · obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.1 hne
      have hkW : k ∉ W := Finset.disjoint_left.1 hd hk
      by_cases hs : L = {k}
      · rw [hs, sum_singleton]; exact hsingle k hkW
      · -- `L` is a loser and his partner; the two constraints add up to the total payment
        have hsub : L ⊆ {k, partner k} := fun i hi => by
          rw [mem_insert, mem_singleton]
          by_cases hik : i = k
          · exact Or.inl hik
          · exact Or.inr (partner_eq k hkW i (Finset.disjoint_left.1 hd hi) hik
              (hL i hi k hk hik))
        have hp : partner k ∈ L := by
          by_contra hp
          refine hs (Finset.eq_singleton_iff_unique_mem.2 ⟨hk, fun i hi => ?_⟩)
          have := hsub hi
          rw [mem_insert, mem_singleton] at this
          exact this.resolve_right fun e => hp (e ▸ hi)
        have hLe : L = {k, partner k} := Finset.Subset.antisymm hsub fun i hi => by
          rw [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl <;> assumption
        have h32 : ∀ k, k ∉ W → 0 ∉ ({k, partner k} : Finset (Fin 16)) ∧
            ∑ i ∈ ({k, partner k} : Finset (Fin 16)), c i = 32 ∧
            W \ {k, partner k} = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide +kernel
        obtain ⟨g1, g2, g3⟩ := h32 k hkW
        rw [hLe, fill_pair k hkW, sum_bids, g2, ite_eq_right g1, g3]
        simp [price]; linarith

/-- The constraints of the six losers. -/
theorem core_constraints {t : ℝ} {q : Fin 16 → ℝ} (hq : InCore S (bids t) W fun i => q i) :
    16 ≤ q 0 + q 1 + q 2 + q 3 + q 4 ∧ 16 ≤ q 0 + q 3 + q 4 + q 5 + q 6 ∧
    16 ≤ q 0 + q 1 + q 2 + q 5 + q 6 ∧ 16 ≤ q 5 + q 6 + q 7 + q 8 + q 9 ∧
    16 ≤ q 1 + q 2 + q 7 + q 8 + q 9 ∧ 16 ≤ q 3 + q 4 + q 7 + q 8 + q 9 := by
  have h := (inCore_iff.1 hq).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := h (fill S W {10}) (by decide +kernel)
    rw [sum_subtype_not_mem q, show fill S W {10} \ W = {10} by decide +kernel,
      show W \ fill S W {10} = {0, 1, 2, 3, 4} by decide +kernel] at h1
    simp [bids] at h1; linarith
  · have h1 := h (fill S W {11}) (by decide +kernel)
    rw [sum_subtype_not_mem q, show fill S W {11} \ W = {11} by decide +kernel,
      show W \ fill S W {11} = {0, 3, 4, 5, 6} by decide +kernel] at h1
    simp [bids] at h1; linarith
  · have h1 := h (fill S W {12}) (by decide +kernel)
    rw [sum_subtype_not_mem q, show fill S W {12} \ W = {12} by decide +kernel,
      show W \ fill S W {12} = {0, 1, 2, 5, 6} by decide +kernel] at h1
    simp [bids] at h1; linarith
  · have h1 := h (fill S W {13}) (by decide +kernel)
    rw [sum_subtype_not_mem q, show fill S W {13} \ W = {13} by decide +kernel,
      show W \ fill S W {13} = {5, 6, 7, 8, 9} by decide +kernel] at h1
    simp [bids] at h1; linarith
  · have h1 := h (fill S W {14}) (by decide +kernel)
    rw [sum_subtype_not_mem q, show fill S W {14} \ W = {14} by decide +kernel,
      show W \ fill S W {14} = {1, 2, 7, 8, 9} by decide +kernel] at h1
    simp [bids] at h1; linarith
  · have h1 := h (fill S W {15}) (by decide +kernel)
    rw [sum_subtype_not_mem q, show fill S W {15} \ W = {15} by decide +kernel,
      show W \ fill S W {15} = {3, 4, 7, 8, 9} by decide +kernel] at h1
    simp [bids] at h1; linarith

theorem sum_winners (f : Fin 16 → ℝ) :
    ∑ i : W, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Finset.sum_coe_sort W f]
  simp [W, add_assoc]

theorem price_total (t : ℝ) : ∑ i : W, price t i = 32 := by
  rw [sum_winners]; simp [price]; ring

theorem price_isClosest {t : ℝ} (h3 : 3 ≤ t) (h4 : t ≤ 4) :
    IsClosestMinRevenue S (bids t) W (vickrey S (bids t) W) (fun i => price t i) := by
  have hmin : IsMinRevenue S (bids t) W fun i => price t i := by
    refine ⟨price_inCore h3 h4, fun q hq => ?_⟩
    obtain ⟨q, rfl⟩ := exists_ext q
    obtain ⟨h1, -, -, h2, -, -⟩ := core_constraints hq
    rw [price_total, sum_winners]
    linarith
  refine ⟨hmin, fun q hq => dist_le_of_inner ?_⟩
  obtain ⟨q, rfl⟩ := exists_ext q
  have ht := hq.2 _ hmin.1
  rw [price_total, sum_winners] at ht
  obtain ⟨a1, a2, a3, c1, c2, c3⟩ := core_constraints hq.1
  -- a core vector with total `32` satisfies all six constraints with equality
  have e1 : q 0 + q 1 + q 2 + q 3 + q 4 = 16 := by linarith
  have e2 : q 0 + q 3 + q 4 + q 5 + q 6 = 16 := by linarith
  have e3 : q 0 + q 1 + q 2 + q 5 + q 6 = 16 := by linarith
  have e4 : q 5 + q 6 + q 7 + q 8 + q 9 = 16 := by linarith
  have e5 : q 1 + q 2 + q 7 + q 8 + q 9 = 16 := by linarith
  have e6 : q 3 + q 4 + q 7 + q 8 + q 9 = 16 := by linarith
  simp only [vickrey_eq (by linarith : 0 < t) h4]
  rw [sum_winners fun i => (price t i - if i ∈ ({0, 7, 8, 9} : Finset (Fin 16)) then 0
    else 4 - t) * (q i - price t i)]
  simp [price]
  refine le_of_eq ?_
  linear_combination (-(36 * t - 32) / 105) * (e1 + e2 + e3) - (6 * t + 88) / 105 * (e4 + e5 + e6)

/-- The payment of buyer `0` under the variant, for every bid `t` between `3` and `4`. -/
theorem minRevPayment_buyer0 {t : ℝ} (h3 : 3 ≤ t) (h4 : t ≤ 4) :
    minRevPayment S (bids t) W buyer0 = (36 * t - 32) / 35 := by
  rw [minRevPayment_unique (price_isClosest h3 h4)]; rfl

end CoreAuction.Ten
