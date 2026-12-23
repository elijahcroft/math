import CoreAuction.Certificate

/-!
# A counterexample with six winners and four losers (quadratic rule)

Six items `0..5` and ten buyers `0..9`.

* Buyer `j ≤ 5` wants the single item `j`. Buyer `0` bids `t`, buyers `1..5` bid `10`.
* Buyer `6` wants `{0,1,2,3}` and bids `30`, buyer `7` wants `{0,4,5}` and bids `13`,
  buyer `8` wants `{0,4}` and bids `10`, buyer `9` wants `{0,5}` and bids `10`.

For `9 ≤ t ≤ 10` the winners are the buyers `0..5` and buyer `0` pays `(12 t - 21) / 11`.
-/

open Finset

namespace CoreAuction.Six

def S : Fin 10 → Finset (Fin 6) :=
  ![{0}, {1}, {2}, {3}, {4}, {5}, {0, 1, 2, 3}, {0, 4, 5}, {0, 4}, {0, 5}]

def bids (t : ℝ) : Fin 10 → ℝ := ![t, 10, 10, 10, 10, 10, 30, 13, 10, 10]

def W : Finset (Fin 10) := {0, 1, 2, 3, 4, 5}

def buyer0 : W := ⟨0, by decide⟩

/-- The bids other than that of buyer `0`, as natural numbers. -/
def c : Fin 10 → ℕ := ![0, 10, 10, 10, 10, 10, 30, 13, 10, 10]

/-- The feasible sets of losers. -/
def losers : Finset (Finset (Fin 10)) := {∅, {6}, {7}, {8}, {9}}

theorem loser_sets {L : Finset (Fin 10)} (hL : Feasible S L) (hd : Disjoint L W) : L ∈ losers := by
  have key : ∀ L ∈ (univ \ W).powerset, Feasible S L → L ∈ losers := by decide +kernel
  exact key L (mem_powerset.2 fun i hi =>
    mem_sdiff.2 ⟨mem_univ _, Finset.disjoint_left.1 hd hi⟩) hL

theorem bids_eq (t : ℝ) (i : Fin 10) : bids t i = (c i : ℝ) + if i = 0 then t else 0 := by
  fin_cases i <;> simp [bids, c]

theorem bids_pos {t : ℝ} (ht : 0 < t) (i : Fin 10) : 0 < bids t i := by
  fin_cases i <;> simp [bids, ht]

theorem sum_bids (t : ℝ) (T : Finset (Fin 10)) :
    ∑ i ∈ T, bids t i = ((∑ i ∈ T, c i : ℕ) : ℝ) + if (0 : Fin 10) ∈ T then t else 0 := by
  simp only [bids_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Nat.cast_sum]

theorem update_bids (t x : ℝ) : Function.update (bids t) (buyer0 : Fin 10) x = bids x := by
  funext i
  fin_cases i <;> simp [bids, buyer0, Function.update]

theorem efficient_iff {t : ℝ} (ht : 0 < t) (T : Finset (Fin 10)) :
    Efficient S (bids t) T ↔ T = W := by
  refine efficient_iff_of (by decide +kernel) (bids_pos ht) (fun L hL hd hne => ?_) T
  have key : ∀ L ∈ losers, L ≠ ∅ → 0 ∉ fill S W L ∧ ∑ i ∈ fill S W L, c i ≤ 50 := by
    decide +kernel
  obtain ⟨h1, h2⟩ := key L (loser_sets hL hd) hne
  have h3 : ∑ i ∈ W, c i = 50 ∧ 0 ∈ W := by decide +kernel
  rw [sum_bids, sum_bids, ite_eq_right h1, ite_eq_left h3.2, h3.1]
  have h4 : ((∑ i ∈ fill S W L, c i : ℕ) : ℝ) ≤ (50 : ℕ) := by exact_mod_cast h2
  linarith

theorem vickrey_eq {t : ℝ} (h0 : 0 < t) (h10 : t ≤ 10) (j : W) :
    vickrey S (bids t) W j = if (j : Fin 10) = 0 then 0 else 10 - t := by
  have key : ∀ j ∈ W, ∃ T ∈ ({W.erase 0, fill S W {6}, fill S W {8}, fill S W {9}} :
      Finset (Finset (Fin 10))), Feasible S T ∧ j ∉ T ∧ 0 ∉ T ∧ ∑ i ∈ T, c i = 50 := by
    decide +kernel
  obtain ⟨T, -, h1, h2, h3, h4⟩ := key j j.2
  rw [vickrey_eq_of (B := 50) (fun i => (bids_pos h0 i).le) (fun L hL hd => ?_) h1 h2
    (by rw [sum_bids, h4, ite_eq_right h3]; norm_num)]
  · have h5 : ∀ j ∈ W, (j = 0 → ∑ i ∈ W.erase j, c i = 50 ∧ 0 ∉ W.erase j) ∧
        (j ≠ 0 → ∑ i ∈ W.erase j, c i = 40 ∧ 0 ∈ W.erase j) := by decide +kernel
    rw [sum_bids]
    split_ifs with h6 h7 h7
    · exact absurd h6 ((h5 j j.2).1 h7).2
    · rw [((h5 j j.2).2 h7).1]; push_cast; ring
    · rw [((h5 j j.2).1 h7).1]; norm_num
    · exact absurd ((h5 j j.2).2 h7).2 h6
  · have h5 : ∀ L ∈ losers, ∀ j ∈ W, ∑ i ∈ (fill S W L).erase j, c i +
        (if 0 ∈ (fill S W L).erase j then 10 else 0) ≤ 50 := by decide +kernel
    have h6 := h5 L (loser_sets hL hd) j j.2
    rw [sum_bids]
    split_ifs at h6 ⊢ <;>
    · have h7 := (Nat.cast_le (α := ℝ)).2 h6
      push_cast at h7 ⊢
      linarith

/-- The claimed prices. -/
noncomputable def price (t : ℝ) : Fin 10 → ℝ :=
  ![(12 * t - 21) / 11, (117 - 4 * t) / 11, (117 - 4 * t) / 11, (117 - 4 * t) / 11,
    (82 - 6 * t) / 11, (82 - 6 * t) / 11, 0, 0, 0, 0]

theorem price_inCore {t : ℝ} (h9 : 9 ≤ t) (h10 : t ≤ 10) :
    InCore S (bids t) W (fun i => price t i) := by
  have hnn : ∀ i, 0 ≤ price t i := by
    intro i; fin_cases i <;> simp [price] <;> linarith
  refine inCore_of_losers (fun i _ => hnn i) (fun i hi => ?_) fun L hL hd => ?_
  · revert hi
    fin_cases i <;> simp [price, bids, W] <;> linarith
  · have h := loser_sets hL hd
    simp only [losers, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · rw [sum_empty]; exact sum_nonneg fun i _ => hnn i
    · rw [show W \ fill S W {6} = {0, 1, 2, 3} by decide +kernel]
      simp [price, bids]; linarith
    · rw [show W \ fill S W {7} = {0, 4, 5} by decide +kernel]
      simp [price, bids]; linarith
    · rw [show W \ fill S W {8} = {0, 4} by decide +kernel]
      simp [price, bids]; linarith
    · rw [show W \ fill S W {9} = {0, 5} by decide +kernel]
      simp [price, bids]; linarith

/-- The two constraints that decide the payment. -/
theorem core_constraints {t : ℝ} {q : Fin 10 → ℝ} (hq : InCore S (bids t) W fun i => q i) :
    30 ≤ q 0 + q 1 + q 2 + q 3 ∧ 13 ≤ q 0 + q 4 + q 5 := by
  have h := (inCore_iff.1 hq).1
  constructor
  · have h1 := h (fill S W {6}) (by decide +kernel)
    rw [sum_subtype_not_mem q, show fill S W {6} \ W = {6} by decide +kernel,
      show W \ fill S W {6} = {0, 1, 2, 3} by decide +kernel] at h1
    simp [bids] at h1
    linarith
  · have h1 := h (fill S W {7}) (by decide +kernel)
    rw [sum_subtype_not_mem q, show fill S W {7} \ W = {7} by decide +kernel,
      show W \ fill S W {7} = {0, 4, 5} by decide +kernel] at h1
    simp [bids] at h1
    linarith

theorem price_isClosest {t : ℝ} (h9 : 9 ≤ t) (h10 : t ≤ 10) :
    IsClosestCorePoint S (bids t) W (vickrey S (bids t) W) (fun i => price t i) := by
  refine ⟨price_inCore h9 h10, fun q hq => dist_le_of_inner ?_⟩
  obtain ⟨q, rfl⟩ := exists_ext q
  obtain ⟨h1, h2⟩ := core_constraints hq
  simp only [vickrey_eq (by linarith : 0 < t) h10]
  rw [Finset.sum_coe_sort W fun i =>
    (price t i - if i = 0 then 0 else 10 - t) * (q i - price t i)]
  simp [W, price]
  have hl1 : 0 ≤ (7 * t + 7) / 11 := by linarith
  have hl2 : 0 ≤ (5 * t - 28) / 11 := by linarith
  nlinarith [mul_nonneg hl1 (sub_nonneg.2 h1), mul_nonneg hl2 (sub_nonneg.2 h2)]

/-- The payment of buyer `0` for every bid `t` between `9` and `10`. -/
theorem payment_buyer0 {t : ℝ} (h9 : 9 ≤ t) (h10 : t ≤ 10) :
    payment S (bids t) W buyer0 = (12 * t - 21) / 11 := by
  rw [payment_unique (price_isClosest h9 h10)]; rfl

end CoreAuction.Six
