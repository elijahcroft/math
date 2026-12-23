import CoreAuction.General

/-!
# The counterexample

Seven items `0..6` and fifteen buyers `0..14`.

* Buyer `j ≤ 6` wants the single item `j`. Buyer `0` bids `t`, buyers `1..6` bid `4`.
* Buyers `7..12` want `{0,1}, {0,2}, ..., {0,6}` and bid `4`.
* Buyer `13` wants `{0,1,2,3}` and buyer `14` wants `{0,4,5,6}`; they bid `8`.

For `3 ≤ t ≤ 4` the winners are the buyers `0..6` and the payment of buyer `0` is `(6 t - 8) / 5`.
-/

open Finset

namespace CoreAuction.Example

/-- The bundles. -/
def S : Fin 15 → Finset (Fin 7) :=
  ![{0}, {1}, {2}, {3}, {4}, {5}, {6},
    {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6}, {0, 1, 2, 3}, {0, 4, 5, 6}]

/-- The bids; buyer `0` bids `t`. -/
def bids (t : ℝ) : Fin 15 → ℝ := ![t, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8]

/-- The winners. -/
def W : Finset (Fin 15) := {0, 1, 2, 3, 4, 5, 6}

/-- Buyer `0` as a member of the winning coalition. -/
def buyer0 : W := ⟨0, by decide⟩

/-- The bids other than that of buyer `0`, as natural numbers. -/
def c : Fin 15 → ℕ := ![0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8]

/-- A loser `k` together with all single-item buyers who do not conflict with him. -/
def near (k : Fin 15) : Finset (Fin 15) := insert k (W.filter fun i => Disjoint (S i) (S k))

theorem bids_eq (t : ℝ) (i : Fin 15) : bids t i = (c i : ℝ) + if i = 0 then t else 0 := by
  fin_cases i <;> simp [bids, c]

theorem bids_pos {t : ℝ} (ht : 0 < t) (i : Fin 15) : 0 < bids t i := by
  fin_cases i <;> simp [bids, ht]

theorem sum_bids (t : ℝ) (T : Finset (Fin 15)) :
    ∑ i ∈ T, bids t i = ((∑ i ∈ T, c i : ℕ) : ℝ) + if (0 : Fin 15) ∈ T then t else 0 := by
  simp only [bids_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Nat.cast_sum]

theorem update_bids (t x : ℝ) : Function.update (bids t) (buyer0 : Fin 15) x = bids x := by
  funext i
  fin_cases i <;> simp [bids, buyer0, Function.update]

theorem near_facts : ∀ k, k ∉ W → Feasible S (near k) ∧ 0 ∉ near k ∧ ∑ i ∈ near k, c i ≤ 24 ∧
    near k \ W = {k} ∧ (0 : Fin 15) ∈ W \ near k ∧
    (((W \ near k).erase 0).card = 1 ∧ c k = 4 ∨ ((W \ near k).erase 0).card = 3 ∧ c k = 8) := by
  decide +kernel

/-- Every feasible coalition consists of winners only, or it is a loser `k` with some of the
single-item buyers who do not conflict with him. -/
theorem feasible_cases {T : Finset (Fin 15)} (hT : Feasible S T) :
    T ⊆ W ∨ ∃ k, k ∉ W ∧ k ∈ T ∧ T ⊆ near k := by
  by_cases h : T ⊆ W
  · exact Or.inl h
  · obtain ⟨k, hk, hkW⟩ := Finset.not_subset.1 h
    refine Or.inr ⟨k, hkW, hk, fun i hi => ?_⟩
    have key : ∀ k, k ∉ W → ∀ i, i = k ∨ Disjoint (S i) (S k) → i ∈ near k := by decide +kernel
    refine key k hkW i ?_
    by_cases hik : i = k
    · exact Or.inl hik
    · exact Or.inr (hT i hi k hk hik)

theorem sum_W (t : ℝ) : ∑ i ∈ W, bids t i = 24 + t := by
  have h1 : ∑ i ∈ W, c i = 24 := by decide +kernel
  have h2 : (0 : Fin 15) ∈ W := by decide
  rw [sum_bids, h1, ite_eq_left h2]; norm_num

theorem sum_near_le (t : ℝ) {k : Fin 15} (hk : k ∉ W) {T : Finset (Fin 15)} (hT : T ⊆ near k) :
    ∑ i ∈ T, bids t i ≤ 24 := by
  obtain ⟨-, h0, h1, -⟩ := near_facts k hk
  rw [sum_bids, ite_eq_right fun h => h0 (hT h), add_zero]
  exact_mod_cast (Finset.sum_le_sum_of_subset hT).trans h1

theorem efficient {t : ℝ} (ht : 0 ≤ t) : Efficient S (bids t) W := by
  refine ⟨by decide +kernel, fun T hT => ?_⟩
  rcases feasible_cases hT with h | ⟨k, hk, -, h⟩
  · refine Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => ?_
    rw [bids_eq]; split_ifs <;> positivity
  · rw [sum_W]; linarith [sum_near_le t hk h]

/-- `W` is the only efficient coalition. -/
theorem efficient_unique {t : ℝ} (ht : 0 < t) {T : Finset (Fin 15)}
    (hT : Efficient S (bids t) T) : T = W := by
  have h1 := hT.2 W (efficient ht.le).1
  rcases feasible_cases hT.1 with h | ⟨k, hk, -, h⟩
  · by_contra hne
    obtain ⟨i, hi, hiT⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne h hne)
    have := Finset.sum_lt_sum_of_subset h hi hiT (bids_pos ht i) fun j _ _ => (bids_pos ht j).le
    linarith
  · rw [sum_W] at h1; linarith [sum_near_le t hk h]

/-- The Vickrey prices: `0` for buyer `0` and `4 - t` for the other winners. -/
theorem vickrey_eq {t : ℝ} (h0 : 0 ≤ t) (h4 : t ≤ 4) (j : W) :
    vickrey S (bids t) W j = if (j : Fin 15) = 0 then 0 else 4 - t := by
  have hsub : ∀ {T : Finset (Fin 15)}, Feasible S T → (j : Fin 15) ∉ T → T ⊆ W →
      ∑ i ∈ T, bids t i ≤ ∑ i ∈ W.erase j, bids t i := fun _ hj h =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_erase.2 ⟨fun e => hj (e ▸ hi), h hi⟩) fun i _ _ => by
        rw [bids_eq]; split_ifs <;> positivity
  have herase : ∑ i ∈ W.erase j, bids t i = if (j : Fin 15) = 0 then 24 else 20 + t := by
    have h1 := Finset.add_sum_erase W (bids t) j.2
    have h2 : ∀ j ∈ W, j ≠ 0 → c j = 4 := by decide +kernel
    rw [sum_W, bids_eq] at h1
    split_ifs at h1 ⊢ with hj
    · rw [hj] at h1; simp [c] at h1; rw [hj]; linarith
    · rw [h2 j j.2 hj] at h1; push_cast at h1; linarith
  have hsup : (feasibleWithout S (j : Fin 15)).sup' (feasibleWithout_nonempty S j)
      (fun T => ∑ i ∈ T, bids t i) = 24 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun T hT => ?_
      simp only [feasibleWithout, mem_filter, mem_univ, true_and] at hT
      rcases feasible_cases hT.1 with h | ⟨k, hk, -, h⟩
      · have := hsub hT.1 hT.2 h
        rw [herase] at this
        split_ifs at this <;> linarith
      · exact sum_near_le t hk h
    · have key : ∀ j ∈ W, ∃ T, Feasible S T ∧ j ∉ T ∧ 0 ∉ T ∧ ∑ i ∈ T, c i = 24 := by
        intro j hj
        by_cases h0 : j = 0
        · subst h0; exact ⟨W.erase 0, by decide +kernel⟩
        · have : ∀ j ∈ W, j ≠ 0 → Feasible S (near (j + 6)) ∧ j ∉ near (j + 6) ∧
              0 ∉ near (j + 6) ∧ ∑ i ∈ near (j + 6), c i = 24 := by decide +kernel
          exact ⟨_, this j hj h0⟩
      obtain ⟨T, h1, h2, h3, h4'⟩ := key j j.2
      have h5 := Finset.le_sup' (fun T => ∑ i ∈ T, bids t i)
        (show T ∈ feasibleWithout S (j : Fin 15) by simp [feasibleWithout, h1, h2])
      rw [sum_bids, h4', ite_eq_right h3, add_zero] at h5
      exact_mod_cast h5
  unfold vickrey
  rw [hsup, herase]
  split_ifs <;> ring

/-- The claimed prices, on all buyers. -/
noncomputable def price (t : ℝ) (i : Fin 15) : ℝ :=
  if i = 0 then (6 * t - 8) / 5 else (16 - 2 * t) / 5

theorem sum_winners_not_mem (f : Fin 15 → ℝ) (C : Finset (Fin 15)) :
    ∑ i ∈ univ.filter (fun i : W => (i : Fin 15) ∉ C), f i = ∑ i ∈ W \ C, f i := by
  rw [Finset.sum_filter, Finset.sdiff_eq_filter, Finset.sum_filter]
  exact Finset.sum_coe_sort W fun i => if i ∉ C then f i else 0

theorem price_inCore {t : ℝ} (h3 : 3 ≤ t) (h4 : t ≤ 4) :
    InCore S (bids t) W (fun i => price t i) := by
  have hnn : ∀ i, 0 ≤ price t i := fun i => by unfold price; split_ifs <;> linarith
  rw [inCore_iff]
  refine ⟨fun C hC => ?_, fun j => ?_⟩
  · rw [sum_winners_not_mem (price t) C]
    rcases feasible_cases hC with h | ⟨k, hk, -, h⟩
    · rw [Finset.sdiff_eq_empty_iff_subset.2 h, sum_empty]
      exact Finset.sum_nonneg fun i _ => hnn i
    · obtain ⟨-, -, -, h1, h2, h5⟩ := near_facts k hk
      have hk0 : k ≠ 0 := fun e => hk (e ▸ by decide)
      have h6 : ∑ i ∈ C \ W, bids t i ≤ c k := by
        have : ∑ i ∈ C \ W, bids t i ≤ ∑ i ∈ near k \ W, bids t i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff h le_rfl)
            fun i _ _ => (bids_pos (by linarith) i).le
        rwa [h1, sum_singleton, bids_eq, ite_eq_right hk0, add_zero] at this
      have h7 : ∑ i ∈ W \ near k, price t i ≤ ∑ i ∈ W \ C, price t i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff le_rfl h)
          fun i _ _ => hnn i
      have h8 : ∑ i ∈ (W \ near k).erase 0, price t i
          = ((W \ near k).erase 0).card * ((16 - 2 * t) / 5) := by
        rw [← nsmul_eq_mul]
        refine Finset.sum_eq_card_nsmul fun i hi => ?_
        simp [price, (Finset.mem_erase.1 hi).1]
      rw [← Finset.add_sum_erase _ _ h2, h8] at h7
      refine h6.trans (le_trans ?_ h7)
      simp only [price, ite_true]
      rcases h5 with ⟨h5, h5'⟩ | ⟨h5, h5'⟩ <;> rw [h5, h5'] <;> push_cast <;> linarith
  · have h1 : ∀ j ∈ W, j ≠ 0 → c j = 4 := by decide +kernel
    rw [bids_eq]
    unfold price
    split_ifs with h
    · rw [h]; simp [c]; linarith
    · rw [h1 j j.2 h]; push_cast; linarith

/-- The two constraints that decide the payment. -/
theorem core_constraints {t : ℝ} {q : Fin 15 → ℝ} (hq : InCore S (bids t) W fun i => q i) :
    8 ≤ q 0 + q 1 + q 2 + q 3 ∧ 8 ≤ q 0 + q 4 + q 5 + q 6 := by
  have h := (inCore_iff.1 hq).1
  constructor
  · have h1 := h (near 13) (by decide +kernel)
    have h2 : near 13 \ W = {13} := by decide +kernel
    have h3 : W \ near 13 = {0, 1, 2, 3} := by decide +kernel
    rw [sum_winners_not_mem q, h2, h3] at h1
    simp [bids] at h1
    linarith
  · have h1 := h (near 14) (by decide +kernel)
    have h2 : near 14 \ W = {14} := by decide +kernel
    have h3 : W \ near 14 = {0, 4, 5, 6} := by decide +kernel
    rw [sum_winners_not_mem q, h2, h3] at h1
    simp [bids] at h1
    linarith

theorem price_isClosest {t : ℝ} (h3 : 3 ≤ t) (h4 : t ≤ 4) :
    IsClosestCorePoint S (bids t) W (vickrey S (bids t) W) (fun i => price t i) := by
  refine ⟨price_inCore h3 h4, fun q hq => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q' : Fin 15 → ℝ, q = fun i : W => q' i :=
    ⟨fun i => if h : i ∈ W then q ⟨i, h⟩ else 0, by funext i; simp⟩
  obtain ⟨h1, h2⟩ := core_constraints hq
  simp only [vickrey_eq (by linarith : 0 ≤ t) h4]
  rw [Finset.sum_coe_sort W fun i => (price t i - if i = 0 then 0 else 4 - t) ^ 2,
    Finset.sum_coe_sort W fun i => (q i - if i = 0 then 0 else 4 - t) ^ 2]
  have hsum : ∀ f : Fin 15 → ℝ, ∑ i ∈ W, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
    intro f
    simp [W, add_assoc]
  rw [hsum, hsum]
  have e : ∀ i : Fin 15, price t i = if i = 0 then (6 * t - 8) / 5 else (16 - 2 * t) / 5 :=
    fun _ => rfl
  simp only [e]
  norm_num
  have hl : 0 ≤ (3 * t - 4) / 5 := by linarith
  nlinarith [mul_nonneg hl (sub_nonneg.2 h1), mul_nonneg hl (sub_nonneg.2 h2),
    sq_nonneg (q 0 - (6 * t - 8) / 5), sq_nonneg (q 1 - (16 - 2 * t) / 5),
    sq_nonneg (q 2 - (16 - 2 * t) / 5), sq_nonneg (q 3 - (16 - 2 * t) / 5),
    sq_nonneg (q 4 - (16 - 2 * t) / 5), sq_nonneg (q 5 - (16 - 2 * t) / 5),
    sq_nonneg (q 6 - (16 - 2 * t) / 5)]

/-- The payments of all winners, for every bid `t` of buyer `0` between `3` and `4`. -/
theorem payment_eq {t : ℝ} (h3 : 3 ≤ t) (h4 : t ≤ 4) (j : W) :
    payment S (bids t) W j = if (j : Fin 15) = 0 then (6 * t - 8) / 5 else (16 - 2 * t) / 5 := by
  rw [payment_unique (price_isClosest h3 h4)]; rfl

theorem payment_buyer0 {t : ℝ} (h3 : 3 ≤ t) (h4 : t ≤ 4) :
    payment S (bids t) W buyer0 = (6 * t - 8) / 5 := by
  rw [payment_eq h3 h4]; rfl

end CoreAuction.Example
