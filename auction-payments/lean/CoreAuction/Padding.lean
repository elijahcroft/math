import CoreAuction.MinRevenue

/-!
# Adding winners whom nobody contests

Given an auction, add a finite set `K` of new buyers. Each of them wants one new item that nobody
else wants, and bids `c k ≥ 0`. All of them win, their prices are `0`, and the payments of the old
winners do not change, under both rules.
-/

open Finset

set_option linter.unusedSectionVars false

namespace CoreAuction

variable {M N K : Type} [DecidableEq M] [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]

/-- The bundles after padding. -/
def padS (S : N → Finset M) : N ⊕ K → Finset (M ⊕ K) :=
  Sum.elim (fun i => (S i).map Function.Embedding.inl) (fun k => {Sum.inr k})

/-- The bids after padding. -/
def padB (b : N → ℝ) (c : K → ℝ) : N ⊕ K → ℝ := Sum.elim b c

/-- The winners after padding. -/
def padW (W : Finset N) : Finset (N ⊕ K) := W.disjSum univ

/-- An old winner as a winner after padding. -/
def padOld {W : Finset N} (j : W) : (padW W : Finset (N ⊕ K)) :=
  ⟨Sum.inl j, by simp [padW, j.2]⟩

variable {S : N → Finset M} {b : N → ℝ} {W : Finset N} {c : K → ℝ}

theorem card_padW : (padW W : Finset (N ⊕ K)).card = W.card + Fintype.card K := by
  rw [padW, Finset.card_disjSum, Finset.card_univ]

theorem update_padB (j : N) (x : ℝ) :
    Function.update (padB b c) (Sum.inl j) x = padB (Function.update b j x) c :=
  Sum.update_elim_inl

theorem feasible_pad {T : Finset (N ⊕ K)} :
    Feasible (padS S) T ↔ Feasible S T.toLeft := by
  constructor
  · intro h i hi j hj hij
    have := h (Sum.inl i) (by simpa using hi) (Sum.inl j) (by simpa using hj) (by simpa using hij)
    simpa [padS] using this
  · rintro h (i | i) hi (j | j) hj hij
    · have := h i (by simpa using hi) j (by simpa using hj) (by simpa using hij)
      simpa [padS] using this
    · simp [padS]
    · simp [padS]
    · have : i ≠ j := by simpa using hij
      simp [padS, this]

theorem sum_padB (T : Finset (N ⊕ K)) :
    ∑ i ∈ T, padB b c i = ∑ i ∈ T.toLeft, b i + ∑ k ∈ T.toRight, c k := by
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]; rfl

theorem toLeft_padW : (padW W : Finset (N ⊕ K)).toLeft = W := by simp [padW]
theorem toRight_padW : (padW W : Finset (N ⊕ K)).toRight = univ := by simp [padW]

theorem sum_le_univ (hc : ∀ k, 0 ≤ c k) (s : Finset K) : ∑ k ∈ s, c k ≤ ∑ k, c k :=
  Finset.sum_le_sum_of_subset_of_nonneg (subset_univ s) fun k _ _ => hc k

theorem efficient_pad (hW : Efficient S b W) (hc : ∀ k, 0 ≤ c k) :
    Efficient (padS S) (padB b c) (padW W) := by
  refine ⟨feasible_pad.2 (by rw [toLeft_padW]; exact hW.1), fun T hT => ?_⟩
  rw [sum_padB, sum_padB, toLeft_padW, toRight_padW]
  exact add_le_add (hW.2 _ (feasible_pad.1 hT)) (sum_le_univ hc _)

theorem efficient_pad_iff (hW : ∀ T, Efficient S b T ↔ T = W) (hc : ∀ k, 0 < c k)
    (T : Finset (N ⊕ K)) : Efficient (padS S) (padB b c) T ↔ T = padW W := by
  constructor
  · intro hT
    have hW' := (hW W).2 rfl
    have h1 := hT.2 _ (efficient_pad hW' fun k => (hc k).le).1
    rw [sum_padB, sum_padB, toLeft_padW, toRight_padW] at h1
    have h2 := hW'.2 _ (feasible_pad.1 hT.1)
    have h3 := sum_le_univ (fun k => (hc k).le) T.toRight
    have hR : T.toRight = univ := by
      by_contra hne
      obtain ⟨k, hk, hkT⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne (subset_univ _) hne)
      have := Finset.sum_lt_sum_of_subset (subset_univ T.toRight) hk hkT (hc k)
        fun k _ _ => (hc k).le
      linarith
    have hL : T.toLeft = W := by
      refine (hW _).1 ⟨feasible_pad.1 hT.1, fun T' hT' => ?_⟩
      have := hW'.2 T' hT'
      linarith
    rw [← Finset.toLeft_disjSum_toRight (u := T), hL, hR, padW]
  · rintro rfl
    exact efficient_pad ((hW W).2 rfl) fun k => (hc k).le

theorem vickrey_pad_inl (hc : ∀ k, 0 ≤ c k) (j : W) :
    vickrey (padS S) (padB b c) (padW W) (padOld j) = vickrey S b W j := by
  have hr : ∑ i ∈ (padW W : Finset (N ⊕ K)).erase (padOld j : (padW W : Finset (N ⊕ K))),
      padB b c i = ∑ i ∈ W.erase j, b i + ∑ k, c k := by
    rw [sum_padB]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp [padW, padOld]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp [padW, padOld]
  obtain ⟨⟨T, h1, h2, h3⟩, h4⟩ := vickrey_isGreatest (S := S) (b := b) j
  refine (vickrey_isGreatest _).unique ⟨⟨T.disjSum univ, ?_, ?_, ?_⟩, ?_⟩
  · exact feasible_pad.2 (by simpa using h1)
  · simpa [padOld] using h2
  · rw [hr, sum_padB, h3]; simp
  · rintro y ⟨T', h1', h2', rfl⟩
    have h5 := h4 ⟨T'.toLeft, feasible_pad.1 h1', by simpa [padOld] using h2', rfl⟩
    rw [hr, sum_padB]
    linarith [sum_le_univ hc T'.toRight]

theorem vickrey_pad_inr (hW : Efficient S b W) (hc : ∀ k, 0 ≤ c k) (k : K)
    (hk : Sum.inr k ∈ (padW W : Finset (N ⊕ K))) :
    vickrey (padS S) (padB b c) (padW W) ⟨Sum.inr k, hk⟩ = 0 := by
  have h0 := efficient_pad hW hc
  refine (vickrey_isGreatest _).unique ⟨⟨(padW W).erase (Sum.inr k),
    h0.1.subset (erase_subset _ _), by simp, by simp⟩, ?_⟩
  rintro y ⟨T', h1, h2, rfl⟩
  have h3 : ((padW W : Finset (N ⊕ K)).erase (Sum.inr k)).toLeft = W := by ext i; simp [padW]
  have h4 : ((padW W : Finset (N ⊕ K)).erase (Sum.inr k)).toRight = univ.erase k := by
    ext i; simp [padW]
  have h5 : ∑ i ∈ T'.toRight, c i ≤ ∑ i ∈ univ.erase k, c i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_erase.2 ⟨fun e => h2 (by subst e; simpa using hi), mem_univ _⟩)
      fun i _ _ => hc i
  show ∑ i ∈ T', padB b c i - ∑ i ∈ (padW W : Finset (N ⊕ K)).erase (Sum.inr k), padB b c i ≤ 0
  rw [sum_padB, sum_padB, h3, h4]
  linarith [hW.2 _ (feasible_pad.1 h1)]

/-- The core after padding: the old core, and new prices between `0` and the new bids. -/
theorem inCore_pad (hW : Feasible S W) {q : N ⊕ K → ℝ} :
    InCore (padS S) (padB b c) (padW W) (fun i => q i) ↔
      InCore S b W (fun i => q (Sum.inl i)) ∧ ∀ k, 0 ≤ q (Sum.inr k) ∧ q (Sum.inr k) ≤ c k := by
  have hW' : Feasible (padS S) (padW W : Finset (N ⊕ K)) :=
    feasible_pad.2 (by rw [toLeft_padW]; exact hW)
  have hmem : ∀ k : K, Sum.inr k ∈ (padW W : Finset (N ⊕ K)) := fun k => by simp [padW]
  constructor
  · intro h
    refine ⟨inCore_iff.2 ⟨fun C hC => ?_, fun j => (h.2 (padOld j) :)⟩, fun k =>
      ⟨h.nonneg hW' ⟨_, hmem k⟩, h.2 ⟨_, hmem k⟩⟩⟩
    have h1 := (inCore_iff.1 h).1 (C.disjSum univ) (feasible_pad.2 (by simpa using hC))
    rw [sum_subtype_not_mem q, sum_padB, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight,
      Finset.toLeft_sdiff, Finset.toLeft_sdiff, Finset.toRight_sdiff, Finset.toRight_sdiff,
      toLeft_padW, toRight_padW] at h1
    rw [sum_subtype_not_mem fun i => q (Sum.inl i)]
    simpa using h1
  · rintro ⟨h, hk⟩
    refine inCore_iff.2 ⟨fun C hC => ?_, ?_⟩
    · have h1 := (inCore_iff.1 h).1 _ (feasible_pad.1 hC)
      rw [sum_subtype_not_mem fun i => q (Sum.inl i)] at h1
      rw [sum_subtype_not_mem q, sum_padB, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight,
        Finset.toLeft_sdiff, Finset.toLeft_sdiff, Finset.toRight_sdiff, Finset.toRight_sdiff,
        toLeft_padW, toRight_padW]
      have h2 : C.toRight \ univ = ∅ := Finset.sdiff_eq_empty_iff_subset.2 (subset_univ _)
      rw [h2, sum_empty, add_zero]
      have h3 : 0 ≤ ∑ k ∈ univ \ C.toRight, q (Sum.inr k) := sum_nonneg fun k _ => (hk k).1
      linarith
    · rintro ⟨i | k, hi⟩
      · exact h.2 ⟨i, by simpa [padW] using hi⟩
      · exact (hk k).2

/-- Sums over the winners after padding. -/
theorem sum_pad (f : N ⊕ K → ℝ) :
    ∑ i : (padW W : Finset (N ⊕ K)), f i = ∑ i : W, f (Sum.inl i) + ∑ k, f (Sum.inr k) := by
  rw [Finset.sum_coe_sort (padW W) f, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, toLeft_padW,
    toRight_padW, ← Finset.sum_coe_sort W]

/-- Squared distances after padding. -/
theorem dist_pad (hW : Efficient S b W) (hc : ∀ k, 0 ≤ c k) (q : N ⊕ K → ℝ) :
    ∑ i : (padW W : Finset (N ⊕ K)), (q i - vickrey (padS S) (padB b c) (padW W) i) ^ 2
      = ∑ i : W, (q (Sum.inl i) - vickrey S b W i) ^ 2 + ∑ k, q (Sum.inr k) ^ 2 := by
  obtain ⟨v, hv⟩ := exists_ext (vickrey (padS S) (padB b c) (padW W : Finset (N ⊕ K)))
  have h1 : ∀ i : W, v (Sum.inl i) = vickrey S b W i := fun i => by
    rw [← vickrey_pad_inl hc i, hv]; rfl
  have h2 : ∀ k, v (Sum.inr k) = 0 := fun k => by
    rw [← vickrey_pad_inr hW hc k (by simp [padW]), hv]
  rw [hv, sum_pad fun i => (q i - v i) ^ 2]
  simp only [h1, h2, sub_zero]

/-- The old prices, and `0` for the new winners. -/
noncomputable def padP (p : N → ℝ) : N ⊕ K → ℝ := Sum.elim p fun _ => 0

/-- **Padding does not change the payments of the quadratic rule.** -/
theorem payment_pad (hW : Efficient S b W) (hc : ∀ k, 0 ≤ c k) (j : W) :
    payment (padS S) (padB b c) (padW W) (padOld j) = payment S b W j := by
  obtain ⟨p, hp⟩ := exists_ext (payment S b W)
  have hs := payment_spec hW
  rw [hp] at hs
  have key : IsClosestCorePoint (padS S) (padB b c) (padW W : Finset (N ⊕ K))
      (vickrey (padS S) (padB b c) (padW W)) (fun i => padP (K := K) p i) := by
    refine ⟨(inCore_pad hW.1).2 ⟨hs.1, fun k => ⟨le_rfl, hc k⟩⟩, fun q hq => ?_⟩
    obtain ⟨q, rfl⟩ := exists_ext q
    rw [dist_pad hW hc, dist_pad hW hc]
    have h1 := hs.2 _ ((inCore_pad hW.1).1 hq).1
    have h2 : 0 ≤ ∑ k, q (Sum.inr k) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
    have h3 : ∑ k, padP (K := K) p (Sum.inr k) ^ 2 = 0 := by simp [padP]
    rw [h3, add_zero]
    exact h1.trans (le_add_of_nonneg_right h2)
  rw [payment_unique key, hp]; rfl

theorem isMinRevenue_pad (hW : Feasible S W) (hc : ∀ k, 0 ≤ c k) {q : N ⊕ K → ℝ} :
    IsMinRevenue (padS S) (padB b c) (padW W) (fun i => q i) ↔
      IsMinRevenue S b W (fun i => q (Sum.inl i)) ∧ ∀ k, q (Sum.inr k) = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := (inCore_pad hW).1 h1
    have h4 : ∀ u : N → ℝ, InCore S b W (fun i => u i) →
        ∑ i : W, q (Sum.inl i) + ∑ k, q (Sum.inr k) ≤ ∑ i : W, u i := by
      intro u hu
      have := h2 (fun i => padP (K := K) u i) ((inCore_pad hW).2 ⟨hu, fun k => ⟨le_rfl, hc k⟩⟩)
      rw [sum_pad q, sum_pad (padP (K := K) u)] at this
      simpa [padP] using this
    have h5 : 0 ≤ ∑ k, q (Sum.inr k) := sum_nonneg fun k _ => (h3.2 k).1
    refine ⟨⟨h3.1, fun u hu => ?_⟩, fun k => ?_⟩
    · obtain ⟨u, rfl⟩ := exists_ext u
      linarith [h4 u hu]
    · have h6 := h4 (fun i => q (Sum.inl i)) h3.1
      have h7 : ∑ k, q (Sum.inr k) = 0 := le_antisymm (by linarith) h5
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => (h3.2 k).1).1 h7 k (mem_univ k)
  · rintro ⟨h1, h2⟩
    refine ⟨(inCore_pad hW).2 ⟨h1.1, fun k => by rw [h2 k]; exact ⟨le_rfl, hc k⟩⟩, fun u hu => ?_⟩
    obtain ⟨u, rfl⟩ := exists_ext u
    have h3 := (inCore_pad hW).1 hu
    rw [sum_pad q, sum_pad u]
    have h4 := h1.2 _ h3.1
    have h5 : 0 ≤ ∑ k, u (Sum.inr k) := sum_nonneg fun k _ => (h3.2 k).1
    simp only [h2, sum_const_zero]
    linarith

/-- **Padding does not change the payments of the minimum-revenue variant.** -/
theorem minRevPayment_pad (hW : Efficient S b W) (hc : ∀ k, 0 ≤ c k) (j : W) :
    minRevPayment (padS S) (padB b c) (padW W) (padOld j) = minRevPayment S b W j := by
  obtain ⟨p, hp⟩ := exists_ext (minRevPayment S b W)
  have hs := minRevPayment_spec hW
  rw [hp] at hs
  have key : IsClosestMinRevenue (padS S) (padB b c) (padW W : Finset (N ⊕ K))
      (vickrey (padS S) (padB b c) (padW W)) (fun i => padP (K := K) p i) := by
    refine ⟨(isMinRevenue_pad hW.1 hc).2 ⟨hs.1, fun k => rfl⟩, fun q hq => ?_⟩
    obtain ⟨q, rfl⟩ := exists_ext q
    rw [dist_pad hW hc, dist_pad hW hc]
    have h1 := hs.2 _ ((isMinRevenue_pad hW.1 hc).1 hq).1
    have h2 : 0 ≤ ∑ k, q (Sum.inr k) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
    have h3 : ∑ k, padP (K := K) p (Sum.inr k) ^ 2 = 0 := by simp [padP]
    rw [h3, add_zero]
    exact h1.trans (le_add_of_nonneg_right h2)
  rw [minRevPayment_unique key, hp]; rfl

end CoreAuction
