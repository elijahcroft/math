import CoreAuction.Defs

/-!
# General facts: the paper's reformulation of the core, existence and uniqueness of the payment
-/

open Finset

set_option linter.unusedSectionVars false

namespace CoreAuction

variable {M N : Type} [DecidableEq M] [Fintype N] [DecidableEq N]
  {S : N → Finset M} {b : N → ℝ} {W : Finset N}

theorem Feasible.subset {T T' : Finset N} (h : Feasible S T) (hs : T' ⊆ T) : Feasible S T' :=
  fun i hi j hj hij => h i (hs hi) j (hs hj) hij

/-- The paper's equivalent form of blocking: `C` blocks `(W, p)` iff it is feasible and
`∑_{i ∈ W \ C} p_i < ∑_{j ∈ C \ W} b_j`. -/
theorem blocks_iff {p : W → ℝ} {C : Finset N} :
    Blocks S b W p C ↔
      Feasible S C ∧ ∑ i ∈ univ.filter (fun i : W => (i : N) ∉ C), p i < ∑ i ∈ C \ W, b i := by
  have h1 : ∑ i ∈ C, (if h : i ∈ W then p ⟨i, h⟩ else b i)
      = ∑ i ∈ univ.filter (fun i : W => (i : N) ∈ C), p i + ∑ i ∈ C \ W, b i := by
    rw [← Finset.sum_inter_add_sum_sdiff C W]
    congr 1
    · symm
      refine Finset.sum_bij (fun (i : W) _ => (i : N)) ?_ ?_ ?_ ?_
      · intro i hi; simp at hi ⊢; exact hi
      · intro i _ j _ h; exact Subtype.ext h
      · intro i hi
        rw [mem_inter] at hi
        exact ⟨⟨i, hi.2⟩, by simp [hi.1], rfl⟩
      · intro i _; simp
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_sdiff] at hi
      simp [hi.2]
  have h2 := Finset.sum_filter_add_sum_filter_not (univ : Finset W) (fun i => (i : N) ∈ C) p
  unfold Blocks
  rw [h1, ← h2]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, by linarith⟩
  · rintro ⟨h, h'⟩; exact ⟨h, by linarith⟩

/-- The core region in the form `A p ≥ β`, `p ≤ b` used in the paper. -/
theorem inCore_iff {p : W → ℝ} :
    InCore S b W p ↔
      (∀ C, Feasible S C → ∑ i ∈ C \ W, b i ≤ ∑ i ∈ univ.filter (fun i : W => (i : N) ∉ C), p i) ∧
        ∀ j : W, p j ≤ b j := by
  unfold InCore
  simp only [blocks_iff, not_and, not_lt]

/-- Core prices are nonnegative (the coalition `W - j`). -/
theorem InCore.nonneg {p : W → ℝ} (hW : Feasible S W) (h : InCore S b W p) (j : W) : 0 ≤ p j := by
  have h1 := (inCore_iff.1 h).1 (W.erase j) (hW.subset (erase_subset _ _))
  have h2 : W.erase (j : N) \ W = ∅ := by
    rw [sdiff_eq_empty_iff_subset]; exact erase_subset _ _
  have h3 : (univ.filter fun i : W => (i : N) ∉ W.erase (j : N)) = {j} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_erase, not_and, mem_singleton]
    constructor
    · intro hi
      by_contra hne
      exact hi (fun e => hne (Subtype.ext e)) i.2
    · rintro rfl hne
      exact absurd rfl hne
  rwa [h2, h3, sum_empty, sum_singleton] at h1

/-- "The core region includes the vector formed by the bids of the winning buyers." -/
theorem bids_inCore (hW : Efficient S b W) : InCore S b W (fun j => b j) := by
  refine ⟨?_, fun j => le_rfl⟩
  rintro C ⟨hC, hlt⟩
  have h1 : ∑ i ∈ C, (if h : i ∈ W then (fun j : W => b j) ⟨i, h⟩ else b i) = ∑ i ∈ C, b i :=
    sum_congr rfl fun i _ => by split_ifs <;> rfl
  have h2 : ∑ i : W, b i = ∑ i ∈ W, b i := Finset.sum_coe_sort W b
  rw [h1, h2] at hlt
  exact absurd (hW.2 C hC) (not_le.2 hlt)

/-- There is a core vector closest to any reference vector `r`. -/
theorem exists_closest (hW : Efficient S b W) (r : W → ℝ) :
    ∃ p, IsClosestCorePoint S b W r p := by
  have hclosed : IsClosed {p : W → ℝ | InCore S b W p} := by
    simp only [inCore_iff, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun C => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
  have hsub : {p : W → ℝ | InCore S b W p} ⊆ Set.Icc 0 (fun j => b j) :=
    fun p hp => ⟨fun j => hp.nonneg hW.1 j, fun j => hp.2 j⟩
  have hcomp : IsCompact {p : W → ℝ | InCore S b W p} :=
    isCompact_Icc.of_isClosed_subset hclosed hsub
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn ⟨_, bids_inCore hW⟩
    (f := fun p => ∑ j, (p j - r j) ^ 2) (by fun_prop)
  exact ⟨p, hp, fun q hq => hmin hq⟩

/-- The core is convex. -/
theorem InCore.segment {p q : W → ℝ} (hp : InCore S b W p) (hq : InCore S b W q) {ε : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : InCore S b W (fun j => p j + ε * (q j - p j)) := by
  rw [inCore_iff] at *
  refine ⟨fun C hC => ?_, fun j => ?_⟩
  · have h2 := hp.1 C hC
    have h3 := hq.1 C hC
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    nlinarith
  · have h2 := hp.2 j
    have h3 := hq.2 j
    nlinarith

/-- The closest core vector is unique. -/
theorem closest_unique {r p q : W → ℝ} (hp : IsClosestCorePoint S b W r p)
    (hq : IsClosestCorePoint S b W r q) : p = q := by
  have h1 := hp.2 _ (hp.1.segment hq.1 (ε := 1 / 2) (by norm_num) (by norm_num))
  have h2 := hq.2 _ hp.1
  have h3 : ∑ j, (p j + 1 / 2 * (q j - p j) - r j) ^ 2
      = (∑ j, (p j - r j) ^ 2 + ∑ j, (q j - r j) ^ 2) / 2 - (∑ j, (p j - q j) ^ 2) / 4 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have h4 : ∑ j, (p j - q j) ^ 2 ≤ 0 := by linarith
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (p j - q j)).1
    (le_antisymm h4 (sum_nonneg fun j _ => sq_nonneg _))
  funext j
  have := pow_eq_zero_iff (two_ne_zero) |>.1 (h5 j (mem_univ j))
  linarith

/-- For an efficient `W`, `payment` really is the core vector closest to the Vickrey vector. -/
theorem payment_spec (hW : Efficient S b W) :
    IsClosestCorePoint S b W (vickrey S b W) (payment S b W) := by
  have h := exists_closest hW (vickrey S b W)
  unfold payment
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Any core vector closest to the Vickrey vector is `payment`. -/
theorem payment_unique {p : W → ℝ} (hp : IsClosestCorePoint S b W (vickrey S b W) p) :
    payment S b W = p := by
  have h : ∃ p, IsClosestCorePoint S b W (vickrey S b W) p := ⟨p, hp⟩
  unfold payment
  rw [dite_eq_left h]
  exact closest_unique h.choose_spec hp

/-- `vickrey` really is a maximum over feasible coalitions without `j`, minus the bids of `W - j`. -/
theorem vickrey_isGreatest (j : W) :
    IsGreatest {x | ∃ T, Feasible S T ∧ (j : N) ∉ T ∧ x = ∑ i ∈ T, b i - ∑ i ∈ W.erase j, b i}
      (vickrey S b W j) := by
  constructor
  · obtain ⟨T, hT, h⟩ := Finset.exists_mem_eq_sup' (feasibleWithout_nonempty S (j : N))
      (fun T => ∑ i ∈ T, b i)
    simp only [feasibleWithout, mem_filter, mem_univ, true_and] at hT
    exact ⟨T, hT.1, hT.2, by unfold vickrey; rw [h]⟩
  · rintro x ⟨T, h1, h2, rfl⟩
    unfold vickrey
    have := Finset.le_sup' (fun T => ∑ i ∈ T, b i)
      (show T ∈ feasibleWithout S (j : N) by simp [feasibleWithout, h1, h2])
    linarith

/-- If a winner raises his bid, the winning coalition stays efficient. So the condition "winners
unchanged" in the conjecture costs nothing. -/
theorem Efficient.update (hW : Efficient S b W) (j : W) {x : ℝ} (hx : b j ≤ x) :
    Efficient S (Function.update b j x) W := by
  have key : ∀ T : Finset N, ∑ i ∈ T, Function.update b j x i
      = ∑ i ∈ T, b i + if (j : N) ∈ T then x - b j else 0 := by
    intro T
    split_ifs with h
    · rw [Finset.sum_update_of_mem h, ← Finset.add_sum_erase T b h, Finset.sdiff_singleton_eq_erase]
      ring
    · rw [Finset.sum_update_of_notMem h, add_zero]
  refine ⟨hW.1, fun T hT => ?_⟩
  have h1 := hW.2 T hT
  rw [key, key, ite_eq_left j.2]
  split_ifs <;> linarith

/-- The increment form implies the derivative form. So refuting the derivative form is the
stronger result. -/
theorem increment_implies_derivative (h : PaymentRisesNoFasterThanBid) :
    MarginalIncentiveAtMostOne := by
  intro M N _ _ _ _ S b W j m hb hW hd
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (b j)) (by simp)).1
    (hd.mono Set.Ioi_subset_Ici_self)
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : b j < x := hx
  have h2 := h M N S b W j x hb hx' hW (hW.update j hx'.le)
  rw [slope_def_field, Function.update_eq_self, div_le_one (by linarith)]
  exact h2

end CoreAuction
