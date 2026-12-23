import Herd.Relabel

/-!
# Possible infectors

`V` is a household, `L` describes the infectious period (`Herd/Moments.lean`).
* `anc_law`: the law of the set of possible infectors of `j`, inside any part `K`;
* `epi_gg`, `epi_card`: an epidemic, and those who escape it, in terms of possible infectors.
-/

set_option linter.unusedSectionVars false

namespace Herd
open Finset Polynomial

section
variable {V : Type} [Fintype V] [DecidableEq V] (L : ℝ[X] →ₗ[ℝ] ℝ)

/-- The chance that everyone in `B` has a chain of contacts to `j` inside `B`. -/
noncomputable def aa (B : Finset V) (j : V) : ℝ :=
  Ex (wt L) fun G : V → Finset V => if anc B G j = B then 1 else 0

variable {L} (hL : Mom L)
include hL

theorem aa_nonneg (B : Finset V) (j : V) : 0 ≤ aa L B j :=
  Ex_nonneg _ (wt_nonneg hL) fun G => by split_ifs <;> norm_num

/-- The law of the set of possible infectors of `j` inside `K`. -/
theorem anc_law {B K : Finset V} (hBK : B ⊆ K) {j : V} (hj : j ∈ B) :
    Ex (wt L) (fun G : V → Finset V => if anc K G j = B then (1 : ℝ) else 0) =
      aa L B j * phi L #B ^ (#K - #B) := by
  have h : ∀ G : V → Finset V, (if anc K G j = B then (1 : ℝ) else 0) =
      (if anc B G j = B then 1 else 0) *
        ∏ i, (if i ∈ K \ B then (if Disjoint (G i) B then 1 else 0) else 1) := by
    intro G
    by_cases hd : ∀ i ∈ K \ B, Disjoint (G i) B
    · have : ∏ i, (if i ∈ K \ B then (if Disjoint (G i) B then (1 : ℝ) else 0) else 1) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        split_ifs with h1 h2
        · rfl
        · exact absurd (hd i h1) h2
        · rfl
      rw [this, mul_one]
      simp only [anc_eq_iff hBK hj]
      by_cases h : anc B G j = B
      · simp [h]; simpa using hd
      · simp [h]
    · have h1 : ¬ anc K G j = B := fun h => hd ((anc_eq_iff hBK hj).1 h).2
      push Not at hd
      obtain ⟨i, hi, hid⟩ := hd
      rw [ite_eq_right h1, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp only [hi, hid, ite_true, ite_false]
  rw [Ex_congr _ h, Ex_indep (wt_sum hL) B]
  · rw [aa, Ex_prod (wt L) (fun i O => if i ∈ K \ B then (if Disjoint O B then 1 else 0) else 1)]
    congr 1
    rw [← Finset.card_sdiff_of_subset hBK, ← Finset.prod_const,
      ← Finset.prod_subset (Finset.subset_univ (K \ B))]
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp only [hi, ite_true]
      exact wt_avoid hL i B (Finset.mem_sdiff.1 hi).2
    · intro i _ hi
      simp only [hi, ite_false, mul_one]
      exact wt_sum hL i
  · intro G G' hG
    rw [anc_congr hG]
  · intro G G' hG
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with h1
    all_goals first | rfl | (rw [hG i (Finset.mem_sdiff.1 h1).2] at *; contradiction)

/-- The mean of a sum over `j ∈ K` of a function of the number of possible infectors of `j`. -/
theorem Ex_sum_anc (K : Finset V) (θ : ℕ → ℝ) :
    Ex (wt L) (fun G : V → Finset V => ∑ j ∈ K, θ #(anc K G j)) =
      ∑ j, ∑ B, if j ∈ B ∧ B ⊆ K then θ #B * (aa L B j * phi L #B ^ (#K - #B)) else 0 := by
  have h : ∀ G : V → Finset V, ∑ j ∈ K, θ #(anc K G j) =
      ∑ j, ∑ B, (if j ∈ B ∧ B ⊆ K then θ #B else 0) * (if anc K G j = B then 1 else 0) := by
    intro G
    rw [← Finset.sum_subset (Finset.subset_univ K)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [ite_eq_left ⟨self_mem_anc K G j, anc_subset G hj⟩]
    · intro j _ hj
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact ite_eq_right fun h => hj (h.2 h.1)
  rw [Ex_congr _ h, Ex_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Ex_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Ex_mul_left]
  split_ifs with hB
  · rw [anc_law hL hB.2 hB.1]
  · rw [zero_mul]

/-! ### Epidemic side. `p` is the chance to escape infection from outside. -/

omit hL in
theorem sum_outside_avoid (p : ℝ) (C : Finset V) :
    ∑ A : Finset V, (1 - p) ^ #A * p ^ (Fintype.card V - #A) * (if Disjoint A C then 1 else 0) = p ^ #C := by
  have h := sum_subsets_avoid (fun _ => 1 - p) (fun _ => p) C
  simp only [prod_ite_const, sub_add_cancel] at h
  rw [one_pow, mul_one] at h
  rw [← h]
  exact Finset.sum_congr rfl fun A _ => by split_ifs <;> simp

omit hL in
/-- Mean over the outside infections of a sum over the escaped members. -/
theorem epi_swap (p : ℝ) (θ : ℕ → ℝ) (G : V → Finset V) :
    ∑ A : Finset V, (1 - p) ^ #A * p ^ (Fintype.card V - #A) *
        ∑ j ∈ (infected G A)ᶜ, θ #(anc univ G j) =
      ∑ j, θ #(anc univ G j) * p ^ #(anc univ G j) := by
  have h : ∀ A : Finset V, (1 - p) ^ #A * p ^ (Fintype.card V - #A) *
        ∑ j ∈ (infected G A)ᶜ, θ #(anc univ G j) =
      ∑ j, θ #(anc univ G j) * ((1 - p) ^ #A * p ^ (Fintype.card V - #A) *
        (if Disjoint A (anc univ G j) then 1 else 0)) := by
    intro A
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (infected G A)ᶜ)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_left (escapes_iff.1 hj)]; ring
    · intro j _ hj
      rw [ite_eq_right fun h => hj (escapes_iff.2 h)]; ring
  rw [Finset.sum_congr rfl fun A _ => h A, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, sum_outside_avoid]

/-- Given who escapes, the contacts among them are those of a fresh household. -/
theorem epi_fresh (A : Finset V) :
    Ex (wt L) (fun G : V → Finset V => gg L #(infected G A)ᶜ) =
      Ex (wt L) (fun G : V → Finset V => ∑ j ∈ (infected G A)ᶜ, (#(anc univ G j) : ℝ)) := by
  have h1 : ∀ G : V → Finset V, gg L #(infected G A)ᶜ =
      ∑ B : Finset V, (if (infected G A)ᶜ = B then 1 else 0) * gg L #B := by
    intro G; simp
  have h2 : ∀ G : V → Finset V, ∑ j ∈ (infected G A)ᶜ, (#(anc univ G j) : ℝ) =
      ∑ B : Finset V, (if (infected G A)ᶜ = B then 1 else 0) * ∑ j ∈ B, (#(anc B G j) : ℝ) := by
    intro G
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun j hj => by rw [anc_escaped hj]
  rw [Ex_congr _ h1, Ex_congr _ h2, Ex_sum, Ex_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have h3 := Ex_indep (wt_sum hL) B
    (fun G : V → Finset V => ∑ j ∈ B, (#(anc B G j) : ℝ))
    (fun G : V → Finset V => if (infected G A)ᶜ = B then (1 : ℝ) else 0)
    (fun G G' hG => Finset.sum_congr rfl fun j _ => by rw [anc_congr hG])
    (fun G G' hG => by
      have aux : ∀ G G' : V → Finset V, (∀ i ∉ B, G i = G' i) → (infected G A)ᶜ = B →
          (infected G' A)ᶜ = B := by
        intro G G' hG h
        rw [infected_congr (G := G) (G' := G') fun i hi => hG i fun hiB => ?_, h]
        rw [← h] at hiB
        exact Finset.mem_compl.1 hiB hi
      by_cases h : (infected G A)ᶜ = B
      · rw [ite_eq_left h, ite_eq_left (aux G G' hG h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (aux G' G (fun i hi => (hG i hi).symm) h')])
  rw [Ex_part hL B] at h3
  have h4 : Ex (wt L) (fun G : V → Finset V => (if (infected G A)ᶜ = B then (1 : ℝ) else 0) * gg L #B) =
      gg L #B * Ex (wt L) (fun G : V → Finset V => if (infected G A)ᶜ = B then (1 : ℝ) else 0) := by
    rw [← Ex_mul_left]
    exact Ex_congr _ fun G => mul_comm _ _
  rw [h4, ← h3]
  exact Ex_congr _ fun G => mul_comm _ _

/-- The mean of `gg L (number who escape)`. -/
theorem epi_gg (p : ℝ) :
    Ex (wt L) (fun G : V → Finset V => ∑ A : Finset V,
        (1 - p) ^ #A * p ^ (Fintype.card V - #A) * gg L #(infected G A)ᶜ) =
      Ex (wt L) (fun G : V → Finset V => ∑ j, (#(anc univ G j) : ℝ) * p ^ #(anc univ G j)) := by
  rw [Ex_sum]
  simp only [Ex_mul_left, epi_fresh hL]
  simp only [← Ex_mul_left]
  rw [← Ex_sum]
  exact Ex_congr _ fun G => epi_swap p (fun k => (k : ℝ)) G

omit hL in
theorem epi_card (p : ℝ) :
    Ex (wt L) (fun G : V → Finset V => ∑ A : Finset V,
        (1 - p) ^ #A * p ^ (Fintype.card V - #A) * (#(infected G A)ᶜ : ℝ)) =
      Ex (wt L) (fun G : V → Finset V => ∑ j, p ^ #(anc univ G j)) := by
  refine Ex_congr _ fun G => ?_
  have h := epi_swap p (fun _ => (1 : ℝ)) G
  simpa using h

/-- The law of the number of possible infectors, in the whole household. -/
theorem epi_pairs (p : ℝ) (θ : ℕ → ℝ) :
    Ex (wt L) (fun G : V → Finset V => ∑ j, θ #(anc univ G j) * p ^ #(anc univ G j)) =
      ∑ j, ∑ B : Finset V, (if j ∈ B then aa L B j else 0) *
        (θ #B * (p ^ #B * phi L #B ^ (Fintype.card V - #B))) := by
  rw [Ex_sum_anc hL univ fun k => θ k * p ^ k]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun B _ => ?_
  by_cases h1 : j ∈ B
  · simp [h1]; ring
  · simp [h1]

/-- With positive probability everyone contacts `j`. -/
theorem aa_univ_pos (j : V) : 0 < aa L univ j := by
  have h1 : 0 < Ex (wt L) (fun G : V → Finset V => ∏ i, if i = j then (1 : ℝ) else if j ∈ G i then 1 else 0) := by
    rw [Ex_prod (wt L) (fun i O => if i = j then (1 : ℝ) else if j ∈ O then 1 else 0)]
    refine Finset.prod_pos fun i _ => ?_
    by_cases hij : i = j
    · simp only [hij, ite_true, mul_one]
      rw [wt_sum hL]; norm_num
    · simp only [hij, ite_false]
      have h2 := wt_avoid hL i {j} (by simpa using hij)
      have h3 := wt_sum hL i
      have h4 : ∑ O : Finset V, wt L i O * (if j ∈ O then (1 : ℝ) else 0) =
          ∑ O, wt L i O - ∑ O : Finset V, wt L i O * (if Disjoint O {j} then 1 else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun O _ => ?_
        by_cases hj : j ∈ O <;> simp [hj]
      rw [h4, h2, h3]
      have := phi_lt_one hL (k := #({j} : Finset V)) (by simp)
      linarith
  refine h1.trans_le (Ex_mono _ (wt_nonneg hL) fun G => ?_)
  by_cases h : ∀ i, i ≠ j → j ∈ G i
  · rw [ite_eq_left (anc_eq_univ h)]
    refine Finset.prod_le_one₀ (fun i _ => ?_) fun i _ => ?_ <;> split_ifs <;> norm_num
  · push Not at h
    obtain ⟨i, hi, hij⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hij])]
    split_ifs <;> norm_num

end

end Herd
