import Herd.Relabel
import Herd.Analysis

/-!
# The core inequality

`V` is a household, `L` describes the infectious period (`Herd/Moments.lean`). Steps 1-4 of the
written proof:
* `anc_law`: the law of the set of possible infectors of `j`, inside any part `K`;
* `epi_gg`, `epi_card`: the epidemic side; `vacc_gg`, `vacc_card`: the vaccination side;
* `core_pairs`: the comparison, by a single crossing of the likelihood ratio.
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

/-- Step 1: the law of the set of possible infectors of `j` inside `K`. -/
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

omit hL in
/-- Sum over all sets `K ⊇ B`, each member being in `K` with probability `s`. -/
theorem sum_supersets (B : Finset V) (s f : ℝ) :
    ∑ K : Finset V, (if B ⊆ K then s ^ #K * (1 - s) ^ (Fintype.card V - #K) * f ^ (#K - #B) else 0) =
      s ^ #B * (1 - s + s * f) ^ (Fintype.card V - #B) := by
  have h : ∀ K : Finset V,
      (if B ⊆ K then s ^ #K * (1 - s) ^ (Fintype.card V - #K) * f ^ (#K - #B) else 0) =
      ∏ j, if j ∈ K then (if j ∈ B then s else s * f) else (if j ∈ B then 0 else 1 - s) := by
    intro K
    split_ifs with hBK
    · rw [← prod_ite_const K s (1 - s), ← Finset.card_sdiff_of_subset hBK]
      have : f ^ #(K \ B) = ∏ j, if j ∈ K \ B then f else 1 := by rw [prod_ite_const]; simp
      rw [this, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ K <;> by_cases hjB : j ∈ B
      · simp [hj, hjB]
      · simp [hj, hjB]
      · exact absurd (hBK hjB) hj
      · simp [hj, hjB]
    · obtain ⟨j, hjB, hjK⟩ := Finset.not_subset.1 hBK
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjB, hjK])).symm
  rw [Finset.sum_congr rfl fun K _ => h K, sum_subsets, ← prod_ite_const]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-! ### Vaccination side -/

theorem vacc (s : ℝ) (θ : ℕ → ℝ) :
    ∑ K : Finset V, s ^ #K * (1 - s) ^ (Fintype.card V - #K) *
        Ex (wt L) (fun G : V → Finset V => ∑ j ∈ K, θ #(anc K G j)) =
      ∑ j, ∑ B : Finset V, (if j ∈ B then aa L B j else 0) *
        (θ #B * (s ^ #B * (1 - s + s * phi L #B) ^ (Fintype.card V - #B))) := by
  simp only [Ex_sum_anc hL, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← sum_supersets, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases h1 : j ∈ B <;> by_cases h2 : B ⊆ K <;> simp [h1, h2]
  ring

/-- Step 3: the vaccination side, `E[g(number kept)]`. -/
theorem vacc_gg (s : ℝ) :
    ∑ K : Finset V, s ^ #K * (1 - s) ^ (Fintype.card V - #K) * gg L #K =
      ∑ j, ∑ B : Finset V, (if j ∈ B then aa L B j else 0) *
        ((#B : ℝ) * (s ^ #B * (1 - s + s * phi L #B) ^ (Fintype.card V - #B))) := by
  rw [← vacc hL s fun k => (k : ℝ)]
  exact Finset.sum_congr rfl fun K _ => by rw [Ex_part hL K]

theorem vacc_card (s : ℝ) :
    (Fintype.card V : ℝ) * s =
      ∑ j, ∑ B : Finset V, (if j ∈ B then aa L B j else 0) *
        (s ^ #B * (1 - s + s * phi L #B) ^ (Fintype.card V - #B)) := by
  have h := vacc (V := V) hL s fun _ => (1 : ℝ)
  simp only [one_mul] at h
  rw [← h]
  have h1 : ∀ K : Finset V, s ^ #K * (1 - s) ^ (Fintype.card V - #K) *
      Ex (wt L) (fun _ : V → Finset V => ∑ j ∈ K, (1 : ℝ)) =
      ∑ j, if {j} ⊆ K then s ^ #K * (1 - s) ^ (Fintype.card V - #K) * 1 ^ (#K - #({j} : Finset V)) else 0 := by
    intro K
    rw [Ex_const (wt_sum hL)]
    simp [Finset.sum_ite_mem, mul_comm]
  rw [Finset.sum_congr rfl fun K _ => h1 K, Finset.sum_comm]
  simp only [sum_supersets]
  simp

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

/-- Step 2a: given who escapes, the contacts among them are those of a fresh household. -/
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

/-- Step 2: the epidemic side, `E[g(number escaping)]`. -/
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

/-! ### Step 4: the comparison -/

/-- The escape probability `s` of a member lies strictly between 0 and `p`. -/
theorem s_bounds {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hn : 2 ≤ Fintype.card V)
    (hs : (Fintype.card V : ℝ) * s =
      Ex (wt L) (fun G : V → Finset V => ∑ j, p ^ #(anc univ G j))) : 0 < s ∧ s < p := by
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hcard : ∀ (G : V → Finset V) (j : V), 1 ≤ #(anc univ G j) ∧ #(anc univ G j) ≤ Fintype.card V :=
    fun G j => ⟨Finset.card_pos.2 ⟨j, self_mem_anc _ G j⟩, Finset.card_le_univ _⟩
  constructor
  · have h : (Fintype.card V : ℝ) * p ^ Fintype.card V ≤ Fintype.card V * s := by
      rw [hs]
      calc _ = Ex (wt L) (fun _ : V → Finset V => (Fintype.card V : ℝ) * p ^ Fintype.card V) :=
            (Ex_const (wt_sum hL) _).symm
        _ ≤ _ := Ex_mono _ (wt_nonneg hL) fun G => by
            calc _ = ∑ _j : V, p ^ Fintype.card V := by simp
              _ ≤ _ := Finset.sum_le_sum fun j _ => pow_le_pow_of_le_one hp0.le hp1.le (hcard G j).2
    have h2 := le_of_mul_le_mul_left h hn0
    exact (pow_pos hp0 _).trans_le h2
  · obtain ⟨j0⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have hpn : p ^ Fintype.card V < p := by
      calc p ^ Fintype.card V ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1.le hn
        _ < p := by nlinarith
    have h : Ex (wt L) (fun G : V → Finset V => ∑ j, p ^ #(anc univ G j)) ≤
        Ex (wt L) (fun G : V → Finset V => (Fintype.card V : ℝ) * p +
          (p ^ Fintype.card V - p) * (if anc univ G j0 = univ then 1 else 0)) := by
      refine Ex_mono _ (wt_nonneg hL) fun G => ?_
      have e : (Fintype.card V : ℝ) * p + (p ^ Fintype.card V - p) * (if anc univ G j0 = univ then 1 else 0) =
          ∑ j, (p + if j = j0 then (p ^ Fintype.card V - p) * (if anc univ G j0 = univ then 1 else 0) else 0) := by
        rw [Finset.sum_add_distrib]; simp
      rw [e]
      refine Finset.sum_le_sum fun j _ => ?_
      have hle : p ^ #(anc univ G j) ≤ p := by
        simpa using pow_le_pow_of_le_one hp0.le hp1.le (hcard G j).1
      by_cases hj : j = j0
      · subst hj
        by_cases ha : anc univ G j = univ
        · simp [ha]
        · simpa [ha] using hle
      · simpa [hj] using hle
    have e2 : Ex (wt L) (fun G : V → Finset V => (Fintype.card V : ℝ) * p +
          (p ^ Fintype.card V - p) * (if anc univ G j0 = univ then 1 else 0)) =
        Fintype.card V * p + (p ^ Fintype.card V - p) * aa L univ j0 := by
      have := Ex_const (wt_sum hL (V := V)) ((Fintype.card V : ℝ) * p)
      simp only [aa, Ex, Finset.mul_sum, mul_add] at this ⊢
      rw [Finset.sum_add_distrib, this]
      congr 1
      exact Finset.sum_congr rfl fun G _ => by ring
    rw [e2, ← hs] at h
    have := aa_univ_pos hL j0
    have h3 : (Fintype.card V : ℝ) * s < Fintype.card V * p := by nlinarith
    exact lt_of_mul_lt_mul_left h3 hn0.le

/-- Single crossing: from some threshold `m` on, the epidemic law is the larger one, below it the smaller one. -/
theorem threshold {p s : ℝ} (hs0 : 0 < s) (hsp : s < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℕ, m ≤ n ∧ ∀ x, 1 ≤ x → x ≤ n →
      (x < m → p ^ x * phi L x ^ (n - x) ≤ s ^ x * (1 - s + s * phi L x) ^ (n - x)) ∧
      (m ≤ x → s ^ x * (1 - s + s * phi L x) ^ (n - x) ≤ p ^ x * phi L x ^ (n - x)) := by
  classical
  let P : ℕ → Prop := fun x => 1 ≤ x ∧
    s ^ x * (1 - s + s * phi L x) ^ (n - x) ≤ p ^ x * phi L x ^ (n - x)
  have hPn : P n := ⟨hn, by simpa using pow_le_pow_left₀ hs0.le hsp.le n⟩
  have hex : ∃ x, P x := ⟨n, hPn⟩
  have hstep : ∀ x, x < n → P x → P (x + 1) := by
    intro x hx hP
    refine ⟨by omega, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, n = x + 1 + m := ⟨n - (x + 1), by omega⟩
    have e1 : n - x = m + 1 := by omega
    have e2 : n - (x + 1) = m := by omega
    have h := hP.2
    rw [e1] at h
    rw [e2]
    exact (crossing hs0 hsp hp1 (phi_pos hL x) (phi_lt_one hL hP.1) (phi_pos hL (x + 1)) hP.1
      (phi_jensen hL x) h).le
  refine ⟨Nat.find hex, Nat.find_min' hex hPn, fun x hx1 hxn => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have := Nat.find_min hex hx
    simp only [P, not_and, not_le] at this
    exact (this hx1).le
  · have : ∀ y, Nat.find hex ≤ y → y ≤ n → P y := by
      intro y hy
      induction y, hy using Nat.le_induction with
      | base => exact fun _ => Nat.find_spec hex
      | succ y _ ih => exact fun h => hstep y (by omega) (ih (by omega))
    exact (this x hx hxn).2

/-- The comparison of the two sums over pairs (`j`, set of possible infectors of `j`). -/
theorem core_pairs {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hn : 2 ≤ Fintype.card V)
    (hs : (Fintype.card V : ℝ) * s =
      Ex (wt L) (fun G : V → Finset V => ∑ j, p ^ #(anc univ G j))) :
    ∑ K : Finset V, s ^ #K * (1 - s) ^ (Fintype.card V - #K) * gg L #K <
      Ex (wt L) (fun G : V → Finset V => ∑ j, (#(anc univ G j) : ℝ) * p ^ #(anc univ G j)) := by
  obtain ⟨hs0, hsp⟩ := s_bounds hL hp0 hp1 hn hs
  obtain ⟨m, hmn, hm⟩ := threshold hL hs0 hsp hp1 (n := Fintype.card V) (by omega)
  obtain ⟨j0⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have e1 := epi_pairs (V := V) hL p fun k => (k : ℝ)
  have e2 := epi_pairs (V := V) hL p fun _ => (1 : ℝ)
  simp only [one_mul] at e2
  rw [e1, vacc_gg hL]
  have e3 := (vacc_card (V := V) hL s).symm.trans (hs.trans e2)
  -- abbreviations
  let c : V → Finset V → ℝ := fun j B => if j ∈ B then aa L B j else 0
  let R1 : ℕ → ℝ := fun x => p ^ x * phi L x ^ (Fintype.card V - x)
  let R2 : ℕ → ℝ := fun x => s ^ x * (1 - s + s * phi L x) ^ (Fintype.card V - x)
  have hc : ∀ j B, 0 ≤ c j B := fun j B => by
    simp only [c]; split_ifs; exacts [aa_nonneg hL B j, le_rfl]
  have key : 0 < ∑ j, ∑ B, c j B * (((#B : ℝ) - m + 1 / 2) * (R1 #B - R2 #B)) := by
    have hterm : ∀ j B, 0 ≤ c j B * (((#B : ℝ) - m + 1 / 2) * (R1 #B - R2 #B)) := by
      intro j B
      by_cases hj : j ∈ B
      · refine mul_nonneg (hc j B) ?_
        have hB := hm #B (Finset.card_pos.2 ⟨j, hj⟩) (Finset.card_le_univ B)
        rcases lt_or_ge #B m with h | h
        · have h1 := hB.1 h
          have h2 : (#B : ℝ) + 1 ≤ m := by exact_mod_cast h
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by simp only [R1, R2]; linarith)
        · have h1 := hB.2 h
          have h2 : (m : ℝ) ≤ #B := by exact_mod_cast h
          exact mul_nonneg (by linarith) (by simp only [R1, R2]; linarith)
      · simp [c, hj]
    refine Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun B _ => hterm j B) ⟨j0, mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun B _ => hterm j0 B) ⟨univ, mem_univ _, ?_⟩
    have h1 : 0 < c j0 univ := by simpa [c] using aa_univ_pos hL j0
    have h2 : (m : ℝ) ≤ #(univ : Finset V) := by
      rw [Finset.card_univ]; exact_mod_cast hmn
    have h3 : R2 #(univ : Finset V) < R1 #(univ : Finset V) := by
      simp only [R1, R2, Finset.card_univ, Nat.sub_self, pow_zero, mul_one]
      exact pow_lt_pow_left₀ hsp hs0.le (by omega)
    exact mul_pos h1 (mul_pos (by linarith) (by linarith))
  have e4 : ∑ j, ∑ B, c j B * (((#B : ℝ) - m + 1 / 2) * (R1 #B - R2 #B)) =
      (∑ j, ∑ B, c j B * ((#B : ℝ) * R1 #B) - ∑ j, ∑ B, c j B * ((#B : ℝ) * R2 #B)) -
      ((m : ℝ) - 1 / 2) * (∑ j, ∑ B, c j B * R1 #B - ∑ j, ∑ B, c j B * R2 #B) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun B _ => ?_
    ring
  have e5 : ∑ j, ∑ B, c j B * R1 #B - ∑ j, ∑ B, c j B * R2 #B = 0 := sub_eq_zero.2 e3.symm
  rw [e4, e5, mul_zero, sub_zero] at key
  exact sub_pos.1 key

end

end Herd
