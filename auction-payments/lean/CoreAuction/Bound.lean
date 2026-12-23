import CoreAuction.General

/-!
# What is true: with `w` winners the payment rises at most `max 1 (√(w - 1) / 2)` times as fast

So the conjecture holds whenever there are at most five winners. No derivatives are used: the
statement compares the payments before and after a raise of any size.
-/

open Finset

set_option linter.unusedSectionVars false

namespace CoreAuction

variable {M N : Type} [DecidableEq M] [Fintype N] [DecidableEq N]
  {S : N → Finset M} {b : N → ℝ} {W : Finset N}

/-- If one can move from the closest point `p` a little way towards `q` inside the core, then
`(r - p) · (q - p) ≤ 0`. -/
theorem variational {r p q : W → ℝ} (hp : IsClosestCorePoint S b W r p) {ε₀ : ℝ} (h0 : 0 < ε₀)
    (hq : ∀ ε, 0 < ε → ε ≤ ε₀ → InCore S b W fun j => p j + ε * (q j - p j)) :
    ∑ j, (r j - p j) * (q j - p j) ≤ 0 := by
  by_contra hA
  push Not at hA
  set A := ∑ j, (r j - p j) * (q j - p j) with hAdef
  set B := ∑ j, (q j - p j) ^ 2 with hBdef
  have hB : 0 ≤ B := sum_nonneg fun j _ => sq_nonneg _
  have key : ∀ ε, 0 < ε → ε ≤ ε₀ → 2 * A ≤ ε * B := by
    intro ε h1 h2
    have h3 := hp.2 _ (hq ε h1 h2)
    have h4 : ∑ j, (p j + ε * (q j - p j) - r j) ^ 2
        = ∑ j, (p j - r j) ^ 2 - 2 * ε * A + ε ^ 2 * B := by
      rw [hAdef, hBdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h4] at h3
    have h5 : ε * (2 * A) ≤ ε * (ε * B) := by nlinarith
    exact le_of_mul_le_mul_left h5 h1
  have hpos : 0 < A / (B + 1) := by positivity
  have h1 := key (min ε₀ (A / (B + 1))) (lt_min h0 hpos) (min_le_left _ _)
  have h2 : min ε₀ (A / (B + 1)) * B ≤ A / (B + 1) * B :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hB
  have h3 : A / (B + 1) * B ≤ A := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem sum_update (j : N) (x : ℝ) (T : Finset N) :
    ∑ i ∈ T, Function.update b j x i = ∑ i ∈ T, b i + if j ∈ T then x - b j else 0 := by
  split_ifs with h
  · rw [Finset.sum_update_of_mem h, ← Finset.add_sum_erase T b h, Finset.sdiff_singleton_eq_erase]
    ring
  · rw [Finset.sum_update_of_notMem h, add_zero]

/-- The core after the raise is the old core with the cap `p j ≤ b j` replaced by `p j ≤ x`. -/
theorem inCore_update {j : W} {x : ℝ} {p : W → ℝ} :
    InCore S (Function.update b j x) W p ↔
      (∀ C, Feasible S C → ∑ i ∈ C \ W, b i ≤ ∑ i ∈ univ.filter (fun i : W => (i : N) ∉ C), p i) ∧
        p j ≤ x ∧ ∀ i : W, i ≠ j → p i ≤ b i := by
  rw [inCore_iff]
  refine and_congr (forall₂_congr fun C _ => ?_) ⟨fun h => ⟨?_, fun i hi => ?_⟩, fun h i => ?_⟩
  · rw [sum_update, ite_eq_right fun h => (Finset.mem_sdiff.1 h).2 j.2, add_zero]
  · simpa using h j
  · have := h i
    rwa [Function.update_of_ne fun e => hi (Subtype.ext e)] at this
  · by_cases hi : i = j
    · subst hi; simpa using h.1
    · rw [Function.update_of_ne fun e => hi (Subtype.ext e)]; exact h.2 i hi

/-- When `j` raises his bid, his own Vickrey price stays, and that of any other winner falls by at
most the raise. -/
theorem vickrey_update (j : W) {x : ℝ} (hx : b j ≤ x) (i : W) :
    (i = j → vickrey S (Function.update b j x) W i = vickrey S b W i) ∧
      (i ≠ j → vickrey S (Function.update b j x) W i ≤ vickrey S b W i ∧
        vickrey S b W i - (x - b j) ≤ vickrey S (Function.update b j x) W i) := by
  refine ⟨?_, fun hij => ?_⟩
  · rintro rfl
    unfold vickrey
    rw [sum_update, ite_eq_right (Finset.notMem_erase _ _), add_zero]
    congr 1
    refine Finset.sup'_congr _ rfl fun T hT => ?_
    simp only [feasibleWithout, mem_filter, mem_univ, true_and] at hT
    rw [sum_update, ite_eq_right hT.2, add_zero]
  · have hmem : (j : N) ∈ W.erase (i : N) :=
      Finset.mem_erase.2 ⟨fun e => hij (Subtype.ext e.symm), j.2⟩
    unfold vickrey
    rw [sum_update (j : N) x (W.erase (i : N)), ite_eq_left hmem]
    constructor
    · have : (feasibleWithout S (i : N)).sup' (feasibleWithout_nonempty S i)
          (fun T => ∑ k ∈ T, Function.update b j x k) ≤
          (feasibleWithout S (i : N)).sup' (feasibleWithout_nonempty S i)
          (fun T => ∑ k ∈ T, b k) + (x - b j) := by
        refine Finset.sup'_le _ _ fun T hT => ?_
        have := Finset.le_sup' (fun T => ∑ k ∈ T, b k) hT
        rw [sum_update]
        split_ifs <;> linarith
      linarith
    · have : (feasibleWithout S (i : N)).sup' (feasibleWithout_nonempty S i)
          (fun T => ∑ k ∈ T, b k) ≤
          (feasibleWithout S (i : N)).sup' (feasibleWithout_nonempty S i)
          (fun T => ∑ k ∈ T, Function.update b j x k) := by
        refine Finset.sup'_le _ _ fun T hT => ?_
        have := Finset.le_sup' (fun T => ∑ k ∈ T, Function.update b j x k) hT
        rw [sum_update] at this
        split_ifs at this <;> linarith
      linarith

/-- **Upper bound.** If the winner `j` raises his bid from `b j` to `x`, his payment rises by at
most `max 1 (√(w - 1) / 2) * (x - b j)`, where `w` is the number of winners. -/
theorem payment_rise_le (hW : Efficient S b W) (j : W) {x : ℝ} (hx : b j ≤ x) :
    payment S (Function.update b j x) W j - payment S b W j ≤
      max 1 (√((W.card : ℝ) - 1) / 2) * (x - b j) := by
  have hδ : 0 ≤ x - b j := by linarith
  set p := payment S b W with hpdef
  set p' := payment S (Function.update b j x) W with hp'def
  have hp : IsClosestCorePoint S b W (vickrey S b W) p := payment_spec hW
  have hp' : IsClosestCorePoint S (Function.update b j x) W
      (vickrey S (Function.update b j x) W) p' := payment_spec (hW.update j hx)
  have c1 := inCore_iff.1 hp.1
  have c2 := inCore_update.1 hp'.1
  rcases (hp.1.2 j).eq_or_lt with hcap | hcap
  · -- the old payment equals the old bid; the new payment is at most the new bid
    have h1 : 1 * (x - b j) ≤ max 1 (√((W.card : ℝ) - 1) / 2) * (x - b j) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hδ
    linarith [c2.2.1]
  · -- the cap on the old payment is not active
    have hpin : InCore S (Function.update b j x) W p :=
      inCore_update.2 ⟨c1.1, by linarith, fun i _ => hp.1.2 i⟩
    have v2 : ∑ i, (vickrey S (Function.update b j x) W i - p' i) * (p i - p' i) ≤ 0 :=
      variational hp' one_pos fun ε h0 h1 => hp'.1.segment hpin h0.le h1
    have v1 : ∑ i, (vickrey S b W i - p i) * (p' i - p i) ≤ 0 := by
      have hD : 0 < |p' j - p j| + 1 := by positivity
      refine variational hp (ε₀ := min 1 ((b j - p j) / (|p' j - p j| + 1)))
        (lt_min one_pos (div_pos (by linarith) hD)) fun ε h0 h1 => ?_
      have s := inCore_update.1 (hpin.segment hp'.1 h0.le (h1.trans (min_le_left _ _)))
      refine inCore_iff.2 ⟨s.1, fun i => ?_⟩
      by_cases hi : i = j
      · subst hi
        have h2 : ε * (|p' i - p i| + 1) ≤ b i - p i :=
          (le_div_iff₀ hD).1 (h1.trans (min_le_right _ _))
        have h3 : ε * (p' i - p i) ≤ ε * |p' i - p i| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) h0.le
        show p i + ε * (p' i - p i) ≤ b i
        nlinarith
      · exact s.2.2 i hi
    -- add the two inequalities and complete squares in the coordinates other than `j`
    have hsum : ∑ i, (p' i - p i) ^ 2 ≤
        ∑ i, (vickrey S (Function.update b j x) W i - vickrey S b W i) * (p' i - p i) := by
      have : ∑ i, (p' i - p i) ^ 2 -
          ∑ i, (vickrey S (Function.update b j x) W i - vickrey S b W i) * (p' i - p i)
          = ∑ i, (vickrey S (Function.update b j x) W i - p' i) * (p i - p' i)
            + ∑ i, (vickrey S b W i - p i) * (p' i - p i) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      linarith
    rw [← Finset.add_sum_erase _ _ (mem_univ j), ← Finset.add_sum_erase _ _ (mem_univ j),
      (vickrey_update j hx j).1 rfl, sub_self, zero_mul, zero_add] at hsum
    have hterm : ∑ i ∈ univ.erase j,
        (vickrey S (Function.update b j x) W i - vickrey S b W i) * (p' i - p i) ≤
        ∑ i ∈ univ.erase j, ((p' i - p i) ^ 2 + (x - b j) ^ 2 / 4) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨h1, h2⟩ := (vickrey_update (S := S) j hx i).2 (Finset.mem_erase.1 hi).1
      nlinarith [sq_nonneg ((p' i - p i) -
        (vickrey S (Function.update b j x) W i - vickrey S b W i) / 2)]
    have hcard : ((univ.erase j).card : ℝ) = (W.card : ℝ) - 1 := by
      have h1 : 0 < W.card := Finset.card_pos.2 ⟨j, j.2⟩
      rw [Finset.card_erase_of_mem (mem_univ j), Finset.card_univ, Fintype.card_coe,
        Nat.cast_sub h1, Nat.cast_one]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at hterm
    have hw : 0 ≤ (W.card : ℝ) - 1 := by rw [← hcard]; positivity
    have hsq : (p' j - p j) ^ 2 ≤ (√((W.card : ℝ) - 1) / 2 * (x - b j)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hw]; linarith
    have h1 := abs_le_of_sq_le_sq hsq (by positivity)
    calc p' j - p j ≤ √((W.card : ℝ) - 1) / 2 * (x - b j) := (le_abs_self _).trans h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ

/-- **The conjecture is true when there are at most five winners.** -/
theorem conjecture_true_of_card_le_five (hW : Efficient S b W) (h5 : W.card ≤ 5) (j : W) {x : ℝ}
    (hx : b j ≤ x) :
    payment S (Function.update b j x) W j - payment S b W j ≤ x - b j := by
  have h1 := payment_rise_le hW j hx
  have h2 : √((W.card : ℝ) - 1) / 2 ≤ 1 := by
    have h3 : (W.card : ℝ) ≤ 5 := by exact_mod_cast h5
    have h4 : √((W.card : ℝ) - 1) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    linarith
  rwa [max_eq_left h2, one_mul] at h1

end CoreAuction
