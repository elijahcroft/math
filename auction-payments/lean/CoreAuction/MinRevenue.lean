import CoreAuction.Bound
import CoreAuction.Certificate

/-!
# The minimum-revenue variant of the rule

Section III.B of the paper: "among the core payment vectors with the minimum sum (the minimum revenue
core), the one closest to the Vickrey payment vector is selected". The paper's conjecture is about the
quadratic rule, not about this variant.
-/

open Finset

set_option linter.unusedSectionVars false

namespace CoreAuction

variable {M N : Type} [DecidableEq M] [Fintype N] [DecidableEq N]

/-- `p` is in the core and no core vector has a smaller sum. -/
def IsMinRevenue (S : N → Finset M) (b : N → ℝ) (W : Finset N) (p : W → ℝ) : Prop :=
  InCore S b W p ∧ ∀ q : W → ℝ, InCore S b W q → ∑ j, p j ≤ ∑ j, q j

/-- `p` is a core vector of least sum, and no other such vector is closer to `r`. -/
def IsClosestMinRevenue (S : N → Finset M) (b : N → ℝ) (W : Finset N) (r p : W → ℝ) : Prop :=
  IsMinRevenue S b W p ∧
    ∀ q : W → ℝ, IsMinRevenue S b W q → ∑ j, (p j - r j) ^ 2 ≤ ∑ j, (q j - r j) ^ 2

open Classical in
/-- The payment under the variant. `minRevPayment_spec` and `minRevPayment_unique` show that for an
efficient `W` this vector exists and is the only one. (If there were none, the value is `0`.) -/
noncomputable def minRevPayment (S : N → Finset M) (b : N → ℝ) (W : Finset N) : W → ℝ :=
  if h : ∃ p, IsClosestMinRevenue S b W (vickrey S b W) p then h.choose else 0

variable {S : N → Finset M} {b : N → ℝ} {W : Finset N}

theorem core_isCompact (hW : Feasible S W) : IsCompact {p : W → ℝ | InCore S b W p} := by
  have hclosed : IsClosed {p : W → ℝ | InCore S b W p} := by
    simp only [inCore_iff, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun C => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
  have hsub : {p : W → ℝ | InCore S b W p} ⊆ Set.Icc 0 (fun j => b j) :=
    fun p hp => ⟨fun j => hp.nonneg hW j, fun j => hp.2 j⟩
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

theorem exists_closest_minRev (hW : Efficient S b W) (r : W → ℝ) :
    ∃ p, IsClosestMinRevenue S b W r p := by
  obtain ⟨m, hm, hmin⟩ := (core_isCompact (b := b) hW.1).exists_isMinOn ⟨_, bids_inCore hW⟩
    (f := fun p => ∑ j, p j) (by fun_prop)
  have hm' : IsMinRevenue S b W m := ⟨hm, fun q hq => hmin hq⟩
  have hcomp : IsCompact ({p : W → ℝ | InCore S b W p} ∩ {p | ∑ j, p j ≤ ∑ j, m j}) :=
    (core_isCompact hW.1).inter_right (isClosed_le (by fun_prop) continuous_const)
  obtain ⟨p, hp, hmin2⟩ := hcomp.exists_isMinOn ⟨m, hm, le_refl (∑ j, m j)⟩
    (f := fun p => ∑ j, (p j - r j) ^ 2) (by fun_prop)
  exact ⟨p, ⟨hp.1, fun q hq => le_trans hp.2 (hm'.2 q hq)⟩, fun q hq => hmin2 ⟨hq.1, hq.2 m hm⟩⟩

theorem sum_segment (p q : W → ℝ) (ε : ℝ) :
    ∑ j, (p j + ε * (q j - p j)) = ∑ j, p j + ε * (∑ j, q j - ∑ j, p j) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

theorem IsMinRevenue.sum_eq {p q : W → ℝ} (hp : IsMinRevenue S b W p) (hq : IsMinRevenue S b W q) :
    ∑ j, p j = ∑ j, q j := le_antisymm (hp.2 q hq.1) (hq.2 p hp.1)

theorem IsMinRevenue.segment {p q : W → ℝ} (hp : IsMinRevenue S b W p) (hq : IsMinRevenue S b W q)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsMinRevenue S b W (fun j => p j + ε * (q j - p j)) := by
  refine ⟨hp.1.segment hq.1 h0 h1, fun u hu => ?_⟩
  rw [sum_segment, hp.sum_eq hq, sub_self, mul_zero, add_zero]
  exact hq.2 u hu

theorem closest_minRev_unique {r p q : W → ℝ} (hp : IsClosestMinRevenue S b W r p)
    (hq : IsClosestMinRevenue S b W r q) : p = q := by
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

theorem minRevPayment_spec (hW : Efficient S b W) :
    IsClosestMinRevenue S b W (vickrey S b W) (minRevPayment S b W) := by
  have h := exists_closest_minRev hW (vickrey S b W)
  unfold minRevPayment
  rw [dite_eq_left h]
  exact h.choose_spec

theorem minRevPayment_unique {p : W → ℝ} (hp : IsClosestMinRevenue S b W (vickrey S b W) p) :
    minRevPayment S b W = p := by
  have h : ∃ p, IsClosestMinRevenue S b W (vickrey S b W) p := ⟨p, hp⟩
  unfold minRevPayment
  rw [dite_eq_left h]
  exact closest_minRev_unique h.choose_spec hp

/-- `variational` for any set `P` of vectors in place of the core. -/
theorem variational_set {P : (W → ℝ) → Prop} {r p q : W → ℝ}
    (hp : ∀ u, P u → ∑ j, (p j - r j) ^ 2 ≤ ∑ j, (u j - r j) ^ 2) {ε₀ : ℝ} (h0 : 0 < ε₀)
    (hq : ∀ ε, 0 < ε → ε ≤ ε₀ → P fun j => p j + ε * (q j - p j)) :
    ∑ j, (r j - p j) * (q j - p j) ≤ 0 := by
  by_contra hA
  push Not at hA
  set A := ∑ j, (r j - p j) * (q j - p j) with hAdef
  set B := ∑ j, (q j - p j) ^ 2 with hBdef
  have hB : 0 ≤ B := sum_nonneg fun j _ => sq_nonneg _
  have key : ∀ ε, 0 < ε → ε ≤ ε₀ → 2 * A ≤ ε * B := by
    intro ε h1 h2
    have h3 := hp _ (hq ε h1 h2)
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

/-- **Upper bound for the variant.** If the winner `j` raises his bid from `b j` to `x`, his payment
rises by at most `max 1 ((√w + 1) / 4) * (x - b j)`, where `w` is the number of winners. -/
theorem minRevPayment_rise_le (hW : Efficient S b W) (j : W) {x : ℝ} (hx : b j ≤ x) :
    minRevPayment S (Function.update b j x) W j - minRevPayment S b W j ≤
      max 1 ((√(W.card : ℝ) + 1) / 4) * (x - b j) := by
  have hδ : 0 ≤ x - b j := by linarith
  set p := minRevPayment S b W with hpdef
  set p' := minRevPayment S (Function.update b j x) W with hp'def
  have hp : IsClosestMinRevenue S b W (vickrey S b W) p := minRevPayment_spec hW
  have hp' : IsClosestMinRevenue S (Function.update b j x) W
      (vickrey S (Function.update b j x) W) p' := minRevPayment_spec (hW.update j hx)
  have c1 := inCore_iff.1 hp.1.1
  have c2 := inCore_update.1 hp'.1.1
  rcases (hp.1.1.2 j).eq_or_lt with hcap | hcap
  · have h1 : 1 * (x - b j) ≤ max 1 ((√(W.card : ℝ) + 1) / 4) * (x - b j) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hδ
    linarith [c2.2.1]
  · have hpin : InCore S (Function.update b j x) W p :=
      inCore_update.2 ⟨c1.1, by linarith, fun i _ => hp.1.1.2 i⟩
    -- near `p` one can move towards `p'` inside the old core
    obtain ⟨ε₀, hε₀, hseg⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε, 0 < ε → ε ≤ ε₀ → InCore S b W fun i => p i + ε * (p' i - p i) := by
      have hD : 0 < |p' j - p j| + 1 := by positivity
      refine ⟨min 1 ((b j - p j) / (|p' j - p j| + 1)),
        lt_min one_pos (div_pos (by linarith) hD), fun ε h0 h1 => ?_⟩
      have s := inCore_update.1 (hpin.segment hp'.1.1 h0.le (h1.trans (min_le_left _ _)))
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
    -- so the least total payment is the same before and after
    have htot : ∑ i, p' i = ∑ i, p i := by
      refine le_antisymm (hp'.1.2 p hpin) ?_
      have h1 := hp.1.2 _ (hseg ε₀ hε₀ le_rfl)
      rw [sum_segment] at h1
      have h2 : 0 ≤ ε₀ * (∑ i, p' i - ∑ i, p i) := by linarith
      linarith [nonneg_of_mul_nonneg_right h2 hε₀]
    have v1 : ∑ i, (vickrey S b W i - p i) * (p' i - p i) ≤ 0 := by
      refine variational_set (P := IsMinRevenue S b W) hp.2 hε₀ fun ε h0 h1 =>
        ⟨hseg ε h0 h1, fun u hu => ?_⟩
      rw [sum_segment, htot, sub_self, mul_zero, add_zero]
      exact hp.1.2 u hu
    have v2 : ∑ i, (vickrey S (Function.update b j x) W i - p' i) * (p i - p' i) ≤ 0 := by
      refine variational_set (P := IsMinRevenue S (Function.update b j x) W) hp'.2 one_pos
        fun ε h0 h1 => hp'.1.segment ⟨hpin, fun u hu => ?_⟩ h0.le h1
      rw [← htot]; exact hp'.1.2 u hu
    have hsum : ∑ i, (p' i - p i) ^ 2 ≤
        ∑ i, (vickrey S (Function.update b j x) W i - vickrey S b W i) * (p' i - p i) := by
      have : ∑ i, (p' i - p i) ^ 2 -
          ∑ i, (vickrey S (Function.update b j x) W i - vickrey S b W i) * (p' i - p i)
          = ∑ i, (vickrey S (Function.update b j x) W i - p' i) * (p i - p' i)
            + ∑ i, (vickrey S b W i - p i) * (p' i - p i) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      linarith
    have hzero : ∑ i, (p' i - p i) = 0 := by rw [Finset.sum_sub_distrib, htot, sub_self]
    rw [← Finset.add_sum_erase _ _ (mem_univ j)] at hzero
    rw [← Finset.add_sum_erase _ _ (mem_univ j), ← Finset.add_sum_erase _ _ (mem_univ j),
      (vickrey_update j hx j).1 rfl, sub_self, zero_mul, zero_add] at hsum
    have hterm : ∑ i ∈ univ.erase j,
        (vickrey S (Function.update b j x) W i - vickrey S b W i) * (p' i - p i) ≤
        ∑ i ∈ univ.erase j,
          ((p' i - p i) ^ 2 - (x - b j) / 2 * (p' i - p i) + (x - b j) ^ 2 / 16) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨h1, h2⟩ := (vickrey_update (S := S) j hx i).2 (Finset.mem_erase.1 hi).1
      nlinarith [sq_nonneg ((p' i - p i) - ((x - b j) / 2 +
        (vickrey S (Function.update b j x) W i - vickrey S b W i)) / 2),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    have hcard : ((univ.erase j).card : ℝ) = (W.card : ℝ) - 1 := by
      have h1 : 0 < W.card := Finset.card_pos.2 ⟨j, j.2⟩
      rw [Finset.card_erase_of_mem (mem_univ j), Finset.card_univ, Fintype.card_coe,
        Nat.cast_sub h1, Nat.cast_one]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, hcard] at hterm
    have hrest : ∑ i ∈ univ.erase j, (p' i - p i) = -(p' j - p j) := by linarith
    rw [hrest] at hterm
    have hw : (0 : ℝ) ≤ (W.card : ℝ) := by positivity
    have hsq : (p' j - p j - (x - b j) / 4) ^ 2 ≤ (√(W.card : ℝ) / 4 * (x - b j)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hw]; linarith
    have h1 := (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by positivity))
    calc p' j - p j ≤ (√(W.card : ℝ) + 1) / 4 * (x - b j) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ

/-- Under the variant the payment rises no faster than the bid when there are at most nine
winners. -/
theorem minRev_true_of_card_le_nine (hW : Efficient S b W) (h9 : W.card ≤ 9) (j : W) {x : ℝ}
    (hx : b j ≤ x) :
    minRevPayment S (Function.update b j x) W j - minRevPayment S b W j ≤ x - b j := by
  have h1 := minRevPayment_rise_le hW j hx
  have h2 : (√(W.card : ℝ) + 1) / 4 ≤ 1 := by
    have h3 : (W.card : ℝ) ≤ 9 := by exact_mod_cast h9
    have h4 : √(W.card : ℝ) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    linarith
  rwa [max_eq_left h2, one_mul] at h1

end CoreAuction
