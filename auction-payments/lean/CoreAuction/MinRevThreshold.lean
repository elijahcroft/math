import CoreAuction.Threshold
import CoreAuction.TenWinners

/-!
# The threshold for the minimum-revenue variant: `w` winners are safe if and only if `w ≤ 9`

The paper does not conjecture anything about this variant in general.
-/

open Finset

namespace CoreAuction

/-- The increment statement for the minimum-revenue variant, with exactly `w` winners. -/
def MinRevIncrementHolds (w : ℕ) : Prop :=
  ∀ (M N : Type) [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (S : N → Finset M) (b : N → ℝ) (W : Finset N) (j : W) (x : ℝ), W.card = w →
    (∀ i, 0 ≤ b i) → b j < x →
    Efficient S b W → Efficient S (Function.update b j x) W →
    minRevPayment S (Function.update b j x) W j - minRevPayment S b W j ≤ x - b j

/-- The derivative statement for the minimum-revenue variant, with exactly `w` winners. -/
def MinRevDerivativeHolds (w : ℕ) : Prop :=
  ∀ (M N : Type) [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (S : N → Finset M) (b : N → ℝ) (W : Finset N) (j : W) (m : ℝ), W.card = w →
    (∀ i, 0 ≤ b i) → Efficient S b W →
    HasDerivWithinAt (fun x => minRevPayment S (Function.update b j x) W j) m
      (Set.Ici (b j)) (b j) →
    m ≤ 1

/-- **The same for the minimum-revenue variant, for every number `w ≥ 10` of winners.** Buyer `j` pays
`(36 t - 32) / 35` for every bid `t` between `3` and `4`. -/
theorem minRev_counterexample_every_w (w : ℕ) (hw : 10 ≤ w) :
    ∃ (M N : Type) (_ : Fintype M) (_ : DecidableEq M) (_ : Fintype N) (_ : DecidableEq N)
      (S : N → Finset M) (b : N → ℝ) (W : Finset N) (j : W),
      W.card = w ∧ (∀ i, (S i).Nonempty) ∧ b j = 3 ∧
      ∀ t, 3 ≤ t → t ≤ 4 → (∀ i, 0 < Function.update b j t i) ∧
        (∀ T, Efficient S (Function.update b j t) T ↔ T = W) ∧
        minRevPayment S (Function.update b j t) W j = (36 * t - 32) / 35 := by
  refine ⟨Fin 10 ⊕ Fin (w - 10), Fin 16 ⊕ Fin (w - 10), inferInstance, inferInstance, inferInstance,
    inferInstance, padS Ten.S, padB (Ten.bids 3) (fun _ => 1), padW Ten.W, padOld Ten.buyer0,
    ?_, ?_, rfl, fun t h3 h4 => ?_⟩
  · rw [card_padW, Fintype.card_fin, show Ten.W.card = 10 by decide]; omega
  · have h : ∀ i, (Ten.S i).Nonempty := by decide
    rintro (i | k)
    · simpa [padS] using h i
    · simp [padS]
  · have e : Function.update (padB (Ten.bids 3) fun _ : Fin (w - 10) => (1 : ℝ))
        ((padOld Ten.buyer0 : (padW Ten.W : Finset (Fin 16 ⊕ Fin (w - 10)))) :
          Fin 16 ⊕ Fin (w - 10)) t = padB (Ten.bids t) fun _ => 1 := by
      rw [← Ten.update_bids 3 t]; exact update_padB _ _
    have h0 : 0 < t := by linarith
    have hE := Ten.efficient_iff h0
    rw [e]
    refine ⟨?_, efficient_pad_iff hE fun _ => one_pos, ?_⟩
    · rintro (i | k)
      · exact Ten.bids_pos h0 i
      · exact one_pos
    · rw [minRevPayment_pad ((hE _).2 rfl) (fun _ => zero_le_one), Ten.minRevPayment_buyer0 h3 h4]

/-- **Exact threshold for the minimum-revenue variant, increment form.** -/
theorem minRev_increment_holds_iff (w : ℕ) : MinRevIncrementHolds w ↔ w ≤ 9 := by
  constructor
  · intro h
    by_contra hw
    obtain ⟨M, N, _, _, _, _, S, b, W, j, hcard, -, hbj, ht⟩ :=
      minRev_counterexample_every_w w (by omega)
    obtain ⟨h1, h2, h3⟩ := ht 3 le_rfl (by norm_num)
    obtain ⟨-, h5, h6⟩ := ht 4 (by norm_num) le_rfl
    have e : Function.update b j 3 = b := by rw [← hbj, Function.update_eq_self]
    rw [e] at h1 h2 h3
    have := h M N S b W j 4 hcard (fun i => (h1 i).le) (by rw [hbj]; norm_num) ((h2 W).2 rfl)
      ((h5 W).2 rfl)
    rw [h6, h3, hbj] at this
    norm_num at this
  · rintro hw M N _ _ _ _ S b W j x hcard - hx hW -
    exact minRev_true_of_card_le_nine hW (by omega) j hx.le

/-- **Exact threshold for the minimum-revenue variant, derivative form.** -/
theorem minRev_derivative_holds_iff (w : ℕ) : MinRevDerivativeHolds w ↔ w ≤ 9 := by
  constructor
  · intro h
    by_contra hw
    obtain ⟨M, N, _, _, _, _, S, b, W, j, hcard, -, hbj, ht⟩ :=
      minRev_counterexample_every_w w (by omega)
    obtain ⟨h1, h2, -⟩ := ht 3 le_rfl (by norm_num)
    have e : Function.update b j 3 = b := by rw [← hbj, Function.update_eq_self]
    rw [e] at h1 h2
    have := h M N S b W j (36 / 35) hcard (fun i => (h1 i).le) ((h2 W).2 rfl) (by
      rw [hbj]
      exact hasDeriv_of_affine (by norm_num : (3 : ℝ) < 4) fun x h3 h4 => (ht x h3 h4).2.2)
    norm_num at this
  · rintro hw M N _ _ _ _ S b W j m hcard - hW hd
    refine deriv_le_one (fun x hx => ?_) hd
    have := minRev_true_of_card_le_nine hW (by omega) j hx.le
    simpa only [Function.update_eq_self] using this

end CoreAuction
