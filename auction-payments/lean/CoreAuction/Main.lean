import CoreAuction.Example

/-!
# The conjecture is false
-/

open Finset

namespace CoreAuction

open Example

/-- **The counterexample in one statement.** For every bid `t` of buyer `0` between `3` and `4`: all
bundles are nonempty, all bids are positive, the buyers `0..6` are the one and only efficient coalition, and buyer `0` pays
`(6 t - 8) / 5`. -/
theorem counterexample {t : ℝ} (h3 : 3 ≤ t) (h4 : t ≤ 4) :
    (∀ i, (S i).Nonempty) ∧ (∀ i, 0 < bids t i) ∧ (∀ T, Efficient S (bids t) T ↔ T = W) ∧
      payment S (bids t) W buyer0 = (6 * t - 8) / 5 :=
  ⟨by decide, bids_pos (by linarith), fun _ => ⟨efficient_unique (by linarith), fun h =>
    h ▸ efficient (by linarith)⟩, payment_buyer0 h3 h4⟩

/-- The same without the function `payment`: whatever core vectors `p`, `p'` are closest to the
Vickrey vectors for the bids `3` and `4` of buyer `0`, he pays `2` in `p` and `16/5` in `p'`, and
such vectors exist. The bid rises by `1` and the payment by `6/5`. -/
theorem counterexample_relational :
    (∃ p, IsClosestCorePoint S (bids 3) W (vickrey S (bids 3) W) p) ∧
    (∃ p', IsClosestCorePoint S (bids 4) W (vickrey S (bids 4) W) p') ∧
    ∀ p p', IsClosestCorePoint S (bids 3) W (vickrey S (bids 3) W) p →
      IsClosestCorePoint S (bids 4) W (vickrey S (bids 4) W) p' →
      p buyer0 = 2 ∧ p' buyer0 = 16 / 5 := by
  refine ⟨exists_closest (efficient (by norm_num)) _, exists_closest (efficient (by norm_num)) _,
    fun p p' hp hp' => ⟨?_, ?_⟩⟩
  · rw [← payment_unique hp, payment_buyer0 (by norm_num) (by norm_num)]; norm_num
  · rw [← payment_unique hp', payment_buyer0 (by norm_num) (by norm_num)]; norm_num

/-- **The conjecture (increment form) is false.** -/
theorem conjecture_false : ¬ PaymentRisesNoFasterThanBid := by
  intro h
  have h1 := h (Fin 7) (Fin 15) S (bids 3) W buyer0 4 (fun i => (bids_pos (by norm_num) i).le)
    (by simp [bids, buyer0]; norm_num) (efficient (by norm_num))
    (by rw [update_bids]; exact efficient (by norm_num))
  rw [update_bids, payment_buyer0 (by norm_num) (by norm_num),
    payment_buyer0 (by norm_num) (by norm_num)] at h1
  simp [bids, buyer0] at h1
  norm_num at h1

/-- Right-hand derivative `6/5` at every bid `t` with `3 ≤ t < 4`. -/
theorem hasDerivWithinAt_payment {t : ℝ} (h3 : 3 ≤ t) (h4 : t < 4) :
    HasDerivWithinAt (fun x => payment S (Function.update (bids t) buyer0 x) W buyer0) (6 / 5)
      (Set.Ici t) t := by
  have h1 : HasDerivWithinAt (fun x : ℝ => (6 * x - 8) / 5) (6 / 5) (Set.Ici t) t := by
    have := (((hasDerivAt_id t).const_mul 6).sub_const 8).div_const 5
    simpa using this.hasDerivWithinAt
  refine h1.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h4)] with x hx hx'
    rw [update_bids, payment_buyer0 (h3.trans hx) (le_of_lt hx')]
  · rw [update_bids, payment_buyer0 h3 h4.le]

/-- Two-sided derivative `6/5` at every bid `t` with `3 < t < 4`. -/
theorem hasDerivAt_payment {t : ℝ} (h3 : 3 < t) (h4 : t < 4) :
    HasDerivAt (fun x => payment S (Function.update (bids t) buyer0 x) W buyer0) (6 / 5) t := by
  have h1 : HasDerivAt (fun x : ℝ => (6 * x - 8) / 5) (6 / 5) t := by
    simpa using (((hasDerivAt_id t).const_mul 6).sub_const 8).div_const 5
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds h3, Iio_mem_nhds h4] with x hx hx'
  rw [update_bids, payment_buyer0 (le_of_lt hx) (le_of_lt hx')]

/-- **The conjecture (derivative form) is false.** -/
theorem derivative_conjecture_false : ¬ MarginalIncentiveAtMostOne := by
  intro h
  have h1 := h (Fin 7) (Fin 15) S (bids 3) W buyer0 (6 / 5)
    (fun i => (bids_pos (by norm_num) i).le) (efficient (by norm_num))
    (by
      have e : bids 3 (buyer0 : Fin 15) = 3 := by simp [bids, buyer0]
      rw [e]; exact hasDerivWithinAt_payment le_rfl (by norm_num))
  norm_num at h1

end CoreAuction
