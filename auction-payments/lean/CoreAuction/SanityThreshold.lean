import CoreAuction.Sanity
import CoreAuction.MinRevThreshold

/-!
# Sanity checks for the threshold files (not used in the theorems)
-/

open Finset

namespace CoreAuction

/-- In the paper's small example (bids `8`, `8`, `10`) the variant also gives `5` and `5`. -/
theorem Toy.paper_minRevPayment : minRevPayment Toy.S (Toy.bids 8) Toy.W Toy.w0 = 5 ∧
    minRevPayment Toy.S (Toy.bids 8) Toy.W Toy.w1 = 5 := by
  have hs := payment_spec (Toy.efficient (le_refl (8 : ℝ)))
  obtain ⟨h0, h1⟩ := Toy.paper_payment
  have h : IsClosestMinRevenue Toy.S (Toy.bids 8) Toy.W (vickrey Toy.S (Toy.bids 8) Toy.W)
      (payment Toy.S (Toy.bids 8) Toy.W) := by
    refine ⟨⟨hs.1, fun q hq => ?_⟩, fun q hq => hs.2 q hq.1⟩
    rw [Toy.sum_winners, Toy.sum_winners, h0, h1]
    have := ((Toy.core_iff q).1 hq).2.2
    linarith
  rw [minRevPayment_unique h]
  exact ⟨h0, h1⟩

/-- The core can contain points with different totals, so asking for the least total is a real
condition: in the example `Six` the prices of the quadratic rule and the bids are both in the core. -/
theorem Six.core_totals : InCore Six.S (Six.bids 10) Six.W (fun i => Six.price 10 i) ∧
    InCore Six.S (Six.bids 10) Six.W (fun i => Six.bids 10 i) ∧
    ∑ i : Six.W, Six.price 10 i < ∑ i : Six.W, Six.bids 10 i := by
  refine ⟨Six.price_inCore (by norm_num) le_rfl,
    bids_inCore ((Six.efficient_iff (by norm_num) _).2 rfl), ?_⟩
  rw [Finset.sum_coe_sort Six.W (Six.price 10), Finset.sum_coe_sort Six.W (Six.bids 10)]
  simp [Six.W, Six.price, Six.bids]
  norm_num

/-- Wrong numbers are refuted: buyer `0` pays `9` and not `10` at the bid `10`; under the variant he
pays `16/5` and not `3` at the bid `4`. -/
theorem wrong_numbers_refuted : payment Six.S (Six.bids 10) Six.W Six.buyer0 ≠ 10 ∧
    minRevPayment Ten.S (Ten.bids 4) Ten.W Ten.buyer0 ≠ 3 := by
  rw [Six.payment_buyer0 (by norm_num) le_rfl, Ten.minRevPayment_buyer0 (by norm_num) le_rfl]
  norm_num

/-- The thresholds in numbers: five winners are safe, six are not; nine and ten for the variant. -/
theorem thresholds : IncrementHolds 5 ∧ ¬ IncrementHolds 6 ∧ MinRevIncrementHolds 9 ∧
    ¬ MinRevIncrementHolds 10 := by
  rw [increment_holds_iff, increment_holds_iff, minRev_increment_holds_iff,
    minRev_increment_holds_iff]
  norm_num

end CoreAuction
