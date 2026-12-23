import CoreAuction.Main
import CoreAuction.Bound

/-!
# Sanity checks on the definitions (not used in the theorems)

The paper's own example: two items, two small buyers who want one item each and bid `8`, one big
buyer who wants both and bids `10`. The paper says the small buyers win and the Vickrey prices are
`2` and `2`, which the big buyer may find unfair. Here the first small buyer bids `x`.
-/

open Finset

namespace CoreAuction.Toy

def S : Fin 3 → Finset (Fin 2) := ![{0}, {1}, {0, 1}]
def bids (x : ℝ) : Fin 3 → ℝ := ![x, 8, 10]
def W : Finset (Fin 3) := {0, 1}
def w0 : W := ⟨0, by decide⟩
def w1 : W := ⟨1, by decide⟩

theorem feasible_iff : ∀ T, Feasible S T ↔ T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {2} ∨ T = {0, 1} := by
  decide +kernel

theorem efficient {x : ℝ} (h8 : 8 ≤ x) : Efficient S (bids x) W := by
  refine ⟨by decide, fun T hT => ?_⟩
  rcases (feasible_iff T).1 hT with rfl | rfl | rfl | rfl | rfl <;> simp [bids, W] <;> linarith

theorem vickrey0 (x : ℝ) : vickrey S (bids x) W w0 = 2 := by
  refine (vickrey_isGreatest w0).unique ⟨⟨{2}, by decide, by decide, ?_⟩, ?_⟩
  · rw [show W.erase (w0 : Fin 3) = {1} by decide]; simp [bids]; norm_num
  · rintro y ⟨T, hT, h0, rfl⟩
    rw [show W.erase (w0 : Fin 3) = {1} by decide]
    rcases (feasible_iff T).1 hT with rfl | rfl | rfl | rfl | rfl <;>
      simp [bids, w0] at h0 ⊢
    all_goals norm_num

theorem vickrey1 {x : ℝ} (h10 : x ≤ 10) : vickrey S (bids x) W w1 = 10 - x := by
  refine (vickrey_isGreatest w1).unique ⟨⟨{2}, by decide, by decide, ?_⟩, ?_⟩
  · rw [show W.erase (w1 : Fin 3) = {0} by decide]; simp [bids]
  · rintro y ⟨T, hT, h0, rfl⟩
    rw [show W.erase (w1 : Fin 3) = {0} by decide]
    rcases (feasible_iff T).1 hT with rfl | rfl | rfl | rfl | rfl <;>
      simp [bids, w1] at h0 ⊢
    all_goals linarith

/-- With both small bids equal to `8` the Vickrey prices are `2` and `2`, as in the paper. -/
theorem paper_vickrey : vickrey S (bids 8) W w0 = 2 ∧ vickrey S (bids 8) W w1 = 2 :=
  ⟨vickrey0 8, by rw [vickrey1 (by norm_num)]; norm_num⟩

theorem sum_winners (f : W → ℝ) : ∑ i, f i = f w0 + f w1 := by
  have : (univ : Finset W) = {w0, w1} := by decide
  rw [this, Finset.sum_pair (by decide)]

/-- The big buyer blocks the Vickrey outcome, so the Vickrey vector is not in the core. The core is
therefore not the set of all price vectors. -/
theorem paper_blocked : Blocks S (bids 8) W (vickrey S (bids 8) W) {2} ∧
    ¬ InCore S (bids 8) W (vickrey S (bids 8) W) := by
  have h : Blocks S (bids 8) W (vickrey S (bids 8) W) {2} := by
    refine ⟨by decide, ?_⟩
    rw [sum_winners, paper_vickrey.1, paper_vickrey.2, sum_singleton,
      dite_eq_right (by decide : (2 : Fin 3) ∉ W)]
    simp [bids]; norm_num
  exact ⟨h, fun hc => hc.1 _ h⟩

/-- The core here: `0 ≤ p₀ ≤ x`, `0 ≤ p₁ ≤ 8`, `p₀ + p₁ ≥ 10`. -/
theorem core_iff {x : ℝ} (p : W → ℝ) : InCore S (bids x) W p ↔
    (0 ≤ p w0 ∧ p w0 ≤ x) ∧ (0 ≤ p w1 ∧ p w1 ≤ 8) ∧ 10 ≤ p w0 + p w1 := by
  have hall : ∀ P : W → Prop, (∀ i, P i) ↔ P w0 ∧ P w1 := fun P =>
    ⟨fun h => ⟨h _, h _⟩, fun h i => by
      have : ∀ i : W, i = w0 ∨ i = w1 := by decide
      rcases this i with rfl | rfl
      exacts [h.1, h.2]⟩
  rw [inCore_iff, hall]
  simp only [Finset.sum_filter, sum_winners, feasible_iff]
  have e1 : ({0} : Finset (Fin 3)) \ W = ∅ := by decide
  have e2 : ({1} : Finset (Fin 3)) \ W = ∅ := by decide
  have e3 : ({2} : Finset (Fin 3)) \ W = {2} := by decide
  have e4 : ({0, 1} : Finset (Fin 3)) \ W = ∅ := by decide
  constructor
  · rintro ⟨h, h0, h1⟩
    have a := h {0} (by simp)
    have b := h {1} (by simp)
    have c := h {2} (by simp)
    rw [e1] at a; rw [e2] at b; rw [e3] at c
    simp [w0, w1, bids] at a b c h0 h1
    exact ⟨⟨b, h0⟩, ⟨a, h1⟩, c⟩
  · rintro ⟨⟨a, h0⟩, ⟨b, h1⟩, c⟩
    refine ⟨?_, by simpa [w0, bids] using h0, by simpa [w1, bids] using h1⟩
    rintro C (rfl | rfl | rfl | rfl | rfl)
    · simp; linarith
    · rw [e1]; simpa [w0, w1] using b
    · rw [e2]; simpa [w0, w1] using a
    · rw [e3]; simpa [w0, w1, bids] using c
    · rw [e4]; simp [w0, w1]

/-- The payments in the paper's example, when the first small buyer bids `x` between `8` and `10`:
he pays `1 + x / 2`, the other `9 - x / 2`. At `x = 8` both pay `5`. His payment rises half as fast
as his bid, so here the conjectured inequality is true (and not an equality). -/
theorem payment_eq {x : ℝ} (h8 : 8 ≤ x) (h10 : x ≤ 10) :
    payment S (bids x) W w0 = 1 + x / 2 ∧ payment S (bids x) W w1 = 9 - x / 2 := by
  have h : IsClosestCorePoint S (bids x) W (vickrey S (bids x) W)
      (fun i => if i = w0 then 1 + x / 2 else 9 - x / 2) := by
    have h01 : w1 ≠ w0 := by decide
    constructor
    · rw [core_iff]; simp only [ite_true, ite_eq_right h01]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
    · intro q hq
      rw [core_iff] at hq
      rw [sum_winners, sum_winners]
      simp only [ite_true, ite_eq_right h01, vickrey0 x, vickrey1 h10]
      nlinarith [sq_nonneg (q w0 - q w1 - (x - 8)), mul_nonneg (by linarith : 0 ≤ x - 2)
        (by linarith [hq.2.2] : 0 ≤ q w0 + q w1 - 10), sq_nonneg (q w0 + q w1 - 10)]
  rw [payment_unique h]
  exact ⟨by simp, by simp [show w1 ≠ w0 by decide]⟩

theorem paper_payment : payment S (bids 8) W w0 = 5 ∧ payment S (bids 8) W w1 = 5 := by
  obtain ⟨h0, h1⟩ := payment_eq le_rfl (by norm_num : (8 : ℝ) ≤ 10)
  rw [h0, h1]; norm_num

end CoreAuction.Toy

namespace CoreAuction

open Example

/-- A wrong number is refuted: at the bid `4` buyer `0` does not pay `17/5`. -/
theorem wrong_number_refuted : payment S (bids 4) W buyer0 ≠ 17 / 5 := by
  rw [payment_buyer0 (by norm_num) (by norm_num)]; norm_num

/-- In the counterexample the proved bound `max 1 (√6 / 2) = 1.2247...` is respected by `6/5`. -/
theorem bound_consistent : (6 : ℝ) / 5 ≤ max 1 (√((W.card : ℝ) - 1) / 2) := by
  have h1 : W.card = 7 := by decide
  have h2 : (12 : ℝ) / 5 ≤ √6 := Real.le_sqrt_of_sq_le (by norm_num)
  refine le_trans ?_ (le_max_right _ _)
  rw [h1]; norm_num at h2 ⊢; linarith

end CoreAuction
