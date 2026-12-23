import CoreAuction.Threshold

/-! This file must FAIL to compile. It repeats the end of the proof of the threshold with the wrong
number `6` instead of `5`. -/

open CoreAuction

example (w : ℕ) (hw : w ≤ 6) : IncrementHolds w := by
  rintro M N _ _ _ _ S b W j x hcard - hx hW -
  exact conjecture_true_of_card_le_five hW (by omega) j hx.le
