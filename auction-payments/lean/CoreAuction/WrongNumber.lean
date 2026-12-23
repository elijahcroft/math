import CoreAuction.Main

/-! This file must FAIL to compile. It repeats the proof of the payment at the bid `4`, which is
`16/5`, with the wrong number `17/5`. -/

open CoreAuction CoreAuction.Example

example : payment S (bids 4) W buyer0 = 17 / 5 := by
  rw [payment_buyer0 (by norm_num) (by norm_num)]; norm_num
