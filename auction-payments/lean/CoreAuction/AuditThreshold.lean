import CoreAuction.SanityThreshold

/-! Prints the threshold statements and the axioms they rest on. -/

open CoreAuction

#print IncrementHolds
#print DerivativeHolds
#check @increment_holds_iff
#print axioms increment_holds_iff
#check @derivative_holds_iff
#print axioms derivative_holds_iff
#check @conjecture_iff_forall
#print axioms conjecture_iff_forall
#check @derivative_conjecture_iff_forall
#print axioms derivative_conjecture_iff_forall
#check @counterexample_every_w
#print axioms counterexample_every_w
#check @payment_pad
#print axioms payment_pad
#print IsMinRevenue
#print IsClosestMinRevenue
#print MinRevIncrementHolds
#print MinRevDerivativeHolds
#check @minRevPayment_spec
#print axioms minRevPayment_spec
#check @minRevPayment_unique
#print axioms minRevPayment_unique
#check @minRevPayment_rise_le
#print axioms minRevPayment_rise_le
#check @minRev_increment_holds_iff
#print axioms minRev_increment_holds_iff
#check @minRev_derivative_holds_iff
#print axioms minRev_derivative_holds_iff
#check @minRev_counterexample_every_w
#print axioms minRev_counterexample_every_w
#print axioms Toy.paper_minRevPayment
#print axioms Six.core_totals
#print axioms wrong_numbers_refuted
#print axioms thresholds
