import CoreAuction.Sanity

/-! Prints the final statements and the axioms they rest on. -/

open CoreAuction

#print PaymentRisesNoFasterThanBid
#print MarginalIncentiveAtMostOne
#check @conjecture_false
#print axioms conjecture_false
#check @derivative_conjecture_false
#print axioms derivative_conjecture_false
#check @counterexample
#print axioms counterexample
#check @counterexample_relational
#print axioms counterexample_relational
#check @hasDerivAt_payment
#print axioms hasDerivAt_payment
#check @payment_spec
#print axioms payment_spec
#check @payment_unique
#print axioms payment_unique
#check @vickrey_isGreatest
#print axioms vickrey_isGreatest
#check @increment_implies_derivative
#print axioms increment_implies_derivative
#check @payment_rise_le
#print axioms payment_rise_le
#check @conjecture_true_of_card_le_five
#print axioms conjecture_true_of_card_le_five
#check @Toy.paper_vickrey
#print axioms Toy.paper_vickrey
#check @Toy.paper_blocked
#print axioms Toy.paper_blocked
#check @Toy.paper_payment
#print axioms Toy.paper_payment
#print axioms wrong_number_refuted
#print axioms bound_consistent
