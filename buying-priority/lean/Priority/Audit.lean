import Priority.Main
import Priority.OneClass
import Priority.Examples

/-! Prints the definitions, the final statements and the axioms they rest on.
Allowed: propext, Classical.choice, Quot.sound. -/

open Priority

#print Queue
#print L
#print IsWait
#print IsEquilibrium
#print WaitExistsUnique
#print ClosedForm
#print ExactlyOneEquilibrium
#print ExactlyOneEquilibriumAnyCosts
#print EquilibriumOrdered
#print NothingIsNotBetter
#print V
#print IsSymmetricEquilibrium
#print OneClassTheorem
#print Examples.pair
#check (wait_exists_unique : WaitExistsUnique)
#check (closed_form : ClosedForm)
#check (exactly_one_equilibrium : ExactlyOneEquilibrium)
#check (exactly_one_equilibrium_any_costs : ExactlyOneEquilibriumAnyCosts)
#check (equilibrium_ordered : EquilibriumOrdered)
#check (nothing_is_not_better : NothingIsNotBetter)
#check (one_class : OneClassTheorem)
#check @Examples.single
#check @Examples.pair_equilibrium
#check @Examples.V_balance
#check @Examples.no_equilibrium
#print axioms wait_exists_unique
#print axioms closed_form
#print axioms exactly_one_equilibrium
#print axioms exactly_one_equilibrium_any_costs
#print axioms equilibrium_ordered
#print axioms nothing_is_not_better
#print axioms one_class
#print axioms Examples.single
#print axioms Examples.pair_equilibrium
#print axioms Examples.V_balance
#print axioms Examples.no_equilibrium
