import Hiring.Main
import Hiring.Model
import Hiring.Examples

/-! Prints the definitions, the final statements and the axioms they rest on.
Allowed: propext, Classical.choice, Quot.sound. -/

open Hiring

#print Order
#print relRank
#print Notes
#print Policy
#print chance
#print success
#print threshold
#print MainTheorem
#print CoinPolicy
#print coinChance
#print coinSuccess
#print CoinTheorem
#print wins
#print weight
#print SuccessIsProbability
#print NotesAreEnough
#print Examples.sure
#print Examples.fourth
#print Examples.clever
#check (main_theorem : MainTheorem)
#check (coin_theorem : CoinTheorem)
#check (success_is_probability : SuccessIsProbability)
#check (notes_are_enough : NotesAreEnough)
#check @Examples.classical_three
#check @Examples.one_applicant
#check Examples.condition_needed
#print axioms main_theorem
#print axioms coin_theorem
#print axioms success_is_probability
#print axioms notes_are_enough
#print axioms Examples.classical_three
#print axioms Examples.one_applicant
#print axioms Examples.condition_needed
