import BoldPlay.Main
import BoldPlay.Model
import BoldPlay.Examples

/-! Prints the final statements and the axioms they rest on.
Allowed: propext, Classical.choice, Quot.sound. -/

open BoldPlay

#print afterWin
#print afterLoss
#print Strategy
#print placed
#print chance
#print success
#print bold
#print BoldIsOptimal
#print best
#print reach
#print MainTheorem
#print FairSmall
#print FairOne
#print FairLarge
#print SmallChance
#print HighInflation
#print LowInflation
#print LargeGain
#print NoInflation
#print SameQuestion
#check (main_theorem : MainTheorem)
#check (fair_small : FairSmall)
#check (fair_one : FairOne)
#check (fair_large_never : FairLarge)
#check (small_chance : SmallChance)
#check (high_inflation : HighInflation)
#check (low_inflation : LowInflation)
#check (large_gain : LargeGain)
#check (no_inflation : NoInflation)
#check (same_question : SameQuestion)
#check @exists_exponent
#check @test_of_optimal
#check @chance_is_probability
#check @weight_sum
#check @Examples.never_bet
#check @Examples.bold_at_p
#check @Examples.fair_good
#check @Examples.fair_critical
#check @Examples.fair_below_critical
#check @Examples.fair_two
#check @Examples.subfair_good
#check @Examples.subfair_bad
#check @Examples.large_gain_good
#print axioms main_theorem
#print axioms fair_small
#print axioms fair_one
#print axioms fair_large_never
#print axioms small_chance
#print axioms high_inflation
#print axioms low_inflation
#print axioms large_gain
#print axioms no_inflation
#print axioms same_question
#print axioms exists_exponent
#print axioms test_of_optimal
#print axioms chance_is_probability
#print axioms weight_sum
#print axioms Examples.never_bet
#print axioms Examples.bold_at_p
#print axioms Examples.fair_good
#print axioms Examples.fair_critical
#print axioms Examples.fair_below_critical
#print axioms Examples.fair_two
#print axioms Examples.subfair_good
#print axioms Examples.subfair_bad
#print axioms Examples.large_gain_good
