import Feldman.Examples

/-! Prints the final statements and the axioms they rest on.
Allowed: propext, Classical.choice, Quot.sound. -/

open Feldman

#print Bandit
#print Strategy
#print earlier
#print wins
#print Outcome
#print Bandit.winChance
#print Bandit.resultChance
#print Bandit.outcomeChance
#print Bandit.chance
#print Bandit.condChance
#print atLeast
#print seen
#print special
#print Bandit.good
#print Bandit.IsGreedy
#print Bandit.expectedWins
#print GreedyIsBest
#print GreedyExists
#print GreedyBeatsRandom
#print GreedyBestOnAverage
#print ChancesAreChances
#print PosteriorIsBayes
#print GreedyIfSpecialIsBetter
#print GreedyIfSpecialIsWorse
#check (greedy_is_best : GreedyIsBest)
#check (greedy_exists : GreedyExists)
#check (greedy_beats_random : GreedyBeatsRandom)
#check (greedy_best_on_average : GreedyBestOnAverage)
#check (chances_are_chances : ChancesAreChances)
#check (posterior_is_bayes : PosteriorIsBayes)
#check (greedy_if_special_is_better : GreedyIfSpecialIsBetter)
#check (greedy_if_special_is_worse : GreedyIfSpecialIsWorse)
#check @increment
#check @val_le_val
#check @Examples.record_append
#check @Examples.switch_greedy
#check @Examples.switch_chance
#check @Examples.paper_best
#check @Examples.stay_chance
#check @Examples.posterior_after_loss
#check @Examples.three_better
#check @Examples.three_worse
#check @Examples.tie
#print axioms greedy_is_best
#print axioms greedy_exists
#print axioms greedy_beats_random
#print axioms greedy_best_on_average
#print axioms chances_are_chances
#print axioms posterior_is_bayes
#print axioms greedy_if_special_is_better
#print axioms greedy_if_special_is_worse
#print axioms increment
#print axioms val_le_val
#print axioms Examples.record_append
#print axioms Examples.switch_greedy
#print axioms Examples.switch_chance
#print axioms Examples.paper_best
#print axioms Examples.stay_chance
#print axioms Examples.posterior_after_loss
#print axioms Examples.three_better
#print axioms Examples.three_worse
#print axioms Examples.tie
