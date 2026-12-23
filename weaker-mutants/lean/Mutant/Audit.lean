import Mutant.Clusters
import Mutant.Neutral

/-! Prints the definitions, the final statements and the axioms they rest on.
Allowed: propext, Classical.choice, Quot.sound. -/

open Mutant

#print IsNetwork
#print fitness
#print stepChance
#print after
#print allMutants
#print fixation
#print fixationFrom
#print IsSolution
#print temperature
#print randomStart
#print temperatureStart
#print gap
#print fourPlaces
#print clusters
#print SolutionTheorem
#print TheoremA
#print TheoremB
#print TheoremC
#print TheoremD
#check (solution_theorem : SolutionTheorem)
#check (theorem_A : TheoremA)
#check (theorem_B : TheoremB)
#check (theorem_C : TheoremC)
#check (theorem_D : TheoremD)
#check @stepChance_nonneg
#check @stepChance_sum
#check @allMutants_tendsto
#check @fixation_mean
#check @gap_eq
#check @four_solution
#check four_gap_exact
#check four_values
#check @clusters_of_four
#check @clusters_gap
#check @well_mixed
#print axioms solution_theorem
#print axioms theorem_A
#print axioms theorem_B
#print axioms theorem_C
#print axioms theorem_D
#print axioms allMutants_tendsto
#print axioms fixation_mean
#print axioms gap_eq
#print axioms four_solution
#print axioms four_gap_exact
#print axioms four_values
#print axioms clusters_of_four
#print axioms well_mixed
