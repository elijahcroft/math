import SumDiff.Main
import SumDiff.Examples

/-! Prints the definitions, the final statements and the axioms they rest on.
Allowed: propext, Classical.choice, Quot.sound. -/

open SumDiff

#print sums
#print differences
#print sumIndex
#print diffIndex
#print IndicesAreAttained
#print MainTheorem
#print Conjecture
#print ballGraph
#print start
#print radius
#check (main_theorem : MainTheorem)
#check (conjecture_false : ¬ Conjecture)
#check (indices_are_attained : IndicesAreAttained)
#check Examples.sumIndex_triangle
#check Examples.diffIndex_triangle
#print axioms main_theorem
#print axioms conjecture_false
#print axioms indices_are_attained
#print axioms Examples.sumIndex_triangle
#print axioms Examples.diffIndex_triangle
