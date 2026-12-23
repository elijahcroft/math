import Search.Walk
import Search.Criterion
import Search.Example

/-! Prints the definitions, the final statements and the axioms they rest on.
Allowed: propext, Classical.choice, Quot.sound. -/

open Search

#print Ray
#print Ray.other
#print Hiding
#print Hiding.F
#print Hiding.p
#print Leg
#print position
#print firstTime
#print IsSearch
#print meanTime
#print Optimal
#print finishFirst
#print SimplySearchable
#print bound
#print ForwardBiased
#print Criterion
#print exampleHiding
#print exampleSearch
#print TheoremE
#print TheoremF
#print TheoremG
#check (theorem_E : TheoremE)
#check (theorem_F : TheoremF)
#check (theorem_G : TheoremG)
#check @firstTime_isLeast
#check @meanTime_eq
#check example_time
#check example_time_right
#check example_time_left
#print axioms theorem_E
#print axioms theorem_F
#print axioms theorem_G
#print axioms firstTime_isLeast
#print axioms meanTime_eq
#print axioms example_time
#print axioms example_time_right
#print axioms example_time_left
