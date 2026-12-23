import Repairman.Main
import Repairman.Examples

/-! Prints the definitions, the final statements and the axioms they rest on.
Allowed: propext, Classical.choice, Quot.sound. -/

open Repairman

#print Order
#print tour
#print waiting
#print chance
#print expectedCost
#print IsOptimal
#print OnTheWay
#print HasSkip
#print LeavesTooEarly
#print MainTheorem
#print OptimalOrders
#print DrivesPast
#print NeverDrivesPast
#print ChanceIsProbability
#check (main_theorem : MainTheorem)
#check (optimal_orders : OptimalOrders)
#check (never_drives_past : NeverDrivesPast)
#check (chance_is_probability : ChanceIsProbability)
#check @Examples.two_near_first
#check @Examples.two_far_first
#print Examples.swapped
#print Examples.best
#print Examples.second
#check Examples.best_cost
#check Examples.best_is_optimal
#check Examples.second_visits
#check Examples.second_cost
#check Examples.positive_needed
#print axioms main_theorem
#print axioms optimal_orders
#print axioms never_drives_past
#print axioms chance_is_probability
#print axioms Examples.two_near_first
#print axioms Examples.two_far_first
#print axioms Examples.best_cost
#print axioms Examples.best_is_optimal
#print axioms Examples.second_visits
#print axioms Examples.second_cost
#print axioms Examples.positive_needed
