import Leximin.Examples

/-! Prints the final statements and the axioms they rest on.
Allowed: propext, Classical.choice, Quot.sound. -/

open Leximin

#print Setting
#print Setting.load
#print Setting.IsAllocation
#print Setting.units
#print Setting.maxUnits
#print Setting.IsLottery
#print served
#print Setting.expectedUnits
#print sortedValues
#print LexLess
#print Setting.IsLeximin
#print Conjecture13
#print HalfPlus
#print LeximinExists
#print LeximinUnique
#print HalfPlusSharp
#print FactorSharp
#check (conjecture_13 : Conjecture13)
#check (half_plus_bound : HalfPlus)
#check (leximin_exists : LeximinExists)
#check (leximin_unique : LeximinUnique)
#check (half_plus_sharp : HalfPlusSharp)
#check (factor_sharp : FactorSharp)
#check @exchange
#check @served_of_conflict
#check @oneRoom_expectedUnits
#check @sortedValues_eq
#check @lexLess_iff_lt
#check @Examples.best_isLeximin
#check @Examples.ex2_served
#check @Examples.ex2_expectedUnits
#check @Examples.ex2_maxUnits
#check @Examples.ex1_served
#check @Examples.ex1_expectedUnits
#check @Examples.ex1_maxUnits
#print axioms conjecture_13
#print axioms half_plus_bound
#print axioms leximin_exists
#print axioms leximin_unique
#print axioms half_plus_sharp
#print axioms factor_sharp
#print axioms exchange
#print axioms served_of_conflict
#print axioms oneRoom_expectedUnits
#print axioms sortedValues_eq
#print axioms lexLess_iff_lt
#print axioms Examples.best_isLeximin
#print axioms Examples.ex2_served
#print axioms Examples.ex2_expectedUnits
#print axioms Examples.ex2_maxUnits
#print axioms Examples.ex1_served
#print axioms Examples.ex1_expectedUnits
#print axioms Examples.ex1_maxUnits
