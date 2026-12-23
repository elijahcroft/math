import Keep.Main
import Keep.Examples
import Keep.Integral

/-! Prints the definitions, the final statements and the axioms they rest on.
Allowed: propext, Classical.choice, Quot.sound. -/

open Keep

#print average
#print mean
#print below
#print othersBelow
#print winChance
#print IsEquilibrium
#print MainTheorem
#print BelowFormula
#print LimitsExist
#print BestReply
#print NoRuleIsBetter
#check (main_theorem : MainTheorem)
#check (below_formula : BelowFormula)
#check (limits_exist : LimitsExist)
#check (best_reply : BestReply)
#check (no_rule_is_better : NoRuleIsBetter)
#check @mean_is_integral
#check Examples.two_players
#check Examples.three_players
#check Examples.four_players
#print axioms main_theorem
#print axioms below_formula
#print axioms limits_exist
#print axioms best_reply
#print axioms no_rule_is_better
#print axioms mean_is_integral
#print axioms Examples.two_players
#print axioms Examples.three_players
#print axioms Examples.four_players
