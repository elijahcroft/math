import Herd.Examples

/-! Prints the final statements and the axioms they rest on.
Allowed: propext, Classical.choice, Quot.sound. -/

open Herd

#print PeriodLaw
#print PeriodLaw.avg
#print PeriodLaw.mean
#print contactProb
#print graphProb
#print infected
#print mu
#print PD
#print fractionInfected
#print escape
#print IsEpidemicSize
#print Rstar
#print Rsecond
#print IsDiseaseLevel
#print boost
#print IsShiftedLevel
#print CoreStatement
#print Conjecture_6_2
#print GeneralLaw
#check (core_theorem : CoreStatement)
#check (conjecture_6_2 : Conjecture_6_2)
#check @GeneralLaw.core
#check @GeneralLaw.conjecture_6_2
#check @CountableLaw.toGeneral
#check @graphProb_explicit
#check @graphProb_total
#check @PD_total
#check @mu_fixed
#check @paper_2_5
#check @paper_2_2
#check @size_unique
#check @contacts_fixed
#check @Examples.same_fraction
#check @Examples.second_values
#check @Examples.disease_value
#check @Examples.shifted_example
#print axioms core_theorem
#print axioms conjecture_6_2
#print axioms GeneralLaw.core
#print axioms GeneralLaw.conjecture_6_2
#print axioms CountableLaw.toGeneral
#print axioms graphProb_explicit
#print axioms graphProb_total
#print axioms PD_total
#print axioms mu_fixed
#print axioms paper_2_5
#print axioms paper_2_2
#print axioms size_unique
#print axioms contacts_fixed
#print axioms Examples.same_fraction
#print axioms Examples.second_values
#print axioms Examples.disease_value
#print axioms Examples.shifted_example
