import Herd.Examples

/-! Prints the final statements and the axioms they rest on.
Allowed: propext, Classical.choice, Quot.sound. -/

open Herd

#print PeriodLaw
#print contactProb
#print graphProb
#print infected
#print mu
#print PD
#print fractionInfected
#print PU
#print Rstar
#print RU
#print RDI
#print IsVaccineLevel
#print escape
#print IsEpidemicSize
#print IsDiseaseLevel
#print CoreStatement
#print Conjecture_4_12
#print KappaStatement
#print GeneralLaw
#check (core_theorem : CoreStatement)
#check (conjecture_4_12 : Conjecture_4_12)
#check (kappa_theorem : KappaStatement)
#check @GeneralLaw.core
#check @GeneralLaw.conjecture_4_12
#check @GeneralLaw.kappa
#check @CountableLaw.toGeneral
#check @graphProb_explicit
#check @graphProb_total
#check @PD_total
#check @mu_fixed
#check @paper_2_5
#check @paper_2_2
#check @Examples.core_value
#check @Examples.vaccine_value
#check @Examples.disease_value
#print axioms core_theorem
#print axioms conjecture_4_12
#print axioms kappa_theorem
#print axioms GeneralLaw.core
#print axioms GeneralLaw.conjecture_4_12
#print axioms GeneralLaw.kappa
#print axioms CountableLaw.toGeneral
#print axioms graphProb_explicit
#print axioms graphProb_total
#print axioms PD_total
#print axioms mu_fixed
#print axioms paper_2_5
#print axioms paper_2_2
#print axioms Examples.core_value
#print axioms Examples.vaccine_value
#print axioms Examples.disease_value
