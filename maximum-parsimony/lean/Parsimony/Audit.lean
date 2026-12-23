import Parsimony.Examples

/-! Prints the final statements and the axioms they rest on.
Allowed: propext, Classical.choice, Quot.sound. -/

open Parsimony

#check @atMost_unique
#check @exact_unique
#check @exact_unique_sharper
#check @atMost_unique_iff
#check @exact_unique_iff
#check @PhyloTree.lemma1
#check @PhyloTree.lowering
#check @PhyloTree.card_score_eq
#print axioms atMost_unique
#print axioms exact_unique
#print axioms exact_unique_sharper
#print axioms atMost_unique_iff
#print axioms exact_unique_iff
#print axioms PhyloTree.lemma1
#print axioms PhyloTree.lowering
#print axioms PhyloTree.card_score_eq
#print axioms PhyloTree.Drawing.score_eq
#print axioms Examples.quartet_ne
#print axioms Examples.quartet_score
#print axioms Examples.caterpillar10
