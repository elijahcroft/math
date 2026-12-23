import Herd.General

/-!
# The theorems

`core_theorem` and `conjecture_6_2` prove the two statements of `Herd/Statement.lean`.
-/

namespace Herd

/-- Two first epidemics that infect the same fraction: the one with the larger local rate leaves a stronger second one. -/
theorem core_theorem : CoreStatement := fun T _ _ _ _ _ _ hl hlg hgg h1 _ h2 h2' hn heq =>
  T.toGeneral.core hl hlg hgg h1 h2 h2' hn heq

/-- L. Critcher's Conjecture 6.2. -/
theorem conjecture_6_2 : Conjecture_6_2 := fun T _ _ _ hl hG hn hR => T.toGeneral.conjecture_6_2 hl hG hn hR

end Herd
