import Herd.Infectors
import Herd.Levels62

/-!
# The theorems for every infectious period with a finite, positive mean

`GeneralLaw` is defined in `Herd/Law.lean`. The core inequality is `GeneralLaw.core` in `Herd/Infectors.lean`.
-/

namespace Herd
open Finset

/-- **Conjecture 6.2 for a general infectious period.** -/
theorem GeneralLaw.conjecture_6_2 (T : GeneralLaw) {lamL lamG : ℝ} {n : ℕ} (hl : 0 < lamL) (hG : 0 < lamG)
    (hn : 2 ≤ n) (hR : 1 < Rstar T.avg lamL (lamG * T.mean) n) :
    (∃! h, IsDiseaseLevel T.avg lamL (lamG * T.mean) n h) ∧
    (∃ h, IsShiftedLevel T.avg lamG lamL T.mean n h) ∧
    ∀ h h', IsDiseaseLevel T.avg lamL (lamG * T.mean) n h →
      IsShiftedLevel T.avg lamG lamL T.mean n h' → h' > h :=
  ⟨disease_exists (T.rep hl) (T.mom hl) (mul_pos hG T.mean_pos) hn hR, T.shifted_exists hl hG hn hR,
    fun _ _ h1 h2 => T.shifted_gt hl hG hn h1 h2⟩

end Herd
