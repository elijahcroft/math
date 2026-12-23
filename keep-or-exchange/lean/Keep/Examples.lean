import Keep.Main
import Mathlib.Tactic.NormNum

/-!
# Two, three and four players
-/

namespace Keep.Examples

open Keep

/-- Where the common threshold lies, from two test values. -/
lemma between {N : ℕ} (hN : 1 ≤ N) {lo hi : ℝ} (h1 : 0 ≤ hi) (hlo : eqn N lo < 1)
    (hhi : 1 < eqn N hi) {t : Fin (N + 1) → ℝ} (ht : IsEquilibrium t) (i : Fin (N + 1)) :
    lo < t i ∧ t i < hi := by
  obtain ⟨hok, h⟩ := (equilibrium_iff (by omega) t).1 ht
  have hc : t = fun _ => t i := funext fun j => all_equal hok h j i
  have h2 := h i
  rw [hc] at h2
  have e : eqn N (t i) = 1 := (const_iff (hok i).1 (hok i).2 N i).1 h2
  constructor
  · by_contra hh
    rcases eq_or_lt_of_le (not_lt.1 hh) with h' | h'
    · rw [h'] at e; linarith
    · have := eqn_lt hN (hok i).1 h'; linarith
  · by_contra hh
    rcases eq_or_lt_of_le (not_lt.1 hh) with h' | h'
    · rw [← h'] at e; linarith
    · have := eqn_lt hN h1 h'; linarith

/-- Two players: the threshold `g` is the golden ratio 0.618..., the solution of `g^2 + g = 1`. -/
theorem two_players (t : Fin 2 → ℝ) : IsEquilibrium t ↔ ∀ i, 0 ≤ t i ∧ t i ^ 2 + t i = 1 := by
  obtain ⟨a, a0, a1, h1, h2, _⟩ := main_theorem 2 le_rfl
  have ha := (h1 a a0.le a1.le).2 rfl
  norm_num at ha
  have ga : a ^ 2 + a = 1 := by
    have : (a + 1) * (a ^ 2 + a - 1) = 0 := by linear_combination ha
    rcases mul_eq_zero.1 this with h | h <;> linarith
  rw [h2 t]
  constructor
  · intro h i; rw [h i]; exact ⟨a0.le, ga⟩
  · intro h i
    obtain ⟨x0, hx⟩ := h i
    have : (t i - a) * (t i + a + 1) = 0 := by linear_combination hx - ga
    rcases mul_eq_zero.1 this with h | h <;> linarith

/-- Three players: between 0.691 and 0.692. -/
theorem three_players (t : Fin 3 → ℝ) (ht : IsEquilibrium t) (i : Fin 3) :
    691 / 1000 < t i ∧ t i < 692 / 1000 :=
  between (N := 2) (by norm_num) (by norm_num) (by norm_num [eqn]) (by norm_num [eqn]) ht i

/-- Four players (the case of the conjecture): between 0.737 and 0.738. -/
theorem four_players (t : Fin 4 → ℝ) (ht : IsEquilibrium t) (i : Fin 4) :
    737 / 1000 < t i ∧ t i < 738 / 1000 :=
  between (N := 3) (by norm_num) (by norm_num) (by norm_num [eqn]) (by norm_num [eqn]) ht i

end Keep.Examples
