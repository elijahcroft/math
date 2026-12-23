import BoldPlay.Main
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# The recursion is an ordinary probability

`chance` is defined step by step. Here it is shown to be what one would write down for `n`
independent bets: list all `2 ^ n` sequences of results, give each the product of the chances of its
results, and add up the sequences along which the goal is reached at some time.
-/

namespace BoldPlay

open Finset

variable {r a w : ℝ}

/-- The fortune after the bets with the listed results, if strategy `σ` is used, `h` are
the earlier results and `f` is the fortune at the beginning of the list. -/
noncomputable def play (r a : ℝ) (σ : Strategy) : List Bool → ℝ → List Bool → ℝ
  | _, f, [] => f
  | h, f, true :: l => play r a σ (h ++ [true]) (afterWin r a f (placed σ h f)) l
  | h, f, false :: l => play r a σ (h ++ [false]) (afterLoss a f (placed σ h f)) l

/-- The goal is reached at some time during the bets with the results `l`. -/
def Reached (r a : ℝ) (σ : Strategy) (h : List Bool) (f : ℝ) (l : List Bool) : Prop :=
  ∃ k ≤ l.length, 1 ≤ play r a σ h f (l.take k)

/-- The chance of a sequence of results: the product of `w` for each win, `1 - w` for each loss. -/
noncomputable def weight (w : ℝ) {n : ℕ} (ω : Fin n → Bool) : ℝ :=
  ∏ i, if ω i then w else 1 - w

theorem sum_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    ∑ ω, g ω = ∑ ω : Fin n → Bool, g (Fin.cons true ω) + ∑ ω : Fin n → Bool, g (Fin.cons false ω) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp g, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

theorem weight_cons {n : ℕ} (b : Bool) (ω : Fin n → Bool) :
    weight w (Fin.cons b ω : Fin (n + 1) → Bool) = (if b then w else 1 - w) * weight w ω := by
  simp [weight, Fin.prod_univ_succ]

/-- The chances of all sequences of `n` results add up to `1`. -/
theorem weight_sum (n : ℕ) : ∑ ω : Fin n → Bool, weight w ω = 1 := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [sum_cons]
    simp only [weight_cons, ← mul_sum, ih]
    simp

theorem ofFn_cons {n : ℕ} (b : Bool) (ω : Fin n → Bool) :
    List.ofFn (Fin.cons b ω : Fin (n + 1) → Bool) = b :: List.ofFn ω := by
  simp [List.ofFn_succ]

theorem reached_now {σ : Strategy} {h l : List Bool} {f : ℝ} (hf : 1 ≤ f) :
    Reached r a σ h f l := ⟨0, Nat.zero_le _, by simpa [play] using hf⟩

theorem reached_true {σ : Strategy} {h l : List Bool} {f : ℝ} (hf : f < 1) :
    Reached r a σ h f (true :: l) ↔
      Reached r a σ (h ++ [true]) (afterWin r a f (placed σ h f)) l := by
  constructor
  · rintro ⟨k, hk, h1⟩
    cases k with
    | zero => simp only [List.take_zero, play] at h1; linarith
    | succ k => exact ⟨k, by simpa using hk, by simpa [play] using h1⟩
  · rintro ⟨k, hk, h1⟩
    exact ⟨k + 1, by simpa using hk, by simpa [play] using h1⟩

theorem reached_false {σ : Strategy} {h l : List Bool} {f : ℝ} (hf : f < 1) :
    Reached r a σ h f (false :: l) ↔
      Reached r a σ (h ++ [false]) (afterLoss a f (placed σ h f)) l := by
  constructor
  · rintro ⟨k, hk, h1⟩
    cases k with
    | zero => simp only [List.take_zero, play] at h1; linarith
    | succ k => exact ⟨k, by simpa using hk, by simpa [play] using h1⟩
  · rintro ⟨k, hk, h1⟩
    exact ⟨k + 1, by simpa using hk, by simpa [play] using h1⟩

open Classical in
/-- **`chance` is the probability that the goal is reached within `n` independent bets.** -/
theorem chance_is_probability (r a w : ℝ) (σ : Strategy) (n : ℕ) (h : List Bool) (f : ℝ) :
    chance r a w σ n h f =
      ∑ ω : Fin n → Bool, if Reached r a σ h f (List.ofFn ω) then weight w ω else 0 := by
  induction n generalizing h f with
  | zero =>
    have : Reached r a σ h f [] ↔ 1 ≤ f := by
      constructor
      · rintro ⟨k, _, h1⟩; simpa [play] using h1
      · exact fun hf => reached_now hf
    simp [chance, this, weight]
  | succ n ih =>
    rcases le_or_gt 1 f with hf | hf
    · rw [chance_of_one_le _ _ _ hf]
      simp only [reached_now hf, ite_true]
      exact (weight_sum _).symm
    · rw [chance_succ _ _ _ hf, ih, ih, sum_cons, mul_sum, mul_sum]
      congr 1 <;> refine sum_congr rfl fun ω _ => ?_
      · rw [ofFn_cons, weight_cons]
        simp only [reached_true hf, ite_true, mul_ite, mul_zero]
      · rw [ofFn_cons, weight_cons]
        simp only [reached_false hf, mul_ite, mul_zero]
        simp

end BoldPlay
