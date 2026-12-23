import BoldPlay.Main
import Mathlib.Tactic.NormNum

/-!
# Checks of the definitions

Small examples that show that the definitions say what they should, and that both answers
(optimal, not optimal) occur in fair and in unfavourable casinos.
-/

namespace BoldPlay.Examples

open BoldPlay

/-- A stake that is larger than the fortune counts as staking everything. -/
example : placed (fun _ _ => 100) [] (1 / 2) = 1 / 2 := by norm_num [placed]

/-- A negative stake counts as no stake. -/
example : placed (fun _ _ => -3) [] (1 / 2) = 0 := by norm_num [placed]

/-- With `r = 1`, `a = 1 / 2` and fortune `1 / 2` bold play stakes everything; after a win
the fortune is `1` of today's prices, that is `2 / 3` of the new price. -/
example : bold 1 (1 / 2) [] (1 / 2) = 1 / 2 ∧ afterWin 1 (1 / 2) (1 / 2) (1 / 2) = 2 / 3 := by
  norm_num [bold, afterWin]

/-- With fortune `9 / 10` bold play stakes `3 / 5`; a win then leads exactly to the goal. -/
example : bold 1 (1 / 2) [] (9 / 10) = 3 / 5 ∧ afterWin 1 (1 / 2) (9 / 10) (3 / 5) = 1 := by
  norm_num [bold, afterWin]

/-- Who never bets and has less than the price never reaches the goal. -/
theorem never_bet {r a w : ℝ} (ha : 0 ≤ a) {f : ℝ} (h0 : 0 ≤ f) (h1 : f < 1) :
    success r a w (fun _ _ => 0) f = 0 := by
  have key : ∀ n h f, 0 ≤ f → f < 1 → chance r a w (fun _ _ => 0) n h f = 0 := by
    intro n
    induction n with
    | zero => intro h f _ h1; simp [chance, h1]
    | succ n ih =>
      intro h f h0 h1
      have e : placed (fun _ _ => 0) h f = 0 := by simp [placed, h0]
      have hA : (0 : ℝ) < 1 + a := by linarith
      have g0 : 0 ≤ f / (1 + a) := by positivity
      have g1 : f / (1 + a) < 1 := by rw [div_lt_one hA]; linarith
      rw [chance_succ _ _ _ h1, e]
      simp only [afterWin, afterLoss, mul_zero, add_zero, sub_zero, ih _ _ g0 g1]
  simp [success, key _ _ _ h0 h1]

/-- From the fortune `p` one won bet is needed: bold play succeeds with chance `w`. -/
theorem bold_at_p {r a w : ℝ} (ha : 0 ≤ a) (har : a < r) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    success r a w (bold r a) ((1 + a) / (1 + r)) = w :=
  (valueEq (ha.trans_lt har) ha har hw0 hw1).at_p (ha.trans_lt har) (reach_pos (ha.trans_lt har) ha)
    (reach_lt_one ha har)

/-- Fair, `r = 1 / 2`: a won bet of 2 brings 1; win chance `2 / 3`, prices grow by a quarter. -/
theorem fair_good : BoldIsOptimal (1 / 2) (1 / 4) (2 / 3) := by
  have := (fair_small (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num at this ⊢
  exact this

/-- Fair, `r = 4 / 5`: the critical inflation is 44 percent. At 44 percent bold play is optimal. -/
theorem fair_critical : BoldIsOptimal (4 / 5) (44 / 100) (5 / 9) := by
  have := (fair_small (4 / 5) (44 / 100) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num at this ⊢
  exact this

/-- At 43 percent it is not. -/
theorem fair_below_critical : ¬ BoldIsOptimal (4 / 5) (43 / 100) (5 / 9) := by
  have := mt (fair_small (4 / 5) (43 / 100) (by norm_num) (by norm_num) (by norm_num)).1
    (by norm_num)
  norm_num at this ⊢
  exact this

/-- "Not optimal" means that some strategy is really better from some fortune. -/
theorem fair_two : ∃ f, 0 ≤ f ∧ f < 1 ∧ ∃ σ : Strategy,
    success 2 1 (1 / 3) (bold 2 1) f < success 2 1 (1 / 3) σ f := by
  have := fair_large_never 2 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num [BoldIsOptimal] at this ⊢
  obtain ⟨f, h0, h1, σ, h⟩ := this
  exact ⟨f, h0, h1, σ, h⟩

/-- Unfavourable, `r = 4 / 5`, `w = 53 / 100`, inflation 10 percent: optimal. -/
theorem subfair_good : BoldIsOptimal (4 / 5) (1 / 10) (53 / 100) := by
  rw [low_inflation _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  have hv := valueEq (r := 4 / 5) (a := 1 / 10) (w := 53 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hp : reach (4 / 5) (1 / 10) = 11 / 18 := by norm_num [reach]
  rw [hp] at hv
  have e1 := hv.low (5 / 16) (by norm_num) (by norm_num)
  have e2 := hv.low (45 / 88) (by norm_num) (by norm_num)
  have e3 := hv.high (405 / 484) (by norm_num) (by norm_num)
  have e4 := hv.nonneg ((405 / 484 / (11 / 18) - 1) / (4 / 5))
  norm_num at e1 e2 e3 e4 ⊢
  linarith

/-- The same casino with inflation 30 percent: not optimal. -/
theorem subfair_bad : ¬ BoldIsOptimal (4 / 5) (3 / 10) (53 / 100) := by
  rw [low_inflation _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  have hv := valueEq (r := 4 / 5) (a := 3 / 10) (w := 53 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hp : reach (4 / 5) (3 / 10) = 13 / 18 := by norm_num [reach]
  rw [hp] at hv
  have e1 := hv.low (5 / 16) (by norm_num) (by norm_num)
  have e2 := hv.low (45 / 104) (by norm_num) (by norm_num)
  have e3 := hv.low (405 / 676) (by norm_num) (by norm_num)
  have e4 := hv.high (3645 / 4394) (by norm_num) (by norm_num)
  have e5 := hv.low ((3645 / 4394 / (13 / 18) - 1) / (4 / 5)) (by norm_num) (by norm_num)
  have e6 := hv.le_one ((3645 / 4394 / (13 / 18) - 1) / (4 / 5) / (13 / 18))
  norm_num at e1 e2 e3 e4 e5 e6 ⊢
  linarith

/-- Unfavourable with a large gain, `r = 2`, `w = 1 / 4`, inflation 1 percent: optimal. So the
condition for `r > 1` is not empty. -/
theorem large_gain_good : BoldIsOptimal 2 (1 / 100) (1 / 4) := by
  rw [large_gain _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hv := valueEq (r := 2) (a := 1 / 100) (w := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hp : reach 2 (1 / 100) = 101 / 300 := by norm_num [reach]
  rw [hp] at hv
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (1 / 2 / (101 / 300) - 1) / 2 := ⟨_, rfl⟩
  have e1 := hv.high (1 / 2) (by norm_num) (by norm_num)
  have e2 := hv.low x (by rw [hx]; norm_num) (by rw [hx]; norm_num)
  have e3 := hv.high (x / (101 / 300)) (by rw [hx]; norm_num) (by rw [hx]; norm_num)
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (x / (101 / 300) / (101 / 300) - 1) / 2 := ⟨_, rfl⟩
  have e4 := hv.high y (by rw [hy, hx]; norm_num) (by rw [hy, hx]; norm_num)
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (y / (101 / 300) - 1) / 2 := ⟨_, rfl⟩
  have e5 := hv.high z (by rw [hz, hy, hx]; norm_num) (by rw [hz, hy, hx]; norm_num)
  have e6 := hv.nonneg ((z / (101 / 300) - 1) / 2)
  rw [← hx] at e1
  rw [← hy] at e3
  rw [← hz] at e4
  norm_num only at e1 e2 e3 e4 e5 e6 ⊢
  linarith

end BoldPlay.Examples
