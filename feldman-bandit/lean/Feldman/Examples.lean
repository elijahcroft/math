import Feldman.Main
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Small examples which show that the definitions mean what they should -/

namespace Feldman.Examples
open Finset Feldman

/-! ## Lists of results -/

example : earlier ![true, false, true] 0 = [] := by decide
example : earlier ![true, false, true] 2 = [true, false] := by decide
example : wins ![true, false, true] = 2 := by decide

/-! ## A strategy may also look at the arms played so far

A rule `ρ` which sees the whole record (arms and results, oldest first) is nothing more general: the
results alone determine the record. -/

/-- The record that arises from the rule `ρ` and the given results. -/
def record {Arm : Type} (ρ : List (Arm × Bool) → Arm) (results : List Bool) : List (Arm × Bool) :=
  results.foldl (fun past b => past ++ [(ρ past, b)]) []

/-- The strategy that belongs to a rule which sees the whole record. -/
def fromRecord {Arm : Type} (ρ : List (Arm × Bool) → Arm) : Strategy Arm := fun l => ρ (record ρ l)

theorem record_nil {Arm : Type} (ρ : List (Arm × Bool) → Arm) : record ρ [] = [] := rfl

/-- Each game adds the arm which the strategy plays, together with the result. -/
theorem record_append {Arm : Type} (ρ : List (Arm × Bool) → Arm) (l : List Bool) (b : Bool) :
    record ρ (l ++ [b]) = record ρ l ++ [(fromRecord ρ l, b)] := by
  simp [record, fromRecord, List.foldl_append]

/-! ## The example of the paper (page 323)

Two arms, `α = 0.8`, `β = 0.3`; arm `0` is the special one with chance `p`. The paper says: for
`1/2 ≤ p ≤ 7/9` it is best to use each arm once when one wants at least one win in two games, and the
best chance does not depend on `p`. It is `1 - 0.2 * 0.7 = 0.86`. -/

/-- The example of the paper. -/
noncomputable def paper (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Bandit (Fin 2) where
  α := 4 / 5
  β := 3 / 10
  prior := ![p, 1 - p]
  α_nonneg := by norm_num
  α_le_one := by norm_num
  β_nonneg := by norm_num
  β_le_one := by norm_num
  prior_nonneg := by
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  prior_sum := by simp

/-- Arm `0` first; after a loss arm `1`. -/
def switch : Strategy (Fin 2)
  | [false] => 1
  | _ => 0

/-- Always arm `0`. -/
def stay : Strategy (Fin 2) := fun _ => 0

variable {p : ℝ}

theorem switch_greedy (h0 : 1 / 2 ≤ p) (h1 : p ≤ 7 / 9) :
    (paper p (by linarith) (by linarith)).IsGreedy 2 switch := by
  rw [Bandit.isGreedy_iff, greedyW_succ]
  refine ⟨?_, fun b => (greedyW_succ _ _ _).2 ⟨?_, fun c r t => t.elim0⟩⟩
  · intro i
    fin_cases i <;> simp [paper, switch]; linarith
  · intro i
    cases b <;> fin_cases i <;> simp [paper, switch, after, upd, pr] <;> linarith

theorem switch_chance (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (paper p h0 h1).chance switch (atLeast (Fin 2) 2 1) = 43 / 50 := by
  rw [Bandit.chance_atLeast]
  simp [val_succ, val_zero, paper, switch, after, upd, pr]
  ring

/-- Every greedy strategy reaches the chance `0.86`, for each `p` from `1/2` to `7/9`. -/
theorem paper_best (h0 : 1 / 2 ≤ p) (h1 : p ≤ 7 / 9) (σ : Strategy (Fin 2))
    (hσ : (paper p (by linarith) (by linarith)).IsGreedy 2 σ) :
    (paper p (by linarith) (by linarith)).chance σ (atLeast (Fin 2) 2 1) = 43 / 50 := by
  rw [← switch_chance (p := p) (by linarith) (by linarith)]
  exact le_antisymm (greedy_is_best _ _ 2 1 _ _ (switch_greedy h0 h1))
    (greedy_is_best _ _ 2 1 _ _ hσ)

/-- Always staying with arm `0` gives `0.51 + 0.45 p`, which is less than `0.86` if `p < 7/9`. So the
choice of the strategy matters. -/
theorem stay_chance (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (paper p h0 h1).chance stay (atLeast (Fin 2) 2 1) = 51 / 100 + 9 / 20 * p := by
  rw [Bandit.chance_atLeast]
  simp [val_succ, val_zero, paper, stay, after, upd, pr]
  ring

/-- With `p = 3/5`: after a loss on arm `0` the chance that it is the special one falls from `0.6`
to `0.3`. -/
theorem posterior_after_loss :
    (paper (3 / 5) (by norm_num) (by norm_num)).condChance switch (special 2 0)
      (seen (Fin 2) ![false, true] 1) = 3 / 10 := by
  rw [posterior_is_bayes]
  simp [prod_filter, paper, switch, Bandit.resultChance, Bandit.winChance]
  norm_num

/-! ## Three arms, and both kinds of special arm -/

/-- Three arms with the prior chances `1/2, 1/3, 1/6`. -/
noncomputable def three (α β : ℝ) (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1) : Bandit (Fin 3) where
  α := α
  β := β
  prior := ![1 / 2, 1 / 3, 1 / 6]
  α_nonneg := hα.1
  α_le_one := hα.2
  β_nonneg := hβ.1
  β_le_one := hβ.2
  prior_nonneg := by intro i; fin_cases i <;> simp
  prior_sum := by simp [Fin.sum_univ_three]; norm_num

variable {α β : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)

/-- If the special arm is the better one, the greedy rule starts with the arm that is most likely
to be special. -/
theorem three_better (h : β < α) (σ : Strategy (Fin 3)) :
    (three α β hα hβ).IsGreedy 1 σ ↔ σ [] = 0 := by
  rw [Bandit.isGreedy_iff, greedyW_succ]
  constructor
  · rintro ⟨h0, -⟩
    have := h0 0
    generalize σ [] = i at *
    fin_cases i <;> simp [three] at * <;> nlinarith
  · intro h0
    refine ⟨fun i => ?_, fun b r t => t.elim0⟩
    rw [h0]
    fin_cases i <;> simp [three] <;> nlinarith

/-- If the special arm is the worse one, the greedy rule starts with the arm that is least likely
to be special. -/
theorem three_worse (h : α < β) (σ : Strategy (Fin 3)) :
    (three α β hα hβ).IsGreedy 1 σ ↔ σ [] = 2 := by
  rw [Bandit.isGreedy_iff, greedyW_succ]
  constructor
  · rintro ⟨h0, -⟩
    have := h0 2
    generalize σ [] = i at *
    fin_cases i <;> simp [three] at * <;> nlinarith
  · intro h0
    refine ⟨fun i => ?_, fun b r t => t.elim0⟩
    rw [h0]
    fin_cases i <;> simp [three] <;> nlinarith

/-- Ties: if both arms are equally likely, a greedy strategy may start with either of them. -/
theorem tie (σ : Strategy (Fin 2)) :
    (paper (1 / 2) (by norm_num) (by norm_num)).IsGreedy 1 σ := by
  rw [Bandit.isGreedy_iff, greedyW_succ]
  refine ⟨fun i => ?_, fun b r t => t.elim0⟩
  generalize σ [] = j
  fin_cases i <;> fin_cases j <;> simp [paper] <;> norm_num

end Feldman.Examples
