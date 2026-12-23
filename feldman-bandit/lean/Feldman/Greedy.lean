import Feldman.Model
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# Conditional chances and weights

Bayes' rule for the model of `Feldman/Statement.lean`, and the translation of "most likely to be a
good arm" into "best arm in terms of the weights".
-/

namespace Feldman
open Finset

variable {Arm : Type} [Fintype Arm] [DecidableEq Arm] (B : Bandit Arm)

omit [DecidableEq Arm] in
lemma Bandit.hα : 0 ≤ B.α ∧ B.α ≤ 1 := ⟨B.α_nonneg, B.α_le_one⟩
omit [DecidableEq Arm] in
lemma Bandit.hβ : 0 ≤ B.β ∧ B.β ≤ 1 := ⟨B.β_nonneg, B.β_le_one⟩

lemma Bandit.resultChance_eq (h i : Arm) (b : Bool) :
    B.resultChance h i b = pr B.α B.β h i b := rfl

lemma Bandit.outcomeChance_eq {n : ℕ} (σ : Strategy Arm) (ω : Outcome Arm n) :
    B.outcomeChance σ ω = B.prior ω.1 * path B.α B.β σ ω.1 ω.2 := rfl

/-- Expected rewards are the values of `Feldman/Model.lean`. -/
lemma Bandit.sum_outcome (σ : Strategy Arm) (n : ℕ) (φ : ℕ → ℝ) :
    ∑ ω : Outcome Arm n, B.outcomeChance σ ω * φ (wins ω.2) = val B.α B.β n φ B.prior σ := by
  simp only [Fintype.sum_prod_type, B.outcomeChance_eq, val, mul_sum, mul_assoc]

lemma Bandit.chance_atLeast (σ : Strategy Arm) (n k : ℕ) :
    B.chance σ (atLeast Arm n k) =
      val B.α B.β n (fun t => if k ≤ t then 1 else 0) B.prior σ := by
  rw [← B.sum_outcome, Bandit.chance, atLeast, sum_filter]
  exact sum_congr rfl fun ω _ => by split_ifs <;> simp

/-- The weight of arm `h` after the first `t` results of `r`. -/
def Bandit.weight {n : ℕ} (σ : Strategy Arm) (r : Fin n → Bool) (t : ℕ) (h : Arm) : ℝ :=
  B.prior h * lik B.α B.β σ h r t

lemma Bandit.weight_nonneg {n : ℕ} (σ : Strategy Arm) (r : Fin n → Bool) (t : ℕ) (h : Arm) :
    0 ≤ B.weight σ r t h :=
  mul_nonneg (B.prior_nonneg h) (prod_nonneg fun _ _ => pr_nonneg B.hα B.hβ _ _ _)

/-- The chance that the special arm has the property `P` and that the first `t` results are those
of `r`. -/
lemma Bandit.chance_inter {n : ℕ} (σ : Strategy Arm) (r : Fin n → Bool) (t : ℕ) (P : Arm → Prop)
    [DecidablePred P] (E : Finset (Outcome Arm n)) (hE : ∀ ω, ω ∈ E ↔ P ω.1) :
    B.chance σ (E ∩ seen Arm r t) = ∑ h with P h, B.weight σ r t h := by
  have e : E ∩ seen Arm r t =
      univ.filter fun ω : Outcome Arm n => P ω.1 ∧ earlier ω.2 t = earlier r t := by
    ext ω; simp [seen, hE]
  rw [e, Bandit.chance, sum_filter, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun h _ => ?_
  by_cases hP : P h
  · simp only [hP, true_and, ite_true, B.outcomeChance_eq, Bandit.weight, ← sum_path, mul_sum,
      mul_ite, mul_zero]
  · simp [hP]

lemma Bandit.chance_seen {n : ℕ} (σ : Strategy Arm) (r : Fin n → Bool) (t : ℕ) :
    B.chance σ (seen Arm r t) = ∑ h, B.weight σ r t h := by
  have := B.chance_inter σ r t (fun _ => True) univ (by simp)
  simpa using this

lemma Bandit.condChance_special {n : ℕ} (σ : Strategy Arm) (r : Fin n → Bool) (t : ℕ) (i : Arm) :
    B.condChance σ (special n i) (seen Arm r t) =
      B.weight σ r t i / ∑ h, B.weight σ r t h := by
  rw [Bandit.condChance, B.chance_seen,
    B.chance_inter σ r t (fun h => h = i) _ (by simp [special])]
  simp [filter_eq']

lemma Bandit.condChance_good {n : ℕ} (σ : Strategy Arm) (r : Fin n → Bool) (t : ℕ) (i : Arm) :
    B.condChance σ (B.good n i) (seen Arm r t) =
      (∑ h, if B.winChance h i = max B.α B.β then B.weight σ r t h else 0) /
        ∑ h, B.weight σ r t h := by
  classical
  rw [Bandit.condChance, B.chance_seen,
    B.chance_inter σ r t (fun h => B.winChance h i = max B.α B.β) _ (by simp [Bandit.good]),
    sum_filter]

/-- Comparing the chances to be good is the same as comparing `(α - β) * weight`. -/
lemma Bandit.good_le_iff {n : ℕ} (σ : Strategy Arm) (r : Fin n → Bool) (t : ℕ) (i j : Arm) :
    B.condChance σ (B.good n i) (seen Arm r t) ≤ B.condChance σ (B.good n j) (seen Arm r t) ↔
      (B.α - B.β) * B.weight σ r t i ≤ (B.α - B.β) * B.weight σ r t j := by
  rw [B.condChance_good, B.condChance_good]
  have h0 := B.weight_nonneg σ r t
  set W := B.weight σ r t with hW
  rcases (sum_nonneg fun h (_ : h ∈ univ) => h0 h).eq_or_lt with hS | hS
  · -- results which cannot occur
    have hz : ∀ h, W h = 0 := fun h => (sum_eq_zero_iff_of_nonneg fun h _ => h0 h).1 hS.symm h (mem_univ h)
    simp [hz]
  rw [div_le_div_iff_of_pos_right hS]
  rcases lt_trichotomy B.α B.β with hlt | heq | hgt
  · -- the special arm is worse: an arm is good if it is not special
    have e : ∀ i, (∑ h, if B.winChance h i = max B.α B.β then W h else 0) = ∑ h, W h - W i := by
      intro i
      have : ∀ h, (if B.winChance h i = max B.α B.β then W h else 0) =
          W h - if h = i then W h else 0 := by
        intro h
        by_cases hi : i = h
        · subst hi; simp [Bandit.winChance, max_eq_right hlt.le, hlt.ne]
        · simp [Bandit.winChance, max_eq_right hlt.le, hi, Ne.symm hi]
      simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [e, e]
    constructor <;> intro h <;> nlinarith
  · -- equal chances: every arm is good
    have e : ∀ h i, B.winChance h i = max B.α B.β := by
      intro h i; simp [Bandit.winChance, heq]
    simp [e, heq]
  · -- the special arm is better: an arm is good if it is special
    have e : ∀ i, (∑ h, if B.winChance h i = max B.α B.β then W h else 0) = W i := by
      intro i
      have : ∀ h, (if B.winChance h i = max B.α B.β then W h else 0) =
          if h = i then W h else 0 := by
        intro h
        by_cases hi : i = h
        · subst hi; simp [Bandit.winChance, max_eq_left hgt.le]
        · simp [Bandit.winChance, max_eq_left hgt.le, hi, Ne.symm hi, hgt.ne]
      simp only [this, sum_ite_eq', mem_univ, ite_true]
    rw [e, e]
    constructor <;> intro h <;> nlinarith

/-- The greedy rule of `Feldman/Statement.lean` is the rule "best arm in terms of the weights". -/
theorem Bandit.isGreedy_iff (n : ℕ) (σ : Strategy Arm) :
    B.IsGreedy n σ ↔ GreedyW B.α B.β n B.prior σ :=
  forall_congr' fun r => forall_congr' fun t => forall_congr' fun i => B.good_le_iff σ r t i _

end Feldman
