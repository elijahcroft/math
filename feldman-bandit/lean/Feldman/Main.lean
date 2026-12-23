import Feldman.Greedy

/-! # The theorems: proofs of the statements in `Feldman/Statement.lean` -/

namespace Feldman
open Finset

/-- **The conjecture of Nouiehed and Ross on the Feldman bandit is true**, for any number of arms. -/
theorem greedy_is_best : GreedyIsBest := by
  intro Arm _ _ B n k σ τ hσ
  rw [B.chance_atLeast, B.chance_atLeast]
  refine val_le_val B.hα B.hβ (fun a b hab => ?_) ((B.isGreedy_iff n σ).1 hσ) τ
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hab) h2
  · exact zero_le_one
  · exact le_rfl

/-- Greedy strategies exist. -/
theorem greedy_exists : GreedyExists := by
  intro Arm _ _ B
  have : Nonempty Arm := by
    by_contra h
    have := B.prior_sum
    rw [not_nonempty_iff] at h
    simp at this
  exact ⟨greedyFrom B.α B.β B.prior, fun n => (B.isGreedy_iff n _).2 (greedyW_greedyFrom n _)⟩

/-- Choosing a strategy at random does not help. -/
theorem greedy_beats_random : GreedyBeatsRandom := by
  intro Arm _ _ B n k σ hσ J _ q τ hq hq1
  calc ∑ j, q j * B.chance (τ j) (atLeast Arm n k)
      ≤ ∑ j, q j * B.chance σ (atLeast Arm n k) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (greedy_is_best Arm B n k σ (τ j) hσ) (hq j)
    _ = B.chance σ (atLeast Arm n k) := by rw [← sum_mul, hq1, one_mul]

/-- A greedy strategy has the largest expected number of wins. -/
theorem greedy_best_on_average : GreedyBestOnAverage := by
  intro Arm _ _ B n σ τ hσ
  have e : ∀ σ, B.expectedWins σ n = val B.α B.β n (fun t => (t : ℝ)) B.prior σ :=
    fun σ => B.sum_outcome σ n _
  rw [e, e]
  exact val_le_val B.hα B.hβ (fun a b hab => Nat.cast_le.2 hab) ((B.isGreedy_iff n σ).1 hσ) τ

/-- The chances of the outcomes are at least `0` and add up to `1`. -/
theorem chances_are_chances : ChancesAreChances := by
  intro Arm _ _ B n σ
  refine ⟨fun ω => mul_nonneg (B.prior_nonneg _) (prod_nonneg fun _ _ =>
    pr_nonneg B.hα B.hβ _ _ _), ?_⟩
  have h := B.chance_seen σ (fun _ : Fin n => true) 0
  have e : seen Arm (fun _ : Fin n => true) 0 = univ := by ext ω; simp [seen]
  rw [e] at h
  rw [h]
  simp [Bandit.weight, B.prior_sum]

/-- Bayes' rule. -/
theorem posterior_is_bayes : PosteriorIsBayes := by
  intro Arm _ _ B n σ r t h
  exact B.condChance_special σ r t h

lemma Bandit.special_le_iff {Arm : Type} [Fintype Arm] [DecidableEq Arm] (B : Bandit Arm) {n : ℕ}
    (σ : Strategy Arm) (r : Fin n → Bool) (t : ℕ) (i j : Arm) :
    B.condChance σ (special n i) (seen Arm r t) ≤ B.condChance σ (special n j) (seen Arm r t) ↔
      B.weight σ r t i ≤ B.weight σ r t j := by
  rw [B.condChance_special, B.condChance_special]
  have h0 := B.weight_nonneg σ r t
  rcases (sum_nonneg fun h (_ : h ∈ univ) => h0 h).eq_or_lt with hS | hS
  · have hz : ∀ h, B.weight σ r t h = 0 :=
      fun h => (sum_eq_zero_iff_of_nonneg fun h _ => h0 h).1 hS.symm h (mem_univ h)
    simp [hz]
  · exact div_le_div_iff_of_pos_right hS

/-- If `α > β`, greedy means: always play an arm that is most likely to be the special one. -/
theorem greedy_if_special_is_better : GreedyIfSpecialIsBetter := by
  intro Arm _ _ B n σ hlt
  refine forall_congr' fun r => forall_congr' fun t => forall_congr' fun i => ?_
  rw [B.good_le_iff, B.special_le_iff]
  exact mul_le_mul_iff_right₀ (sub_pos.2 hlt)

/-- If `α < β`, greedy means: always play an arm that is least likely to be the special one. -/
theorem greedy_if_special_is_worse : GreedyIfSpecialIsWorse := by
  intro Arm _ _ B n σ hlt
  refine forall_congr' fun r => forall_congr' fun t => forall_congr' fun i => ?_
  rw [B.good_le_iff, B.special_le_iff]
  exact mul_le_mul_left_of_neg (sub_neg.2 hlt)

end Feldman
