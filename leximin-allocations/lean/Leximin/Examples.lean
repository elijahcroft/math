import Leximin.Main
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Lex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Checks of the definitions, and two examples from the paper

* `sortedValues` lists the values in increasing order; `LexLess` is the usual order of a dictionary.
* `ex2` is Example 2 of the paper (two facilities, four agents). As stated there, the leximin
  utilities are 3/4, 3/4, 1/2, 1/2; `best` is a lottery that attains them and is proved to be
  leximin-optimal. It allocates 3 units in expectation, and 3 is also the maximum.
* `ex1` is the instance in Example 1 of the paper: one facility with 4 units, demands 3 and 2.
  Leximin serves each agent with probability 1/2 and allocates 5/2 units in expectation, the maximum
  is 3.
-/

namespace Leximin
open Finset

/-! ## The definitions -/

/-- `sortedValues u` contains the values `u i`, each as often as it occurs ... -/
theorem sortedValues_values {N : Type} [Fintype N] (u : N → ℝ) :
    (sortedValues u : Multiset ℝ) = univ.val.map u := Multiset.sort_eq _ _

/-- ... in increasing order. -/
theorem sortedValues_sorted {N : Type} [Fintype N] (u : N → ℝ) :
    (sortedValues u).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _

/-- These two properties determine it. -/
theorem sortedValues_eq {N : Type} [Fintype N] (u : N → ℝ) (l : List ℝ) (hl : l.Pairwise (· ≤ ·))
    (h : (l : Multiset ℝ) = univ.val.map u) : sortedValues u = l :=
  (Multiset.coe_eq_coe.1 ((sortedValues_values u).trans h.symm)).eq_of_pairwise'
    (sortedValues_sorted u) hl

/-- For lists of the same length, `LexLess` is the lexicographic order of the library. -/
theorem lexLess_iff_lt {v w : List ℝ} (h : v.length = w.length) : LexLess v w ↔ v < w := by
  rw [List.lt_iff_exists]
  constructor
  · rintro ⟨k, hk, heq, hlt⟩
    have hk' : k < w.length := h ▸ hk
    refine Or.inr ⟨k, hk, hk', fun j hj => ?_, ?_⟩
    · simpa [List.getD, hj.trans hk, hj.trans hk'] using heq j hj
    · simpa [List.getD, hk, hk'] using hlt
  · rintro (⟨-, h'⟩ | ⟨k, hk, hk', heq, hlt⟩)
    · omega
    · refine ⟨k, hk, fun j hj => ?_, ?_⟩
      · simpa [List.getD, hj.trans hk, hj.trans hk'] using heq j hj
      · simpa [List.getD, hk, hk'] using hlt

instance {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] (S : Setting N M) :
    DecidablePred S.IsAllocation := fun A =>
  decidable_of_iff ((∀ i f, A i = some f → f ∈ S.acceptable i) ∧ ∀ f, S.load A f ≤ S.capacity f)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

namespace Examples

/-! ## Example 2 of the paper -/

/-- Facilities 0 and 1 with 1 and 2 units. Agents 0, 1, 2, 3 (called 1 to 4 in the paper) need
1, 1, 1, 2 units; agent 0 accepts facility 0, agent 1 both, agents 2 and 3 facility 1. -/
def ex2 : Setting (Fin 4) (Fin 2) where
  demand := ![1, 1, 1, 2]
  demand_pos := by decide
  capacity := ![1, 2]
  acceptable := ![{0}, {0, 1}, {1}, {1}]

def A₁ : Fin 4 → Option (Fin 2) := ![some 0, none, none, some 1]
def A₂ : Fin 4 → Option (Fin 2) := ![none, some 0, none, some 1]
def A₃ : Fin 4 → Option (Fin 2) := ![some 0, some 1, some 1, none]

/-- The lottery that draws `A₁` and `A₂` with probability 1/4 each and `A₃` with probability 1/2. -/
noncomputable def best (A : Fin 4 → Option (Fin 2)) : ℝ :=
  (if A = A₁ then 1 / 4 else 0) + (if A = A₂ then 1 / 4 else 0) + (if A = A₃ then 1 / 2 else 0)

theorem best_isLottery : ex2.IsLottery best where
  nonneg A := by unfold best; positivity
  sum_one := by
    simp only [best, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    norm_num
  feasible A hA := by
    by_cases h1 : A = A₁
    · rw [h1]; decide
    by_cases h2 : A = A₂
    · rw [h2]; decide
    by_cases h3 : A = A₃
    · rw [h3]; decide
    simp [best, h1, h2, h3] at hA

theorem served_best : served best = ![3 / 4, 3 / 4, 1 / 2, 1 / 2] := by
  funext i
  simp only [served, best, sum_add_distrib, sum_ite_eq', mem_filter, mem_univ, true_and]
  fin_cases i <;> simp [A₁, A₂, A₃] <;> norm_num

theorem sorted_best : sortedValues (served best) = [1 / 2, 1 / 2, 3 / 4, 3 / 4] := by
  refine sortedValues_eq _ _ (by norm_num) ?_
  rw [served_best]
  have : (univ : Finset (Fin 4)).val.map ![(3 / 4 : ℝ), 3 / 4, 1 / 2, 1 / 2] =
      ([3 / 4, 3 / 4, 1 / 2, 1 / 2] : List ℝ) := rfl
  rw [this, Multiset.coe_eq_coe]
  exact List.perm_append_comm (l₁ := [1 / 2, 1 / 2]) (l₂ := [3 / 4, 3 / 4])

/-- At most one of the agents 2 and 3 is served, at most two of the agents 0, 1 and 3. -/
theorem ex2_limits : ∀ A, ex2.IsAllocation A →
    #{i ∈ ({2, 3} : Finset (Fin 4)) | (A i).isSome} ≤ 1 ∧
    #{i ∈ ({0, 1, 3} : Finset (Fin 4)) | (A i).isSome} ≤ 2 := by
  decide +kernel

/-- This lottery is leximin-optimal. -/
theorem best_isLeximin : ex2.IsLeximin best := by
  refine ⟨best_isLottery, fun q hq hlex => ?_⟩
  have h1 := sum_served_le _ 1 (fun A hA => (ex2_limits A hA).1) hq
  have h2 := sum_served_le _ 2 (fun A hA => (ex2_limits A hA).2) hq
  rw [sum_insert (by decide), sum_singleton] at h1
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton] at h2
  push_cast at h1 h2
  rw [sorted_best] at hlex
  obtain ⟨k, hk, heq, hlt⟩ := hlex
  replace hk : k < 4 := hk
  generalize served q = u at *
  have hle := fun a (m : ℕ) (hm : m < 4) => entry_le_iff u a (k := m) (by simpa using hm)
  have hlt' := fun a (m : ℕ) (hm : m < 4) => entry_lt_iff u a (k := m) (by simpa using hm)
  -- everybody has at least 1/2
  have ha : ∀ i, 1 / 2 ≤ u i := by
    intro i
    by_contra hi
    have h0 := (hlt' (1 / 2) 0 (by norm_num)).2 (card_pos.2 ⟨i, by simpa using hi⟩)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp at hlt h0; linarith
    · have := heq 0 hk0
      simp at this h0; linarith
  have hu2 : u 2 ≤ 1 / 2 := by linarith [ha 3]
  have hu3 : u 3 ≤ 1 / 2 := by linarith [ha 2]
  -- so the first difference is not at position 0 or 1
  have hk2 : 2 ≤ k := by
    by_contra hk2
    have hc : k < #{i | u i ≤ 1 / 2} := by
      refine (not_le.1 hk2).trans_le ?_
      rw [← card_pair (show (2 : Fin 4) ≠ 3 by decide)]
      refine card_le_card fun i hi => ?_
      rcases mem_insert.1 hi with rfl | hi
      · simpa using hu2
      · rw [mem_singleton.1 hi]; simpa using hu3
    have h0 := (hle (1 / 2) k hk).2 hc
    interval_cases k <;> simp at hlt h0 <;> linarith
  -- agents 0 and 1 have at least 3/4
  have h34 : ¬ (sortedValues u).getD 2 0 < 3 / 4 := by
    rcases hk2.eq_or_lt with rfl | hk3
    · simp at hlt ⊢; linarith
    · have := heq 2 hk3
      simp at this ⊢; linarith
  rw [hlt' _ 2 (by norm_num)] at h34
  have hb : ∀ i, i ≠ 2 → i ≠ 3 → 3 / 4 ≤ u i := by
    intro i hi2 hi3
    by_contra hi
    apply h34
    have hc : #({i, 2, 3} : Finset (Fin 4)) = 3 := card_eq_three.2 ⟨i, 2, 3, hi2, hi3, by decide, rfl⟩
    refine lt_of_lt_of_le (by rw [hc]; norm_num) (card_le_card (s := {i, 2, 3}) fun j hj => ?_)
    simp only [mem_insert, mem_singleton] at hj
    simp only [mem_filter, mem_univ, true_and]
    rcases hj with rfl | rfl | rfl <;> linarith
  have hb0 := hb 0 (by decide) (by decide)
  have hb1 := hb 1 (by decide) (by decide)
  -- so everybody has at most 3/4, and there is no difference at all
  have hall : ∀ i, u i ≤ 3 / 4 := by
    intro i
    fin_cases i <;> simp <;> linarith [ha 2, ha 3]
  have h0 := (hle (3 / 4) k hk).2 (by
    rw [filter_true_of_mem fun i _ => hall i]
    simpa using hk)
  interval_cases k <;> simp at hlt h0 <;> linarith

/-- As stated in the paper, every leximin-optimal lottery has the utilities 3/4, 3/4, 1/2, 1/2; ... -/
theorem ex2_served {p : (Fin 4 → Option (Fin 2)) → ℝ} (hp : ex2.IsLeximin p) :
    served p = ![3 / 4, 3 / 4, 1 / 2, 1 / 2] :=
  (funext (served_unique hp best_isLeximin)).trans served_best

/-- ... it allocates 3 units in expectation, ... -/
theorem ex2_expectedUnits {p : (Fin 4 → Option (Fin 2)) → ℝ} (hp : ex2.IsLeximin p) :
    ex2.expectedUnits p = 3 := by
  rw [expectedUnits_eq, ex2_served hp]
  simp [Fin.sum_univ_four, ex2]
  norm_num

/-- ... and 3 units is the maximum. -/
theorem ex2_maxUnits : ex2.maxUnits = 3 := by decide +kernel

/-! ## The instance of Example 1 of the paper -/

/-- One facility with 4 units, two agents who need 3 and 2 units. -/
def ex1 : Setting (Fin 2) Unit where
  demand := ![3, 2]
  demand_pos := by decide
  capacity _ := 4
  acceptable _ := univ

theorem ex1_served {p : (Fin 2 → Option Unit) → ℝ} (hp : ex1.IsLeximin p) (i : Fin 2) :
    served p i = 1 / 2 := by
  have := served_of_conflict hp (by decide +kernel) (by decide +kernel) i
  simpa using this

theorem ex1_expectedUnits {p : (Fin 2 → Option Unit) → ℝ} (hp : ex1.IsLeximin p) :
    ex1.expectedUnits p = 5 / 2 := by
  rw [expectedUnits_eq]
  simp only [ex1_served hp, Fin.sum_univ_two]
  simp [ex1]
  norm_num

theorem ex1_maxUnits : ex1.maxUnits = 3 := by decide +kernel

end Examples
end Leximin
