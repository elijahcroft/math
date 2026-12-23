import Leximin.Statement
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Linarith

/-!
# Sorted vectors

The entry at position `k` of the sorted vector is described by counting (`entry_le_iff`): it is at
most `a` exactly if more than `k` agents have a value at most `a`. From this we get
`lexLess_of_raise`: if one agent with value `t` rises above `t`, nobody with a value up to `t` falls,
and everybody above `t` stays above `t`, then the sorted vector gets lexicographically larger.
-/

namespace Leximin
open Finset

/-- In a sorted list, the entries with a downward closed property `P` come first. -/
theorem getD_iff_lt_countP (P : ℝ → Prop) [DecidablePred P] (hP : ∀ a b, a ≤ b → P b → P a) :
    ∀ (l : List ℝ), l.Pairwise (· ≤ ·) → ∀ k < l.length, (P (l.getD k 0) ↔ k < l.countP (P ·))
  | [], _, k, hk => by simp at hk
  | x :: l, hl, k, hk => by
    rw [List.pairwise_cons] at hl
    by_cases hx : P x
    · rw [List.countP_cons_of_pos (by simpa using hx)]
      cases k with
      | zero => simpa using hx
      | succ k =>
        have := getD_iff_lt_countP P hP l hl.2 k (by simpa using hk)
        simpa using this
    · have h0 : (x :: l).countP (P ·) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · simpa using hx
        · simpa using fun h => hx (hP _ _ (hl.1 y hy) h)
      rw [h0]
      simp only [Nat.not_lt_zero, iff_false]
      intro h
      apply hx
      cases k with
      | zero => simpa using h
      | succ k =>
        have hk' : k < l.length := by simpa using hk
        have hm : l.getD k 0 ∈ l := by
          have h' : l.getD k 0 = l[k] := by simp [List.getD, hk']
          rw [h']; exact List.getElem_mem hk'
        exact hP _ _ (hl.1 _ hm) (by simpa using h)

variable {N : Type} [Fintype N]

theorem length_sortedValues (u : N → ℝ) : (sortedValues u).length = Fintype.card N := by
  simp [sortedValues]

/-- Counting description of the entries of the sorted vector. -/
theorem entry_iff (u : N → ℝ) (P : ℝ → Prop) [DecidablePred P] (hP : ∀ a b, a ≤ b → P b → P a)
    {k : ℕ} (hk : k < Fintype.card N) :
    P ((sortedValues u).getD k 0) ↔ k < #{i | P (u i)} := by
  rw [getD_iff_lt_countP P hP (sortedValues u) (Multiset.pairwise_sort _ _) k
    (by rwa [length_sortedValues])]
  have h : (sortedValues u).countP (P ·) = #{i | P (u i)} := by
    rw [← Multiset.coe_countP, sortedValues, Multiset.sort_eq, Multiset.countP_map]
    rfl
  rw [h]

theorem entry_le_iff (u : N → ℝ) (a : ℝ) {k : ℕ} (hk : k < Fintype.card N) :
    (sortedValues u).getD k 0 ≤ a ↔ k < #{i | u i ≤ a} :=
  entry_iff u (· ≤ a) (fun _ _ h h' => h.trans h') hk

theorem entry_lt_iff (u : N → ℝ) (a : ℝ) {k : ℕ} (hk : k < Fintype.card N) :
    (sortedValues u).getD k 0 < a ↔ k < #{i | u i < a} :=
  entry_iff u (· < a) (fun _ _ h h' => h.trans_lt h') hk

/-- For the lexicographic comparison it is enough that at some position the entry gets larger, and
no earlier entry gets smaller. -/
theorem lexLess_of_le {v w : List ℝ} {k : ℕ} (hk : k < v.length)
    (hle : ∀ j < k, v.getD j 0 ≤ w.getD j 0) (hlt : v.getD k 0 < w.getD k 0) : LexLess v w := by
  classical
  have hex : ∃ m, v.getD m 0 < w.getD m 0 := ⟨k, hlt⟩
  have hmk : Nat.find hex ≤ k := Nat.find_min' hex hlt
  refine ⟨Nat.find hex, hmk.trans_lt hk, fun j hj => ?_, Nat.find_spec hex⟩
  exact le_antisymm (hle j (hj.trans_le hmk)) (not_lt.1 (Nat.find_min hex hj))

/-- Raising an agent `i` above its value `u i`, while nobody with a value `≤ u i` gets less and
everybody with a value `> u i` stays above `u i`, gives a lexicographically larger sorted vector. -/
theorem lexLess_of_raise {u w : N → ℝ} (i : N) (hi : u i < w i)
    (hlow : ∀ j, u j ≤ u i → u j ≤ w j) (hhigh : ∀ j, u i < u j → u i < w j) :
    LexLess (sortedValues u) (sortedValues w) := by
  classical
  have hsub : ∀ a ≤ u i, ∀ j, w j ≤ a → u j ≤ a := by
    intro a ha j hj
    rcases le_or_gt (u j) (u i) with h | h
    · exact (hlow j h).trans hj
    · exact absurd (hj.trans ha) (not_le.2 (hhigh j h))
  have hlt : #{j | w j ≤ u i} < #{j | u j ≤ u i} := by
    apply card_lt_card
    rw [ssubset_iff_of_subset (fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hsub _ le_rfl j hj)]
    exact ⟨i, by simp, by simpa using hi⟩
  have hcard : #{j | u j ≤ u i} ≤ Fintype.card N := card_le_univ _
  apply lexLess_of_le (k := #{j | w j ≤ u i})
  · rw [length_sortedValues]; omega
  · intro j hj
    have hjN : j < Fintype.card N := by omega
    have h1 : (sortedValues w).getD j 0 ≤ u i := (entry_le_iff w _ hjN).2 hj
    rw [entry_le_iff u _ hjN]
    refine ((entry_le_iff w _ hjN).1 le_rfl).trans_le (card_le_card fun m hm => ?_)
    simp only [mem_filter, mem_univ, true_and] at hm ⊢
    exact hsub _ h1 m hm
  · have hkN : #{j | w j ≤ u i} < Fintype.card N := by omega
    exact ((entry_le_iff u _ hkN).2 hlt).trans_lt
      (not_le.1 fun h => lt_irrefl _ ((entry_le_iff w _ hkN).1 h))

end Leximin
