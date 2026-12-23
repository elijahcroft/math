import Leximin.Half
import Leximin.Existence
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp

/-!
# Instances in which only one agent can be served at a time, and the sharpness of the bound

If no allocation serves two agents, but every agent can be served, then leximin serves each of the
`n` agents with probability `1 / n` (`served_of_conflict`). The instance `oneRoom h K` has one
facility with `2 h - 1` units, one agent that needs all of them and `K` agents that need `h` units.
-/

namespace Leximin
open Finset

section Conflict
variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] {S : Setting N M}
  {p : (N → Option M) → ℝ}

/-- If no allocation serves more than `c` agents of the set `T`, the utilities of the agents in `T`
add up to at most `c`. -/
theorem sum_served_le (T : Finset N) (c : ℕ)
    (h : ∀ A, S.IsAllocation A → #{i ∈ T | (A i).isSome} ≤ c) (hp : S.IsLottery p) :
    ∑ i ∈ T, served p i ≤ c := by
  have h1 : (c : ℝ) = ∑ A, p A * c := by rw [← sum_mul, hp.sum_one, one_mul]
  simp only [served_eq]
  rw [sum_comm, h1]
  refine sum_le_sum fun A _ => ?_
  by_cases hA : p A = 0
  · simp [hA]
  rw [← mul_sum, sum_boole]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h A (hp.feasible A hA)) (hp.nonneg A)

/-- If no allocation serves two agents, the utilities add up to at most 1. -/
theorem sum_served_le_one
    (hone : ∀ A, S.IsAllocation A → ∀ i j, (A i).isSome → (A j).isSome → i = j)
    (hp : S.IsLottery p) : ∑ i, served p i ≤ 1 := by
  have := sum_served_le univ 1 (fun A hA => card_le_one.2 fun i hi j hj =>
    hone A hA i j (by simpa using hi) (by simpa using hj)) hp
  simpa using this

/-- The lottery that draws one of the maps `a i` uniformly at random. -/
noncomputable def uniform (a : N → N → Option M) (A : N → Option M) : ℝ :=
  ∑ i, if A = a i then 1 / (Fintype.card N : ℝ) else 0

theorem uniform_isLottery [Nonempty N] {a : N → N → Option M} (ha : ∀ i, S.IsAllocation (a i)) :
    S.IsLottery (uniform a) where
  nonneg A := sum_nonneg fun i _ => by split_ifs <;> positivity
  sum_one := by
    unfold uniform
    rw [sum_comm]
    simp
  feasible A hA := by
    by_contra h
    refine hA (sum_eq_zero fun i _ => ite_eq_right ?_)
    rintro rfl
    exact h (ha i)

theorem le_served_uniform {a : N → N → Option M} (h : ∀ i, (a i i).isSome) (i : N) :
    1 / (Fintype.card N : ℝ) ≤ served (uniform a) i := by
  have h0 : ∀ A, 0 ≤ uniform a A := fun A => sum_nonneg fun i _ => by split_ifs <;> positivity
  calc 1 / (Fintype.card N : ℝ) = if a i = a i then 1 / (Fintype.card N : ℝ) else 0 := by simp
    _ ≤ uniform a (a i) :=
      single_le_sum (f := fun j => if a i = a j then 1 / (Fintype.card N : ℝ) else 0)
        (fun j _ => by split_ifs <;> positivity) (mem_univ i)
    _ ≤ served (uniform a) i :=
      single_le_sum (f := uniform a) (fun A _ => h0 A) (mem_filter.2 ⟨mem_univ _, h i⟩)

theorem served_of_conflict (hp : S.IsLeximin p)
    (hone : ∀ A, S.IsAllocation A → ∀ i j, (A i).isSome → (A j).isSome → i = j)
    (halone : ∀ i, ∃ A, S.IsAllocation A ∧ (A i).isSome) (i : N) :
    served p i = 1 / Fintype.card N := by
  have : Nonempty N := ⟨i⟩
  have hn : 0 < Fintype.card N := Fintype.card_pos
  choose a ha has using halone
  have hge : ∀ j, 1 / (Fintype.card N : ℝ) ≤ served p j := by
    intro j
    by_contra hj
    refine hp.2 _ (uniform_isLottery ha) ⟨0, by rwa [length_sortedValues], by simp, ?_⟩
    have h1 : (sortedValues (served p)).getD 0 0 < 1 / (Fintype.card N : ℝ) :=
      (entry_lt_iff _ _ hn).2 (card_pos.2 ⟨j, by simpa using hj⟩)
    refine h1.trans_le (not_lt.1 fun h2 => ?_)
    obtain ⟨m, hm⟩ := card_pos.1 ((entry_lt_iff _ _ hn).1 h2)
    exact absurd (le_served_uniform has m) (not_le.2 (by simpa using hm))
  have hsum : ∑ j, (served p j - 1 / (Fintype.card N : ℝ)) ≤ 0 := by
    have hn' : (Fintype.card N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h1 : ∑ _j : N, 1 / (Fintype.card N : ℝ) = 1 := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      field_simp
    rw [sum_sub_distrib, h1]
    linarith [sum_served_le_one hone hp.1]
  have h0 := (sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hge j)).1
    (le_antisymm hsum (sum_nonneg fun j _ => sub_nonneg.2 (hge j))) i (mem_univ i)
  linarith

end Conflict

/-! ## The instance -/

/-- One facility with `2 h - 1` units; the agent `none` needs `2 h - 1` units, the `K` agents
`some k` need `h` units each. Everybody accepts the facility. -/
def oneRoom (h K : ℕ) (hh : 1 ≤ h) : Setting (Option (Fin K)) Unit where
  demand i := if i = none then 2 * h - 1 else h
  demand_pos i := by split_ifs <;> omega
  capacity _ := 2 * h - 1
  acceptable _ := univ

variable {h K : ℕ} (hh : 1 ≤ h)

theorem oneRoom_demand_ge (i : Option (Fin K)) : h ≤ (oneRoom h K hh).demand i := by
  simp only [oneRoom]; split_ifs <;> omega

theorem oneRoom_demand_le (i : Option (Fin K)) : (oneRoom h K hh).demand i ≤ 2 * h - 1 := by
  simp only [oneRoom]; split_ifs <;> omega

theorem oneRoom_conflict (A : Option (Fin K) → Option Unit) (hA : (oneRoom h K hh).IsAllocation A)
    (i j : Option (Fin K)) (hi : (A i).isSome) (hj : (A j).isSome) : i = j := by
  by_contra hij
  have hi' : A i = some () := Option.eq_some_of_isSome hi
  have hj' : A j = some () := Option.eq_some_of_isSome hj
  have h1 : ∑ m ∈ {i, j}, (oneRoom h K hh).demand m ≤ (oneRoom h K hh).load A () :=
    sum_le_sum_of_subset fun m hm => by
      rcases mem_insert.1 hm with rfl | hm
      · simpa using hi'
      · rw [mem_singleton.1 hm]; simpa using hj'
  rw [sum_pair hij] at h1
  have h2 : (oneRoom h K hh).load A () ≤ 2 * h - 1 := hA.fits ()
  have h3 := oneRoom_demand_ge hh i
  have h4 := oneRoom_demand_ge hh j
  omega

theorem oneRoom_alone (i : Option (Fin K)) :
    ∃ A, (oneRoom h K hh).IsAllocation A ∧ (A i).isSome := by
  refine ⟨fun j => if j = i then some () else none, ⟨fun j f _ => mem_univ f, fun f => ?_⟩, by simp⟩
  have : (oneRoom h K hh).load (fun j => if j = i then some () else none) f =
      (oneRoom h K hh).demand i := by
    simp [Setting.load, filter_eq']
  rw [this]
  exact oneRoom_demand_le hh i

theorem oneRoom_served {p : (Option (Fin K) → Option Unit) → ℝ}
    (hp : (oneRoom h K hh).IsLeximin p) (i : Option (Fin K)) : served p i = 1 / (K + 1) := by
  rw [served_of_conflict hp (oneRoom_conflict hh) (oneRoom_alone hh) i]
  simp

/-- Every leximin-optimal lottery allocates `h + (h - 1) / (K + 1)` units in expectation. -/
theorem oneRoom_expectedUnits {p : (Option (Fin K) → Option Unit) → ℝ}
    (hp : (oneRoom h K hh).IsLeximin p) :
    (oneRoom h K hh).expectedUnits p = h + ((h : ℝ) - 1) / (K + 1) := by
  rw [expectedUnits_eq]
  simp only [oneRoom_served hh hp]
  rw [Fintype.sum_option]
  have h1 : ((oneRoom h K hh).demand none : ℝ) = 2 * h - 1 := by
    simp only [oneRoom, ite_true]
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have h2 : ∀ k : Fin K, ((oneRoom h K hh).demand (some k) : ℝ) = h := fun k => by simp [oneRoom]
  have hK : (K : ℝ) + 1 ≠ 0 := by positivity
  simp only [h1, h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem oneRoom_maxUnits [DecidablePred (oneRoom h K hh).IsAllocation] :
    (oneRoom h K hh).maxUnits = 2 * h - 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun A hA => ?_
    have h2 : (oneRoom h K hh).load A () ≤ 2 * h - 1 := (mem_filter.1 hA).2.fits ()
    rw [← sum_load]
    simpa using h2
  · obtain ⟨A, hA, h0⟩ := oneRoom_alone (K := K) hh none
    refine le_trans ?_ (le_sup (f := (oneRoom h K hh).units) (mem_filter.2 ⟨mem_univ A, hA⟩))
    exact single_le_sum (f := (oneRoom h K hh).demand) (fun _ _ => Nat.zero_le _)
      (mem_filter.2 ⟨mem_univ none, h0⟩)

end Leximin
