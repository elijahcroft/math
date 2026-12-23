import Leximin.Exchange
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Leximin-optimal lotteries exist, and all of them give the same utilities

Existence: every entry of the sorted vector is a continuous function of the lottery, and the set of
lotteries is compact. So one can maximize the first entry, then the second one among the maximizers,
and so on. Uniqueness of the utilities is Theorem 8 of the paper: if two optimal lotteries differed,
their average would be better.
-/

namespace Leximin
open Finset

/-! ## Maximizing one function after the other -/

theorem exists_lexMax {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) (e : ℕ → X → ℝ) (he : ∀ k, Continuous (e k)) (n : ℕ) :
    ∃ p ∈ K, ∀ q ∈ K, ∀ m < n, (∀ j < m, e j p = e j q) → ¬ e m p < e m q := by
  have key : ∀ n : ℕ, ∃ K' ⊆ K, IsCompact K' ∧ K'.Nonempty ∧ ∀ p ∈ K', ∀ q ∈ K,
      (∀ m < n, (∀ j < m, e j p = e j q) → ¬ e m p < e m q) ∧
      ((∀ j < n, e j p = e j q) → q ∈ K') := by
    intro n
    induction n with
    | zero => exact ⟨K, subset_rfl, hK, hne, fun p _ q hq => ⟨by simp, fun _ => hq⟩⟩
    | succ n ih =>
      obtain ⟨K', hsub, hK', hne', h⟩ := ih
      obtain ⟨p₀, hp₀, hmax⟩ := hK'.exists_isMaxOn hne' (he n).continuousOn
      refine ⟨K' ∩ {p | e n p₀ ≤ e n p}, Set.inter_subset_left.trans hsub,
        hK'.inter_right (isClosed_le continuous_const (he n)), ⟨p₀, hp₀, le_refl (e n p₀)⟩, ?_⟩
      rintro p ⟨hp, hpn⟩ q hq
      refine ⟨fun m hm heq => ?_, fun heq => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · exact (h p hp q hq).1 m hm heq
        · exact not_lt.2 ((hmax ((h p hp q hq).2 heq)).trans hpn)
      · refine ⟨(h p hp q hq).2 fun j hj => heq j (hj.trans n.lt_succ_self), ?_⟩
        have h1 := heq n n.lt_succ_self
        exact (h1 ▸ hpn : e n p₀ ≤ e n q)
  obtain ⟨K', hsub, -, ⟨p, hp⟩, h⟩ := key n
  exact ⟨p, hsub hp, fun q hq => (h p hp q hq).1⟩

/-! ## The entries of the sorted vector are continuous -/

theorem continuous_entry {N : Type} [Fintype N] (k : ℕ) :
    Continuous fun u : N → ℝ => (sortedValues u).getD k 0 := by
  classical
  by_cases hk : k < Fintype.card N
  · rw [OrderTopology.continuous_iff]
    intro a
    constructor
    · have h : (fun u : N → ℝ => (sortedValues u).getD k 0) ⁻¹' Set.Ioi a =
          ⋃ T ∈ {T : Finset N | #T ≤ k}, ⋂ i ∈ Tᶜ, {u : N → ℝ | a < u i} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq,
          mem_compl, exists_prop]
        rw [← not_le, entry_le_iff u a hk, not_lt]
        constructor
        · intro h
          exact ⟨_, h, fun i hi => by simpa using hi⟩
        · rintro ⟨T, hT, h⟩
          refine (card_le_card fun i hi => ?_).trans hT
          by_contra hiT
          exact absurd (h i hiT) (not_lt.2 (by simpa using hi))
      rw [h]
      exact isOpen_biUnion fun T _ => isOpen_biInter_finset fun i _ =>
        isOpen_lt continuous_const (continuous_apply i)
    · have h : (fun u : N → ℝ => (sortedValues u).getD k 0) ⁻¹' Set.Iio a =
          ⋃ T ∈ {T : Finset N | k < #T}, ⋂ i ∈ T, {u : N → ℝ | u i < a} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq,
          exists_prop]
        rw [entry_lt_iff u a hk]
        constructor
        · intro h
          exact ⟨_, h, fun i hi => by simpa using hi⟩
        · rintro ⟨T, hT, h⟩
          exact hT.trans_le (card_le_card fun i hi => by simpa using h i hi)
      rw [h]
      exact isOpen_biUnion fun T _ => isOpen_biInter_finset fun i _ =>
        isOpen_lt (continuous_apply i) continuous_const
  · have h : ∀ u : N → ℝ, (sortedValues u).getD k 0 = 0 := by
      intro u
      have : (sortedValues u).length ≤ k := by rw [length_sortedValues]; omega
      simp [List.getD, this]
    simp only [h]
    exact continuous_const

variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

omit [DecidableEq M] in
theorem continuous_served : Continuous fun p : (N → Option M) → ℝ => served p := by
  refine continuous_pi fun i => ?_
  unfold served
  exact continuous_finsetSum _ fun A _ => continuous_apply A

/-! ## The set of lotteries is compact and not empty -/

theorem isCompact_lotteries (S : Setting N M) : IsCompact {p | S.IsLottery p} := by
  have h : {p | S.IsLottery p} = Set.Icc 0 1 ∩
      ({p | ∑ A, p A = 1} ∩ ⋂ A, ⋂ (_ : ¬ S.IsAllocation A), {p | p A = 0}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_Icc]
    constructor
    · intro hp
      refine ⟨⟨hp.nonneg, fun A => ?_⟩, hp.sum_one, fun A hA => ?_⟩
      · rw [Pi.one_apply, ← hp.sum_one]
        exact single_le_sum (fun B _ => hp.nonneg B) (mem_univ A)
      · by_contra h
        exact hA (hp.feasible A h)
    · rintro ⟨⟨h0, -⟩, h1, h2⟩
      exact ⟨h0, h1, fun A hA => by_contra fun h => hA (h2 A h)⟩
  rw [h]
  refine isCompact_Icc.inter_right (IsClosed.inter ?_ ?_)
  · exact isClosed_eq (continuous_finsetSum _ fun A _ => continuous_apply A) continuous_const
  · exact isClosed_iInter fun A => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply A) continuous_const

omit [Fintype M] [DecidableEq N] in
theorem isAllocation_empty (S : Setting N M) : S.IsAllocation fun _ => none where
  accepted i f h := by simp at h
  fits f := by simp [Setting.load]

theorem exists_lottery (S : Setting N M) : ∃ p, S.IsLottery p := by
  refine ⟨fun A => if A = fun _ => none then 1 else 0, fun A => ?_, by simp, fun A hA => ?_⟩
  · split_ifs <;> norm_num
  · have : A = fun _ => none := by
      by_contra h
      simp [h] at hA
    exact this ▸ isAllocation_empty S

/-- A leximin-optimal lottery exists. -/
theorem exists_isLeximin (S : Setting N M) : ∃ p, S.IsLeximin p := by
  obtain ⟨p, hp, h⟩ := exists_lexMax (isCompact_lotteries S) (exists_lottery S)
    (fun k p => (sortedValues (served p)).getD k 0)
    (fun k => (continuous_entry k).comp continuous_served) (Fintype.card N)
  refine ⟨p, hp, fun q hq hlex => ?_⟩
  obtain ⟨k, hk, heq, hlt⟩ := hlex
  rw [length_sortedValues] at hk
  exact h q hq k hk heq hlt

/-! ## All leximin-optimal lotteries give the same utilities -/

theorem unique_aux {S : Setting N M} {p q : (N → Option M) → ℝ} (hp : S.IsLeximin p)
    (hq : S.IsLottery q) (i : N) (hi : served p i < served q i)
    (hmin : ∀ j, served p j ≠ served q j → served p i ≤ served p j ∧ served p i ≤ served q j) :
    False := by
  have hav : ∀ j, served (fun A => (p A + q A) / 2) j = (served p j + served q j) / 2 := by
    intro j
    simp only [served, ← sum_add_distrib, sum_div]
  refine hp.2 (fun A => (p A + q A) / 2) ⟨fun A => ?_, ?_, fun A hA => ?_⟩
    (lexLess_of_raise i ?_ (fun j hj => ?_) fun j hj => ?_)
  · have := hp.1.nonneg A
    have := hq.nonneg A
    linarith
  · rw [← sum_div, sum_add_distrib, hp.1.sum_one, hq.sum_one]
    norm_num
  · by_cases h : p A = 0
    · refine hq.feasible A fun h' => hA ?_
      simp [h, h']
    · exact hp.1.feasible A h
  · rw [hav]; linarith
  · rw [hav]
    by_cases h : served p j = served q j
    · linarith
    · have := hmin j h
      linarith
  · rw [hav]
    by_cases h : served p j = served q j
    · linarith
    · have := hmin j h
      linarith

/-- Theorem 8 of the paper. -/
theorem served_unique {S : Setting N M} {p q : (N → Option M) → ℝ} (hp : S.IsLeximin p)
    (hq : S.IsLeximin q) (i : N) : served p i = served q i := by
  by_contra hne
  have hD : (univ.filter fun j => served p j ≠ served q j).Nonempty := ⟨i, by simpa using hne⟩
  obtain ⟨j, hj, hmin⟩ := exists_min_image _ (fun j => min (served p j) (served q j)) hD
  replace hj : served p j ≠ served q j := by simpa using hj
  replace hmin : ∀ m, served p m ≠ served q m →
      min (served p j) (served q j) ≤ min (served p m) (served q m) := fun m hm =>
    hmin m (by simpa using hm)
  rcases lt_or_gt_of_ne hj with h | h
  · refine unique_aux hp hq.1 j h fun m hm => ?_
    have := hmin m hm
    rw [min_eq_left h.le] at this
    exact le_min_iff.1 this
  · refine unique_aux hq hp.1 j h fun m hm => ?_
    have := hmin m hm.symm
    rw [min_eq_right h.le] at this
    exact (le_min_iff.1 this).symm

/-- Conversely, a lottery with the utilities of a leximin-optimal lottery is leximin-optimal. -/
theorem isLeximin_of_served_eq {S : Setting N M} {p q : (N → Option M) → ℝ} (hp : S.IsLeximin p)
    (hq : S.IsLottery q) (h : ∀ i, served q i = served p i) : S.IsLeximin q :=
  ⟨hq, by rw [show served q = served p from funext h]; exact hp.2⟩

end Leximin
