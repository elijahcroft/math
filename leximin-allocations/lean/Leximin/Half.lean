import Leximin.Exchange
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The bound (Steps 2 to 4 of the written proof)

Agents with utility at most 1/2 are called *low*. `exists_rehouse` is Step 2, `facility_bound` is
Step 3 and `half_plus` is Step 4.
-/

namespace Leximin
open Finset

variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] {S : Setting N M}
  {p : (N → Option M) → ℝ}

/-! ## Changing an allocation -/

omit [DecidableEq N] [Fintype M] in
theorem demand_le_load {A : N → Option M} {i : N} {f : M} (h : A i = some f) :
    S.demand i ≤ S.load A f :=
  single_le_sum (f := S.demand) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ i, h⟩)

omit [DecidableEq N] [Fintype M] in
theorem load_mono {A B : N → Option M} {f : M} (h : ∀ i, A i = some f → B i = some f) :
    S.load A f ≤ S.load B f :=
  sum_le_sum_of_subset fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact h i hi

omit [Fintype M] in
/-- Putting agent `z` at facility `f`, if there is room. -/
theorem isAllocation_update {L : N → Option M} (hL : S.IsAllocation L) {z : N} {f : M}
    (hz : f ∈ S.acceptable z) (hne : L z ≠ some f) (hfit : S.load L f + S.demand z ≤ S.capacity f) :
    S.IsAllocation (Function.update L z (some f)) where
  accepted i g hg := by
    by_cases hi : i = z
    · subst hi
      rw [Function.update_self] at hg
      exact Option.some.inj hg ▸ hz
    · rw [Function.update_of_ne hi] at hg
      exact hL.accepted i g hg
  fits g := by
    by_cases hg : g = f
    · subst hg
      have h : (univ.filter fun i => Function.update L z (some g) i = some g) =
          insert z (univ.filter fun i => L i = some g) := by
        ext i
        by_cases hi : i = z
        · subst hi; simp
        · simp [hi]
      have hz' : z ∉ univ.filter fun i => L i = some g := by simpa using hne
      rw [Setting.load, h, sum_insert hz', add_comm]
      exact hfit
    · refine (load_mono fun i hi => ?_).trans (hL.fits g)
      by_cases hiz : i = z
      · subst hiz
        rw [Function.update_self] at hi
        exact absurd (Option.some.inj hi).symm hg
      · rwa [Function.update_of_ne hiz] at hi

omit [DecidableEq N] [Fintype M] in
/-- Leaving some agents out. -/
theorem isAllocation_restrict {B : N → Option M} (hB : S.IsAllocation B) (Q : N → Prop)
    [DecidablePred Q] : S.IsAllocation fun i => if Q i then B i else none where
  accepted i f h := by
    by_cases hi : Q i
    · exact hB.accepted i f (by simpa [hi] using h)
    · simp [hi] at h
  fits f := by
    refine (load_mono fun i hi => ?_).trans (hB.fits f)
    by_cases h : Q i
    · simpa [h] using hi
    · simp [h] at hi

omit [DecidableEq N] in
/-- Adding up the units facility by facility. -/
theorem sum_load (A : N → Option M) : ∑ f, S.load A f = S.units A := by
  simp only [Setting.load, Setting.units, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  cases h : A i with
  | none => simp
  | some g => simp

omit [DecidableEq N] [Fintype M] [DecidableEq M] in
theorem units_congr {A B : N → Option M} (h : ∀ i, (A i).isSome = (B i).isSome) :
    S.units A = S.units B := by
  simp only [Setting.units, h]

/-! ## Step 2: re-housing -/

/-- The agents served by `B` can be housed such that every one of them who is *not* at its home (the
facility given by `A`) finds no room there. -/
theorem exists_rehouse {A B : N → Option M} (hA : S.IsAllocation A) (hB : S.IsAllocation B) :
    ∃ L, S.IsAllocation L ∧ (∀ i, (L i).isSome = (B i).isSome) ∧
      ∀ z f, A z = some f → (B z).isSome → L z ≠ some f →
        S.capacity f < S.load L f + S.demand z := by
  classical
  let T : Finset (N → Option M) :=
    univ.filter fun L => S.IsAllocation L ∧ ∀ i, (L i).isSome = (B i).isSome
  have hT : T.Nonempty := ⟨B, by simp [T, hB]⟩
  obtain ⟨L, hLT, hmax⟩ :=
    exists_max_image T (fun L => #{i | L i = A i ∧ (A i).isSome}) hT
  obtain ⟨hL, hsame⟩ : S.IsAllocation L ∧ ∀ i, (L i).isSome = (B i).isSome := by
    simpa [T] using hLT
  refine ⟨L, hL, hsame, fun z f hz hBz hne => ?_⟩
  by_contra hroom
  have hL' := isAllocation_update hL (hA.accepted z f hz) hne (not_lt.1 hroom)
  have hmem : Function.update L z (some f) ∈ T := by
    simp only [T, mem_filter, mem_univ, true_and]
    refine ⟨hL', fun i => ?_⟩
    by_cases hi : i = z
    · subst hi; simp [hBz]
    · rw [Function.update_of_ne hi, hsame]
  refine absurd (hmax _ hmem) (not_le.2 (card_lt_card ?_))
  rw [ssubset_iff_of_subset]
  · refine ⟨z, ?_, ?_⟩
    · simp [hz]
    · simp [hz, hne]
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    have hiz : i ≠ z := by
      rintro rfl
      exact hne (hi.1.trans hz)
    rwa [Function.update_of_ne hiz]

/-! ## Step 3: one facility -/

/-- `cut p B` is `B` without the agents whose utility under `p` is larger than 1/2. -/
noncomputable def cut (p : (N → Option M) → ℝ) (B : N → Option M) (i : N) : Option M :=
  if served p i ≤ 1 / 2 then B i else none

omit [DecidableEq M] in
theorem cut_low {B : N → Option M} {i : N} (h : served p i ≤ 1 / 2) : cut p B i = B i :=
  ite_eq_left h

omit [DecidableEq M] in
theorem cut_high {B : N → Option M} {i : N} (h : ¬ served p i ≤ 1 / 2) : cut p B i = none :=
  ite_eq_right h

/-- What Steps 1 and 2 give for the served set `B`: `L` houses exactly the low agents of `B`; a low
agent that `B` does not serve finds no room anywhere; a low agent that is not at its home in `L`
finds no room at home. -/
structure Housed (S : Setting N M) (p : (N → Option M) → ℝ) (A B L : N → Option M) : Prop where
  alloc : S.IsAllocation L
  same : ∀ i, (L i).isSome = (cut p B i).isSome
  blocked : ∀ i f, served p i ≤ 1 / 2 → ¬ (B i).isSome → f ∈ S.acceptable i →
    S.capacity f < S.load L f + S.demand i
  home : ∀ z f, cut p A z = some f → L z ≠ some f → S.capacity f < S.load L f + S.demand z

theorem exists_housed (hp : S.IsLeximin p) {A : N → Option M} (hA : S.IsAllocation A)
    {B : N → Option M} (hB : p B ≠ 0) : ∃ L, Housed S p A B L := by
  have hcutA : S.IsAllocation (cut p A) := isAllocation_restrict hA _
  have hcutB : S.IsAllocation (cut p B) := isAllocation_restrict (hp.1.feasible B hB) _
  obtain ⟨L, hL, hsame, hhome⟩ := exists_rehouse hcutA hcutB
  have hblocked : ∀ i f, served p i ≤ 1 / 2 → ¬ (B i).isSome → f ∈ S.acceptable i →
      S.capacity f < S.load L f + S.demand i := by
    intro i f hi hBi hf
    by_contra hroom
    have hLi : L i ≠ some f := by
      intro h
      have := hsame i
      rw [cut_low hi, h] at this
      exact hBi (by simpa using this.symm)
    obtain ⟨j, hj, hBj, hLj⟩ := exchange hp hB hBi
      (isAllocation_update hL hf hLi (not_lt.1 hroom)) (by simp)
    apply hLj
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, hsame, cut_low (hj.trans hi)]
      exact hBj
  refine ⟨L, hL, hsame, hblocked, fun z f hz hne => ?_⟩
  by_cases hBz : (cut p B z).isSome
  · exact hhome z f hz hBz hne
  · have hlow : served p z ≤ 1 / 2 := by
      by_contra h
      rw [cut_high h] at hz
      exact absurd hz (by simp)
    exact hblocked z f hlow (by rwa [cut_low hlow] at hBz) (hcutA.accepted z f hz)

/-- **Step 3.** At a facility `f` which is the home of a low agent, the expected number of units
used by low agents is at least `(D_f + 1) / 2`, where `D_f` is the demand of the low agents with
home `f`. -/
theorem facility_bound (hp : S.IsLeximin p) {A : N → Option M} (hA : S.IsAllocation A)
    {L : (N → Option M) → N → Option M} (hL : ∀ B, p B ≠ 0 → Housed S p A B (L B))
    {z₀ : N} {f : M} (hz₀ : cut p A z₀ = some f) :
    (S.load (cut p A) f : ℝ) + 1 ≤ 2 * ∑ B, p B * S.load (L B) f := by
  have hcutA : S.IsAllocation (cut p A) := isAllocation_restrict hA _
  have hD1 : 1 ≤ S.load (cut p A) f := (S.demand_pos z₀).trans_le (demand_le_load hz₀)
  have hDc := hcutA.fits f
  -- the smallest load `x`
  have hne : (univ.filter fun B => p B ≠ 0).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have h1 := hp.1.sum_one
    rw [sum_eq_zero fun B _ => not_not.1 (h (mem_univ B))] at h1
    exact zero_ne_one h1
  obtain ⟨B₀, hB₀, hmin⟩ := exists_min_image _ (fun B => S.load (L B) f) hne
  replace hB₀ : p B₀ ≠ 0 := by simpa using hB₀
  replace hmin : ∀ B, p B ≠ 0 → S.load (L B₀) f ≤ S.load (L B) f := fun B hB =>
    hmin B (by simpa using hB)
  generalize hx : S.load (L B₀) f = x at hmin
  have havg : ∀ g : (N → Option M) → ℝ, (∀ B, p B ≠ 0 → g B ≤ S.load (L B) f) →
      ∑ B, p B * g B ≤ ∑ B, p B * S.load (L B) f := by
    intro g hg
    refine sum_le_sum fun B _ => ?_
    by_cases hB : p B = 0
    · simp [hB]
    · exact mul_le_mul_of_nonneg_left (hg B hB) (hp.1.nonneg B)
  have hconst : (x : ℝ) ≤ ∑ B, p B * S.load (L B) f := by
    have := havg (fun _ => x) fun B hB => by exact_mod_cast hmin B hB
    rwa [← sum_mul, hp.1.sum_one, one_mul] at this
  have hD1' : (1 : ℝ) ≤ S.load (cut p A) f := by exact_mod_cast hD1
  have hDc' : (S.load (cut p A) f : ℝ) ≤ S.capacity f := by exact_mod_cast hDc
  by_cases h1 : S.load (cut p A) f ≤ x
  · have h1' : (S.load (cut p A) f : ℝ) ≤ x := by exact_mod_cast h1
    linarith
  -- some low agent `z` with home `f` is not at `f`
  obtain ⟨z, hz, hzL⟩ : ∃ z, cut p A z = some f ∧ L B₀ z ≠ some f := by
    by_contra h
    push Not at h
    exact h1 (hx ▸ load_mono h)
  have hzb := (hL B₀ hB₀).home z f hz hzL
  have hzD := demand_le_load (S := S) hz
  -- so somebody, `i`, is at `f`
  obtain ⟨i, hi⟩ : ∃ i, L B₀ i = some f := by
    by_contra h
    push Not at h
    have h0 : S.load (L B₀) f = 0 := by
      rw [Setting.load, filter_eq_empty_iff.2 fun i _ => h i, sum_empty]
    omega
  have hix : S.demand i ≤ x := hx ▸ demand_le_load hi
  have hilow : served p i ≤ 1 / 2 := by
    by_contra h
    have := (hL B₀ hB₀).same i
    rw [hi, cut_high h] at this
    simp at this
  have hif : f ∈ S.acceptable i := (hL B₀ hB₀).alloc.accepted i f hi
  by_cases h2 : S.capacity f + 1 ≤ 2 * x
  · have h2' : (S.capacity f : ℝ) + 1 ≤ 2 * x := by exact_mod_cast h2
    linarith
  have h2' : (2 : ℝ) * x ≤ S.capacity f + 1 := by exact_mod_cast (not_le.1 h2).le
  have hlow := havg (fun B => x + (if (B i).isSome then 0 else 1) * (S.capacity f + 1 - 2 * x)) (by
    intro B hB
    by_cases hBi : (B i).isSome
    · have : (x : ℝ) ≤ S.load (L B) f := by exact_mod_cast hmin B hB
      simpa [hBi] using this
    · have h3 := (hL B hB).blocked i f hilow hBi hif
      have h4 : S.capacity f + 1 ≤ S.load (L B) f + x := by omega
      have h4' : (S.capacity f : ℝ) + 1 ≤ S.load (L B) f + x := by exact_mod_cast h4
      simp only [hBi]
      norm_num
      linarith)
  have hsum : ∑ B, p B * ((x : ℝ) + (if (B i).isSome then 0 else 1) * (S.capacity f + 1 - 2 * x)) =
      x + (1 - served p i) * (S.capacity f + 1 - 2 * x) := by
    rw [one_sub_served hp.1 i, sum_mul]
    simp only [mul_add, sum_add_distrib, ← sum_mul, hp.1.sum_one, one_mul, mul_assoc]
  rw [hsum] at hlow
  have h5 : 1 / 2 * ((S.capacity f : ℝ) + 1 - 2 * x) ≤
      (1 - served p i) * (S.capacity f + 1 - 2 * x) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

/-! ## Step 4: adding up -/

omit [DecidableEq M] in
/-- The expected number of units allocated to low agents. -/
theorem sum_units_cut (p : (N → Option M) → ℝ) :
    ∑ B, p B * (S.units (cut p B) : ℝ) =
      ∑ i, if served p i ≤ 1 / 2 then (S.demand i : ℝ) * served p i else 0 := by
  simp only [Setting.units, Nat.cast_sum, mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : served p i ≤ 1 / 2
  · rw [ite_eq_left hi, served_eq, mul_sum]
    refine sum_congr rfl fun B _ => ?_
    rw [cut_low hi]
    split_ifs <;> simp [mul_comm]
  · rw [ite_eq_right hi]
    exact sum_eq_zero fun B _ => by simp [cut_high hi]

/-- Case 1: `A` serves a low agent. -/
theorem half_case_one (hp : S.IsLeximin p) {A : N → Option M} (hA : S.IsAllocation A)
    {z₀ : N} {f₀ : M} (hz₀ : cut p A z₀ = some f₀) :
    (S.units A : ℝ) + 1 ≤ 2 * S.expectedUnits p := by
  classical
  have hex : ∀ B, ∃ L, p B ≠ 0 → Housed S p A B L := fun B => by
    by_cases hB : p B = 0
    · exact ⟨B, fun h => absurd hB h⟩
    · obtain ⟨L, hL⟩ := exists_housed hp hA hB
      exact ⟨L, fun _ => hL⟩
  choose L hL using hex
  -- the low agents
  have h1 : (S.units (cut p A) : ℝ) + 1 ≤ 2 * ∑ B, p B * (S.units (cut p B) : ℝ) := by
    have hf : ∀ f, (S.load (cut p A) f : ℝ) + (if f = f₀ then 1 else 0) ≤
        2 * ∑ B, p B * S.load (L B) f := by
      intro f
      by_cases hz : ∃ z, cut p A z = some f
      · obtain ⟨z, hz⟩ := hz
        have := facility_bound hp hA hL hz
        split_ifs <;> linarith
      · have hff : f ≠ f₀ := by
          rintro rfl
          exact hz ⟨z₀, hz₀⟩
        have h0 : S.load (cut p A) f = 0 := by
          rw [Setting.load, filter_eq_empty_iff.2 fun i _ h => hz ⟨i, h⟩, sum_empty]
        have : 0 ≤ ∑ B, p B * (S.load (L B) f : ℝ) :=
          sum_nonneg fun B _ => mul_nonneg (hp.1.nonneg B) (Nat.cast_nonneg _)
        simp only [h0, hff, ite_false]
        norm_num
        exact this
    have hs := sum_le_sum fun f (_ : f ∈ univ) => hf f
    rw [sum_add_distrib, ← Nat.cast_sum, sum_load, ← mul_sum, sum_comm] at hs
    simp only [sum_ite_eq', mem_univ, ite_true] at hs
    refine hs.trans_eq ?_
    congr 1
    refine sum_congr rfl fun B _ => ?_
    by_cases hB : p B = 0
    · simp [hB]
    · rw [← mul_sum, ← Nat.cast_sum, sum_load, units_congr (hL B hB).same]
  -- the others pay for themselves
  have h2 : (S.units A : ℝ) - S.units (cut p A) ≤
      2 * S.expectedUnits p - 2 * ∑ B, p B * (S.units (cut p B) : ℝ) := by
    rw [sum_units_cut, expectedUnits_eq]
    simp only [Setting.units, Nat.cast_sum, sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : served p i ≤ 1 / 2
    · rw [cut_low hi, ite_eq_left hi]; simp
    · have hd : (0 : ℝ) ≤ S.demand i := Nat.cast_nonneg _
      have h3 : (S.demand i : ℝ) * (1 / 2) ≤ S.demand i * served p i :=
        mul_le_mul_of_nonneg_left (not_le.1 hi).le hd
      rw [cut_high hi, ite_eq_right hi]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      split_ifs <;> linarith
  linarith

/-- Case 2: `A` serves only agents with utility larger than 1/2. -/
theorem half_case_two (hp : S.IsLeximin p) {A : N → Option M} (hA : S.IsAllocation A)
    (hhigh : ∀ i, (A i).isSome → 1 / 2 < served p i) {z : N} (hz : (A z).isSome) :
    (S.units A : ℝ) + 1 ≤ 2 * S.expectedUnits p := by
  -- if `z` is not served, somebody outside `A` is served
  have h1 : ∀ B, p B * ((∑ i, if (A i).isSome then
        (if (B i).isSome then (S.demand i : ℝ) else 0) else 0) + (if (B z).isSome then 0 else 1)) ≤
      p B * S.units B := by
    intro B
    by_cases hB : p B = 0
    · simp [hB]
    refine mul_le_mul_of_nonneg_left ?_ (hp.1.nonneg B)
    have hterm : ∀ i, (0 : ℝ) ≤ (if (B i).isSome then (S.demand i : ℝ) else 0) := fun i => by
      split_ifs <;> simp
    have hle : ∀ i ∈ univ, (if (A i).isSome then (if (B i).isSome then (S.demand i : ℝ) else 0) else 0)
        ≤ (if (B i).isSome then (S.demand i : ℝ) else 0) := fun i _ => by
      have := hterm i
      split_ifs at this ⊢ <;> first | exact le_rfl | exact this
    simp only [Setting.units, Nat.cast_sum, sum_filter, Nat.cast_ite, Nat.cast_zero]
    by_cases hBz : (B z).isSome
    · simpa [hBz] using sum_le_sum hle
    · obtain ⟨j, -, hBj, hAj⟩ := exchange hp hB hBz hA hz
      have hd : (1 : ℝ) ≤ S.demand j := by exact_mod_cast S.demand_pos j
      rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add (a := j) univ
        (fun i => if (B i).isSome then (S.demand i : ℝ) else 0) (mem_univ j)]
      have := sum_le_sum fun i (hi : i ∈ univ.erase j) => hle i (mem_univ i)
      simp only [hBz, hBj, hAj, ite_true, Bool.false_eq_true, ite_false]
      linarith
  have h2 : ∑ B, p B * ((∑ i, if (A i).isSome then
        (if (B i).isSome then (S.demand i : ℝ) else 0) else 0) + (if (B z).isSome then 0 else 1)) =
      (∑ i, if (A i).isSome then (S.demand i : ℝ) * served p i else 0) + (1 - served p z) := by
    simp only [mul_add, sum_add_distrib, ← one_sub_served hp.1 z]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : (A i).isSome
    · simp only [hi, ite_true, served_eq, mul_sum]
      refine sum_congr rfl fun B _ => ?_
      split_ifs <;> simp [mul_comm]
    · simp [hi]
  have h3 : (S.units A : ℝ) + (2 * served p z - 1) ≤
      2 * ∑ i, if (A i).isSome then (S.demand i : ℝ) * served p i else 0 := by
    have h4 : ∀ i ∈ univ, (if (A i).isSome then (S.demand i : ℝ) else 0) +
        (if i = z then 2 * served p z - 1 else 0) ≤
        2 * if (A i).isSome then (S.demand i : ℝ) * served p i else 0 := by
      intro i _
      by_cases hi : (A i).isSome
      · have hu := hhigh i hi
        have hd : (1 : ℝ) ≤ S.demand i := by exact_mod_cast S.demand_pos i
        by_cases hiz : i = z
        · subst hiz
          simp only [hi, ite_true]
          nlinarith [mul_nonneg (sub_nonneg.2 hd) (by linarith : (0 : ℝ) ≤ 2 * served p i - 1)]
        · simp only [hi, hiz, ite_true, ite_false]
          nlinarith
      · have hiz : i ≠ z := by
          rintro rfl
          exact hi hz
        simp [hi, hiz]
    have := sum_le_sum h4
    rw [sum_add_distrib, ← mul_sum] at this
    simpa [Setting.units, sum_filter] using this
  have h5 := sum_le_sum fun B (_ : B ∈ univ) => h1 B
  rw [h2] at h5
  change _ ≤ S.expectedUnits p at h5
  linarith

/-- **The bound.** -/
theorem half_plus (hp : S.IsLeximin p) {A : N → Option M} (hA : S.IsAllocation A)
    (h1 : 1 ≤ S.units A) : (S.units A : ℝ) + 1 ≤ 2 * S.expectedUnits p := by
  by_cases h : ∃ z, (A z).isSome ∧ served p z ≤ 1 / 2
  · obtain ⟨z, hz, hlow⟩ := h
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hz
    exact half_case_one hp hA (z₀ := z) (f₀ := f) (by rw [cut_low hlow, hf])
  · push Not at h
    obtain ⟨z, hz⟩ : ∃ z, (A z).isSome := by
      by_contra h0
      push Not at h0
      rw [Setting.units, filter_eq_empty_iff.2 fun i _ => h0 i, sum_empty] at h1
      omega
    exact half_case_two hp hA h hz

end Leximin
