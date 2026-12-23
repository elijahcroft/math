import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

/-!
# Steps along edges, and two independent relations

`d i` (`i : ι`) are the differences that occur. A step along an edge changes the number by `d i` or by
`-d i`; it is written as a pair (sign, `i`), and as the vector `vec` with the single entry `1` or `-1`.
-/

namespace SumDiff

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Lab (ι : Type*) := Bool × ι

def sg (b : Bool) : ℤ := if b then 1 else -1

def vec (u : Lab ι) : ι → ℤ := fun i => if i = u.2 then sg u.1 else 0

/-- The step backwards. -/
def opp (u : Lab ι) : Lab ι := (!u.1, u.2)

/-- The change of the number. -/
def val (d : ι → ℤ) (u : Lab ι) : ℤ := sg u.1 * d u.2

/-- The change of the number belonging to a sum of steps. -/
def ev (d : ι → ℤ) (n : ι → ℤ) : ℤ := ∑ i, n i * d i

/-- Sum of the absolute values of the entries. -/
def n1 (n : ι → ℤ) : ℤ := ∑ i, |n i|

omit [Fintype ι] [DecidableEq ι] in
lemma sg_cases (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma opp_opp (u : Lab ι) : opp (opp u) = u := by simp [opp]

omit [Fintype ι] [DecidableEq ι] in
lemma sg_opp (u : Lab ι) : sg (opp u).1 = -sg u.1 := by
  rcases u with ⟨b, i⟩; cases b <;> simp [opp, sg]

omit [Fintype ι] in
lemma vec_opp (u : Lab ι) : vec (opp u) = -vec u := by
  rcases u with ⟨b, j⟩
  funext i
  cases b <;> simp only [vec, opp, Pi.neg_apply] <;> split_ifs <;> simp [sg, *]

omit [Fintype ι] [DecidableEq ι] in
lemma val_opp (d : ι → ℤ) (u : Lab ι) : val d (opp u) = -val d u := by
  simp only [val, sg_opp]; simp [opp]

lemma ev_vec (d : ι → ℤ) (u : Lab ι) : ev d (vec u) = val d u := by
  simp [ev, vec, val]

omit [DecidableEq ι] in
lemma ev_add (d m n : ι → ℤ) : ev d (m + n) = ev d m + ev d n := by
  simp only [ev, Pi.add_apply, add_mul, sum_add_distrib]

omit [DecidableEq ι] in
lemma ev_sub (d m n : ι → ℤ) : ev d (m - n) = ev d m - ev d n := by
  simp only [ev, Pi.sub_apply, sub_mul, sum_sub_distrib]

omit [Fintype ι] in
lemma vec_bound (u : Lab ι) (i : ι) : -1 ≤ vec u i ∧ vec u i ≤ 1 := by
  unfold vec
  rcases sg_cases u.1 with h | h <;> split_ifs <;> simp [h]

omit [Fintype ι] [DecidableEq ι] in
lemma val_ne_zero {d : ι → ℤ} (hpos : ∀ i, 0 < d i) (u : Lab ι) : val d u ≠ 0 := by
  have := hpos u.2
  rcases sg_cases u.1 with h | h <;> simp only [val, h] <;> omega

/-! ### Sums of steps without cancellation -/

def vecs (U : List (Lab ι)) : ι → ℤ := (U.map vec).sum

omit [Fintype ι] in
@[simp] lemma vecs_cons (u : Lab ι) (U : List (Lab ι)) : vecs (u :: U) = vec u + vecs U := by
  simp [vecs]

omit [Fintype ι] in
@[simp] lemma vecs_nil : vecs ([] : List (Lab ι)) = 0 := rfl

/-- No step occurs together with its opposite. -/
def NoOpp (T : List (Lab ι)) : Prop := ∀ u ∈ T, opp u ∉ T

omit [Fintype ι] in
lemma sign_nonneg (u : Lab ι) (T : List (Lab ι)) (h : opp u ∉ T) :
    0 ≤ sg u.1 * vecs T u.2 := by
  induction T with
  | nil => simp
  | cons w T ih =>
    have h1 := ih (fun h' => h (by simp [h']))
    have h2 : opp u ≠ w := fun h' => h (by simp [h'])
    rw [vecs_cons, Pi.add_apply, mul_add]
    refine add_nonneg ?_ h1
    unfold vec
    split_ifs with hi
    · rcases u with ⟨b, i⟩
      rcases w with ⟨b', j⟩
      simp only at hi
      subst hi
      cases b <;> cases b' <;> simp_all [opp, sg]
    · simp

lemma n1_cons (u : Lab ι) (n : ι → ℤ) (h : 0 ≤ sg u.1 * n u.2) :
    n1 (vec u + n) = n1 n + 1 := by
  have : ∀ i, |(vec u + n) i| = |n i| + if i = u.2 then 1 else 0 := by
    intro i
    simp only [Pi.add_apply, vec]
    split_ifs with hi
    · subst hi
      rcases sg_cases u.1 with h' | h' <;> rw [h'] at h ⊢
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    · simp
  simp only [n1, this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

lemma n1_le (U : List (Lab ι)) : n1 (vecs U) ≤ U.length := by
  induction U with
  | nil => simp [n1]
  | cons u U ih =>
    have h1 : n1 (vec u + vecs U) ≤ n1 (vec u) + n1 (vecs U) := by
      simp only [n1, ← sum_add_distrib]
      exact sum_le_sum fun i _ => abs_add_le _ _
    have h2 : n1 (vec u) = 1 := by
      have := n1_cons u 0 (by simp)
      simpa [n1] using this
    rw [vecs_cons, List.length_cons]; push_cast; linarith

lemma n1_eq (T : List (Lab ι)) (h : NoOpp T) : n1 (vecs T) = T.length := by
  induction T with
  | nil => simp [n1]
  | cons u T ih =>
    have h1 := ih (fun w hw hw' => h w (by simp [hw]) (by simp [hw']))
    have h2 : opp u ∉ T := fun h' => h u (by simp) (by simp [h'])
    rw [vecs_cons, n1_cons u _ (sign_nonneg u T h2), h1]; simp

/-- If a list of steps has the same sum and the same length as a list without cancellation, then it
is a rearrangement of it. -/
lemma perm_of_vecs (U T : List (Lab ι)) (hT : NoOpp T) (h : vecs U = vecs T)
    (hl : U.length = T.length) : U.Perm T := by
  induction U generalizing T with
  | nil => rw [List.eq_nil_of_length_eq_zero (l := T) (by simpa using hl.symm)]
  | cons u U ih =>
    have hu : u ∈ T := by
      by_contra hcon
      have h1 := n1_cons (opp u) (vecs T) (sign_nonneg (opp u) T (by simpa using hcon))
      have h2 : vec (opp u) + vecs T = vecs U := by
        rw [← h, vecs_cons, vec_opp]; abel
      have h3 := n1_le U
      have h4 := n1_eq T hT
      rw [h2, h4, ← hl] at h1
      simp only [List.length_cons] at h1
      push_cast at h1
      linarith
    have hp := List.perm_cons_erase hu
    have h5 : vecs T = vec u + vecs (T.erase u) := by
      rw [← vecs_cons]; exact (hp.map vec).sum_eq
    refine (List.Perm.cons u (ih (T.erase u) ?_ ?_ ?_)).trans hp.symm
    · exact fun w hw hw' => hT w (List.mem_of_mem_erase hw) (List.mem_of_mem_erase hw')
    · rw [vecs_cons, h5] at h; exact add_left_cancel h
    · have := hp.length_eq
      simp only [List.length_cons] at this hl
      omega

/-! ### The seven vertices

A triangle `v₁ v₂ v₃` with the steps `a, b, c`, and a point `z` joined to each `vᵢ` by a path of the two
steps `gᵢ, hᵢ` over `wᵢ`. The number at `z` is taken as `0`. -/

lemma seven_bad {d : ι → ℤ} (a b c g₁ h₁ g₂ h₂ g₃ h₃ : Lab ι)
    (h0 : val d a + val d b + val d c = 0) (hopp : NoOpp [a, b, c])
    (e₁ : vec g₁ + vec h₁ + vec a - vec g₂ - vec h₂ = vec a + vec b + vec c)
    (e₂ : vec g₂ + vec h₂ + vec b - vec g₃ - vec h₃ = vec a + vec b + vec c)
    (n₁ : val d g₁ + val d h₁ ≠ val d g₃) (n₂ : val d g₁ ≠ val d g₃ + val d h₃)
    (n₃ : val d g₂ + val d h₂ ≠ 0) (n₄ : val d g₂ ≠ val d g₃ + val d h₃)
    (n₅ : val d g₂ ≠ val d g₁ + val d h₁) : False := by
  have v₁ := congrArg (ev d) e₁
  have v₂ := congrArg (ev d) e₂
  simp only [ev_add, ev_sub, ev_vec] at v₁ v₂
  have hT : NoOpp [a, b, c, c] := by
    intro u hu hu'
    refine hopp u ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; tauto
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu' ⊢; tauto
  have hP : [g₁, h₁, opp g₃, opp h₃].Perm [a, b, c, c] := by
    refine perm_of_vecs _ _ hT ?_ rfl
    simp only [vecs_cons, vecs_nil, vec_opp, add_zero]
    have := congrArg₂ (· + ·) e₁ e₂
    funext i
    have h := congrFun this i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h ⊢
    linarith
  have hg : g₁ = a ∨ g₁ = b ∨ g₁ = c := by
    have := hP.subset (List.mem_cons_self (a := g₁))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this; tauto
  rcases hg with rfl | rfl | rfl
  · have hP' := hP.cons_inv
    have hh : h₁ = b ∨ h₁ = c := by
      have := hP'.subset (List.mem_cons_self (a := h₁))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this; tauto
    rcases hh with rfl | rfl
    · have : opp g₃ = c := by
        have := hP'.cons_inv.subset (List.mem_cons_self (a := opp g₃))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this; tauto
      have h1 := val_opp d g₃
      rw [this] at h1
      omega
    · omega
  · have hP' := (hP.trans (List.Perm.swap g₁ a [c, c])).cons_inv
    have hh : h₁ = a ∨ h₁ = c := by
      have := hP'.subset (List.mem_cons_self (a := h₁))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this; tauto
    rcases hh with rfl | rfl
    · have : opp g₃ = c := by
        have := hP'.cons_inv.subset (List.mem_cons_self (a := opp g₃))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this; tauto
      have h1 := val_opp d g₃
      rw [this] at h1
      omega
    · omega
  · have hP' := (hP.trans (List.perm_middle (a := g₁) (l₁ := [a, b]) (l₂ := [g₁]))).cons_inv
    have hh : h₁ = a ∨ h₁ = b ∨ h₁ = g₁ := by
      have := hP'.subset (List.mem_cons_self (a := h₁))
      simpa using this
    rcases hh with rfl | rfl | rfl
    · -- the only case in which `w₂` is needed
      by_cases hab : h₁ = b
      · subst hab; omega
      · have hP₂ : [g₂, h₂].Perm [h₁, opp b] := by
          refine perm_of_vecs _ _ ?_ ?_ rfl
          · intro u hu hu'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hu'
            have self : ∀ u : Lab ι, opp u ≠ u := by
              rintro ⟨x, i⟩; cases x <;> simp [opp]
            rcases hu with rfl | rfl <;> rcases hu' with h | h
            · exact self _ h
            · exact hab (by simpa using congrArg opp h)
            · exact hab (by simpa using h.symm)
            · exact self _ h
          · simp only [vecs_cons, vecs_nil, vec_opp, add_zero]
            funext i
            have h := congrFun e₁ i
            simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h ⊢
            linarith
        have hg₂ : g₂ = h₁ ∨ g₂ = opp b := by
          have := hP₂.subset (List.mem_cons_self (a := g₂))
          simpa using this
        rcases hg₂ with rfl | rfl
        · omega
        · rw [val_opp] at *; omega
    · omega
    · omega

omit [Fintype ι] [DecidableEq ι] in
lemma opp_ne (u : Lab ι) : opp u ≠ u := by
  rcases u with ⟨x, i⟩; cases x <;> simp [opp]

omit [Fintype ι] [DecidableEq ι] in
/-- No two steps of a triangle are opposite: the third one would change nothing. -/
lemma triangle_noOpp {d : ι → ℤ} (hpos : ∀ i, 0 < d i) (a b c : Lab ι)
    (h0 : val d a + val d b + val d c = 0) : NoOpp [a, b, c] := by
  have oab : opp a ≠ b := fun h => val_ne_zero hpos c (by rw [← h, val_opp] at h0; omega)
  have obc : opp b ≠ c := fun h => val_ne_zero hpos a (by rw [← h, val_opp] at h0; omega)
  have oca : opp c ≠ a := fun h => val_ne_zero hpos b (by rw [← h, val_opp] at h0; omega)
  have oba : opp b ≠ a := fun h => oab (by rw [← h, opp_opp])
  have ocb : opp c ≠ b := fun h => obc (by rw [← h, opp_opp])
  have oac : opp a ≠ c := fun h => oca (by rw [← h, opp_opp])
  intro u hu hu'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hu'
  rcases hu with rfl | rfl | rfl <;> rcases hu' with h | h | h <;>
    first | exact opp_ne _ h | exact absurd h (by assumption)

omit [Fintype ι] [DecidableEq ι] in
/-- Steps with the same index that are not opposite are equal. -/
lemma eq_of_index (u w : Lab ι) (h : opp u ≠ w) (h' : u.2 = w.2) : u = w := by
  rcases u with ⟨x, i⟩
  rcases w with ⟨x', j⟩
  simp only at h'; subst h'
  cases x <;> cases x' <;> first | rfl | exact absurd rfl h

omit [Fintype ι] in
/-- The sum of the steps of a triangle has an entry `1` or `-1`. -/
lemma triangle_unit {d : ι → ℤ} (hpos : ∀ i, 0 < d i) (a b c : Lab ι)
    (h0 : val d a + val d b + val d c = 0) :
    ∃ j, (vec a + vec b + vec c) j = 1 ∨ (vec a + vec b + vec c) j = -1 := by
  have hopp := triangle_noOpp hpos a b c h0
  have oab : opp a ≠ b := fun h => hopp a (by simp) (by simp [h])
  have oca : opp c ≠ a := fun h => hopp c (by simp) (by simp [h])
  by_cases h1 : a.2 = b.2
  · have h1' := eq_of_index a b oab h1
    have h2 : c.2 ≠ a.2 := fun h => by
      have := eq_of_index c a oca h
      rw [← h1', this] at h0
      exact val_ne_zero hpos a (by omega)
    refine ⟨c.2, ?_⟩
    have h3 : c.2 ≠ b.2 := h1 ▸ h2
    simpa [vec, h2, h3] using sg_cases c.1
  · by_cases h2 : a.2 = c.2
    · refine ⟨b.2, ?_⟩
      have h3 : b.2 ≠ c.2 := h2 ▸ (Ne.symm h1)
      simpa [vec, Ne.symm h1, h3] using sg_cases b.1
    · refine ⟨a.2, ?_⟩
      simpa [vec, h1, h2] using sg_cases a.1

/-- Five steps whose sum `s` is parallel to the triangle sum: then `s` is `1` or `-1` times it. -/
lemma five_steps {d : ι → ℤ} (hpos : ∀ i, 0 < d i) (a b c : Lab ι)
    (h0 : val d a + val d b + val d c = 0) (u₁ u₂ u₃ u₄ u₅ : Lab ι)
    (hpar : ∀ i j, (vec a + vec b + vec c) i * (vec u₁ + vec u₂ + vec u₃ + vec u₄ + vec u₅) j
      - (vec a + vec b + vec c) j * (vec u₁ + vec u₂ + vec u₃ + vec u₄ + vec u₅) i = 0) :
    ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
      ∀ i, (vec u₁ + vec u₂ + vec u₃ + vec u₄ + vec u₅) i = t * (vec a + vec b + vec c) i := by
  obtain ⟨j₀, hj₀⟩ := triangle_unit hpos a b c h0
  have hn3 : n1 (vec a + vec b + vec c) = 3 := by
    have := n1_eq _ (triangle_noOpp hpos a b c h0)
    simpa [add_assoc] using this
  have h5 : n1 (vec u₁ + vec u₂ + vec u₃ + vec u₄ + vec u₅) ≤ 5 := by
    have := n1_le [u₁, u₂, u₃, u₄, u₅]
    simpa [add_assoc] using this
  have hodd : ∑ i, (vec u₁ + vec u₂ + vec u₃ + vec u₄ + vec u₅) i ≠ 0 := by
    have hsum : ∀ u : Lab ι, ∑ i, vec u i = sg u.1 := by intro u; simp [vec]
    simp only [Pi.add_apply, sum_add_distrib, hsum]
    have k₁ := sg_cases u₁.1
    have k₂ := sg_cases u₂.1
    have k₃ := sg_cases u₃.1
    have k₄ := sg_cases u₄.1
    have k₅ := sg_cases u₅.1
    omega
  generalize vec u₁ + vec u₂ + vec u₃ + vec u₄ + vec u₅ = s at *
  generalize vec a + vec b + vec c = r at *
  have ht : ∀ i, s i = (r j₀ * s j₀) * r i := by
    intro i
    have := hpar i j₀
    rcases hj₀ with h' | h' <;> rw [h'] at this ⊢ <;> linarith
  generalize r j₀ * s j₀ = t at ht
  refine ⟨t, ?_, ht⟩
  have h6 : n1 s = |t| * 3 := by
    rw [← hn3]; simp only [n1, ht, abs_mul, ← mul_sum]
  have h7 : |t| ≤ 1 := by omega
  have h8 := abs_le.1 h7
  have h9 : t ≠ 0 := by
    rintro rfl
    exact hodd (by simp [ht])
  omega

/-- The label sums of the cycles contain two vectors that are not parallel. -/
theorem two_relations {d : ι → ℤ} (hpos : ∀ i, 0 < d i)
    (a b c g₁ h₁ g₂ h₂ g₃ h₃ : Lab ι)
    (hab : val d g₂ + val d h₂ = val d g₁ + val d h₁ + val d a)
    (hbc : val d g₃ + val d h₃ = val d g₂ + val d h₂ + val d b)
    (hca : val d g₁ + val d h₁ = val d g₃ + val d h₃ + val d c)
    (z₁ : val d g₁ + val d h₁ ≠ 0) (z₂ : val d g₂ + val d h₂ ≠ 0) (z₃ : val d g₃ + val d h₃ ≠ 0)
    (w₁₂ : val d g₁ ≠ val d g₂ + val d h₂) (w₁₃ : val d g₁ ≠ val d g₃ + val d h₃)
    (w₂₁ : val d g₂ ≠ val d g₁ + val d h₁) (w₂₃ : val d g₂ ≠ val d g₃ + val d h₃)
    (w₃₁ : val d g₃ ≠ val d g₁ + val d h₁) (w₃₂ : val d g₃ ≠ val d g₂ + val d h₂) :
    ∃ r₁ r₂ : ι → ℤ, ev d r₁ = 0 ∧ ev d r₂ = 0 ∧ (∀ i, |r₁ i| ≤ 5) ∧ (∀ i, |r₂ i| ≤ 5) ∧
      ∃ i j, r₁ i * r₂ j - r₁ j * r₂ i ≠ 0 := by
  by_contra hcon
  have h0 : val d a + val d b + val d c = 0 := by omega
  have hr0 : ev d (vec a + vec b + vec c) = 0 := by simp only [ev_add, ev_vec]; omega
  -- a cycle of length five is `1` or `-1` times the triangle
  have five : ∀ u₁ u₂ u₃ u₄ u₅ : Lab ι, ev d (vec u₁ + vec u₂ + vec u₃ + vec u₄ + vec u₅) = 0 →
      ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ ∀ i,
        (vec u₁ + vec u₂ + vec u₃ + vec u₄ + vec u₅) i = t * (vec a + vec b + vec c) i := by
    intro u₁ u₂ u₃ u₄ u₅ h
    refine five_steps hpos a b c h0 u₁ u₂ u₃ u₄ u₅ ?_
    by_contra hne
    push Not at hne
    refine hcon ⟨_, _, hr0, h, fun i => ?_, fun i => ?_, hne⟩
    · have ha := vec_bound a i
      have hb := vec_bound b i
      have hc := vec_bound c i
      rw [abs_le]; simp only [Pi.add_apply]; constructor <;> linarith
    · have h1 := vec_bound u₁ i
      have h2 := vec_bound u₂ i
      have h3 := vec_bound u₃ i
      have h4 := vec_bound u₄ i
      have h5 := vec_bound u₅ i
      rw [abs_le]; simp only [Pi.add_apply]; constructor <;> linarith
  obtain ⟨t₁, ht₁, e₁⟩ := five g₁ h₁ a (opp g₂) (opp h₂)
    (by simp only [ev_add, ev_vec, val_opp]; omega)
  obtain ⟨t₂, ht₂, e₂⟩ := five g₂ h₂ b (opp g₃) (opp h₃)
    (by simp only [ev_add, ev_vec, val_opp]; omega)
  obtain ⟨t₃, ht₃, e₃⟩ := five g₃ h₃ c (opp g₁) (opp h₁)
    (by simp only [ev_add, ev_vec, val_opp]; omega)
  simp only [vec_opp, Pi.add_apply, Pi.neg_apply] at e₁ e₂ e₃
  -- the three cycles add up to the triangle
  have hsum : t₁ + t₂ + t₃ = 1 := by
    obtain ⟨j₀, hj₀⟩ := triangle_unit hpos a b c h0
    have h1 := e₁ j₀
    have h2 := e₂ j₀
    have h3 := e₃ j₀
    simp only [Pi.add_apply] at hj₀
    rcases hj₀ with h' | h' <;> rw [h'] at h1 h2 h3 <;> linarith
  -- exactly one factor is `-1`; the three cases are rotations of each other
  have hcase : (t₁ = 1 ∧ t₂ = 1) ∨ (t₃ = 1 ∧ t₁ = 1) ∨ (t₂ = 1 ∧ t₃ = 1) := by omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine seven_bad a b c g₁ h₁ g₂ h₂ g₃ h₃ h0 (triangle_noOpp hpos _ _ _ h0) ?_ ?_
      w₃₁.symm w₁₃ z₂ w₂₃ w₂₁
    · funext i; have := e₁ i; simp only [Pi.add_apply, Pi.sub_apply]; linarith
    · funext i; have := e₂ i; simp only [Pi.add_apply, Pi.sub_apply]; linarith
  · have h0' : val d c + val d a + val d b = 0 := by omega
    refine seven_bad c a b g₃ h₃ g₁ h₁ g₂ h₂ h0' (triangle_noOpp hpos _ _ _ h0') ?_ ?_
      w₂₃.symm w₃₂ z₁ w₁₂ w₁₃
    · funext i; have := e₃ i; simp only [Pi.add_apply, Pi.sub_apply]; linarith
    · funext i; have := e₁ i; simp only [Pi.add_apply, Pi.sub_apply]; linarith
  · have h0' : val d b + val d c + val d a = 0 := by omega
    refine seven_bad b c a g₂ h₂ g₃ h₃ g₁ h₁ h0' (triangle_noOpp hpos _ _ _ h0') ?_ ?_
      w₁₂.symm w₂₁ z₃ w₃₁ w₃₂
    · funext i; have := e₂ i; simp only [Pi.add_apply, Pi.sub_apply]; linarith
    · funext i; have := e₃ i; simp only [Pi.add_apply, Pi.sub_apply]; linarith

end SumDiff
