import Search.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The corrected condition: Theorems F and G

Lower bound for the cost: `low a w = b (p' - F'(w)) - a (1 - F(a) - F'(w))`, where ray `j` is explored to `a` and the other ray to `w`.
-/

namespace Search

open Finset

variable {n : ℕ}

/-- A lower bound for the cost still to come when ray `j` is explored to `a` and the other ray to `w`. -/
noncomputable def low (h : Hiding n) (j : Ray) (a w : ℝ) : ℝ :=
  h.len j * (h.p j.other - h.F j.other w) - a * (1 - h.F j a - h.F j.other w)

/-- The key inequality: after exploring ray `j` to `a`, a leg to `y` on the other ray, then finishing in order. -/
lemma key {h : Hiding n} {j : Ray} (hc : Criterion h j) {a w y : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) (hwy : w ≤ y) :
    low h j a w ≤ y * (1 - h.F j a - h.F j.other y) + h.len j * (h.p j.other - h.F j.other y) := by
  have hb := h.len_pos j
  have hb' := h.len_pos j.other
  have hp := p_add h j
  have g1 := F_le_p h j a
  have g2 := F_le_p h j.other w
  have g3 := F_le_p h j.other y
  have g4 := F_nonneg h j.other w
  have hy : 0 ≤ y := hw.trans hwy
  have g5 : 0 ≤ y * (1 - h.F j a - h.F j.other y) := mul_nonneg hy (by linarith)
  have g6 : 0 ≤ h.len j * (h.p j.other - h.F j.other y) := mul_nonneg hb.le (by linarith)
  unfold low
  rcases le_or_gt (h.len j) a with hab | hab
  · rw [F_end h j hab] at g5 ⊢
    have g7 : 0 ≤ (a - h.len j) * (h.p j.other - h.F j.other w) := mul_nonneg (by linarith) (by linarith)
    have g8 : 1 - h.p j = h.p j.other := by linarith
    rw [g8] at g5 ⊢
    linarith
  · have g7 : 0 ≤ (h.len j - a) * h.F j.other w := mul_nonneg (by linarith) g4
    rcases hy.lt_or_eq with hy0 | hy0
    · rcases le_or_gt y (h.len j.other) with hyb | hyb
      · have := hc a y ha hab hy0 hyb
        linarith
      · have := hc a (h.len j.other) ha hab hb' le_rfl
        rw [F_end h j.other le_rfl] at this
        rw [F_end h j.other hyb.le]
        have g8 : 0 ≤ (y - h.len j.other) * (1 - h.F j a - h.p j.other) := mul_nonneg (by linarith) (by linarith)
        linarith
    · subst hy0
      have hw0 : w = 0 := le_antisymm hwy hw
      subst hw0
      rw [F_zero]
      have : 0 ≤ a * (1 - h.F j a - 0) := mul_nonneg ha (by linarith [F_nonneg h j.other 0, F_le_p h j.other 0])
      linarith

/-- Under the condition the cost of any finite list of legs that covers everything is at least `low`; and the same with a leg on the
other ray in front (that leg explored the other ray from `w` to `u j.other`). -/
lemma cost_ge {h : Hiding n} {j : Ray} (hc : Criterion h j) (legs : List Leg) (h0 : ∀ l ∈ legs, 0 ≤ l.2) (u : Ray → ℝ)
    (hu : ∀ k, 0 ≤ u k) (hcov : Covers h u legs) :
    low h j (u j) (u j.other) ≤ cost h u legs ∧
    ∀ w, 0 ≤ w → w ≤ u j.other → low h j (u j) w ≤ u j.other * unfound h u + cost h u legs := by
  induction legs generalizing u with
  | nil =>
    have hz : unfound h u = 0 := by
      refine sum_eq_zero fun i _ => ?_
      split_ifs with g
      · rfl
      · rcases (h.prob_nonneg i).lt_or_eq with g1 | g1
        · rcases hcov i g1 with g2 | ⟨l, hl, -⟩
          · exact absurd g2 g
          · simp at hl
        · exact g1.symm
    have hz' := hz
    rw [unfound_eq h j] at hz'
    have g1 := F_le_p h j (u j)
    have g2 := F_le_p h j.other (u j.other)
    have g3 := p_add h j
    have g4 : h.p j.other - h.F j.other (u j.other) = 0 := by linarith
    simp only [cost, hz]
    constructor
    · rw [low, hz', g4]; simp
    · intro w hw hwy
      have := key hc (hu j) hw hwy
      rw [hz', g4] at this
      linarith
  | cons l legs ih =>
    obtain ⟨k, x⟩ := l
    have hx : 0 ≤ x := h0 (k, x) (by simp)
    have hu' : ∀ i, 0 ≤ explore u k x i := fun i => by
      unfold explore; split_ifs; exacts [(hu i).trans (le_max_left _ _), hu i]
    obtain ⟨ih1, ih2⟩ := ih (fun l hl => h0 l (List.mem_cons_of_mem _ hl)) (explore u k x) hu' hcov.tail
    have e1 := unfound_eq h j u
    have e2 := unfound_eq h j (explore u k x)
    have n1 := unfound_nonneg h u
    have n2 := unfound_nonneg h (explore u k x)
    have hxn : 0 ≤ x * unfound h (explore u k x) := mul_nonneg hx n2
    have hon := mul_nonneg (hu j.other) n1
    simp only [cost]
    rcases ray_cases j k with rfl | rfl
    · have a1 : explore u k x k = max (u k) x := by simp [explore]
      have a2 : explore u k x k.other = u k.other := by simp [explore, other_ne k]
      rw [a1, a2] at ih1 ih2 e2
      rcases le_or_gt (u k) x with hle | hlt
      · rw [max_eq_right hle] at ih1 ih2 e2
        have hsum : x * unfound h (explore u k x) + low h k x (u k.other)
            = h.len k * (h.p k.other - h.F k.other (u k.other)) := by rw [e2, low]; ring
        constructor
        · have : 0 ≤ u k * (1 - h.F k (u k) - h.F k.other (u k.other)) := by rw [← e1]; exact mul_nonneg (hu k) n1
          rw [low]
          linarith
        · intro w hw hwy
          have := key hc (hu k) hw hwy
          rw [← e1] at this
          linarith
      · rw [max_eq_left hlt.le] at ih1 ih2 e2
        have hsame : unfound h (explore u k x) = unfound h u := by rw [e1, e2]
        constructor
        · linarith
        · intro w hw hwy
          have := ih2 w hw hwy
          rw [hsame] at this hxn ⊢
          linarith
    · have a1 : explore u j.other x j = u j := by simp [explore, (other_ne j).symm]
      have a2 : explore u j.other x j.other = max (u j.other) x := by simp [explore]
      rw [a1, a2] at ih1 ih2 e2
      rcases le_or_gt (u j.other) x with hle | hlt
      · rw [max_eq_right hle] at ih1 ih2 e2
        constructor
        · exact ih2 (u j.other) (hu _) hle
        · intro w hw hwy
          have := ih2 w hw (hwy.trans hle)
          linarith
      · rw [max_eq_left hlt.le] at ih1 ih2 e2
        have hsame : unfound h (explore u j.other x) = unfound h u := by rw [e1, e2]
        constructor
        · linarith
        · intro w hw hwy
          have := ih2 w hw hwy
          rw [hsame] at this hxn ⊢
          linarith

/-! ## The cost of the special searches -/

lemma finishFirst_isSearch (h : Hiding n) (j : Ray) : IsSearch h (finishFirst h j) := by
  constructor
  · intro l hl
    simp only [finishFirst, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact (h.len_pos _).le
  · intro i _
    rcases ray_cases j (h.ray i) with g | g
    · exact ⟨(j, h.len j), by simp [finishFirst], g.symm, g ▸ h.dist_le i⟩
    · exact ⟨(j.other, h.len j.other), by simp [finishFirst], g.symm, g ▸ h.dist_le i⟩

lemma cost_finishFirst (h : Hiding n) (j : Ray) : cost h (fun _ => 0) (finishFirst h j) = h.len j * h.p j.other := by
  have hb := (h.len_pos j).le
  have hb' := (h.len_pos j.other).le
  have hp := p_add h j
  simp only [finishFirst, cost, unfound_eq h j, explore, other_ne j, (other_ne j).symm, ite_true, ite_false,
    max_eq_right hb, max_eq_right hb', F_zero, F_end h _ le_rfl]
  linear_combination (- h.len j - h.len j.other) * hp

/-- The search `x`, `y`, end, end: one early turn on each ray. -/
def oneTurn (h : Hiding n) (j : Ray) (x y : ℝ) : List Leg := [(j, x), (j.other, y), (j, h.len j), (j.other, h.len j.other)]

lemma oneTurn_isSearch (h : Hiding n) (j : Ray) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : IsSearch h (oneTurn h j x y) := by
  constructor
  · intro l hl
    simp only [oneTurn, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    exacts [hx, hy, (h.len_pos _).le, (h.len_pos _).le]
  · intro i _
    rcases ray_cases j (h.ray i) with g | g
    · exact ⟨(j, h.len j), by simp [oneTurn], g.symm, g ▸ h.dist_le i⟩
    · exact ⟨(j.other, h.len j.other), by simp [oneTurn], g.symm, g ▸ h.dist_le i⟩

lemma cost_oneTurn (h : Hiding n) (j : Ray) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxb : x ≤ h.len j)
    (hyb : y ≤ h.len j.other) : cost h (fun _ => 0) (oneTurn h j x y) = h.len j * h.p j.other
      + ((x + y) * (1 - h.F j x) - (h.len j + y) * h.F j.other y) := by
  have hp := p_add h j
  simp only [oneTurn, cost, unfound_eq h j, explore, other_ne j, (other_ne j).symm, ite_true, ite_false,
    max_eq_right hx, max_eq_right hy, max_eq_right hxb, max_eq_right hyb, F_zero, F_end h _ le_rfl]
  linear_combination (- h.len j - h.len j.other) * hp

/-! ## Theorem F -/

lemma meanTime_le_iff {h : Hiding n} {L L' : List Leg} (hL : IsSearch h L) (hL' : IsSearch h L') :
    meanTime h L ≤ meanTime h L' ↔ cost h (fun _ => 0) L ≤ cost h (fun _ => 0) L' := by
  rw [meanTime_eq hL, meanTime_eq hL']
  constructor <;> intro <;> linarith

lemma optimal_iff (h : Hiding n) (j : Ray) : Optimal h (finishFirst h j) ↔ Criterion h j := by
  constructor
  · rintro ⟨h1, h2⟩ x y hx hxb hy hyb
    have h3 := (meanTime_le_iff h1 (oneTurn_isSearch h j hx hy.le)).1 (h2 _ (oneTurn_isSearch h j hx hy.le))
    rw [cost_finishFirst, cost_oneTurn h j hx hy.le hxb.le hyb] at h3
    linarith
  · intro hc
    refine ⟨finishFirst_isSearch h j, fun L hL => (meanTime_le_iff (finishFirst_isSearch h j) hL).2 ?_⟩
    have := (cost_ge hc L hL.nonneg (fun _ => 0) (fun _ => le_rfl) hL.covers).1
    rw [cost_finishFirst]
    simpa [low, F_zero] using this

lemma simplySearchable_iff (h : Hiding n) (j : Ray) (hr : h.p j.other / h.len j.other ≤ h.p j / h.len j) :
    SimplySearchable h ↔ Criterion h j := by
  rw [← optimal_iff]
  refine ⟨?_, fun hj => ⟨j, hj⟩⟩
  rintro ⟨k, hk⟩
  rcases ray_cases j k with rfl | rfl
  · exact hk
  · refine ⟨finishFirst_isSearch h j, fun L hL => ?_⟩
    refine ((meanTime_le_iff (finishFirst_isSearch h j) hk.1).2 ?_).trans (hk.2 L hL)
    rw [cost_finishFirst, cost_finishFirst, other_other]
    rw [div_le_div_iff₀ (h.len_pos _) (h.len_pos _)] at hr
    linarith

theorem theorem_F : TheoremF := fun _ h j => ⟨optimal_iff h j, simplySearchable_iff h j⟩

/-! ## Theorem G -/

lemma len_sum (h : Hiding n) (j : Ray) : h.len .right + h.len .left = h.len j + h.len j.other := by
  cases j
  · rfl
  · exact add_comm _ _

lemma forwardBiased_iff (h : Hiding n) (j : Ray) (hr : h.p j.other / h.len j.other ≤ h.p j / h.len j) :
    ForwardBiased h ↔
      (∀ y, 0 < y → y ≤ h.len j.other → (h.len j + y) * h.F j.other y ≤ y) ∧
      (∀ x, 0 ≤ x → x < h.len j → (h.len j + h.len j.other) * h.p j.other ≤ (x + h.len j.other) * (1 - h.F j x)) := by
  have hb := h.len_pos j
  have hb' := h.len_pos j.other
  have hp := p_add h j
  rw [div_le_div_iff₀ hb' hb] at hr
  have hpj : h.p j = 1 - h.p j.other := by linarith
  have m1 : max (h.p j.other * (h.len j + h.len j.other) - h.len j.other) 0 = 0 := by
    refine max_eq_right ?_
    rw [hpj] at hr
    linarith
  have m2 : max (h.p j * (h.len j + h.len j.other) - h.len j) 0
      = h.len j.other - (h.len j + h.len j.other) * h.p j.other := by
    rw [hpj] at hr ⊢
    rw [max_eq_left (by linarith)]
    ring
  have b1 : ∀ y, 0 ≤ y → (h.F j.other y ≤ bound h j.other y ↔ (h.len j + y) * h.F j.other y ≤ y) := by
    intro y hy
    rw [bound, len_sum h j, m1, le_div_iff₀ (by linarith)]
    constructor <;> intro <;> linarith
  have b2 : ∀ x, 0 ≤ x → (h.F j x ≤ bound h j x ↔
      (h.len j + h.len j.other) * h.p j.other ≤ (x + h.len j.other) * (1 - h.F j x)) := by
    intro x hx
    rw [bound, len_sum h j, m2, le_div_iff₀ (by linarith)]
    constructor <;> intro <;> linarith
  constructor
  · intro hf
    exact ⟨fun y hy hyb => (b1 y hy.le).1 (hf j.other y hy.le hyb), fun x hx hxb => (b2 x hx).1 (hf j x hx hxb.le)⟩
  · rintro ⟨h1, h2⟩ k x hx hxb
    rcases ray_cases j k with rfl | rfl
    · rw [b2 x hx]
      rcases hxb.lt_or_eq with g | g
      · exact h2 x hx g
      · rw [g, F_end h k le_rfl, hpj, sub_sub_cancel]
    · rw [b1 x hx]
      rcases hx.lt_or_eq with g | g
      · exact h1 x g hxb
      · rw [← g, F_zero, mul_zero]

theorem theorem_G : TheoremG := by
  intro n h
  refine ⟨fun j hr => forwardBiased_iff h j hr, fun hs => ?_⟩
  have main : ∀ j : Ray, h.p j.other / h.len j.other ≤ h.p j / h.len j → ForwardBiased h := by
    intro j hr
    have hc := (simplySearchable_iff h j hr).1 hs
    rw [forwardBiased_iff h j hr]
    constructor
    · intro y hy hyb
      have := hc 0 y le_rfl (h.len_pos j) hy hyb
      rw [F_zero] at this
      linarith
    · intro x hx hxb
      have := hc x (h.len j.other) hx hxb (h.len_pos _) le_rfl
      rwa [F_end h j.other le_rfl] at this
  rcases le_total (h.p Ray.left / h.len Ray.left) (h.p Ray.right / h.len Ray.right) with g | g
  · exact main .right g
  · exact main .left g

end Search
