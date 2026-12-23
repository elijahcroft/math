import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Costs of lists of clients, computed from the back

`v y p Q z` is the expected sum of arrival times if the clients of the list `Q` are still to be visited,
the repairman stands at `z` and the clock shows `0`. `W p Q` is the expected number of active clients.
-/

namespace Repairman

variable {ι : Type*} (y p : ι → ℝ)

/-- Expected number of active clients of a list. -/
noncomputable def W (p : ι → ℝ) : List ι → ℝ
  | [] => 0
  | c :: Q => p c + W p Q

/-- Expected sum of arrival times, starting from `z` at time `0`: the way to an active client `c` is
paid by `c` and by all active clients after it. -/
noncomputable def v (y p : ι → ℝ) : List ι → ℝ → ℝ
  | [], _ => 0
  | c :: Q, z => p c * (|z - y c| * (1 + W p Q) + v y p Q (y c)) + (1 - p c) * v y p Q z

/-- Mean of `g` at the position of the last active client of the list (`z` if nobody is active). -/
noncomputable def avg (y p : ι → ℝ) : List ι → (ℝ → ℝ) → ℝ → ℝ
  | [], g, z => g z
  | c :: L, g, z => p c * avg y p L g (y c) + (1 - p c) * avg y p L g z

/-- `p b * gain Q z` is the additional cost if client `b` is put between `Q` and `S`. -/
noncomputable def gain (y p : ι → ℝ) (b : ι) (S : List ι) : List ι → ℝ → ℝ
  | [], z => |z - y b| * (1 + W p S) + v y p S (y b) - v y p S z
  | c :: Q, z => p c * (|z - y c| + gain y p b S Q (y c)) + (1 - p c) * gain y p b S Q z

/-- Probability that nobody in the list is active. -/
noncomputable def off (p : ι → ℝ) : List ι → ℝ
  | [] => 1
  | c :: Q => (1 - p c) * off p Q

@[simp] lemma W_nil : W p [] = 0 := rfl
@[simp] lemma W_cons (c : ι) (Q : List ι) : W p (c :: Q) = p c + W p Q := rfl
@[simp] lemma off_nil : off p [] = 1 := rfl
@[simp] lemma off_cons (c : ι) (Q : List ι) : off p (c :: Q) = (1 - p c) * off p Q := rfl
@[simp] lemma v_nil (z : ℝ) : v y p [] z = 0 := rfl
lemma v_cons (c : ι) (Q : List ι) (z : ℝ) : v y p (c :: Q) z =
    p c * (|z - y c| * (1 + W p Q) + v y p Q (y c)) + (1 - p c) * v y p Q z := rfl

@[simp] lemma W_append (A B : List ι) : W p (A ++ B) = W p A + W p B := by
  induction A with
  | nil => simp
  | cons c A ih => simp [ih, add_assoc]

@[simp] lemma off_append (A B : List ι) : off p (A ++ B) = off p A * off p B := by
  induction A with
  | nil => simp
  | cons c A ih => simp [ih, mul_assoc]

section basic
variable {p} (hp : ∀ c, 0 < p c ∧ p c ≤ 1)
include hp

lemma W_nonneg (Q : List ι) : 0 ≤ W p Q := by
  induction Q with
  | nil => simp
  | cons c Q ih => have := (hp c).1; simp only [W_cons]; linarith

lemma off_mem (Q : List ι) : 0 ≤ off p Q ∧ off p Q ≤ 1 := by
  induction Q with
  | nil => simp
  | cons c Q ih =>
    have h1 := hp c
    simp only [off_cons]
    constructor
    · exact mul_nonneg (by linarith) ih.1
    · nlinarith [ih.1, ih.2]

/-- The cost changes by at most `W` per unit of the starting point. -/
lemma v_lip (Q : List ι) (z z' : ℝ) : v y p Q z ≤ v y p Q z' + W p Q * |z - z'| := by
  induction Q with
  | nil => simp
  | cons c Q ih =>
    have h1 := hp c
    have hW := W_nonneg hp Q
    have h2 : |z - y c| ≤ |z' - y c| + |z - z'| := by
      have := abs_sub_le z z' (y c); linarith
    simp only [v_cons, W_cons]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg h1.1.le (by linarith : 0 ≤ 1 + W p Q))
    have h4 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - p c)
    nlinarith

lemma gain_ge (b : ι) (S Q : List ι) (z : ℝ) : |z - y b| ≤ gain y p b S Q z := by
  induction Q generalizing z with
  | nil =>
    have := v_lip y hp S z (y b)
    simp only [gain]; nlinarith
  | cons c Q ih =>
    have h1 := hp c
    have h2 := mul_le_mul_of_nonneg_left (ih (y c)) h1.1.le
    have h3 := mul_le_mul_of_nonneg_left (ih z) (by linarith : 0 ≤ 1 - p c)
    have h4 := mul_le_mul_of_nonneg_left (abs_sub_le z (y c) (y b)) h1.1.le
    simp only [gain]; nlinarith

lemma gain_nonneg (b : ι) (S Q : List ι) (z : ℝ) : 0 ≤ gain y p b S Q z :=
  (abs_nonneg _).trans (gain_ge y hp b S Q z)

lemma gain_pos (b : ι) (S Q : List ι) (h : ∃ c ∈ Q, y c ≠ y b) (z : ℝ) :
    0 < gain y p b S Q z := by
  induction Q generalizing z with
  | nil => simp at h
  | cons c Q ih =>
    have h1 := hp c
    have h0 := abs_nonneg (z - y c)
    simp only [gain]
    by_cases hc : y c = y b
    · obtain ⟨d, hd, hdb⟩ := h
      have hd' : d ∈ Q := by
        rcases List.mem_cons.1 hd with rfl | h
        · exact absurd hc hdb
        · exact h
      have h2 := ih ⟨d, hd', hdb⟩ (y c)
      have h3 := gain_nonneg y hp b S Q z
      have h4 := mul_pos h1.1 (by linarith : 0 < |z - y c| + gain y p b S Q (y c))
      have h5 := mul_nonneg (by linarith : 0 ≤ 1 - p c) h3
      linarith
    · have h2 := gain_ge y hp b S Q (y c)
      have h2' : 0 < |y c - y b| := abs_pos.2 (sub_ne_zero.2 hc)
      have h3 := gain_nonneg y hp b S Q z
      have h4 := mul_pos h1.1 (by linarith : 0 < |z - y c| + gain y p b S Q (y c))
      have h5 := mul_nonneg (by linarith : 0 ≤ 1 - p c) h3
      linarith

end basic

/-- What an inserted client `b` costs. -/
lemma v_insert (b : ι) (S Q : List ι) (z : ℝ) :
    v y p (Q ++ b :: S) z = v y p (Q ++ S) z + p b * gain y p b S Q z := by
  induction Q generalizing z with
  | nil => simp only [List.nil_append, v_cons, gain]; ring
  | cons c Q ih => simp only [List.cons_append, v_cons, gain, ih, W_append, W_cons]; ring

/-! ### Means over the last position -/

lemma avg_append_singleton (L : List ι) (c : ι) (g : ℝ → ℝ) (z : ℝ) :
    avg y p (L ++ [c]) g z = avg y p L (fun s => p c * g (y c) + (1 - p c) * g s) z := by
  induction L generalizing z with
  | nil => simp [avg]
  | cons a L ih => simp only [List.cons_append, avg, ih]

lemma avg_add (L : List ι) (g g' : ℝ → ℝ) (z : ℝ) :
    avg y p L (fun s => g s + g' s) z = avg y p L g z + avg y p L g' z := by
  induction L generalizing z with
  | nil => rfl
  | cons a L ih => simp only [avg, ih]; ring

lemma avg_div (L : List ι) (g : ℝ → ℝ) (k : ℝ) (z : ℝ) :
    avg y p L (fun s => g s / k) z = avg y p L g z / k := by
  induction L generalizing z with
  | nil => rfl
  | cons a L ih => simp only [avg, ih]; ring

lemma avg_zero (L : List ι) (z : ℝ) : avg y p L (fun _ => 0) z = 0 := by
  induction L generalizing z with
  | nil => rfl
  | cons a L ih => simp only [avg, ih]; ring

lemma avg_mono {p} (hp : ∀ c, 0 < p c ∧ p c ≤ 1) (L : List ι) (g g' : ℝ → ℝ) (z : ℝ)
    (hz : g z ≤ g' z) (hL : ∀ c ∈ L, g (y c) ≤ g' (y c)) : avg y p L g z ≤ avg y p L g' z := by
  induction L generalizing z with
  | nil => exact hz
  | cons a L ih =>
    have h1 := hp a
    have h2 := ih (y a) (hL a (by simp)) (fun c hc => hL c (by simp [hc]))
    have h3 := ih z hz (fun c hc => hL c (by simp [hc]))
    simp only [avg]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 h1.1.le)
      (mul_le_mul_of_nonneg_left h3 (by linarith))

lemma avg_neg {p} (hp : ∀ c, 0 < p c ∧ p c ≤ 1) (L : List ι) (g : ℝ → ℝ) (z : ℝ)
    (hz : g z < 0) (hL : ∀ c ∈ L, g (y c) < 0) : avg y p L g z < 0 := by
  induction L generalizing z with
  | nil => exact hz
  | cons a L ih =>
    have h1 := hp a
    have h2 := ih (y a) (hL a (by simp)) (fun c hc => hL c (by simp [hc]))
    have h3 := ih z hz (fun c hc => hL c (by simp [hc]))
    simp only [avg]
    nlinarith [mul_pos h1.1 (neg_pos.2 h2), mul_nonneg (by linarith : 0 ≤ 1 - p a) (neg_pos.2 h3).le]

/-- Two rests with equal expected number of clients behind the same beginning. -/
lemma v_append_sub (L Q Q' : List ι) (hW : W p Q = W p Q') (z : ℝ) :
    v y p (L ++ Q) z - v y p (L ++ Q') z
      = avg y p L (fun s => v y p Q s - v y p Q' s) z := by
  induction L generalizing z with
  | nil => rfl
  | cons a L ih =>
    simp only [List.cons_append, avg, ← ih, v_cons, W_append, hW]; ring

/-! ### Splitting the line at a point -/

lemma abs_split (a b t : ℝ) : |a - b| = |min a t - min b t| + |max a t - max b t| := by
  rcases le_total a t with ha | ha <;> rcases le_total b t with hb | hb <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, ha, hb, sub_self, abs_zero,
      add_zero, zero_add]
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

lemma v_split (t : ℝ) (Q : List ι) (z : ℝ) :
    v y p Q z = v (fun c => min (y c) t) p Q (min z t) + v (fun c => max (y c) t) p Q (max z t) := by
  induction Q generalizing z with
  | nil => simp
  | cons c Q ih => simp only [v_cons, ih, abs_split z (y c) t]; ring

/-! ### The weighted sum of the moves -/

variable (lft : ι → Prop) [DecidablePred lft]

/-- `L`: clients of the left side already moved to the front; `A`: clients of the right side seen so
far; `Q`: the clients still to be treated; `T`: the rest of the order. Each client `c` of the left side
is moved in front of the block `A`, and the change of the cost is divided by `W A`. -/
noncomputable def D (T : List ι) (z : ℝ) : List ι → List ι → List ι → ℝ
  | _, _, [] => 0
  | L, A, c :: Q =>
      if lft c then
        (v y p (L ++ c :: (A ++ (Q ++ T))) z - v y p (L ++ (A ++ c :: (Q ++ T))) z) / W p A
          + D T z (L ++ [c]) A Q
      else D T z L (A ++ [c]) Q

lemma D_split (y₁ y₂ : ι → ℝ) (T : List ι) (z z₁ z₂ : ℝ)
    (h : ∀ Q, v y p Q z = v y₁ p Q z₁ + v y₂ p Q z₂) (L A Q : List ι) :
    D y p lft T z L A Q = D y₁ p lft T z₁ L A Q + D y₂ p lft T z₂ L A Q := by
  induction Q generalizing L A with
  | nil => simp [D]
  | cons c Q ih =>
    simp only [D]
    split_ifs
    · rw [ih, h, h]; ring
    · exact ih _ _

/-- The same sum behind a common beginning `P`. -/
lemma D_avg (P T : List ι) (z : ℝ) (L A Q : List ι) :
    D y p lft T z (P ++ L) A Q = avg y p P (fun s => D y p lft T s L A Q) z := by
  induction Q generalizing L A with
  | nil => simp [D, avg_zero]
  | cons c Q ih =>
    simp only [D]
    split_ifs
    · rw [avg_add, avg_div, ← v_append_sub, ← ih]
      · simp only [List.append_assoc]
      · simp only [W_append, W_cons]; ring
    · exact ih _ _

/-- If no rearrangement is cheaper than `m`, the weighted sum of the moves cannot be too negative. -/
lemma D_ge {p} (hp : ∀ c, 0 < p c ∧ p c ≤ 1) (T : List ι) (z m : ℝ) (L A Q : List ι)
    (hm : ∀ O, O.Perm (L ++ (A ++ (Q ++ T))) → m ≤ v y p O z) (hA : 0 < W p A) :
    -((v y p (L ++ (A ++ (Q ++ T))) z - m) / W p A) ≤ D y p lft T z L A Q := by
  induction Q generalizing L A with
  | nil =>
    have := hm _ (List.Perm.refl _)
    simp only [D]
    rw [neg_nonpos]
    exact div_nonneg (by linarith) hA.le
  | cons c Q ih =>
    simp only [D]
    split_ifs
    · have h1 := ih (L ++ [c]) A (fun O hO => hm O (hO.trans (by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact List.Perm.append_left _ List.perm_middle.symm))) hA
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 ⊢
      have h2 : (v y p (L ++ c :: (A ++ (Q ++ T))) z - v y p (L ++ (A ++ c :: (Q ++ T))) z) / W p A
          = (v y p (L ++ c :: (A ++ (Q ++ T))) z - m) / W p A
            - (v y p (L ++ (A ++ c :: (Q ++ T))) z - m) / W p A := by ring
      linarith
    · have hc := hp c
      have hW : W p (A ++ [c]) = W p A + p c := by simp
      have h1 := ih L (A ++ [c]) (fun O hO => hm O (hO.trans (by simp))) (by linarith)
      have h0 := hm _ (List.Perm.refl _)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h0 ⊢
      refine le_trans ?_ h1
      rw [neg_le_neg_iff, hW]
      exact div_le_div_of_nonneg_left (by linarith) hA (by linarith)

end Repairman
