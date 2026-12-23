import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Sums over the future, in the language of relative ranks

`m` applicants have been seen, `k` are still to come. A function `φ : ℕ → ℕ` tells for each present
relative rank `i < m` the final rank `φ i`. If the next applicant has relative rank `r`, the present
rank `i` becomes `skip r i`. A quantity `g φ` that depends on the final ranks is summed over all
futures by `B`.
-/

namespace Hiring

open Finset

/-- The new relative rank of the applicant with relative rank `i` after one of relative rank `r` came. -/
def skip (r i : ℕ) : ℕ := if i < r then i else i + 1

lemma skip_strictMono (r : ℕ) : StrictMono (skip r) := by
  intro a b h
  unfold skip
  split_ifs <;> omega

lemma skip_le (r i : ℕ) : skip r i ≤ i + 1 := by unfold skip; split_ifs <;> omega

lemma skip_zero (i : ℕ) : skip 0 i = i + 1 := by simp [skip]

/-- Sum of `g` over all futures: `k` applicants still to come, `m` seen. -/
noncomputable def B : ℕ → ℕ → ((ℕ → ℕ) → ℝ) → ℝ
  | 0, _, g => g id
  | k + 1, m, g => ∑ j ∈ range (m + 1), B k (m + 1) (fun φ => g (φ ∘ skip j))

/-- Value (times `1/(1-q_1)`, summed over all futures) of making an offer to every candidate from now on.
`a i` is the refusal probability of the person with final rank `i` among those who are not the best. -/
noncomputable def W (a : ℕ → ℝ) : ℕ → ℕ → ((ℕ → ℕ) → ℝ) → ℝ
  | 0, _, g => g id
  | k + 1, m, g => B (k + 1) m g
      + ∑ j ∈ range (m + 1), W a k (m + 1) (fun φ => g (φ ∘ skip j) * (if j = 0 then a (φ 0) else 1))

/-- Optimal value, if only candidates may get offers. -/
noncomputable def V (a : ℕ → ℝ) : ℕ → ℕ → ((ℕ → ℕ) → ℝ) → ℝ
  | 0, _, g => g id
  | k + 1, m, g =>
      max (B (k + 1) m g + V a k (m + 1) (fun φ => g (φ ∘ skip 0) * a (φ 0)))
          (V a k (m + 1) (fun φ => g (φ ∘ skip 0)))
        + ∑ j ∈ range m, V a k (m + 1) (fun φ => g (φ ∘ skip (j + 1)))

/-- `g ≤ g'` on all increasing `φ`. -/
def Le (g g' : (ℕ → ℕ) → ℝ) : Prop := ∀ φ : ℕ → ℕ, StrictMono φ → g φ ≤ g' φ

/-- nonnegative on all increasing `φ`. -/
def NN (g : (ℕ → ℕ) → ℝ) : Prop := ∀ φ : ℕ → ℕ, StrictMono φ → 0 ≤ g φ

/-- nonnegative, and smaller if final ranks get worse. -/
def Good (g : (ℕ → ℕ) → ℝ) : Prop :=
  NN g ∧ ∀ φ ψ : ℕ → ℕ, StrictMono φ → StrictMono ψ → (∀ i, φ i ≤ ψ i) → g ψ ≤ g φ

/-- depends only on the first `c` values. -/
def Dep (c : ℕ) (u : (ℕ → ℕ) → ℝ) : Prop := ∀ φ ψ : ℕ → ℕ, (∀ i < c, φ i = ψ i) → u φ = u ψ

/-- the constant function one -/
def one : (ℕ → ℕ) → ℝ := fun _ => 1

lemma comp_sm {φ : ℕ → ℕ} (h : StrictMono φ) (j : ℕ) : StrictMono (φ ∘ skip j) :=
  h.comp (skip_strictMono j)

lemma Le.step {g g' : (ℕ → ℕ) → ℝ} (h : Le g g') (j : ℕ) :
    Le (fun φ => g (φ ∘ skip j)) (fun φ => g' (φ ∘ skip j)) := fun _ hφ => h _ (comp_sm hφ j)

lemma NN.step {g : (ℕ → ℕ) → ℝ} (h : NN g) (j : ℕ) : NN (fun φ => g (φ ∘ skip j)) :=
  fun _ hφ => h _ (comp_sm hφ j)

lemma NN.mul {g u : (ℕ → ℕ) → ℝ} (h : NN g) (hu : NN u) : NN (fun φ => g φ * u φ) :=
  fun φ hφ => mul_nonneg (h φ hφ) (hu φ hφ)

lemma Good.step {g : (ℕ → ℕ) → ℝ} (h : Good g) (j : ℕ) : Good (fun φ => g (φ ∘ skip j)) :=
  ⟨h.1.step j, fun _ _ hφ hψ hl => h.2 _ _ (comp_sm hφ j) (comp_sm hψ j) fun _ => hl _⟩

lemma Good.mul {g u : (ℕ → ℕ) → ℝ} (h : Good g) (hu : Good u) : Good (fun φ => g φ * u φ) :=
  ⟨h.1.mul hu.1, fun φ ψ hφ hψ hl => mul_le_mul (h.2 φ ψ hφ hψ hl) (hu.2 φ ψ hφ hψ hl) (hu.1 ψ hψ) (h.1 φ hφ)⟩

lemma good_one : Good one := ⟨fun _ _ => zero_le_one, fun _ _ _ _ _ => le_refl _⟩

lemma good_a {a : ℕ → ℝ} (h0 : ∀ i, 0 ≤ a i) (ha : ∀ i j, i ≤ j → a j ≤ a i) (i : ℕ) :
    Good (fun φ => a (φ i)) :=
  ⟨fun _ _ => h0 _, fun _ _ _ _ hl => ha _ _ (hl i)⟩

/-! ## B -/

lemma B_mono : ∀ (k m : ℕ) {g g' : (ℕ → ℕ) → ℝ}, Le g g' → B k m g ≤ B k m g'
  | 0, _, _, _, h => h id strictMono_id
  | k + 1, m, _, _, h => sum_le_sum fun j _ => B_mono k (m + 1) (h.step j)

lemma B_mul : ∀ (k m : ℕ) (c : ℝ) (g : (ℕ → ℕ) → ℝ), B k m (fun φ => c * g φ) = c * B k m g
  | 0, _, _, _ => rfl
  | k + 1, m, c, g => by
      simp only [B, mul_sum]
      exact sum_congr rfl fun j _ => B_mul k (m + 1) c (fun φ => g (φ ∘ skip j))

lemma B_sub : ∀ (k m : ℕ) (g g' : (ℕ → ℕ) → ℝ),
    B k m (fun φ => g φ - g' φ) = B k m g - B k m g'
  | 0, _, _, _ => rfl
  | k + 1, m, g, g' => by
      simp only [B, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => B_sub k (m + 1) (fun φ => g (φ ∘ skip j)) (fun φ => g' (φ ∘ skip j))

lemma B_nonneg : ∀ (k m : ℕ) {g : (ℕ → ℕ) → ℝ}, NN g → 0 ≤ B k m g
  | 0, _, _, h => h id strictMono_id
  | k + 1, m, _, h => sum_nonneg fun j _ => B_nonneg k (m + 1) (h.step j)

lemma B_one_succ (k m : ℕ) : B (k + 1) m one = ((m : ℝ) + 1) * B k (m + 1) one := by
  have : ∀ j : ℕ, (fun φ : ℕ → ℕ => one (φ ∘ skip j)) = one := fun _ => rfl
  simp [B, this]

lemma B_one_pos : ∀ k m : ℕ, 0 < B k m one
  | 0, _ => by simp [B, one]
  | k + 1, m => by
      rw [B_one_succ]
      exact mul_pos (by positivity) (B_one_pos k (m + 1))

/-- Whatever comes, a rank grows by at most `k`; so the average of a good function is at least its value
at the worst final ranks. -/
lemma B_ge : ∀ (k m : ℕ) {g : (ℕ → ℕ) → ℝ}, Good g → B k m one * g (fun i => i + k) ≤ B k m g
  | 0, m, g, _ => by simp [B, one, Function.id_def]
  | k + 1, m, g, h => by
      rw [B_one_succ]
      have key : ∀ j ∈ range (m + 1), B k (m + 1) one * g (fun i => i + (k + 1))
          ≤ B k (m + 1) (fun φ => g (φ ∘ skip j)) := by
        intro j _
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (B_one_pos k (m + 1)).le) (B_ge k (m + 1) (h.step j))
        have hk : ∀ c : ℕ, StrictMono (fun i : ℕ => i + c) := fun c a b hab => Nat.add_lt_add_right hab c
        refine h.2 _ _ (comp_sm (hk k) j) (hk (k + 1)) fun i => ?_
        have := skip_le j i
        simp only [Function.comp]
        omega
      have := sum_le_sum key
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this
      simp only [B]
      linarith

/-! ## The comparison lemma

A block of `c` best applicants among `M = m + c` seen, and `m` others. `g` looks at the final ranks of the
`m` others, `u` at those of the block. Then `g` is on average not larger than without the block. -/

lemma skip_low {c j : ℕ} (h : j < c) (i : ℕ) : skip j (i + c) = i + (c + 1) := by
  unfold skip; split_ifs <;> omega

lemma skip_high (c i l : ℕ) : skip (c + i) (l + c) = skip i l + c := by
  unfold skip; split_ifs <;> omega

lemma skip_below {c j i : ℕ} (h : i < c) (hj : c ≤ j) : skip j i = i := by
  unfold skip; split_ifs <;> omega

lemma Dep.low {c : ℕ} {u : (ℕ → ℕ) → ℝ} (h : Dep c u) (j : ℕ) :
    Dep (c + 1) (fun φ => u (φ ∘ skip j)) := fun φ ψ hh => h _ _ fun i hi =>
  hh _ (lt_of_le_of_lt (skip_le j i) (by omega))

lemma Dep.high {c : ℕ} {u : (ℕ → ℕ) → ℝ} (h : Dep c u) {j : ℕ} (hj : c ≤ j) (φ : ℕ → ℕ) :
    u (φ ∘ skip j) = u φ := h _ _ fun i hi => by simp [skip_below hi hj]

/-- splitting a sum over the relative rank of the next applicant into "in or above the block" and "below" -/
lemma split_sum (f : ℕ → ℝ) {m M c : ℕ} (hM : M = m + c) :
    ∑ j ∈ range (M + 1), f j = ∑ j ∈ range c, f j + ∑ i ∈ range (m + 1), f (c + i) := by
  rw [← sum_range_add]; congr 2; omega

lemma couple_B : ∀ (k K m M c : ℕ) (g u : (ℕ → ℕ) → ℝ), K = k + c → M = m + c → Good g → NN u →
    Dep c u → B K m one * B k M (fun φ => g (fun i => φ (i + c)) * u φ) ≤ B K m g * B k M u
  | 0, K, m, M, c, g, u, hK, hM, hg, hu, _ => by
      have hK' : K = c := by omega
      subst hK'
      have := mul_le_mul_of_nonneg_right (B_ge K m hg) (hu id strictMono_id)
      simp only [B, id] at this ⊢
      linarith
  | k + 1, K, m, M, c, g, u, hK, hM, hg, hu, hd => by
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨k + c, by omega⟩
      have low : ∀ j ∈ range c, B (K' + 1) m one *
          B k (M + 1) (fun φ => g (fun i => (φ ∘ skip j) (i + c)) * u (φ ∘ skip j))
          ≤ B (K' + 1) m g * B k (M + 1) (fun φ => u (φ ∘ skip j)) := by
        intro j hj
        have h := couple_B k (K' + 1) m (M + 1) (c + 1) g (fun φ => u (φ ∘ skip j)) (by omega) (by omega)
          hg (hu.step j) (hd.low j)
        simpa only [Function.comp, skip_low (mem_range.1 hj)] using h
      have high : ∀ i ∈ range (m + 1), B K' (m + 1) one *
          B k (M + 1) (fun φ => g (fun l => (φ ∘ skip (c + i)) (l + c)) * u (φ ∘ skip (c + i)))
          ≤ B K' (m + 1) (fun φ => g (φ ∘ skip i)) * B k (M + 1) (fun φ => u (φ ∘ skip (c + i))) := by
        intro i _
        have h := couple_B k K' (m + 1) (M + 1) c (fun φ => g (φ ∘ skip i)) u (by omega) (by omega)
          (hg.step i) hu hd
        have e : ∀ φ, u (φ ∘ skip (c + i)) = u φ := hd.high (Nat.le_add_right c i)
        simp only [e]
        simpa only [Function.comp, skip_high, Function.comp_def] using h
      have h1 := sum_le_sum low
      have h2 := sum_le_sum high
      have e : ∀ i φ, u (φ ∘ skip (c + i)) = u φ := fun i => hd.high (Nat.le_add_right c i)
      rw [← mul_sum, ← mul_sum] at h1
      rw [← mul_sum] at h2
      simp only [e] at h2
      rw [← sum_mul] at h2
      have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have h3 := mul_le_mul_of_nonneg_left h2 hm
      rw [show B (k + 1) M (fun φ => g (fun i => φ (i + c)) * u φ) = _ from split_sum _ hM,
        show B (k + 1) M u = _ from split_sum _ hM, mul_add, mul_add]
      refine add_le_add h1 ?_
      simp only [e, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [B_one_succ]
      have h4 : B (K' + 1) m g = ∑ i ∈ range (m + 1), B K' (m + 1) (fun φ => g (φ ∘ skip i)) := rfl
      rw [h4]
      linarith

/-! ## W -/

/-- the factor for a refusal of a candidate -/
noncomputable def ef (a : ℕ → ℝ) (j : ℕ) : (ℕ → ℕ) → ℝ := fun φ => if j = 0 then a (φ 0) else 1

lemma ef_nn {a : ℕ → ℝ} (h0 : ∀ i, 0 ≤ a i) (j : ℕ) : NN (ef a j) := by
  intro φ _; unfold ef; split_ifs
  · exact h0 _
  · exact zero_le_one

lemma W_succ (a : ℕ → ℝ) (k m : ℕ) (g : (ℕ → ℕ) → ℝ) : W a (k + 1) m g = B (k + 1) m g
    + ∑ j ∈ range (m + 1), W a k (m + 1) (fun φ => g (φ ∘ skip j) * ef a j φ) := rfl

lemma W_sub (a : ℕ → ℝ) : ∀ (k m : ℕ) (g g' : (ℕ → ℕ) → ℝ),
    W a k m (fun φ => g φ - g' φ) = W a k m g - W a k m g'
  | 0, _, _, _ => rfl
  | k + 1, m, g, g' => by
      have h : ∀ j, W a k (m + 1) (fun φ => (g (φ ∘ skip j) - g' (φ ∘ skip j)) * ef a j φ)
          = W a k (m + 1) (fun φ => g (φ ∘ skip j) * ef a j φ)
            - W a k (m + 1) (fun φ => g' (φ ∘ skip j) * ef a j φ) := fun j => by
        rw [← W_sub a k (m + 1)]; simp only [sub_mul]
      simp only [W_succ, B_sub, h, sum_sub_distrib]
      ring

lemma couple_W {a : ℕ → ℝ} (h0 : ∀ i, 0 ≤ a i) :
    ∀ (k K m M c : ℕ) (g u : (ℕ → ℕ) → ℝ), K = k + c → M = m + c → 1 ≤ c → Good g → NN u →
    Dep c u → B K m one * W a k M (fun φ => g (fun i => φ (i + c)) * u φ) ≤ B K m g * W a k M u
  | 0, K, m, M, c, g, u, hK, hM, _, hg, hu, _ => by
      have hK' : K = c := by omega
      subst hK'
      have := mul_le_mul_of_nonneg_right (B_ge K m hg) (hu id strictMono_id)
      simp only [W, id] at this ⊢
      linarith
  | k + 1, K, m, M, c, g, u, hK, hM, hc, hg, hu, hd => by
      have h0B := couple_B (k + 1) K m M c g u hK hM hg hu hd
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨k + c, by omega⟩
      have low : ∀ j ∈ range c, B (K' + 1) m one *
          W a k (M + 1) (fun φ => g (fun i => (φ ∘ skip j) (i + c)) * u (φ ∘ skip j) * ef a j φ)
          ≤ B (K' + 1) m g * W a k (M + 1) (fun φ => u (φ ∘ skip j) * ef a j φ) := by
        intro j hj
        have h := couple_W h0 k (K' + 1) m (M + 1) (c + 1) g (fun φ => u (φ ∘ skip j) * ef a j φ)
          (by omega) (by omega) (by omega) hg ((hu.step j).mul (ef_nn h0 j))
          (fun φ ψ hh => by
            have h1 := hd.low j φ ψ hh
            have h2 : ef a j φ = ef a j ψ := by unfold ef; rw [hh 0 (by omega)]
            simp only at h1
            simp only [h1, h2])
        simpa only [Function.comp, skip_low (mem_range.1 hj), mul_assoc] using h
      have e : ∀ i φ, u (φ ∘ skip (c + i)) * ef a (c + i) φ = u φ := fun i φ => by
        have hne : c + i ≠ 0 := by omega
        rw [hd.high (Nat.le_add_right c i), ef, ite_eq_right hne, mul_one]
      have high : ∀ i ∈ range (m + 1), B K' (m + 1) one *
          W a k (M + 1) (fun φ => g (fun l => (φ ∘ skip (c + i)) (l + c)) * u (φ ∘ skip (c + i))
            * ef a (c + i) φ)
          ≤ B K' (m + 1) (fun φ => g (φ ∘ skip i)) * W a k (M + 1) u := by
        intro i _
        have h := couple_W h0 k K' (m + 1) (M + 1) c (fun φ => g (φ ∘ skip i)) u (by omega) (by omega)
          hc (hg.step i) hu hd
        simp only [mul_assoc, e]
        simpa only [Function.comp, skip_high, Function.comp_def] using h
      have h1 := sum_le_sum low
      have h2 := sum_le_sum high
      rw [← mul_sum, ← mul_sum] at h1
      rw [← mul_sum, ← sum_mul] at h2
      have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have h3 := mul_le_mul_of_nonneg_left h2 hm
      rw [W_succ, W_succ, split_sum _ hM, split_sum _ hM, mul_add, mul_add, mul_add, mul_add]
      refine add_le_add h0B (add_le_add h1 ?_)
      simp only [e, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [B_one_succ]
      have h4 : B (K' + 1) m g = ∑ i ∈ range (m + 1), B K' (m + 1) (fun φ => g (φ ∘ skip i)) := rfl
      rw [h4]
      linarith

end Hiring
