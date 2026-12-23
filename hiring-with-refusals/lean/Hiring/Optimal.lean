import Hiring.Operators

/-!
# The threshold rule is optimal, in the language of relative ranks

`T p a k m h g` is the value of the policy `p` (offer probabilities) when `m` applicants, none of them the
best of all, have been seen, `k` others (and the best of all) are to come, the notebook is `h`, and `g` is
the chance of all refusals so far as a function of the final ranks.
-/

namespace Hiring

open Finset

noncomputable def T (p : List (ℕ × Bool) → ℕ → ℝ) (a : ℕ → ℝ) :
    ℕ → ℕ → List (ℕ × Bool) → ((ℕ → ℕ) → ℝ) → ℝ
  | 0, _, h, g => p h 0 * g id
  | k + 1, m, h, g => p h 0 * B (k + 1) m g + ∑ j ∈ range (m + 1),
      (p h j * T p a k (m + 1) (h ++ [(j, true)]) (fun φ => g (φ ∘ skip j) * a (φ j))
        + (1 - p h j) * T p a k (m + 1) (h ++ [(j, false)]) (fun φ => g (φ ∘ skip j)))

variable {a : ℕ → ℝ}

lemma V_mono (h0 : ∀ i, 0 ≤ a i) : ∀ (k m : ℕ) {g g' : (ℕ → ℕ) → ℝ}, Le g g' → V a k m g ≤ V a k m g'
  | 0, _, _, _, h => h id strictMono_id
  | k + 1, m, g, g', h => by
      refine add_le_add (max_le_max (add_le_add (B_mono _ _ h) (V_mono h0 k (m + 1) ?_))
        (V_mono h0 k (m + 1) (h.step 0))) (sum_le_sum fun j _ => V_mono h0 k (m + 1) (h.step (j + 1)))
      exact fun φ hφ => mul_le_mul_of_nonneg_right (h.step 0 φ hφ) (h0 _)

/-- No policy, with or without coins, beats `V`. -/
lemma T_le_V (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) {p : List (ℕ × Bool) → ℕ → ℝ}
    (hp : ∀ h j, 0 ≤ p h j ∧ p h j ≤ 1) :
    ∀ (k m : ℕ) (h : List (ℕ × Bool)) {g : (ℕ → ℕ) → ℝ}, NN g → T p a k m h g ≤ V a k m g
  | 0, _, h, g, hg => by
      have := hg id strictMono_id
      have := mul_le_mul_of_nonneg_right (hp h 0).2 this
      simpa [T, V] using this
  | k + 1, m, h, g, hg => by
      have hna : ∀ j, NN (fun φ : ℕ → ℕ => g (φ ∘ skip j) * a (φ j)) :=
        fun j => (hg.step j).mul fun _ _ => h0 _
      have t1 := fun j => T_le_V h0 h1 hp k (m + 1) (h ++ [(j, true)]) (hna j)
      have t0 := fun j => T_le_V h0 h1 hp k (m + 1) (h ++ [(j, false)]) (hg.step j)
      simp only [T, V]
      rw [sum_range_succ', add_comm (∑ j ∈ range m, _), ← add_assoc]
      refine add_le_add ?_ (sum_le_sum fun j _ => ?_)
      · obtain ⟨p0, p1⟩ := hp h 0
        have e1 := mul_le_mul_of_nonneg_left (add_le_add_right (t1 0) (B (k + 1) m g)) p0
        have e0 := mul_le_mul_of_nonneg_left (t0 0) (sub_nonneg.2 p1)
        have m1 := mul_le_mul_of_nonneg_left (le_max_left (B (k + 1) m g
          + V a k (m + 1) (fun φ => g (φ ∘ skip 0) * a (φ 0))) (V a k (m + 1) (fun φ => g (φ ∘ skip 0)))) p0
        have m0 := mul_le_mul_of_nonneg_left (le_max_right (B (k + 1) m g
          + V a k (m + 1) (fun φ => g (φ ∘ skip 0) * a (φ 0))) (V a k (m + 1) (fun φ => g (φ ∘ skip 0))))
          (sub_nonneg.2 p1)
        linarith
      · obtain ⟨p0, p1⟩ := hp h (j + 1)
        have hle : V a k (m + 1) (fun φ => g (φ ∘ skip (j + 1)) * a (φ (j + 1)))
            ≤ V a k (m + 1) (fun φ => g (φ ∘ skip (j + 1))) := V_mono h0 k (m + 1) fun φ hφ =>
          mul_le_of_le_one_right (hg.step (j + 1) φ hφ) (h1 _)
        have e1 := mul_le_mul_of_nonneg_left ((t1 (j + 1)).trans hle) p0
        have e0 := mul_le_mul_of_nonneg_left (t0 (j + 1)) (sub_nonneg.2 p1)
        linarith

/-- Offer minus no offer to a candidate, if nobody has refused so far (Step 2 of the written proof). -/
noncomputable def D (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, m => B (k + 1) m one + V a k (m + 1) (fun φ => a (φ 0)) - V a k (m + 1) one

/-- Step 2: once an offer is right with an empty history, it stays right. -/
lemma D_step (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) (ha : ∀ i j, i ≤ j → a j ≤ a i) (k m : ℕ)
    (h : 0 ≤ D a (k + 1) m) : 0 ≤ D a k (m + 1) := by
  cases k with
  | zero => exact zero_le_one
  | succ k =>
      simp only [D] at h ⊢
      -- passing the next applicant is possible
      have v1 : ((m : ℝ) + 2) * V a k (m + 2) one ≤ V a (k + 1) (m + 1) one := by
        have e : ∀ j, (fun φ : ℕ → ℕ => one (φ ∘ skip j)) = one := fun _ => rfl
        simp only [V, e, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        have := le_max_right (B (k + 1) (m + 1) one + V a k (m + 1 + 1) (fun φ => one (φ ∘ skip 0) * a (φ 0)))
          (V a k (m + 1 + 1) one)
        linarith
      have v2 : V a (k + 1) (m + 1) (fun φ => a (φ 0)) ≤ B (k + 1) (m + 1) (fun φ => a (φ 0))
          + ((m : ℝ) + 2) * V a k (m + 2) (fun φ => a (φ 0)) := by
        have e : ∀ j, (fun φ : ℕ → ℕ => a ((φ ∘ skip (j + 1)) 0)) = fun φ => a (φ 0) := by
          intro j; funext φ; simp [skip]
        have hb : 0 ≤ B (k + 1) (m + 1) (fun φ => a (φ 0)) := B_nonneg _ _ fun _ _ => h0 _
        have i1 : V a k (m + 1 + 1) (fun φ => a ((φ ∘ skip 0) 0) * a (φ 0))
            ≤ V a k (m + 1 + 1) (fun φ => a (φ 0)) :=
          V_mono h0 _ _ fun φ _ => mul_le_of_le_one_left (h0 _) (h1 _)
        have i2 : V a k (m + 1 + 1) (fun φ => a ((φ ∘ skip 0) 0)) ≤ V a k (m + 1 + 1) (fun φ => a (φ 0)) :=
          V_mono h0 _ _ fun φ hφ => ha _ _ (hφ.monotone (Nat.zero_le _))
        have := max_le (add_le_add_right i1 (B (k + 1) (m + 1) (fun φ => a (φ 0))))
          (i2.trans (le_add_of_nonneg_left hb))
        simp only [V, e, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        linarith
      have b1 : B (k + 1) (m + 1) (fun φ => a (φ 0)) ≤ B (k + 1) (m + 1) one :=
        B_mono _ _ fun φ _ => h1 _
      have b2 := B_one_succ (k + 1) m
      have : 0 ≤ ((m : ℝ) + 2) * (B (k + 1) (m + 1) one + V a k (m + 1 + 1) (fun φ => a (φ 0))
          - V a k (m + 1 + 1) one) := by linarith
      exact nonneg_of_mul_nonneg_right this (by positivity)

/-- Step 3: from then on, offers to all candidates are optimal, whoever has refused. -/
lemma V_eq_W (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) (ha : ∀ i j, i ≤ j → a j ≤ a i) :
    ∀ (k m : ℕ) {g : (ℕ → ℕ) → ℝ}, 0 ≤ D a k m → Good g → V a k m g = W a k m g
  | 0, _, _, _, _ => rfl
  | k + 1, m, g, hD, hg => by
      have hD' := D_step h0 h1 ha k m hD
      have hga : Good (fun φ : ℕ → ℕ => a (φ 0)) := good_a h0 ha 0
      have i1 := V_eq_W h0 h1 ha k (m + 1) hD' ((hg.step 0).mul hga)
      have i2 := fun j => V_eq_W h0 h1 ha k (m + 1) hD' (hg.step j)
      have i3 := V_eq_W h0 h1 ha k (m + 1) hD' good_one
      have i4 := V_eq_W h0 h1 ha k (m + 1) hD' hga
      have cp := couple_W h0 k (k + 1) m (m + 1) 1 g (fun φ => 1 - a (φ 0)) rfl rfl le_rfl hg
        (fun φ _ => sub_nonneg.2 (h1 _)) (fun φ ψ hh => by simp only [hh 0 Nat.one_pos])
      have s1 : W a k (m + 1) (fun φ => g (fun i => φ (i + 1)) * (1 - a (φ 0)))
          = W a k (m + 1) (fun φ => g (φ ∘ skip 0)) - W a k (m + 1) (fun φ => g (φ ∘ skip 0) * a (φ 0)) := by
        rw [← W_sub]
        have : ∀ φ : ℕ → ℕ, φ ∘ skip 0 = fun i => φ (i + 1) := fun φ => by funext i; simp [skip]
        simp only [this, mul_sub, mul_one]
      have s2 : W a k (m + 1) (fun φ => 1 - a (φ 0))
          = W a k (m + 1) one - W a k (m + 1) (fun φ => a (φ 0)) := by rw [← W_sub]; rfl
      rw [s1, s2] at cp
      simp only [D] at hD
      rw [i3, i4] at hD
      have hBg : 0 ≤ B (k + 1) m g := B_nonneg _ _ hg.1
      have hle : B (k + 1) m one * (W a k (m + 1) (fun φ => g (φ ∘ skip 0))
          - W a k (m + 1) (fun φ => g (φ ∘ skip 0) * a (φ 0))) ≤ B (k + 1) m one * B (k + 1) m g := by
        refine cp.trans ?_
        rw [mul_comm (B (k + 1) m one)]
        exact mul_le_mul_of_nonneg_left (by linarith) hBg
      have hle' := le_of_mul_le_mul_left hle (B_one_pos (k + 1) m)
      have hmax : max (B (k + 1) m g + V a k (m + 1) (fun φ => g (φ ∘ skip 0) * a (φ 0)))
          (V a k (m + 1) (fun φ => g (φ ∘ skip 0)))
          = B (k + 1) m g + V a k (m + 1) (fun φ => g (φ ∘ skip 0) * a (φ 0)) := by
        refine max_eq_left ?_
        rw [i1, i2 0]; linarith
      simp only [V, W]
      rw [hmax, sum_range_succ', i1]
      simp only [i2, ite_true, Nat.succ_ne_zero, ite_false, mul_one]
      ring

/-- The threshold rule in terms of offer probabilities: the first `s` applicants pass. -/
noncomputable def thr (s : ℕ) : List (ℕ × Bool) → ℕ → ℝ :=
  fun h j => if s ≤ h.length ∧ j = 0 then 1 else 0

lemma T_thr_eq_W (s : ℕ) : ∀ (k m : ℕ) (h : List (ℕ × Bool)) (g : (ℕ → ℕ) → ℝ), h.length = m → s ≤ m →
    T (thr s) a k m h g = W a k m g
  | 0, m, h, g, hh, hs => by simp [T, W, thr, hh, hs]
  | k + 1, m, h, g, hh, hs => by
      have t1 := fun j b f => T_thr_eq_W s k (m + 1) (h ++ [(j, b)]) f (by simp [hh]) (by omega)
      simp only [T, W, t1]
      have p0 : thr s h 0 = 1 := by simp [thr, hh, hs]
      rw [p0, one_mul]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j = 0
      · subst hj; simp [p0]
      · have : thr s h j = 0 := by simp [thr, hj]
        simp [this, hj]

/-- Some threshold rule reaches the optimal value, if nobody has refused so far. -/
lemma exists_threshold (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) (ha : ∀ i j, i ≤ j → a j ≤ a i) :
    ∀ (k m : ℕ), ∃ s, m ≤ s ∧ s ≤ m + k ∧ ∀ h : List (ℕ × Bool), h.length = m →
      T (thr s) a k m h one = V a k m one := by
  intro k
  induction k with
  | zero => exact fun m => ⟨m, le_rfl, le_rfl, fun h hh => by simp [T, V, thr, hh]⟩
  | succ k ih =>
      intro m
      by_cases hD : 0 ≤ D a (k + 1) m
      · exact ⟨m, le_rfl, by omega, fun h hh => by
          rw [T_thr_eq_W m _ m h _ hh le_rfl, V_eq_W h0 h1 ha _ _ hD good_one]⟩
      · obtain ⟨s, hs1, hs2, hs⟩ := ih (m + 1)
        refine ⟨s, by omega, by omega, fun h hh => ?_⟩
        have p0 : ∀ j, thr s h j = 0 := fun j => by
          have : ¬ s ≤ h.length := by omega
          simp [thr, this]
        have e : ∀ j, (fun φ : ℕ → ℕ => one (φ ∘ skip j)) = one := fun _ => rfl
        have e' : (fun φ : ℕ → ℕ => one (φ ∘ skip 0) * a (φ 0)) = fun φ => a (φ 0) := by
          funext φ; simp [one]
        have hmax : max (B (k + 1) m one + V a k (m + 1) (fun φ => a (φ 0))) (V a k (m + 1) one)
            = V a k (m + 1) one := by
          simp only [D] at hD
          exact max_eq_right (by linarith)
        have t := fun j => hs (h ++ [(j, false)]) (by simp [hh])
        simp only [T, V, p0, e, e', t, hmax]
        simp [sum_const]
        ring

end Hiring
