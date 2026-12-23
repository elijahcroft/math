import Keep.Game

/-!
# Two different thresholds are impossible in an equilibrium
-/

namespace Keep

open Finset Filter Topology

variable {n : ℕ}

/-- The inequality that replaces steps (1) to (4) of the written proof. -/
lemma key {a b x : ℝ} (hb : 0 ≤ b) (hab : b < a) (h0 : 0 ≤ x) :
    F b a * (F b x - F a x) ≤ (a - b) * F b x := by
  have hd : 0 < a - b := by linarith
  have hab0 : 0 ≤ b * a := mul_nonneg hb (by linarith)
  have hba : 0 < b * a + (a - b) := by linarith
  rw [F_high hab.le]
  rcases le_total x b with h | h
  · rw [F_low h, F_low (h.trans hab.le)]
    have e1 : b * x - a * x ≤ 0 := by nlinarith
    exact (mul_nonpos_of_nonneg_of_nonpos hba.le e1).trans (mul_nonneg hd.le (mul_nonneg hb h0))
  · rw [F_high h]
    rcases le_total x a with h' | h'
    · rw [F_low h']
      -- both sides are linear in `x`; the difference is a sum of nonnegative terms
      have e : (a - b) * ((a - b) * (b * x + (x - b)) - (b * a + (a - b)) * (b * x + (x - b) - a * x))
          = (a - x) * ((a - b) * b ^ 2 + (b * a + (a - b)) * ((a - b) * b))
            + (x - b) * ((a - b) * (b * a + (a - b)) * a) := by ring
      have r1 : 0 ≤ (a - x) * ((a - b) * b ^ 2 + (b * a + (a - b)) * ((a - b) * b)) :=
        mul_nonneg (by linarith) (by positivity)
      have r2 : 0 ≤ (x - b) * ((a - b) * (b * a + (a - b)) * a) :=
        mul_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith))
      have := nonneg_of_mul_nonneg_right (e ▸ add_nonneg r1 r2) hd
      linarith
    · rw [F_high h']
      have e1 : b * x + (x - b) - (a * x + (x - a)) = (a - b) * (1 - x) := by ring
      have e2 : (b * a + (a - b)) * (1 - x) ≤ b * x + (x - b) := by nlinarith
      rw [e1]
      calc (b * a + (a - b)) * ((a - b) * (1 - x)) = (a - b) * ((b * a + (a - b)) * (1 - x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e2 hd.le

lemma not_lt_thresholds {t : Fin n → ℝ} (ht : Ok t) (h : ∀ i, G t i (t i) = mean (G t i)) (i j : Fin n) :
    ¬ t j < t i := by
  intro hlt
  have hij : i ≠ j := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  set a := t i with ha
  set b := t j with hb
  set P : ℝ → ℝ := fun x => ∏ k ∈ (univ.erase i).erase j, F (t k) x with hP
  have gi : G t i = fun x => F b x * P x := by
    funext x
    exact (mul_prod_erase (univ.erase i) (fun k => F (t k) x) (mem_erase.2 ⟨hij.symm, mem_univ j⟩)).symm
  have gj : G t j = fun x => F a x * P x := by
    funext x
    have := (mul_prod_erase (univ.erase j) (fun k => F (t k) x) (mem_erase.2 ⟨hij, mem_univ i⟩)).symm
    rw [erase_right_comm] at this
    exact this
  obtain ⟨b0, b1⟩ := ht j
  obtain ⟨a0, a1⟩ := ht i
  have m1 := G_hasMean ht i
  have m2 := G_hasMean ht j
  rw [← h i, gi] at m1
  rw [← h j, gj] at m2
  have hm := (m1.mul (a - b)).sub ((m1.sub m2).mul (F b a))
  have Pmono : P b ≤ P a := prod_F_mono ht _ b0 hlt.le
  have Pone : P 1 = 1 := prod_F_one ht _
  have hpos := mean_pos (by
      have cP : Continuous P := prod_F_continuous t _
      have c1 := (F_continuous b).mul cP
      have c2 := (F_continuous a).mul cP
      exact (continuous_const.mul c1).sub (continuous_const.mul (c1.sub c2)))
    (fun x x0 _ => by
      have k := mul_le_mul_of_nonneg_right (key b0 hlt x0) (prod_F_nonneg ht ((univ.erase i).erase j) x0)
      have k' : F b a * (F b x - F a x) * P x ≤ (a - b) * F b x * P x := k
      nlinarith)
    (by rw [F_one b1, F_one a1, Pone]; linarith) hm
  have e1 : F b a = b * a + (a - b) := F_high hlt.le
  have e2 : F a b = a * b := F_low hlt.le
  have hF : 0 < F b a := by rw [e1]; have := mul_nonneg b0 a0; linarith
  have h2 : 0 < F b a * ((a - b) * P a - (F b a * P a - F a b * P b)) := by
    simp only at hpos
    linarith
  have h3 := (mul_pos_iff_of_pos_left hF).1 h2
  rw [e1, e2] at h3
  have h4 : 0 ≤ a * b * (P a - P b) := mul_nonneg (mul_nonneg a0 b0) (by linarith)
  linarith

lemma all_equal {t : Fin n → ℝ} (ht : Ok t) (h : ∀ i, G t i (t i) = mean (G t i)) (i j : Fin n) :
    t i = t j := le_antisymm (not_lt.1 (not_lt_thresholds ht h i j)) (not_lt.1 (not_lt_thresholds ht h j i))

end Keep
