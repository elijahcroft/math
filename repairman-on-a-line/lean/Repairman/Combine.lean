import Repairman.Strips

/-!
# The three strips together

For a fixed start `z` the weighted sum `Tot` is negative. Then the common beginning `P` of the order is
added, and one of the rearrangements must be strictly cheaper.
-/

namespace Repairman

variable {ι : Type*} (y : ι → ℝ) {p : ι → ℝ} (lft : ι → Prop) [DecidablePred lft]

/-- The weighted sum is negative for every start `z`, provided the left clients are at or below `z`,
sorted from near to far, and the right ones are beyond `x`. -/
lemma Tot_neg (hp : ∀ c, 0 < p c ∧ p c ≤ 1) (b x : ι) (C S : List ι) (z : ℝ) (hzx : z ≤ y x)
    (hxb : y x ≤ y b) (hbl : ¬ lft b)
    (hC : ∀ c ∈ C, (lft c → y c ≤ z) ∧ (¬ lft c → y x ≤ y c))
    (hs : C.Pairwise (fun c d => lft c → lft d → y d ≤ y c))
    (hstrict : (∃ c ∈ b :: C, y x < y c) ∨ (z < y x ∧ ∃ c ∈ C, lft c)) :
    Tot y p lft b x C S z < 0 := by
  have hpx := (hp x).1
  -- the three strips
  let y₃ : ι → ℝ := fun c => max (y c) (y x)
  let y₂ : ι → ℝ := fun c => max (min (y c) (y x)) z
  let y₁ : ι → ℝ := fun c => min (min (y c) (y x)) z
  have hv : ∀ Q, v y p Q z = v y₁ p Q z + (v y₂ p Q z + v y₃ p Q (y x)) := by
    intro Q
    have h1 := v_split y p (y x) Q z
    have h2 := v_split (fun c => min (y c) (y x)) p z Q (min z (y x))
    rw [min_eq_left hzx, max_eq_right hzx] at h1
    rw [min_eq_left hzx, min_self, max_self] at h2
    rw [h1, h2, add_assoc]
  have hT : Tot y p lft b x C S z
      = Tot y₁ p lft b x C S z + (Tot y₂ p lft b x C S z + Tot y₃ p lft b x C S (y x)) := by
    have h23 : ∀ Q, (v y p Q z - v y₁ p Q z) = v y₂ p Q z + v y₃ p Q (y x) := by
      intro Q; rw [hv]; ring
    have key : ∀ (L A Q : List ι), D y p lft (x :: S) z L A Q = D y₁ p lft (x :: S) z L A Q
        + (D y₂ p lft (x :: S) z L A Q + D y₃ p lft (x :: S) (y x) L A Q) := by
      intro L A Q
      induction Q generalizing L A with
      | nil => simp [D]
      | cons c Q ih =>
        simp only [D]
        split_ifs
        · rw [ih, hv, hv]; ring
        · exact ih _ _
    unfold Tot
    rw [key, hv, hv]; ring
  have h₁ : Tot y₁ p lft b x C S z ≤ 0 := by
    refine Tot_lower y₁ lft hp b x C S z ?_ ?_ ?_ ?_
    · simp only [y₁, min_self]; exact min_eq_right hzx
    · simp only [y₁, min_eq_right hxb]; exact min_eq_right hzx
    · intro c hc
      refine ⟨fun _ => min_le_right _ _, fun h => ?_⟩
      simp only [y₁, min_eq_right ((hC c hc).2 h)]; exact min_eq_right hzx
    · exact hs.imp (fun h hc hd => min_le_min_right _ (min_le_min_right _ (h hc hd)))
  have h₂ : Tot y₂ p lft b x C S z ≤ -(p x * gain y₂ p x S (b :: C) (y x)) := by
    refine Tot_middle y₂ lft hp b x C S z (y x) hzx ?_ ?_ hbl ?_
    · simp only [y₂, min_self]; exact max_eq_left hzx
    · simp only [y₂, min_eq_right hxb]; exact max_eq_left hzx
    · intro c hc
      constructor
      · intro h
        simp only [y₂]
        exact max_eq_right ((min_le_left _ _).trans ((hC c hc).1 h))
      · intro h
        simp only [y₂, min_eq_right ((hC c hc).2 h)]; exact max_eq_left hzx
  have h₃ : Tot y₃ p lft b x C S (y x) ≤ -gain y₃ p x S (b :: C) (y x) := by
    refine Tot_upper y₃ lft hp b x C S (y x) (max_self _) ?_
    intro c hc h
    exact max_eq_right (((hC c hc).1 h).trans hzx)
  have h₂' := mul_nonneg hpx.le (gain_nonneg y₂ hp x S (b :: C) (y x))
  have h₃' := gain_nonneg y₃ hp x S (b :: C) (y x)
  rw [hT]
  rcases hstrict with ⟨c, hc, hcx⟩ | ⟨hz, c, hc, hcl⟩
  · have : 0 < gain y₃ p x S (b :: C) (y x) := by
      refine gain_pos y₃ hp x S _ ⟨c, hc, ?_⟩ _
      simp only [y₃, max_self, max_eq_left hcx.le]; exact hcx.ne'
    linarith
  · have : 0 < gain y₂ p x S (b :: C) (y x) := by
      refine gain_pos y₂ hp x S _ ⟨c, by simp [hc], ?_⟩ _
      have h1 : y₂ c = z := max_eq_right ((min_le_left _ _).trans ((hC c hc).1 hcl))
      have h2 : y₂ x = y x := by simp only [y₂, min_self]; exact max_eq_left hzx
      rw [h1, h2]; exact hz.ne
    have := mul_pos hpx this
    linarith

/-- An order `P, b, C, x, S` with these properties can be rearranged to a strictly cheaper one. -/
theorem exists_better (hp : ∀ c, 0 < p c ∧ p c ≤ 1) (P C S : List ι) (b x : ι) (z₀ : ℝ)
    (hbl : ¬ lft b) (hxb : y x ≤ y b)
    (hs : C.Pairwise (fun c d => lft c → lft d → y d ≤ y c))
    (hzx : ∀ z, (z = z₀ ∨ ∃ u ∈ P, y u = z) → z ≤ y x ∧
      (∀ c ∈ C, (lft c → y c ≤ z) ∧ (¬ lft c → y x ≤ y c)) ∧
      ((∃ c ∈ b :: C, y x < y c) ∨ (z < y x ∧ ∃ c ∈ C, lft c))) :
    ∃ O : List ι, O.Perm (P ++ b :: C ++ x :: S) ∧
      v y p O z₀ < v y p (P ++ b :: C ++ x :: S) z₀ := by
  by_contra hcon
  push Not at hcon
  have hpx := (hp x).1
  have h1 := D_ge y lft hp (x :: S) z₀ (v y p (P ++ b :: C ++ x :: S) z₀) P [b] C
    (fun O hO => hcon O (by simpa using hO)) (by simpa using (hp b).1)
  have h2 := hcon (P ++ x :: (b :: C ++ S)) (by
    simp only [List.append_assoc, List.cons_append]
    exact List.Perm.append_left _ (by
      simpa using (List.perm_middle (a := x) (l₁ := b :: C) (l₂ := S)).symm))
  have h3 : D y p lft (x :: S) z₀ P [b] C
      + (v y p (P ++ x :: (b :: C ++ S)) z₀ - v y p (P ++ (b :: C ++ x :: S)) z₀) / p x
      = avg y p P (fun s => Tot y p lft b x C S s) z₀ := by
    have := D_avg y p lft P (x :: S) z₀ [] [b] C
    rw [List.append_nil] at this
    unfold Tot
    rw [avg_add, avg_div, this, v_append_sub]
    simp only [W_append, W_cons]; ring
  have h4 : avg y p P (fun s => Tot y p lft b x C S s) z₀ < 0 := by
    refine avg_neg y hp P _ z₀ ?_ ?_
    · obtain ⟨ha, hb, hc⟩ := hzx z₀ (Or.inl rfl)
      exact Tot_neg y lft hp b x C S z₀ ha hxb hbl hb hs hc
    · intro u hu
      obtain ⟨ha, hb, hc⟩ := hzx (y u) (Or.inr ⟨u, hu, rfl⟩)
      exact Tot_neg y lft hp b x C S (y u) ha hxb hbl hb hs hc
  have h5 : v y p (P ++ ([b] ++ (C ++ x :: S))) z₀ - v y p (P ++ b :: C ++ x :: S) z₀ = 0 := by
    simp
  rw [h5, zero_div, neg_zero] at h1
  have h6 : 0 ≤ (v y p (P ++ x :: (b :: C ++ S)) z₀ - v y p (P ++ (b :: C ++ x :: S)) z₀) / p x := by
    refine div_nonneg ?_ hpx.le
    have : P ++ (b :: C ++ x :: S) = P ++ b :: C ++ x :: S := by simp
    rw [this]; linarith
  linarith

end Repairman
