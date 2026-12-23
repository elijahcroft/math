import Keep.Mean
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid

/-!
# The game: the formula for `below`, and best replies
-/

namespace Keep

open Finset Filter Topology

/-- The formula for `below`. -/
noncomputable def F (t x : ℝ) : ℝ := t * x + max (x - t) 0

lemma F_low {t x : ℝ} (h : x ≤ t) : F t x = t * x := by
  unfold F; rw [max_eq_right (by linarith), add_zero]

lemma F_high {t x : ℝ} (h : t ≤ x) : F t x = t * x + (x - t) := by
  unfold F; rw [max_eq_left (by linarith)]

lemma F_continuous (t : ℝ) : Continuous (F t) := by
  unfold F
  exact (continuous_const.mul continuous_id).add ((continuous_id.sub continuous_const).max continuous_const)

lemma F_mono {t : ℝ} (h0 : 0 ≤ t) {x y : ℝ} (h : x ≤ y) : F t x ≤ F t y :=
  add_le_add (mul_le_mul_of_nonneg_left h h0) (max_le_max (by linarith) le_rfl)

lemma F_nonneg {t x : ℝ} (h0 : 0 ≤ t) (hx : 0 ≤ x) : 0 ≤ F t x :=
  add_nonneg (mul_nonneg h0 hx) (le_max_right _ _)

lemma F_zero {t : ℝ} (h0 : 0 ≤ t) : F t 0 = 0 := by rw [F_low h0, mul_zero]

lemma F_one {t : ℝ} (h1 : t ≤ 1) : F t 1 = 1 := by rw [F_high h1]; ring

lemma hasMean_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : HasMean (fun v => if v ≤ x then 1 else 0) x := by
  have := (hasMean_const 1).sub (hasMean_gt h0 h1)
  rw [sub_sub_cancel] at this
  refine this.congr fun u _ _ => ?_
  by_cases h : u ≤ x
  · simp [h, not_lt.2 h]
  · simp [h, not_le.1 h]

lemma hasMean_below {t x : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    HasMean (fun u => if t ≤ u then (if u ≤ x then 1 else 0) else mean fun v => if v ≤ x then 1 else 0)
      (F t x) := by
  rw [(hasMean_le h0 h1).eq]
  rcases le_total t x with h | h
  · have := ((hasMean_const x).add ((hasMean_ge t0 t1).mul (1 - x))).sub (hasMean_gt h0 h1)
    rw [F_high h]
    have e : x + (1 - x) * (1 - t) - (1 - x) = t * x + (x - t) := by ring
    rw [e] at this
    refine this.congr fun u _ _ => ?_
    split_ifs <;> linarith
  · have := (hasMean_const x).sub ((hasMean_ge t0 t1).mul x)
    rw [F_low h]
    have e : x - x * (1 - t) = t * x := by ring
    rw [e] at this
    rcases eq_or_lt_of_le h with rfl | h'
    · -- `x = t`: only the first number `u = t` itself makes a difference
      have h2 := ((hasMean_const x).add ((hasMean_ge t0 t1).mul (1 - x))).sub (hasMean_gt h0 h1)
      have e2 : x + (1 - x) * (1 - x) - (1 - x) = x * x := by ring
      rw [e2] at h2
      refine h2.congr fun u _ _ => ?_
      split_ifs <;> linarith
    · refine this.congr fun u _ _ => ?_
      split_ifs <;> linarith

lemma below_eq {t x : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (h0 : 0 ≤ x) (h1 : x ≤ 1) : below t x = F t x :=
  (hasMean_below t0 t1 h0 h1).eq

theorem below_formula : BelowFormula := fun _ _ t0 t1 h0 h1 => below_eq t0 t1 h0 h1

variable {n : ℕ}

/-- `othersBelow` by the formula -/
noncomputable def G (t : Fin n → ℝ) (i : Fin n) (x : ℝ) : ℝ := ∏ j ∈ univ.erase i, F (t j) x

/-- all thresholds are between 0 and 1 -/
def Ok (t : Fin n → ℝ) : Prop := ∀ j, 0 ≤ t j ∧ t j ≤ 1

lemma others_eq {t : Fin n → ℝ} (ht : Ok t) (i : Fin n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    othersBelow t i x = G t i x :=
  prod_congr rfl fun j _ => below_eq (ht j).1 (ht j).2 h0 h1

lemma prod_F_mono {t : Fin n → ℝ} (ht : Ok t) (S : Finset (Fin n)) {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) :
    ∏ j ∈ S, F (t j) x ≤ ∏ j ∈ S, F (t j) y :=
  Finset.prod_le_prod₀ (fun j _ => F_nonneg (ht j).1 h0) fun j _ => F_mono (ht j).1 h

lemma prod_F_nonneg {t : Fin n → ℝ} (ht : Ok t) (S : Finset (Fin n)) {x : ℝ} (h0 : 0 ≤ x) :
    0 ≤ ∏ j ∈ S, F (t j) x := prod_nonneg fun j _ => F_nonneg (ht j).1 h0

lemma prod_F_one {t : Fin n → ℝ} (ht : Ok t) (S : Finset (Fin n)) : ∏ j ∈ S, F (t j) 1 = 1 :=
  prod_eq_one fun j _ => F_one (ht j).2

lemma prod_F_continuous (t : Fin n → ℝ) (S : Finset (Fin n)) : Continuous fun x => ∏ j ∈ S, F (t j) x :=
  continuous_finsetProd S fun j _ => F_continuous (t j)

/-! ## Best replies, for any function `g` in the place of `othersBelow` -/

/-- the winning chance with threshold `s` and first number `u`, if `g x` is the chance that all others
are below `x` and `I` is the mean of `g` -/
noncomputable def play (g : ℝ → ℝ) (I s u : ℝ) : ℝ := if s ≤ u then g u else I

lemma play_hasMean {g : ℝ → ℝ} (hm : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → g x ≤ g y) (h0 : 0 ≤ g 0) (I : ℝ)
    {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : ∃ w, HasMean (play g I s) w := by
  obtain ⟨J, hJ⟩ := exists_hasMean (f := fun u => if s ≤ u then g u else 0) (by
    intro x y hx hxy hy
    split_ifs with a b b
    · exact hm x y hx hxy hy
    · linarith
    · exact h0.trans (hm 0 y le_rfl (hx.trans hxy) hy)
    · exact le_rfl)
  refine ⟨_, ((hJ.add (hasMean_const I)).sub ((hasMean_ge s0 s1).mul I)).congr fun u _ _ => ?_⟩
  unfold play
  split_ifs <;> ring

/-- Threshold `t` is best exactly when `g t` equals the mean of `g`. -/
lemma best_iff {g : ℝ → ℝ} (hc : Continuous g) (hm : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → g x ≤ g y)
    (g0 : g 0 = 0) (g1 : g 1 = 1) {I : ℝ} (hI : HasMean g I) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (∀ s, 0 ≤ s → s ≤ 1 → mean (play g I s) ≤ mean (play g I t)) ↔ g t = I := by
  have hW : ∀ s, 0 ≤ s → s ≤ 1 → HasMean (play g I s) (mean (play g I s)) := fun s s0 s1 => by
    obtain ⟨w, hw⟩ := play_hasMean hm g0.ge I s0 s1
    rw [hw.eq]; exact hw
  have I0 : 0 ≤ I := (hasMean_const 0).mono hI fun x h0 h1 => g0 ▸ hm 0 x le_rfl h0 h1
  have I1 : I ≤ 1 := hI.mono (hasMean_const 1) fun x h0 h1 => g1 ▸ hm x 1 h0 h1 le_rfl
  constructor
  · intro best
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · -- `g t < I`: a slightly larger threshold is better
      obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := intermediate_value_Icc t1 hc.continuousOn
        (show (g t + I) / 2 ∈ Set.Icc (g t) (g 1) from ⟨by linarith, by rw [g1]; linarith⟩)
      have hts : t < s := lt_of_le_of_ne hs1 fun e => by rw [← e] at hs; linarith
      have s0 : 0 ≤ s := t0.trans hs1
      have := ((hW t t0 t1).add (((hasMean_ge t0 t1).sub (hasMean_ge s0 hs2)).mul (I - g s))).mono (hW s s0 hs2)
        fun u u0 u1 => by
          unfold play
          split_ifs with a b b
          · simp
          · have := hm u s u0 (not_le.1 b).le hs2
            linarith
          · linarith
          · simp
      have b := best s s0 hs2
      have : 0 < (I - g s) * (1 - t - (1 - s)) := mul_pos (by linarith) (by linarith)
      linarith
    · -- `g t > I`: a slightly smaller threshold is better
      obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := intermediate_value_Icc t0 hc.continuousOn
        (show (g t + I) / 2 ∈ Set.Icc (g 0) (g t) from ⟨by rw [g0]; linarith, by linarith⟩)
      have hts : s < t := lt_of_le_of_ne hs2 fun e => by rw [e] at hs; linarith
      have s1 : s ≤ 1 := hs2.trans t1
      have := ((hW t t0 t1).add (((hasMean_ge hs1 s1).sub (hasMean_ge t0 t1)).mul (g s - I))).mono (hW s hs1 s1)
        fun u u0 u1 => by
          unfold play
          split_ifs with a b b
          · simp
          · linarith
          · have := hm s u hs1 b u1
            linarith
          · simp
      have b := best s hs1 s1
      have : 0 < (g s - I) * (1 - s - (1 - t)) := mul_pos (by linarith) (by linarith)
      linarith
  · intro h s s0 s1
    refine (hW s s0 s1).mono (hW t t0 t1) fun u u0 u1 => ?_
    unfold play
    split_ifs with a b b
    · exact le_rfl
    · rw [← h]; exact hm u t u0 (not_le.1 b).le t1
    · rw [← h]; exact hm t u t0 b u1
    · exact le_rfl

/-! ## The game itself -/

lemma mean_others {t : Fin n → ℝ} (ht : Ok t) (i : Fin n) : mean (othersBelow t i) = mean (G t i) :=
  mean_congr fun _ h0 h1 => others_eq ht i h0 h1

lemma G_mono {t : Fin n → ℝ} (ht : Ok t) (i : Fin n) (x y : ℝ) (h0 : 0 ≤ x) (h : x ≤ y) (_ : y ≤ 1) :
    G t i x ≤ G t i y := prod_F_mono ht _ h0 h

lemma G_hasMean {t : Fin n → ℝ} (ht : Ok t) (i : Fin n) : HasMean (G t i) (mean (G t i)) := by
  obtain ⟨I, hI⟩ := exists_hasMean (G_mono ht i)
  rw [hI.eq]; exact hI

lemma win_eq {t : Fin n → ℝ} (ht : Ok t) (i : Fin n) (s : ℝ) :
    winChance t i s = mean (play (G t i) (mean (G t i)) s) := by
  unfold winChance
  refine mean_congr fun u h0 h1 => ?_
  unfold play
  rw [others_eq ht i h0 h1]
  rw [show (mean fun v => othersBelow t i v) = mean (G t i) from mean_others ht i]

lemma G_zero {t : Fin n → ℝ} (hn : 2 ≤ n) (ht : Ok t) (i : Fin n) : G t i 0 = 0 := by
  have : (univ.erase i : Finset (Fin n)).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
  obtain ⟨j, hj⟩ := this
  exact prod_eq_zero hj (F_zero (ht j).1)

lemma best_reply_iff (hn : 2 ≤ n) {t : Fin n → ℝ} (ht : Ok t) (i : Fin n) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    (∀ r, 0 ≤ r → r ≤ 1 → winChance t i r ≤ winChance t i s) ↔ G t i s = mean (G t i) := by
  simp only [win_eq ht i]
  exact best_iff (prod_F_continuous t _) (G_mono ht i) (G_zero hn ht i) (prod_F_one ht _) (G_hasMean ht i) s0 s1

theorem best_reply : BestReply := by
  intro n hn t ht i s s0 s1
  rw [best_reply_iff hn ht i s0 s1, others_eq ht i s0 s1, mean_others ht i]

lemma equilibrium_iff (hn : 2 ≤ n) (t : Fin n → ℝ) :
    IsEquilibrium t ↔ Ok t ∧ ∀ i, G t i (t i) = mean (G t i) := by
  constructor
  · intro h
    have ht : Ok t := fun i => (h i).1
    exact ⟨ht, fun i => (best_reply_iff hn ht i (ht i).1 (ht i).2).1 (h i).2⟩
  · rintro ⟨ht, h⟩ i
    exact ⟨ht i, (best_reply_iff hn ht i (ht i).1 (ht i).2).2 (h i)⟩

theorem limits_exist : LimitsExist := by
  refine ⟨fun x h0 h1 => ⟨hasMean_le h0 h1, fun t t0 t1 => ?_⟩, fun n t ht i => ⟨?_, fun s s0 s1 => ?_⟩⟩
  · rw [below_eq t0 t1 h0 h1]; exact hasMean_below t0 t1 h0 h1
  · rw [mean_others ht i]
    exact (G_hasMean ht i).congr fun x h0 h1 => others_eq ht i h0 h1
  · obtain ⟨w, hw⟩ := play_hasMean (G_mono ht i) (prod_F_nonneg ht _ le_rfl) (mean (G t i)) s0 s1
    rw [win_eq ht i, hw.eq]
    refine hw.congr fun u h0 h1 => ?_
    unfold play
    rw [others_eq ht i h0 h1, show (mean fun v => othersBelow t i v) = mean (G t i) from mean_others ht i]

theorem no_rule_is_better : NoRuleIsBetter := by
  intro n hn t he i κ hκ w hw
  obtain ⟨ht, h⟩ := (equilibrium_iff hn t).1 he
  have hwin := (limits_exist.2 n t ht i).2 (t i) (ht i).1 (ht i).2
  refine HasMean.mono hw hwin fun u u0 u1 => ?_
  obtain ⟨k0, k1⟩ := hκ u
  rw [show (mean fun v => othersBelow t i v) = mean (othersBelow t i) from rfl, others_eq ht i u0 u1,
    mean_others ht i, ← h i]
  split_ifs with a
  · have := G_mono ht i _ _ (ht i).1 a u1
    nlinarith
  · have := G_mono ht i _ _ u0 (not_le.1 a).le (ht i).2
    nlinarith

end Keep
