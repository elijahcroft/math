import BoldPlay.Inverse
import BoldPlay.Small
import BoldPlay.Classic
import BoldPlay.Large

/-!
# The theorems
-/

namespace BoldPlay

open Filter Topology

variable {r a w : ℝ}

/-- Win chance above `1 / 2`: the pair of cost functions with and without inflation. -/
theorem exists_pair (ha : 0 ≤ a) (har : a < r) (hw2 : 1 / 2 < w)
    (hw1 : w * (1 + r) ≤ 1) :
    ∃ C D, Pair r (1 / (1 + r)) w ((1 - w) / w) (1 + a) C D := by
  have hr : 0 < r := ha.trans_lt har
  have hw : 0 < w := by linarith
  have h1r : 0 < 1 + r := by linarith
  have hr1 : r < 1 := by nlinarith
  have e : reach r a = (1 + a) * (1 / (1 + r)) := by rw [reach]; ring
  have h := par_game hr ha har hw hw1
  rw [e] at h
  have h₀ : Par r (1 / (1 + r)) w ((1 - w) / w) := by
    refine ⟨hr, by positivity, by rw [div_lt_one h1r]; linarith, hw, h.w1, h.wL, ?_, ?_⟩
    · rw [le_div_iff₀ h1r]; exact hw1
    · rw [one_div_mul_cancel h1r.ne']
  obtain ⟨F, hF, _, _, _, h0⟩ := exists_start h
  obtain ⟨C, hC, hCN, _, _⟩ := exists_limit h hF h0
  obtain ⟨D, hD, hDN, hS, hT⟩ := classic h₀ (one_div_mul_cancel h1r.ne') hw2.le
  exact ⟨C, D, h, h₀, one_div_mul_cancel h1r.ne', by linarith, by linarith, hr1,
    by rw [div_le_one hw]; linarith, hC, hCN, hD, hDN, hS, hT⟩

/-- If the test holds for every cost function, bold play is optimal. -/
theorem optimal_of_cost (ha : 0 ≤ a) (har : a < r) (hw : 0 < w) (hw1 : w * (1 + r) ≤ 1)
    (hpr : reach r a * r < 1)
    (hB : ∀ C, Prof (reach r a) w C → Next r (reach r a) ((1 - w) / w) C C →
      C (1 / ((1 - w) / w)) ≤ 1 / r) : BoldIsOptimal r a w := by
  have hr : 0 < r := ha.trans_lt har
  rcases le_or_gt w (1 / 2) with hw2 | hw2
  · obtain ⟨C, hC, hN, hT⟩ := small_split (par_game hr ha har hw hw1) hw2 hB
    exact optimal_of_split hr ha har hw hw1 hpr hC hN hT
  · obtain ⟨C, D, H⟩ := exists_pair ha har hw2 hw1
    have e : (1 + a) * (1 / (1 + r)) = reach r a := by rw [reach]; ring
    have hC := H.hC
    have hN := H.hCN
    rw [e] at hC hN
    exact optimal_of_split hr ha har hw hw1 hpr hC hN (H.split_of_test (hB C hC hN))

theorem mul_le_one_of (hr : 0 < r) (hw1 : w ≤ 1 / (1 + r)) : w * (1 + r) ≤ 1 := by
  rwa [le_div_iff₀ (by linarith)] at hw1

theorem main_theorem : MainTheorem := by
  intro r a w ha har hw hw1 k hk
  have hr : 0 < r := ha.trans har
  have hw1' := mul_le_one_of hr hw1
  have h := par_game hr ha.le har hw hw1'
  refine ⟨test_of_optimal hr ha.le har hw h.w1 hk, fun ht => ?_⟩
  have hv := valueEq hr ha.le har hw.le h.w1.le
  have hpr := lt_of_test hv hr h.p0 h.p1 hw h.w1 ht
  exact optimal_of_cost ha.le har hw hw1' hpr fun C hC hN => cost_of_test h hpr hC hN hv ht

/-- Exponents as in the main theorem exist. -/
theorem exists_exponent (ha : 0 ≤ a) (har : a < r) : ∃ k : ℕ, reach r a ^ k < r :=
  exists_pow_small (reach_lt_one ha har) (ha.trans_lt har)

theorem small_chance : SmallChance := by
  intro r a w ha har hr1 hw hw2
  have hr : 0 < r := ha.trans har
  have hw1 : w * (1 + r) ≤ 1 := by nlinarith
  have h := par_game hr ha.le har hw hw1
  refine optimal_of_cost ha.le har hw hw1 (by nlinarith [h.p0, h.p1]) fun C hC _ => ?_
  have hL := h.L0
  have h1 : 1 / ((1 - w) / w) ≤ 1 := by
    rw [div_le_one hL, le_div_iff₀ hw]; linarith
  refine (hC.le_one (by positivity) h1).trans ?_
  rw [le_div_iff₀ hr]; linarith

theorem high_inflation : HighInflation := by
  intro r a w ha har hr1 hw hw1 hra
  have hr : 0 < r := ha.trans har
  rcases le_or_gt w (1 / 2) with hw2 | hw2
  · exact small_chance r a w ha har hr1 hw hw2
  have hw1' := mul_le_one_of hr hw1
  have h := par_game hr ha.le har hw hw1'
  obtain ⟨C, D, H⟩ := exists_pair ha.le har hw2 hw1'
  have e : (1 + a) * (1 / (1 + r)) = reach r a := by rw [reach]; ring
  have hC := H.hC
  have hN := H.hCN
  have hT := H.split_of_test (H.test_of_ge (by
    rw [e, reach, le_div_iff₀ (by linarith)]; exact hra))
  rw [e] at hC hN
  exact optimal_of_split hr ha.le har hw hw1' (by nlinarith [h.p0, h.p1]) hC hN hT

theorem fair_small : FairSmall := by
  intro r a ha har hr1
  have hr : 0 < r := ha.trans har
  have h1r : 0 < 1 + r := by linarith
  exact ⟨fair_small_only_if hr hr1 ha har (one_div_mul_cancel h1r.ne'),
    high_inflation r a _ ha har hr1.le (by positivity) le_rfl⟩

theorem fair_one : FairOne := by
  intro a ha ha1
  exact small_chance 1 a _ ha ha1 le_rfl (by norm_num) le_rfl

theorem fair_large_never : FairLarge := by
  intro r a ha har hr1
  exact fair_large hr1 ha har (one_div_mul_cancel (by linarith))

theorem large_gain : LargeGain := by
  intro r a w ha har hr1 hw hw1
  have hr : 0 < r := ha.trans har
  have h := par_game hr ha.le har hw (mul_le_one_of hr hw1)
  have := main_theorem r a w ha har hw hw1 0 (by simpa using hr1)
  rw [this, div_le_iff₀ (by linarith [h.w1])]
  simp only [pow_zero, mul_one]
  rw [mul_comm (1 - w)]

theorem low_inflation : LowInflation := by
  intro r a w ha har hr1 hw hw1 hra
  have hr : 0 < r := ha.trans har
  have h := par_game hr ha.le har hw (mul_le_one_of hr hw1)
  have hv := valueEq hr ha.le har hw.le h.w1.le
  have hp := h.p0
  have hpr : reach r a < r := by rw [reach, div_lt_iff₀ (by linarith)]; exact hra
  have h3 : reach r a ≤ reach r a / r := by
    rw [le_div_iff₀ hr]; nlinarith
  have h4 : reach r a / r < 1 := by rwa [div_lt_one hr]
  have e : (reach r a / r / reach r a - 1) / r = (1 - r) / r ^ 2 := by
    field_simp
  have hq : 0 < 1 - w := by linarith [h.w1]
  have := main_theorem r a w ha har hw hw1 1 (by simpa using hpr)
  rw [this, pow_one, pow_one]
  have e2 := hv.high _ h3 h4
  rw [e] at e2
  rw [show success r a w (bold r a) (reach r a / r) = _ from e2, div_le_iff₀ (by positivity)]
  constructor <;> intro h5 <;> linarith

/-- Without inflation: the theorem of Dubins and Savage for these casinos. -/
theorem no_inflation : NoInflation := by
  intro r w hr hw hw1
  have hw1' := mul_le_one_of hr hw1
  have h := par_game hr le_rfl hr hw hw1'
  have hpp : reach r 0 * (1 + r) = 1 := by rw [reach_mul hr, add_zero]
  have hpr : reach r 0 * r < 1 := by linarith [h.p0]
  rcases le_or_gt w (1 / 2) with hw2 | hw2
  · obtain ⟨C, hC, hN, hT⟩ := small_split_of_eq h hpp hw2
    exact optimal_of_split hr le_rfl hr hw hw1' hpr hC hN hT
  · obtain ⟨C, hC, hN, _, hT⟩ := classic h hpp hw2.le
    exact optimal_of_split hr le_rfl hr hw hw1' hpr hC hN hT

/-! ## Agreement with dynamic programming -/

theorem best_of_one_le (n : ℕ) {f : ℝ} (hf : 1 ≤ f) : best r a w n f = 1 := by
  cases n <;> simp [best, hf]

theorem best_succ (n : ℕ) {f : ℝ} (hf : f < 1) :
    best r a w (n + 1) f = sSup ((fun s => w * best r a w n (afterWin r a f s)
        + (1 - w) * best r a w n (afterLoss a f s)) '' Set.Icc 0 f) := by
  simp [best, not_le.2 hf]

theorem best_mem (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) (f : ℝ) :
    0 ≤ best r a w n f ∧ best r a w n f ≤ 1 := by
  have hq : 0 ≤ 1 - w := by linarith
  have key : ∀ n (f : ℝ), 0 ≤ best r a w n f ∧ best r a w n f ≤ 1 := by
    intro n
    induction n with
    | zero => intro f; simp only [best]; split_ifs <;> norm_num
    | succ n ih =>
      intro f
      rcases le_or_gt 1 f with h1 | h1
      · rw [best_of_one_le _ h1]; norm_num
      rw [best_succ _ h1]
      constructor
      · refine Real.sSup_nonneg ?_
        rintro _ ⟨s, _, rfl⟩
        exact add_nonneg (mul_nonneg hw0 (ih _).1) (mul_nonneg hq (ih _).1)
      · refine Real.sSup_le ?_ zero_le_one
        rintro _ ⟨s, _, rfl⟩
        have e1 := mul_le_mul_of_nonneg_left (ih (afterWin r a f s)).2 hw0
        have e2 := mul_le_mul_of_nonneg_left (ih (afterLoss a f s)).2 hq
        show w * best r a w n (afterWin r a f s) + (1 - w) * best r a w n (afterLoss a f s) ≤ 1
        linarith
  exact key n f

theorem le_best_succ (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) {f s : ℝ}
    (hf : f < 1) (hs : 0 ≤ s) (hsf : s ≤ f) :
    w * best r a w n (afterWin r a f s) + (1 - w) * best r a w n (afterLoss a f s)
      ≤ best r a w (n + 1) f := by
  rw [best_succ _ hf]
  refine le_csSup ⟨1, ?_⟩ ⟨s, ⟨hs, hsf⟩, rfl⟩
  rintro _ ⟨t, _, rfl⟩
  have e1 := mul_le_mul_of_nonneg_left
    (best_mem (r := r) (a := a) hw0 hw1 n (afterWin r a f t)).2 hw0
  have e2 := mul_le_mul_of_nonneg_left
    (best_mem (r := r) (a := a) hw0 hw1 n (afterLoss a f t)).2
    (by linarith : (0 : ℝ) ≤ 1 - w)
  show w * best r a w n (afterWin r a f t) + (1 - w) * best r a w n (afterLoss a f t) ≤ 1
  linarith

/-- No strategy does better within `n` bets than `best`. -/
theorem chance_le_best (hr : 0 ≤ r) (ha : 0 ≤ a) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (σ : Strategy) (n : ℕ)
    (h : List Bool) {f : ℝ} (hf : 0 ≤ f) : chance r a w σ n h f ≤ best r a w n f := by
  induction n generalizing h f with
  | zero => simp [chance, best]
  | succ n ih =>
    rcases le_or_gt 1 f with h1 | h1
    · rw [chance_of_one_le _ _ _ h1, best_of_one_le _ h1]
    rw [chance_succ _ _ _ h1]
    obtain ⟨p0, p1⟩ := placed_mem σ h hf
    refine le_trans ?_ (le_best_succ hw0 hw1 n h1 p0 p1)
    have g1 : 0 ≤ afterWin r a f (placed σ h f) :=
      div_nonneg (add_nonneg hf (mul_nonneg hr p0)) (by linarith)
    have g2 : 0 ≤ afterLoss a f (placed σ h f) := div_nonneg (by linarith) (by linarith)
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ g1) hw0)
      (mul_le_mul_of_nonneg_left (ih _ g2) (by linarith))

theorem same_question : SameQuestion := by
  intro r a w hr ha hw hw1
  have hq : 0 < 1 - w := by linarith
  have hA : (0 : ℝ) < 1 + a := by linarith
  have bdd : ∀ f, 0 ≤ f → BddAbove (Set.range fun n => best r a w n f) := fun f hf =>
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (best_mem hw.le hw1.le n f).2⟩
  rw [optimal_iff_excessive hr ha.le hw.le hw1.le]
  constructor
  · intro H f h0 _
    have le : ∀ n f, 0 ≤ f → best r a w n f ≤ boldV r a w f := by
      intro n
      induction n with
      | zero =>
        intro f _
        simp only [best]
        split_ifs with h1
        · exact (ever_of_one_le _ _ h1).ge
        · exact (ever_mem hw.le hw1.le _ _ f).1
      | succ n ih =>
        intro f hf
        rcases le_or_gt 1 f with h1 | h1
        · rw [best_of_one_le _ h1]; exact (ever_of_one_le _ _ h1).ge
        rw [best_succ _ h1]
        refine csSup_le ⟨_, ⟨0, ⟨le_rfl, hf⟩, rfl⟩⟩ ?_
        rintro _ ⟨s, ⟨s0, s1⟩, rfl⟩
        refine le_trans ?_ (H f s s0 s1 h1)
        have g1 : 0 ≤ afterWin r a f s := by rw [afterWin]; positivity
        have g2 : 0 ≤ afterLoss a f s := div_nonneg (by linarith) hA.le
        exact add_le_add (mul_le_mul_of_nonneg_left (ih _ g1) hw.le)
          (mul_le_mul_of_nonneg_left (ih _ g2) hq.le)
    refine le_antisymm (ciSup_le fun n => le n f h0) (ciSup_le fun n => ?_)
    exact (chance_le_best hr.le ha.le hw.le hw1.le _ n [] h0).trans (le_ciSup (bdd f h0) n)
  · intro H f s s0 s1 h1
    have hf : 0 ≤ f := s0.trans s1
    have g1 : 0 ≤ afterWin r a f s := by rw [afterWin]; positivity
    have g2 : 0 ≤ afterLoss a f s := div_nonneg (by linarith) hA.le
    -- bold play within `n` bets is not better than `best`
    have hn : ∀ n, w * chance r a w (bold r a) n [] (afterWin r a f s)
        + (1 - w) * chance r a w (bold r a) n [] (afterLoss a f s) ≤ boldV r a w f := by
      intro n
      calc _ ≤ w * best r a w n (afterWin r a f s) + (1 - w) * best r a w n (afterLoss a f s) :=
            add_le_add (mul_le_mul_of_nonneg_left
              (chance_le_best hr.le ha.le hw.le hw1.le _ n [] g1) hw.le)
              (mul_le_mul_of_nonneg_left
              (chance_le_best hr.le ha.le hw.le hw1.le _ n [] g2) hq.le)
        _ ≤ best r a w (n + 1) f := le_best_succ hw.le hw1.le n h1 s0 s1
        _ ≤ ⨆ n, best r a w n f := le_ciSup (bdd f hf) (n + 1)
        _ = boldV r a w f := H f hf h1
    exact le_of_tendsto' (((tendsto_ever (r := r) (a := a) hw.le hw1.le (bold r a) []
      (afterWin r a f s)).const_mul w).add ((tendsto_ever (r := r) (a := a) hw.le hw1.le
      (bold r a) [] (afterLoss a f s)).const_mul (1 - w))) hn

end BoldPlay
