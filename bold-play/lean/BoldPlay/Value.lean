import BoldPlay.Statement
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The value of bold play

Basic facts about the success chance: it lies between 0 and 1, it satisfies the
"one step" equation, and bold play is optimal exactly when no single stake, followed by
bold play, is better than bold play (`optimal_iff_excessive`).
-/

namespace BoldPlay

open Filter Topology

variable {r a w : ℝ}

theorem chance_mem (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (σ : Strategy) (n : ℕ) (h : List Bool) (f : ℝ) :
    0 ≤ chance r a w σ n h f ∧ chance r a w σ n h f ≤ 1 := by
  induction n generalizing h f with
  | zero => simp only [chance]; split_ifs <;> norm_num
  | succ n ih =>
    simp only [chance]
    split_ifs
    · norm_num
    · have h1 := ih (h ++ [true]) (afterWin r a f (placed σ h f))
      have h2 := ih (h ++ [false]) (afterLoss a f (placed σ h f))
      have hq : 0 ≤ 1 - w := by linarith
      have e1 := mul_nonneg hw0 h1.1
      have e2 := mul_nonneg hq h2.1
      have e3 := mul_le_mul_of_nonneg_left h1.2 hw0
      have e4 := mul_le_mul_of_nonneg_left h2.2 hq
      constructor <;> linarith

theorem chance_of_one_le (σ : Strategy) (n : ℕ) (h : List Bool) {f : ℝ} (hf : 1 ≤ f) :
    chance r a w σ n h f = 1 := by
  cases n <;> simp [chance, hf]

theorem chance_succ (σ : Strategy) (n : ℕ) (h : List Bool) {f : ℝ} (hf : f < 1) :
    chance r a w σ (n + 1) h f =
      w * chance r a w σ n (h ++ [true]) (afterWin r a f (placed σ h f))
        + (1 - w) * chance r a w σ n (h ++ [false]) (afterLoss a f (placed σ h f)) := by
  simp [chance, not_le.2 hf]

theorem chance_le_succ (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (σ : Strategy) (n : ℕ) (h : List Bool) (f : ℝ) :
    chance r a w σ n h f ≤ chance r a w σ (n + 1) h f := by
  induction n generalizing h f with
  | zero =>
    by_cases hf : 1 ≤ f
    · rw [chance_of_one_le _ _ _ hf, chance_of_one_le _ _ _ hf]
    · have := (chance_mem (r := r) (a := a) hw0 hw1 σ 1 h f).1
      simpa [chance, hf] using this
  | succ n ih =>
    by_cases hf : 1 ≤ f
    · rw [chance_of_one_le _ _ _ hf, chance_of_one_le _ _ _ hf]
    · rw [chance_succ _ _ _ (not_le.1 hf), chance_succ _ _ _ (not_le.1 hf)]
      have e1 := mul_le_mul_of_nonneg_left (ih (h ++ [true]) (afterWin r a f (placed σ h f))) hw0
      have e2 := mul_le_mul_of_nonneg_left (ih (h ++ [false]) (afterLoss a f (placed σ h f)))
        (by linarith : (0 : ℝ) ≤ 1 - w)
      linarith

/-- The success chance when the results so far are `h`. -/
noncomputable def ever (r a w : ℝ) (σ : Strategy) (h : List Bool) (f : ℝ) : ℝ :=
  ⨆ n, chance r a w σ n h f

theorem success_eq (σ : Strategy) (f : ℝ) : success r a w σ f = ever r a w σ [] f := rfl

theorem bdd_chance (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (σ : Strategy) (h : List Bool) (f : ℝ) :
    BddAbove (Set.range fun n => chance r a w σ n h f) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact (chance_mem hw0 hw1 σ n h f).2⟩

theorem tendsto_ever (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (σ : Strategy) (h : List Bool) (f : ℝ) :
    Tendsto (fun n => chance r a w σ n h f) atTop (𝓝 (ever r a w σ h f)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => chance_le_succ hw0 hw1 σ n h f)
    (bdd_chance hw0 hw1 σ h f)

theorem chance_le_ever (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (σ : Strategy) (n : ℕ) (h : List Bool) (f : ℝ) :
    chance r a w σ n h f ≤ ever r a w σ h f :=
  le_ciSup (bdd_chance hw0 hw1 σ h f) n

theorem ever_mem (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (σ : Strategy) (h : List Bool) (f : ℝ) :
    0 ≤ ever r a w σ h f ∧ ever r a w σ h f ≤ 1 :=
  ⟨(chance_mem hw0 hw1 σ 0 h f).1.trans (chance_le_ever hw0 hw1 σ 0 h f),
    ciSup_le fun n => (chance_mem hw0 hw1 σ n h f).2⟩

theorem ever_of_one_le (σ : Strategy) (h : List Bool) {f : ℝ} (hf : 1 ≤ f) :
    ever r a w σ h f = 1 := by
  simp [ever, chance_of_one_le _ _ _ hf]

theorem ever_step (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (σ : Strategy) (h : List Bool) {f : ℝ} (hf : f < 1) :
    ever r a w σ h f = w * ever r a w σ (h ++ [true]) (afterWin r a f (placed σ h f))
        + (1 - w) * ever r a w σ (h ++ [false]) (afterLoss a f (placed σ h f)) := by
  have h1 := (tendsto_add_atTop_iff_nat 1).2 (tendsto_ever (r := r) (a := a) hw0 hw1 σ h f)
  have h2 := ((tendsto_ever (r := r) (a := a) hw0 hw1 σ (h ++ [true])
      (afterWin r a f (placed σ h f))).const_mul w).add
    ((tendsto_ever (r := r) (a := a) hw0 hw1 σ (h ++ [false])
      (afterLoss a f (placed σ h f))).const_mul (1 - w))
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  rw [chance_succ _ _ _ hf]

theorem chance_congr (σ τ : Strategy) (h h' : List Bool)
    (H : ∀ l f, σ (h ++ l) f = τ (h' ++ l) f) (n : ℕ) (f : ℝ) :
    chance r a w σ n h f = chance r a w τ n h' f := by
  induction n generalizing h h' f with
  | zero => rfl
  | succ n ih =>
    have e : placed σ h f = placed τ h' f := by
      have := H [] f
      simp only [List.append_nil] at this
      simp [placed, this]
    simp only [chance, e]
    rw [ih (h ++ [true]) (h' ++ [true]) (fun l f => by simpa using H (true :: l) f),
      ih (h ++ [false]) (h' ++ [false]) (fun l f => by simpa using H (false :: l) f)]

theorem ever_congr (σ τ : Strategy) (h h' : List Bool)
    (H : ∀ l f, σ (h ++ l) f = τ (h' ++ l) f) (f : ℝ) :
    ever r a w σ h f = ever r a w τ h' f := by
  simp only [ever, chance_congr (r := r) (a := a) (w := w) σ τ h h' H]

/-- The success chance of bold play. -/
noncomputable abbrev boldV (r a w : ℝ) (f : ℝ) : ℝ := success r a w (bold r a) f

theorem ever_bold (h : List Bool) (f : ℝ) : ever r a w (bold r a) h f = boldV r a w f :=
  ever_congr (bold r a) (bold r a) h [] (fun _ _ => rfl) f

theorem placed_of_mem {σ : Strategy} {h : List Bool} {f : ℝ} (h0 : 0 ≤ σ h f) (h1 : σ h f ≤ f) :
    placed σ h f = σ h f := by
  simp [placed, h0, h1]

theorem placed_mem (σ : Strategy) (h : List Bool) {f : ℝ} (hf : 0 ≤ f) :
    0 ≤ placed σ h f ∧ placed σ h f ≤ f :=
  ⟨le_max_left _ _, max_le hf (min_le_right _ _)⟩

theorem ever_zero (σ : Strategy) (h : List Bool) :
    ever r a w σ h 0 = 0 := by
  have key : ∀ n (h : List Bool), chance r a w σ n h 0 = 0 := by
    intro n
    induction n with
    | zero => intro h; simp [chance]
    | succ n ih =>
      intro h
      have e : placed σ h 0 = 0 := by
        have := placed_mem σ h le_rfl
        linarith [this.1, this.2]
      rw [chance_succ _ _ _ one_pos, e]
      simp [afterWin, afterLoss, ih]
  simp [ever, key]

/-- What is used about the value `V` of bold play. -/
structure ValueEq (r p w : ℝ) (V : ℝ → ℝ) : Prop where
  nonneg : ∀ g, 0 ≤ V g
  le_one : ∀ g, V g ≤ 1
  zero : V 0 = 0
  one : ∀ g, 1 ≤ g → V g = 1
  low : ∀ g, 0 ≤ g → g < p → V g = w * V (g / p)
  high : ∀ g, p ≤ g → g < 1 → V g = w + (1 - w) * V ((g / p - 1) / r)

theorem reach_lt_one (ha : 0 ≤ a) (har : a < r) : reach r a < 1 := by
  rw [reach, div_lt_one (by linarith)]; linarith

theorem reach_pos (hr : 0 < r) (ha : 0 ≤ a) : 0 < reach r a := by
  rw [reach]; positivity

theorem reach_mul (hr : 0 < r) : reach r a * (1 + r) = 1 + a := by
  rw [reach]; field_simp

theorem valueEq (hr : 0 < r) (ha : 0 ≤ a) (har : a < r) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ValueEq r (reach r a) w (boldV r a w) := by
  have hp0 := reach_pos hr ha
  have hp1 := reach_lt_one ha har
  have hp := reach_mul (a := a) hr
  have hA : (0 : ℝ) < 1 + a := by linarith
  refine ⟨fun g => (ever_mem hw0 hw1 _ _ g).1, fun g => (ever_mem hw0 hw1 _ _ g).2,
    ever_zero _ _, fun g hg => ever_of_one_le _ _ hg, fun g h0 h1 => ?_,
    fun g h0 h1 => ?_⟩
  · have hb : bold r a [] g = g := by
      refine min_eq_left ?_
      rw [le_div_iff₀ hr]
      nlinarith
    have hs : placed (bold r a) [] g = g := by
      rw [placed_of_mem] <;> rw [hb]
      exact h0
    have e1 : afterWin r a g g = g / reach r a := by
      rw [afterWin, div_eq_div_iff hA.ne' hp0.ne', ← hp]; ring
    have e2 : afterLoss a g g = 0 := by simp [afterLoss]
    rw [boldV, success_eq, ever_step hw0 hw1 _ _ (h1.trans hp1), hs, e1, e2, ever_zero,
      ever_bold]
    ring
  · have h2 : (1 + a - g) / r ≤ g := by
      rw [div_le_iff₀ hr]
      nlinarith
    have hb : bold r a [] g = (1 + a - g) / r := min_eq_right h2
    have hs : placed (bold r a) [] g = (1 + a - g) / r := by
      rw [placed_of_mem] <;> rw [hb]
      · exact div_nonneg (by linarith) hr.le
      · exact h2
    have e1 : afterWin r a g ((1 + a - g) / r) = 1 := by
      rw [afterWin, div_eq_one_iff_eq hA.ne']; field_simp; ring
    have e2 : afterLoss a g ((1 + a - g) / r) = (g / reach r a - 1) / r := by
      rw [afterLoss, div_sub_one hp0.ne', div_div, div_eq_div_iff hA.ne' (by positivity), ← hp]
      field_simp
      ring
    rw [boldV, success_eq, ever_step hw0 hw1 _ _ h1, hs, e1, e2, ever_of_one_le _ _ le_rfl,
      ever_bold]
    ring

/-- No single stake followed by bold play is better than bold play. -/
def Excessive (r a w : ℝ) (V : ℝ → ℝ) : Prop :=
  ∀ f s, 0 ≤ s → s ≤ f → f < 1 →
    w * V (afterWin r a f s) + (1 - w) * V (afterLoss a f s) ≤ V f

theorem chance_le_of_excessive (hr : 0 < r) (ha : 0 ≤ a) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {U : ℝ → ℝ}
    (hU0 : ∀ g, 0 ≤ g → 0 ≤ U g) (hU1 : ∀ g, 1 ≤ g → 1 ≤ U g) (hU : Excessive r a w U)
    (σ : Strategy) (n : ℕ) (h : List Bool) {f : ℝ} (hf : 0 ≤ f) : chance r a w σ n h f ≤ U f := by
  induction n generalizing h f with
  | zero =>
    simp only [chance]
    split_ifs with h1
    · exact hU1 f h1
    · exact hU0 f hf
  | succ n ih =>
    by_cases h1 : 1 ≤ f
    · rw [chance_of_one_le _ _ _ h1]; exact hU1 f h1
    · rw [chance_succ _ _ _ (not_le.1 h1)]
      obtain ⟨p0, p1⟩ := placed_mem σ h hf
      have hA : (0 : ℝ) < 1 + a := by linarith
      have g1 : 0 ≤ afterWin r a f (placed σ h f) := by rw [afterWin]; positivity
      have g2 : 0 ≤ afterLoss a f (placed σ h f) := div_nonneg (by linarith) hA.le
      have e1 := mul_le_mul_of_nonneg_left (ih (h ++ [true]) g1) hw0
      have e2 := mul_le_mul_of_nonneg_left (ih (h ++ [false]) g2) (by linarith : (0 : ℝ) ≤ 1 - w)
      linarith [hU f _ p0 p1 (not_le.1 h1)]

/-- Bold play is optimal exactly when one free stake followed by bold play never helps. -/
theorem optimal_iff_excessive (hr : 0 < r) (ha : 0 ≤ a) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    BoldIsOptimal r a w ↔ Excessive r a w (boldV r a w) := by
  constructor
  · intro H f s h0 h1 h2
    let σ : Strategy := fun h g => if h = [] then s else bold r a h g
    have hs : placed σ [] f = s := by
      rw [placed_of_mem] <;> simp [σ, h0, h1]
    have e : ∀ b g, ever r a w σ [b] g = boldV r a w g := fun b g => by
      rw [← ever_bold [b]]
      exact ever_congr _ _ _ _ (fun l f => by simp [σ]) g
    have := H f (h0.trans h1) h2 σ
    rw [success_eq, ever_step hw0 hw1 _ _ h2, hs, List.nil_append, List.nil_append, e, e] at this
    exact this
  · intro H f h0 _ σ
    exact ciSup_le fun n => chance_le_of_excessive hr ha hw0 hw1
      (fun g _ => (ever_mem hw0 hw1 _ _ g).1) (fun g hg => (ever_of_one_le _ _ hg).ge) H σ n [] h0

end BoldPlay
