import Keep.Statement
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The mean over a uniform random number
-/

namespace Keep

open Finset Filter Topology

/-- The averages of `f` converge to `I`. -/
def HasMean (f : ℝ → ℝ) (I : ℝ) : Prop := Tendsto (average f) atTop (𝓝 I)

lemma HasMean.eq {f : ℝ → ℝ} {I : ℝ} (h : HasMean f I) : mean f = I := h.limUnder_eq

lemma grid {N k : ℕ} (hk : k < N) : 0 < ((k : ℝ) + 1) / N ∧ ((k : ℝ) + 1) / N ≤ 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  refine ⟨by positivity, (div_le_one hN).2 ?_⟩
  exact_mod_cast hk

lemma average_mono {f g : ℝ → ℝ} (h : ∀ x, 0 ≤ x → x ≤ 1 → f x ≤ g x) (N : ℕ) :
    average f N ≤ average g N := by
  unfold average
  refine div_le_div_of_nonneg_right (sum_le_sum fun k hk => ?_) (Nat.cast_nonneg N)
  have := grid (mem_range.1 hk)
  exact h _ this.1.le this.2

lemma average_congr {f g : ℝ → ℝ} (h : ∀ x, 0 ≤ x → x ≤ 1 → f x = g x) : average f = average g :=
  funext fun N => le_antisymm (average_mono (fun x a b => (h x a b).le) N)
    (average_mono (fun x a b => (h x a b).ge) N)

lemma mean_congr {f g : ℝ → ℝ} (h : ∀ x, 0 ≤ x → x ≤ 1 → f x = g x) : mean f = mean g := by
  unfold mean; rw [average_congr h]

lemma HasMean.congr {f g : ℝ → ℝ} {I : ℝ} (h : HasMean f I) (e : ∀ x, 0 ≤ x → x ≤ 1 → g x = f x) :
    HasMean g I := by unfold HasMean; rw [average_congr e]; exact h

lemma HasMean.mono {f g : ℝ → ℝ} {I J : ℝ} (hf : HasMean f I) (hg : HasMean g J)
    (h : ∀ x, 0 ≤ x → x ≤ 1 → f x ≤ g x) : I ≤ J :=
  le_of_tendsto_of_tendsto' hf hg (average_mono h)

lemma HasMean.add {f g : ℝ → ℝ} {I J : ℝ} (hf : HasMean f I) (hg : HasMean g J) :
    HasMean (fun x => f x + g x) (I + J) := by
  refine (Tendsto.add hf hg).congr fun N => ?_
  simp only [average, sum_add_distrib, add_div]

lemma HasMean.sub {f g : ℝ → ℝ} {I J : ℝ} (hf : HasMean f I) (hg : HasMean g J) :
    HasMean (fun x => f x - g x) (I - J) := by
  refine (Tendsto.sub hf hg).congr fun N => ?_
  simp only [average, sum_sub_distrib, sub_div]

lemma HasMean.mul {f : ℝ → ℝ} {I : ℝ} (c : ℝ) (hf : HasMean f I) : HasMean (fun x => c * f x) (c * I) := by
  refine (Tendsto.const_mul c hf).congr fun N => ?_
  simp only [average, ← mul_sum, mul_div_assoc]

lemma hasMean_const (c : ℝ) : HasMean (fun _ => c) c := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [average, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- telescoping sum over the grid -/
lemma tele (Ψ : ℝ → ℝ) {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ range N, (Ψ (((k : ℝ) + 1) / N) - Ψ ((k : ℝ) / N)) = Ψ 1 - Ψ 0 := by
  have h := sum_range_sub (fun k : ℕ => Ψ ((k : ℝ) / N)) N
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, div_self this] at h
  exact h

lemma small (c : ℝ) : Tendsto (fun N : ℕ => c / (N : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat c

/-- If `Ψ` grows between `x` and `y` at a rate between `f x` and `f y`, then the mean of `f` is
`Ψ 1 - Ψ 0`. -/
lemma hasMean_of_primitive {f Ψ : ℝ → ℝ} (h : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 →
    f x * (y - x) ≤ Ψ y - Ψ x ∧ Ψ y - Ψ x ≤ f y * (y - x)) : HasMean f (Ψ 1 - Ψ 0) := by
  have bounds : ∀ᶠ N : ℕ in atTop, Ψ 1 - Ψ 0 ≤ average f N ∧ average f N ≤ Ψ 1 - Ψ 0 + (f 1 - f 0) / N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have step : ∀ k ∈ range N, f ((k : ℝ) / N) / N ≤ Ψ (((k : ℝ) + 1) / N) - Ψ ((k : ℝ) / N) ∧
        Ψ (((k : ℝ) + 1) / N) - Ψ ((k : ℝ) / N) ≤ f (((k : ℝ) + 1) / N) / N := by
      intro k hk
      have h1 : ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / N := by ring
      have := h ((k : ℝ) / N) (((k : ℝ) + 1) / N) (by positivity) (by gcongr; linarith)
        (grid (mem_range.1 hk)).2
      rw [h1, mul_one_div, mul_one_div] at this
      exact this
    have s1 := sum_le_sum fun k hk => (step k hk).1
    have s2 := sum_le_sum fun k hk => (step k hk).2
    rw [tele Ψ hN] at s1 s2
    rw [← sum_div] at s1 s2
    refine ⟨s2, ?_⟩
    have t := tele f hN
    rw [sum_sub_distrib] at t
    have : average f N = (∑ k ∈ range N, f ((k : ℝ) / N)) / N + (f 1 - f 0) / N := by
      unfold average; rw [← t]; ring
    rw [this]; linarith
  have lim : Tendsto (fun N : ℕ => Ψ 1 - Ψ 0 + (f 1 - f 0) / N) atTop (𝓝 (Ψ 1 - Ψ 0)) := by
    simpa using (tendsto_const_nhds (x := Ψ 1 - Ψ 0)).add (small (f 1 - f 0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

lemma sum_blocks (g : ℕ → ℝ) (M : ℕ) : ∀ N : ℕ,
    ∑ i ∈ range (N * M), g i = ∑ k ∈ range N, ∑ j ∈ range M, g (k * M + j)
  | 0 => by simp
  | N + 1 => by rw [Nat.succ_mul, sum_range_add, sum_blocks g M N, sum_range_succ]

/-- Every monotone function has a mean. -/
lemma exists_hasMean {f : ℝ → ℝ} (hf : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → f x ≤ f y) : ∃ I, HasMean f I := by
  set C := f 1 - f 0
  -- refining the grid `N` by the factor `M`
  have refine_grid : ∀ N M : ℕ, 0 < N → 0 < M →
      average f (N * M) ≤ average f N ∧ average f N - C / N ≤ average f (N * M) := by
    intro N M hN hM
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have e : average f (N * M)
        = (∑ k ∈ range N, (∑ j ∈ range M, f ((((k * M + j : ℕ) : ℝ) + 1) / ((N * M : ℕ) : ℝ))) / M) / N := by
      unfold average
      rw [sum_blocks, ← sum_div, div_div, Nat.cast_mul, mul_comm (N : ℝ)]
    have pt : ∀ k ∈ range N, ∀ j ∈ range M,
        f ((k : ℝ) / N) ≤ f ((((k * M + j : ℕ) : ℝ) + 1) / ((N * M : ℕ) : ℝ)) ∧
        f ((((k * M + j : ℕ) : ℝ) + 1) / ((N * M : ℕ) : ℝ)) ≤ f (((k : ℝ) + 1) / N) := by
      intro k hk j hj
      have hj' : (j : ℝ) + 1 ≤ M := by exact_mod_cast mem_range.1 hj
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have a1 : (k : ℝ) / N ≤ (((k * M + j : ℕ) : ℝ) + 1) / ((N * M : ℕ) : ℝ) := by
        push_cast
        rw [div_le_div_iff₀ hN' (by positivity)]
        nlinarith
      have a2 : (((k * M + j : ℕ) : ℝ) + 1) / ((N * M : ℕ) : ℝ) ≤ ((k : ℝ) + 1) / N := by
        push_cast
        rw [div_le_div_iff₀ (by positivity) hN']
        nlinarith
      have g := (grid (mem_range.1 hk)).2
      exact ⟨hf _ _ (by positivity) a1 (a2.trans g), hf _ _ (by positivity) a2 g⟩
    have inner : ∀ k ∈ range N, f ((k : ℝ) / N)
          ≤ (∑ j ∈ range M, f ((((k * M + j : ℕ) : ℝ) + 1) / ((N * M : ℕ) : ℝ))) / M ∧
        (∑ j ∈ range M, f ((((k * M + j : ℕ) : ℝ) + 1) / ((N * M : ℕ) : ℝ))) / M ≤ f (((k : ℝ) + 1) / N) := by
      intro k hk
      have b1 := sum_le_sum fun j hj => (pt k hk j hj).1
      have b2 := sum_le_sum fun j hj => (pt k hk j hj).2
      simp only [sum_const, card_range, nsmul_eq_mul] at b1 b2
      exact ⟨(le_div_iff₀ hM').2 (by linarith), (div_le_iff₀ hM').2 (by linarith)⟩
    have t := tele f hN
    rw [sum_sub_distrib] at t
    have c1 := sum_le_sum fun k hk => (inner k hk).1
    have c2 := sum_le_sum fun k hk => (inner k hk).2
    constructor
    · rw [e]; exact div_le_div_of_nonneg_right c2 hN'.le
    · rw [e]
      have : average f N - C / N = (∑ k ∈ range N, f ((k : ℝ) / N)) / N := by
        unfold average C; rw [← t]; ring
      rw [this]
      exact div_le_div_of_nonneg_right c1 hN'.le
  have cross : ∀ N M : ℕ, 0 < N → 0 < M → average f N - C / N ≤ average f M := fun N M hN hM => by
    have h1 := (refine_grid N M hN hM).2
    have h2 := (refine_grid M N hM hN).1
    rw [mul_comm] at h2
    exact h1.trans h2
  have bdd : BddBelow (Set.range fun M : ℕ => average f (M + 1)) :=
    ⟨average f 1 - C / (1 : ℕ), by rintro _ ⟨M, rfl⟩; exact cross 1 (M + 1) one_pos M.succ_pos⟩
  refine ⟨⨅ M : ℕ, average f (M + 1), ?_⟩
  have lo : ∀ᶠ N : ℕ in atTop, (⨅ M : ℕ, average f (M + 1)) ≤ average f N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
    exact ciInf_le bdd K
  have hi : ∀ᶠ N : ℕ in atTop, average f N ≤ (⨅ M : ℕ, average f (M + 1)) + C / N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have := le_ciInf fun M : ℕ => cross N (M + 1) hN M.succ_pos
    linarith
  have lim : Tendsto (fun N : ℕ => (⨅ M : ℕ, average f (M + 1)) + C / N) atTop
      (𝓝 (⨅ M : ℕ, average f (M + 1))) := by
    simpa using (tendsto_const_nhds (x := ⨅ M : ℕ, average f (M + 1))).add (small C)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim lo hi

/-- The chance that a uniform number is at least `t`. -/
lemma hasMean_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : HasMean (fun u => if t ≤ u then 1 else 0) (1 - t) := by
  have := hasMean_of_primitive (f := fun u => if t ≤ u then 1 else 0) (Ψ := fun u => max (u - t) 0) (by
    intro x y _ hxy _
    split_ifs with hx hy hy
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; constructor <;> linarith
    · linarith
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; constructor <;> linarith
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; constructor <;> linarith)
  rwa [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero] at this

/-- The chance that a uniform number is larger than `x`. -/
lemma hasMean_gt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : HasMean (fun u => if x < u then 1 else 0) (1 - x) := by
  have := hasMean_of_primitive (f := fun u => if x < u then 1 else 0) (Ψ := fun u => max (u - x) 0) (by
    intro z y _ hxy _
    split_ifs with hx hy hy
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; constructor <;> linarith
    · linarith
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; constructor <;> linarith
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; constructor <;> linarith)
  rwa [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero] at this

/-- A continuous function that is nonnegative on `[0,1]` and positive at 1 has a positive mean. -/
lemma mean_pos {f : ℝ → ℝ} {I : ℝ} (hc : Continuous f) (h0 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x)
    (h1 : 0 < f 1) (hI : HasMean f I) : 0 < I := by
  have hev := (hc.tendsto 1).eventually (lt_mem_nhds (half_lt_self h1))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set c := max 0 (1 - ε / 2) with hcdef
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : c < 1 := max_lt one_pos (by linarith)
  have hm := (hasMean_ge hc0 hc1.le).mul (f 1 / 2)
  have := hm.mono hI fun x hx0 hx1 => by
    split_ifs with hx
    · have : dist x 1 < ε := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
        have : 1 - ε / 2 ≤ x := (le_max_right _ _).trans hx
        linarith
      have := hball this
      linarith
    · rw [mul_zero]; exact h0 x hx0 hx1
  have : 0 < f 1 / 2 * (1 - c) := by
    have : 0 < 1 - c := by linarith
    positivity
  linarith

end Keep
