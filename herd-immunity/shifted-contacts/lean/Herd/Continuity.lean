import Herd.Compare
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial

/-!
# Continuity in the local rate, monotonicity in the escape probability

* `PD_continuousOn`: the final size probabilities are continuous in the local rate and the escape probability;
* `second_strictMono`: after a first epidemic with a given local rate `γ ≥ λ`, the threshold sum of the second epidemic
  increases strictly with the escape probability, from 0 to `μ_n`.
-/

set_option linter.unusedSectionVars false

namespace Herd
open Finset Polynomial Topology Filter

namespace GeneralLaw
variable (T : GeneralLaw)

/-- `γ ↦ E[e^(-γ T)]` -/
noncomputable def lap (γ : ℝ) : ℝ := T.avg fun t => Real.exp (-(γ * t))

theorem nice_ex {γ : ℝ} (h : 0 < γ) : Nice fun t => Real.exp (-(γ * t)) := (ex γ h).2

theorem lap_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : T.lap b ≤ T.lap a ∧ T.lap a ≤ T.lap b + (b - a) / a := by
  have hb := ha.trans_le hab
  constructor
  · exact T.avg_mono (nice_ex hb) (nice_ex ha) fun t ht => Real.exp_le_exp.2 (by nlinarith)
  · have h1 : T.avg (fun t => Real.exp (-(b * t)) + (b - a) / a * 1) = T.lap b + (b - a) / a := by
      rw [T.avg_add _ _ (nice_ex hb) ((Nice.const 1).mul_left _), T.avg_mul _ _ (Nice.const 1), T.avg_one, mul_one]
      rfl
    rw [← h1]
    refine T.avg_mono (nice_ex ha) ((nice_ex hb).add ((Nice.const 1).mul_left _)) fun t ht => ?_
    have e1 : Real.exp (-(b * t)) = Real.exp (-(a * t)) * Real.exp (-((b - a) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 := Real.add_one_le_exp (-((b - a) * t))
    have e3 := Real.exp_pos (-(a * t))
    have e4 : a * t * Real.exp (-(a * t)) ≤ 1 := by
      have h2 := Real.add_one_le_exp (a * t)
      have h3 : Real.exp (a * t) * Real.exp (-(a * t)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have e5 : (b - a) / a * (a * t * Real.exp (-(a * t))) ≤ (b - a) / a * 1 :=
      mul_le_mul_of_nonneg_left e4 (div_nonneg (sub_nonneg.2 hab) ha.le)
    have e6 : (b - a) / a * (a * t * Real.exp (-(a * t))) = (b - a) * t * Real.exp (-(a * t)) := by
      field_simp
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_left e2 e3.le]

theorem lap_continuousOn : ContinuousOn T.lap (Set.Ioi 0) := by
  intro a ha
  have ha : (0 : ℝ) < a := ha
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : Tendsto (fun b => |b - a| / min a b) (𝓝 a) (𝓝 0) := by
    have : ContinuousAt (fun b => |b - a| / min a b) a := by
      refine ContinuousAt.div ?_ ?_ (lt_min ha ha).ne'
      · exact ((continuous_id.sub continuous_const).abs).continuousAt
      · exact (continuous_const.min continuous_id).continuousAt
    simpa [ContinuousAt] using this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [lt_mem_nhds ha] with b hb
  rw [Real.norm_eq_abs]
  rcases le_total a b with h | h
  · obtain ⟨h2, h3⟩ := T.lap_bounds ha h
    rw [min_eq_left h, abs_of_nonneg (sub_nonneg.2 h), abs_le]
    constructor <;> linarith [div_nonneg (sub_nonneg.2 h) ha.le]
  · obtain ⟨h2, h3⟩ := T.lap_bounds hb h
    rw [min_eq_right h, abs_of_nonpos (sub_nonpos.2 h), neg_sub, abs_le]
    constructor <;> linarith [div_nonneg (sub_nonneg.2 h) hb.le]

/-- Means of polynomials in `e^(-γ T)` are continuous in `γ`. -/
theorem poly_continuousOn (p : ℝ[X]) :
    ContinuousOn (fun γ => T.avg fun t => p.eval (Real.exp (-(γ * t)))) (Set.Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr fun γ hγ => ?_
    simp only [eval_add]
    exact T.avg_add _ _ (nice_poly hγ p) (nice_poly hγ q)
  | monomial k a =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [eval_monomial, pow_zero]
      exact continuousOn_const
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have h1 : ContinuousOn (fun γ => a * T.lap (k * γ)) (Set.Ioi 0) :=
        continuousOn_const.mul (T.lap_continuousOn.comp (continuous_const.mul continuous_id).continuousOn
          fun γ hγ => mul_pos hk' hγ)
      refine h1.congr fun γ hγ => ?_
      simp only [eval_monomial]
      rw [lap, ← T.avg_mul a _ (nice_ex (mul_pos hk' hγ))]
      congr 1
      funext t
      rw [← Real.exp_natCast_mul]
      congr 2; ring

theorem graphProb_continuousOn {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V) :
    ContinuousOn (fun γ => graphProb T.avg γ G) (Set.Ioi 0) := by
  have h1 : ContinuousOn (fun γ => ∏ i, T.avg fun t =>
      (∏ j, if j ∈ G i then (if i = j then 0 else 1 - X) else (if i = j then 1 else X) : ℝ[X]).eval
        (Real.exp (-(γ * t)))) (Set.Ioi 0) :=
    continuousOn_finsetProd _ fun i _ => T.poly_continuousOn _
  refine h1.congr fun γ hγ => ?_
  simp only
  rw [graphProb_eq (T.rep hγ)]
  rfl

theorem PD_continuousOn {s : Set ℝ} {γ p : ℝ → ℝ} (hγ : ContinuousOn γ s) (hγ0 : ∀ κ ∈ s, 0 < γ κ)
    (hp : ContinuousOn p s) (n v : ℕ) : ContinuousOn (fun κ => PD T.avg (γ κ) n (p κ) v) s := by
  unfold PD
  refine continuousOn_finsetSum _ fun G _ => continuousOn_finsetSum _ fun A _ => ?_
  split_ifs
  · exact ((T.graphProb_continuousOn G).comp hγ hγ0).mul
      (((continuousOn_const.sub hp).pow _).mul (hp.pow _))
  · exact continuousOn_const

theorem fraction_continuousOn {s : Set ℝ} {γ p : ℝ → ℝ} (hγ : ContinuousOn γ s) (hγ0 : ∀ κ ∈ s, 0 < γ κ)
    (hp : ContinuousOn p s) (n : ℕ) : ContinuousOn (fun κ => fractionInfected T.avg (γ κ) n (p κ)) s := by
  unfold fractionInfected
  exact continuousOn_finsetSum _ fun v _ => continuousOn_const.mul (T.PD_continuousOn hγ hγ0 hp n v)

/-- The threshold sum of the second epidemic. -/
noncomputable def sec (lam : ℝ) (n : ℕ) (γ p : ℝ) : ℝ :=
  ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD T.avg γ n p v * mu T.avg lam (n - v)

theorem sec_continuousOn {s : Set ℝ} {γ p : ℝ → ℝ} (hγ : ContinuousOn γ s) (hγ0 : ∀ κ ∈ s, 0 < γ κ)
    (hp : ContinuousOn p s) (lam : ℝ) (n : ℕ) : ContinuousOn (fun κ => T.sec lam n (γ κ) (p κ)) s := by
  unfold sec
  exact continuousOn_finsetSum _ fun v _ =>
    (continuousOn_const.mul (T.PD_continuousOn hγ hγ0 hp n v)).mul continuousOn_const

/-- Groups who escape, for all local rates `γ ≥ lam` at once. -/
theorem groups_all {lam γ : ℝ} (h : 0 < lam) (hγ : lam ≤ γ) (n : ℕ) : ∃ H : ℕ → ℝ → ℝ,
    (∀ b p, 0 ≤ p → p ≤ 1 → 0 ≤ H b p) ∧ (∀ b p p', 0 ≤ p → p ≤ p' → p' ≤ 1 → H b p ≤ H b p') ∧
    (∀ b, H b 1 = 1) ∧ (∀ p, H n p = 1) ∧ ∀ p b,
      ∑ i ∈ range (n + 1), ((n - i).choose b : ℝ) * T.lin (ex lam h ^ b) ^ (n - i - b) * PD T.avg γ n p i =
        n.choose b * (p ^ b * T.lin (ex lam h ^ b) ^ (n - b) * H b p) := by
  rcases hγ.eq_or_lt with rfl | hlt
  · exact ⟨fun _ _ => 1, fun _ _ _ _ => zero_le_one, fun _ _ _ _ _ _ => le_rfl, fun _ => rfl, fun _ => rfl,
      fun p b => by rw [T.groups_self h, mul_one]⟩
  · obtain ⟨δ, hδ, rfl⟩ : ∃ δ, 0 < δ ∧ γ = lam + δ := ⟨γ - lam, sub_pos.2 hlt, by ring⟩
    have hR := T.rates h hδ
    exact ⟨HH T.lin (ex lam h) (ex δ hδ) n, fun b p h0 h1 => (HH_mem T.lin_avg hR h0 h1).1,
      fun b p p' h0 h1 h2 => HH_mono T.lin_avg hR h0 h1 h2, fun b => HH_one n b, fun p => HH_self n p,
      fun p b => T.groups_larger h hδ n p b⟩

theorem sec_props {lam γ : ℝ} (h : 0 < lam) (hγ : lam ≤ γ) {n : ℕ} (hn : 1 ≤ n) :
    (∀ p p', 0 ≤ p → p < p' → p' ≤ 1 → T.sec lam n γ p < T.sec lam n γ p') ∧
      T.sec lam n γ 0 = 0 ∧ T.sec lam n γ 1 = mu T.avg lam n := by
  obtain ⟨H, h0, h1, h2, h3, h4⟩ := T.groups_all h hγ n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS := T.split_self h
  have e : ∀ p, T.sec lam n γ p = (∑ b ∈ range (n + 1), (b * beta (T.moment h) b) *
      (n.choose b * (p ^ b * T.lin (ex lam h ^ b) ^ (n - b) * H b p))) / n := fun p => by
    rw [sec, T.second_sum lam γ hn, sum_groups hS.value (h4 p)]
  have hφ : ∀ b : ℕ, 0 < T.lin (ex lam h ^ b) := (T.rates h h).mean_pos
  have hE : ∀ b : ℕ, 0 ≤ b * beta (T.moment h) b := fun b => by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; simp
    · exact mul_nonneg (Nat.cast_nonneg b) (T.beta_pos h hb).le
  refine ⟨fun p p' hp hpp hp' => ?_, ?_, ?_⟩
  · rw [e, e]
    refine div_lt_div_of_pos_right (Finset.sum_lt_sum (fun b _ => ?_) ⟨n, by simp, ?_⟩) hn0
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (hE b)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hpp.le b) (pow_pos (hφ b) _).le)
        (h1 b p p' hp hpp.le hp') (h0 b p hp (hpp.le.trans hp'))
        (mul_nonneg (pow_nonneg (hp.trans hpp.le) _) (pow_pos (hφ b) _).le)
    · rw [h3, h3]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hpp hp (by omega)) (mul_pos hn0 (T.beta_pos h hn))
  · rw [e, Finset.sum_eq_zero, zero_div]
    intro b _
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; simp
    · rw [zero_pow (by omega)]; ring
  · rw [e]
    simp only [h2, one_pow, one_mul, mul_one]
    have h5 := hS.value n
    rw [div_eq_iff hn0.ne', mul_comm (mu T.avg lam n), ← h5]
    exact Finset.sum_congr rfl fun b _ => by ring

end GeneralLaw

end Herd
