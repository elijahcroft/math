import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The elementary inequality (Section 2 and Lemma 3 of the written proof)

`Lam q s = log (q + (1 - q) e^s)`. The function `s + log (1/q) * s / Lam q s` is nondecreasing on
`s > 0`; from this follows `crossing`: the likelihood ratio crosses 1 only once.
-/

set_option linter.unusedSectionVars false

namespace Herd

/-- `log (q + (1 - q) e^s)` -/
noncomputable def La (q s : ℝ) : ℝ := Real.log (q + (1 - q) * Real.exp s)

section
variable {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
include h0 h1

theorem arg_pos (s : ℝ) : 0 < q + (1 - q) * Real.exp s := by
  have := Real.exp_pos s
  have : 0 < (1 - q) * Real.exp s := mul_pos (by linarith) this
  linarith

theorem La_pos {s : ℝ} (hs : 0 < s) : 0 < La q s := by
  apply Real.log_pos
  have := Real.add_one_lt_exp hs.ne'
  nlinarith [mul_pos (sub_pos.2 h1) hs]

theorem La_mono {s t : ℝ} (hst : s ≤ t) : La q s ≤ La q t := by
  apply Real.log_le_log (arg_pos h0 h1 s)
  have := Real.exp_le_exp.2 hst
  nlinarith

theorem La_hasDeriv (s : ℝ) :
    HasDerivAt (La q) ((1 - q) * Real.exp s / (q + (1 - q) * Real.exp s)) s := by
  have h : HasDerivAt (fun s => q + (1 - q) * Real.exp s) ((1 - q) * Real.exp s) s :=
    ((Real.hasDerivAt_exp s).const_mul (1 - q)).const_add q
  exact h.log (arg_pos h0 h1 s).ne'

/-- The key estimate: `log(1/q) (s Λ'(s) - Λ(s)) ≤ Λ(s)^2`. -/
theorem key {s : ℝ} (hs : 0 < s) :
    -Real.log q * (s * ((1 - q) * Real.exp s / (q + (1 - q) * Real.exp s)) - La q s) ≤ La q s ^ 2 := by
  have hM := arg_pos h0 h1 s
  have hLpos := La_pos h0 h1 hs
  set L := La q s with hL
  -- `F = e^{-L}`, `E = e^{s-L}`
  have hexpL : Real.exp L = q + (1 - q) * Real.exp s := Real.exp_log hM
  set F := Real.exp (-L) with hF
  set E := Real.exp (s - L) with hE
  have hFpos : 0 < F := Real.exp_pos _
  have hEpos : 0 < E := Real.exp_pos _
  have hFM : F * (q + (1 - q) * Real.exp s) = 1 := by
    rw [← hexpL, hF, ← Real.exp_add]; simp
  have hEF : E = Real.exp s * F := by rw [hE, hF, ← Real.exp_add]; ring_nf
  have hsum : (1 - q) * E + q * F = 1 := by rw [hEF]; linear_combination hFM
  have hp : (1 - q) * Real.exp s / (q + (1 - q) * Real.exp s) = (1 - q) * E := by
    rw [div_eq_iff hM.ne', hEF]; linear_combination (-(1 - q) * Real.exp s) * hFM
  rw [hp]
  have hF1 : -L + 1 ≤ F := Real.add_one_le_exp _
  have hE1 : (s - L) + 1 ≤ E := Real.add_one_le_exp _
  have hFle : F ≤ 1 := by rw [hF]; exact Real.exp_le_one_iff.2 (by linarith)
  -- Kullback-Leibler ≤ chi-square
  have hq1 : 0 < 1 - q := by linarith
  have hKL : (1 - q) * (s * ((1 - q) * E) - L) ≤ q * (1 - F) ^ 2 := by
    have e1 : s * ((1 - q) * E) - L = ((1 - q) * E) * (s - L) + (q * F) * (-L) := by
      linear_combination L * hsum
    have a1 : ((1 - q) * E) * (s - L) ≤ ((1 - q) * E) * (E - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a2 : (q * F) * (-L) ≤ (q * F) * (F - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : (1 - q) * (((1 - q) * E) * (E - 1) + (q * F) * (F - 1)) = q * (1 - F) ^ 2 := by
      have : (1 - q) * E = 1 - q * F := by linarith
      calc _ = ((1 - q) * E) * ((1 - q) * E - (1 - q)) + (1 - q) * (q * F) * (F - 1) := by ring
        _ = _ := by rw [this]; ring
    calc _ ≤ (1 - q) * (((1 - q) * E) * (E - 1) + (q * F) * (F - 1)) := by
          rw [e1]; exact mul_le_mul_of_nonneg_left (by linarith) hq1.le
      _ = _ := e2
  have hsq : (1 - F) ^ 2 ≤ L ^ 2 := by
    apply pow_le_pow_left₀ (by linarith); linarith
  have hl : -Real.log q * q ≤ 1 - q := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
    rw [Real.log_inv] at this
    calc _ ≤ (q⁻¹ - 1) * q := mul_le_mul_of_nonneg_right this h0.le
      _ = _ := by field_simp
  have hlpos : 0 < -Real.log q := by linarith [Real.log_neg h0 h1]
  have : (1 - q) * (-Real.log q * (s * ((1 - q) * E) - L)) ≤ (1 - q) * L ^ 2 := by
    calc _ = -Real.log q * ((1 - q) * (s * ((1 - q) * E) - L)) := by ring
      _ ≤ -Real.log q * (q * (1 - F) ^ 2) := mul_le_mul_of_nonneg_left hKL hlpos.le
      _ = (-Real.log q * q) * (1 - F) ^ 2 := by ring
      _ ≤ (1 - q) * (1 - F) ^ 2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq hq1.le
  exact le_of_mul_le_mul_left this hq1

/-- Lemma 1: `s + log(1/q) s / Λ(s)` is nondecreasing on `s > 0`. -/
theorem lemma1 : MonotoneOn (fun s => s + -Real.log q * (s / La q s)) (Set.Ioi 0) := by
  have hd : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s => s + -Real.log q * (s / La q s))
      (1 + -Real.log q * ((1 * La q s -
        s * ((1 - q) * Real.exp s / (q + (1 - q) * Real.exp s))) / La q s ^ 2)) s := by
    intro s hs
    exact (hasDerivAt_id' s).add
      (((hasDerivAt_id' s).div (La_hasDeriv h0 h1 s) (La_pos h0 h1 hs).ne').const_mul _)
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    exact (hd s hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    rw [(hd s hs).deriv]
    have hL := La_pos h0 h1 hs
    have hk := key h0 h1 hs
    have : 1 + -Real.log q * ((1 * La q s -
        s * ((1 - q) * Real.exp s / (q + (1 - q) * Real.exp s))) / La q s ^ 2) =
        (La q s ^ 2 - -Real.log q *
          (s * ((1 - q) * Real.exp s / (q + (1 - q) * Real.exp s)) - La q s)) / La q s ^ 2 := by
      field_simp; ring
    rw [this]
    apply div_nonneg (by linarith) (by positivity)

end

/-- Lemma 3 of the written proof, in logarithms. -/
theorem crossing_log {q c s s' x m : ℝ} (h0 : 0 < q) (h1 : q < 1) (hc : 0 < c)
    (hcq : c < -Real.log q) (hs : 0 < s) (hx : 0 < x) (hm : 0 ≤ m) (hs' : x * s' ≤ (x + 1) * s)
    (H : (m + 1) * La q s ≤ x * c) : m * La q s' < (x + 1) * c := by
  set t := (x + 1) * s / x with ht
  have hxt : x * t = (x + 1) * s := by rw [ht]; field_simp
  have hts : s < t := by
    have : x * s < x * t := by rw [hxt]; nlinarith
    exact lt_of_mul_lt_mul_left this hx.le
  have hs't : s' ≤ t := le_of_mul_le_mul_left (by rw [hxt]; exact hs') hx
  have ht0 : 0 < t := hs.trans hts
  have hLs := La_pos h0 h1 hs
  have hLt := La_pos h0 h1 ht0
  have hmono := lemma1 h0 h1 (Set.mem_Ioi.2 hs) (Set.mem_Ioi.2 ht0) hts.le
  simp only at hmono
  by_contra hcon
  push Not at hcon
  have hcon' : (x + 1) * c ≤ m * La q t :=
    hcon.trans (mul_le_mul_of_nonneg_left (La_mono h0 h1 hs't) hm)
  -- eliminate `m`
  have a1 : m + 1 ≤ x * c / La q s := (le_div_iff₀ hLs).2 H
  have a2 : (x + 1) * c / La q t ≤ m := (div_le_iff₀ hLt).2 hcon'
  have a3 : s ≤ c * (s * (x / La q s) - s * ((x + 1) / La q t)) := by
    have : 1 ≤ x * c / La q s - (x + 1) * c / La q t := by linarith
    calc s = s * 1 := by ring
      _ ≤ s * (x * c / La q s - (x + 1) * c / La q t) := mul_le_mul_of_nonneg_left this hs.le
      _ = _ := by ring
  have e1 : s * ((x + 1) / La q t) = x * (t / La q t) := by
    calc _ = ((x + 1) * s) / La q t := by ring
      _ = _ := by rw [← hxt]; ring
  have e2 : s * (x / La q s) = x * (s / La q s) := by ring
  rw [e1, e2] at a3
  set D := x * (s / La q s) - x * (t / La q t) with hD
  have hDpos : 0 < D := by
    by_contra hn
    push Not at hn
    nlinarith
  have a4 : -Real.log q * D ≤ s := by
    have : x * (-Real.log q * (s / La q s) - -Real.log q * (t / La q t)) ≤ x * (t - s) :=
      mul_le_mul_of_nonneg_left (by linarith) hx.le
    calc _ = x * (-Real.log q * (s / La q s) - -Real.log q * (t / La q t)) := by rw [hD]; ring
      _ ≤ x * (t - s) := this
      _ = s := by linear_combination hxt
  nlinarith

/-- **Single crossing** (Lemma 3 of the written proof). Here `u = φ_x`, `u' = φ_{x+1}`. -/
theorem crossing {q p u u' : ℝ} {x m : ℕ} (h0 : 0 < q) (hqp : q < p) (hp : p < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hu'0 : 0 < u') (hx : 1 ≤ x)
    (hJ : u ^ (x + 1) ≤ u' ^ x)
    (H : q ^ x * (1 - q + q * u) ^ (m + 1) ≤ p ^ x * u ^ (m + 1)) :
    q ^ (x + 1) * (1 - q + q * u') ^ m < p ^ (x + 1) * u' ^ m := by
  have h1 : q < 1 := hqp.trans hp
  have hp0 : 0 < p := h0.trans hqp
  have hd : ∀ {w : ℝ}, 0 < w → 0 < 1 - q + q * w := fun hw => by nlinarith [mul_pos h0 hw]
  have hLa : ∀ {w : ℝ}, 0 < w → La q (-Real.log w) = Real.log (1 - q + q * w) - Real.log w := by
    intro w hw
    rw [La, ← Real.log_div (hd hw).ne' hw.ne', Real.exp_neg, Real.exp_log hw]
    congr 1; field_simp; ring
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have key := crossing_log (q := q) (c := Real.log p - Real.log q) (s := -Real.log u)
    (s' := -Real.log u') (x := x) (m := m) h0 h1
    (by linarith [Real.log_lt_log h0 hqp]) (by linarith [Real.log_neg hp0 hp])
    (by linarith [Real.log_neg hu0 hu1]) hx0 (Nat.cast_nonneg m)
    (by
      have := Real.log_le_log (by positivity) hJ
      rw [Real.log_pow, Real.log_pow] at this
      push_cast at this; linarith)
    (by
      have := Real.log_le_log (mul_pos (pow_pos h0 _) (pow_pos (hd hu0) _)) H
      rw [Real.log_mul (pow_pos h0 _).ne' (pow_pos (hd hu0) _).ne',
        Real.log_mul (pow_pos hp0 _).ne' (pow_pos hu0 _).ne', Real.log_pow, Real.log_pow,
        Real.log_pow, Real.log_pow] at this
      rw [hLa hu0]
      push_cast at this; linarith)
  rw [hLa hu'0] at key
  rw [← Real.log_lt_log_iff (mul_pos (pow_pos h0 _) (pow_pos (hd hu'0) _)) (by positivity),
    Real.log_mul (pow_pos h0 _).ne' (pow_pos (hd hu'0) _).ne',
    Real.log_mul (pow_pos hp0 _).ne' (pow_pos hu'0 _).ne', Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow]
  push_cast
  linarith

end Herd
