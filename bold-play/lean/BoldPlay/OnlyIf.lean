import BoldPlay.Value
import Mathlib.Tactic.LinearCombination

/-!
# If the test fails, bold play is not optimal

The test number is `(1 - w) * V (p ^ k / r)`; it has to be at least `w * w ^ k`.
If it is smaller, one timid stake at a well chosen fortune, followed by bold play,
is better than bold play.
-/

namespace BoldPlay

variable {r a w p : ℝ} {V : ℝ → ℝ}

theorem ValueEq.low' (hv : ValueEq r p w V) (hp : 0 < p) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    V (p * x) = w * V x := by
  rw [hv.low (p * x) (by positivity) (by nlinarith), mul_div_cancel_left₀ _ hp.ne']

theorem ValueEq.high' (hv : ValueEq r p w V) (hr : 0 < r) (hp : 0 < p) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : p * (1 + r * x) < 1) : V (p * (1 + r * x)) = w + (1 - w) * V x := by
  have : p * 1 ≤ p * (1 + r * x) := mul_le_mul_of_nonneg_left (by nlinarith) hp.le
  rw [hv.high _ (by linarith) h1, mul_div_cancel_left₀ _ hp.ne', add_sub_cancel_left,
    mul_div_cancel_left₀ _ hr.ne']

theorem ValueEq.pow (hv : ValueEq r p w V) (hp : 0 < p) (hp1 : p < 1) (j : ℕ) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x < 1) : V (p ^ j * x) = w ^ j * V x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : p ^ (j + 1) * x = p * (p ^ j * x) := by ring
    have h2 : p ^ j * x < 1 := by
      have := pow_le_one₀ (n := j) hp.le hp1.le
      nlinarith
    rw [e, hv.low' hp (by positivity) h2, ih]
    ring

theorem ValueEq.at_p (hv : ValueEq r p w V) (hr : 0 < r) (hp : 0 < p) (hp1 : p < 1) : V p = w := by
  have := hv.high' hr hp (x := 0) le_rfl (by simpa using hp1)
  simpa [hv.zero] using this

/-- The test for `k` and the test for `k + n` say the same. -/
theorem ValueEq.shift (hv : ValueEq r p w V) (hr : 0 < r) (hp : 0 < p) (hp1 : p < 1) {k : ℕ}
    (hk : p ^ k < r) (n : ℕ) : V (p ^ (k + n) / r) = w ^ n * V (p ^ k / r) := by
  rw [← hv.pow hp hp1 n (by positivity) ((div_lt_one hr).2 hk)]
  congr 1
  ring

theorem test_shift (hv : ValueEq r p w V) (hr : 0 < r) (hp : 0 < p) (hp1 : p < 1) (hw : 0 < w)
    {k : ℕ} (hk : p ^ k < r) (n : ℕ) :
    w * w ^ (k + n) ≤ (1 - w) * V (p ^ (k + n) / r) ↔ w * w ^ k ≤ (1 - w) * V (p ^ k / r) := by
  have hn : 0 < w ^ n := by positivity
  have e1 : w * w ^ (k + n) = w ^ n * (w * w ^ k) := by ring
  have e2 : (1 - w) * (w ^ n * V (p ^ k / r)) = w ^ n * ((1 - w) * V (p ^ k / r)) := by ring
  rw [hv.shift hr hp hp1 hk n, e1, e2]
  exact ⟨fun h => le_of_mul_le_mul_left h hn, fun h => mul_le_mul_of_nonneg_left h hn.le⟩

theorem exists_pow_small (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, p ^ n < ε :=
  exists_pow_lt_of_lt_one hε hp1

theorem test_of_no_gain (hv : ValueEq r p w V) (hr : 0 < r) (hp : 0 < p) (hp1 : p < 1)
    (hw : 0 < w) (hw1 : w < 1)
    (hE : ∀ x y, 0 ≤ y → y ≤ x → p * (x + r * y) < 1 →
      w * V x + (1 - w) * V y ≤ V (p * (x + r * y)))
    {k : ℕ} (hk : p ^ k < r) : w * w ^ k ≤ (1 - w) * V (p ^ k / r) := by
  -- choose a large exponent `K = k + n`
  obtain ⟨n, hn⟩ := exists_pow_small hp1 (ε := (1 - p) / p) (div_pos (by linarith) hp)
  rw [← test_shift hv hr hp hp1 hw hk n]
  have hK0 : 0 < p ^ (k + n) := by positivity
  have hKr : p ^ (k + n) / r < 1 := by
    rw [div_lt_one hr, pow_add]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le hp1.le)).trans_lt hk
  have hKp : p * (1 + p ^ (k + n)) < 1 := by
    have h1 : p ^ (k + n) ≤ p ^ n := by
      rw [pow_add]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hp.le hp1.le)
    have h2 := h1.trans_lt hn
    rw [lt_div_iff₀ hp] at h2
    linarith
  generalize k + n = K at *
  have hS : 0 < 1 + p ^ K := by positivity
  -- choose `m`
  obtain ⟨m, hm⟩ := exists_pow_small hp1 (ε := (1 - p) / (p * r * (1 + p ^ K)))
    (div_pos (by linarith) (by positivity))
  rw [lt_div_iff₀ (by positivity)] at hm
  have hpm : 0 < p ^ m := by positivity
  have hxx : p * (1 + r * (p ^ m * (p * (1 + p ^ K)))) < 1 := by
    have : p ^ m * (p * r * (1 + p ^ K)) * p ≤ p ^ m * (p * r * (1 + p ^ K)) :=
      mul_le_of_le_one_right (by positivity) hp1.le
    nlinarith
  have hx1 : p * (1 + r * (p ^ m * p)) < 1 := by
    have : 0 ≤ p * (r * (p ^ m * p * p ^ K)) := by positivity
    nlinarith
  have hpp : p ^ m * p < 1 :=
    (mul_le_of_le_one_left hp.le (pow_le_one₀ hp.le hp1.le)).trans_lt hp1
  -- the values
  have v0 : V (p ^ m * p) = w ^ m * w := by rw [hv.pow hp hp1 m hp.le hp1, hv.at_p hr hp hp1]
  have v1 : V (p * (1 + r * (p ^ m * p))) = w + (1 - w) * (w ^ m * w) := by
    rw [hv.high' hr hp (by positivity) hx1, v0]
  have v2 : V (p ^ (m + 1 + K) * p) = w ^ (m + 1 + K) * w := by
    rw [hv.pow hp hp1 _ hp.le hp1, hv.at_p hr hp hp1]
  have v3 : V (p * (1 + p ^ K)) = w + (1 - w) * V (p ^ K / r) := by
    have e : p * (1 + p ^ K) = p * (1 + r * (p ^ K / r)) := by field_simp
    rw [e, hv.high' hr hp (by positivity) (by rwa [← e])]
  have e4 : p * (1 + r * (p ^ m * p)) + r * (p ^ (m + 1 + K) * p)
      = p * (1 + r * (p ^ m * (p * (1 + p ^ K)))) := by ring
  have v4 : V (p * (p * (1 + r * (p ^ m * p)) + r * (p ^ (m + 1 + K) * p)))
      = w * (w + (1 - w) * (w ^ m * (w + (1 - w) * V (p ^ K / r)))) := by
    rw [e4, hv.low' hp (by positivity) hxx, hv.high' hr hp (by positivity) hxx,
      hv.pow hp hp1 m (by positivity) hKp, v3]
  have key := hE (p * (1 + r * (p ^ m * p))) (p ^ (m + 1 + K) * p) (by positivity) (by
      have h1 : p ^ (m + 1 + K) ≤ 1 := pow_le_one₀ hp.le hp1.le
      have h2 : 0 ≤ r * (p ^ m * p) := by positivity
      nlinarith) (by
      rw [e4]
      have : 0 < p * (1 + r * (p ^ m * (p * (1 + p ^ K)))) := by positivity
      nlinarith)
  rw [v1, v2, v4] at key
  have hpos : 0 < w * ((1 - w) * w ^ m) := by
    have : 0 < 1 - w := by linarith
    positivity
  refine le_of_mul_le_mul_left ?_ hpos
  have e5 : w ^ (m + 1 + K) = w ^ m * w * w ^ K := by ring
  rw [e5] at key
  linarith

theorem no_gain_of_excessive (hr : 0 < r) (ha : 0 ≤ a) (H : Excessive r a w V) (x y : ℝ)
    (h0 : 0 ≤ y) (h1 : y ≤ x) (h2 : reach r a * (x + r * y) < 1) :
    w * V x + (1 - w) * V y ≤ V (reach r a * (x + r * y)) := by
  have hp := reach_pos hr ha
  have hm := reach_mul (a := a) hr
  have hA : (0 : ℝ) < 1 + a := by linarith
  have := H (reach r a * (x + r * y)) (reach r a * (x - y))
    (mul_nonneg hp.le (by linarith)) (mul_le_mul_of_nonneg_left (by nlinarith) hp.le) h2
  have e1 : afterWin r a (reach r a * (x + r * y)) (reach r a * (x - y)) = x := by
    rw [afterWin, div_eq_iff hA.ne', ← hm]; ring
  have e2 : afterLoss a (reach r a * (x + r * y)) (reach r a * (x - y)) = y := by
    rw [afterLoss, div_eq_iff hA.ne', ← hm]; ring
  rwa [e1, e2] at this

/-- **The "only if" half**, for every win chance `0 < w < 1`. -/
theorem test_of_optimal (hr : 0 < r) (ha : 0 ≤ a) (har : a < r) (hw : 0 < w) (hw1 : w < 1)
    {k : ℕ} (hk : reach r a ^ k < r) (H : BoldIsOptimal r a w) :
    w * w ^ k ≤ (1 - w) * boldV r a w (reach r a ^ k / r) := by
  have hv := valueEq hr ha har hw.le hw1.le
  exact test_of_no_gain hv hr (reach_pos hr ha) (reach_lt_one ha har) hw hw1
    (no_gain_of_excessive hr ha ((optimal_iff_excessive hr ha hw.le hw1.le).1 H)) hk

/-! ## The fair casino -/

theorem fair_value_le (hr : 0 < r) (ha : 0 ≤ a) (har : a < r) (hw : w * (1 + r) = 1) {g : ℝ}
    (h0 : 0 ≤ g) (h1 : g < 1) : boldV r a w g ≤ g / (1 + a) := by
  have hw0 : 0 < w := by by_contra h; nlinarith [not_lt.1 h]
  have hw1 : w ≤ 1 := by nlinarith
  have hA : (0 : ℝ) < 1 + a := by linarith
  have hp := reach_pos hr ha
  have hm := reach_mul (a := a) hr
  have hv := valueEq hr ha har hw0.le hw1
  have hpw : reach r a = (1 + a) * w := by
    rw [reach, div_eq_iff (by linarith)]; linear_combination -(1 + a) * hw
  have hid : ∀ x, 0 ≤ x → boldV r a w x ≤ x := by
    intro x hx
    refine ciSup_le fun n => chance_le_of_excessive (U := fun x => x) hr ha hw0.le hw1
      (fun _ h => h) (fun _ h => h) ?_ _ n [] hx
    intro f s hs hsf hf
    have e : w * afterWin r a f s + (1 - w) * afterLoss a f s = f / (1 + a) := by
      rw [afterWin, afterLoss]
      field_simp
      linear_combination s * hw
    show w * afterWin r a f s + (1 - w) * afterLoss a f s ≤ f
    rw [e, div_le_iff₀ hA]
    nlinarith
  rw [le_div_iff₀ hA]
  rcases lt_or_ge g (reach r a) with h | h
  · rw [hv.low g h0 h]
    have := hid (g / reach r a) (by positivity)
    rw [le_div_iff₀ hp] at this
    generalize boldV r a w (g / reach r a) = X at *
    rw [hpw] at this
    linarith
  · rw [hv.high g h h1]
    have h2 : 0 ≤ (g / reach r a - 1) / r :=
      div_nonneg (by rw [sub_nonneg, le_div_iff₀ hp]; linarith) hr.le
    have := hid _ h2
    rw [le_div_iff₀ hr, le_sub_iff_add_le, le_div_iff₀ hp] at this
    have hq : 1 - w = r * w := by linarith
    rw [hq]
    generalize boldV r a w ((g / reach r a - 1) / r) = X at *
    rw [hpw] at this
    linarith

theorem fair_large (hr1 : 1 < r) (ha : 0 < a) (har : a < r) (hw : w * (1 + r) = 1) :
    ¬ BoldIsOptimal r a w := by
  intro H
  have hr : 0 < r := by linarith
  have hw0 : 0 < w := by by_contra h; nlinarith [not_lt.1 h]
  have hw1 : w < 1 := by nlinarith
  have h1 := test_of_optimal hr ha.le har hw0 hw1 (k := 0) (by simpa using hr1) H
  have h2 := fair_value_le hr ha.le har hw (g := 1 / r) (by positivity)
    (by rwa [div_lt_one hr])
  have hq : 1 - w = r * w := by linarith
  rw [pow_zero, pow_zero, hq] at h1
  have hA : (0 : ℝ) < 1 + a := by linarith
  rw [le_div_iff₀ hA] at h2
  have h3 : r * (boldV r a w (1 / r) * (1 + a)) ≤ r * (1 / r) :=
    mul_le_mul_of_nonneg_left h2 hr.le
  rw [mul_one_div_cancel hr.ne'] at h3
  nlinarith [mul_le_mul_of_nonneg_right h1 hA.le, mul_le_mul_of_nonneg_left h3 hw0.le]

theorem fair_small_only_if (hr : 0 < r) (hr1 : r < 1) (ha : 0 < a) (har : a < r)
    (hw : w * (1 + r) = 1) (H : BoldIsOptimal r a w) : r * (1 + r) ≤ 1 + a := by
  by_contra hcon
  rw [not_le] at hcon
  have hw0 : 0 < w := by by_contra h; nlinarith [not_lt.1 h]
  have hw1 : w < 1 := by nlinarith
  have hp := reach_pos hr ha.le
  have hv := valueEq hr ha.le har hw0.le hw1.le
  have hpr : reach r a < r := by rw [reach, div_lt_iff₀ (by linarith)]; exact hcon
  have h1 := test_of_optimal hr ha.le har hw0 hw1 (k := 1) (by simpa using hpr) H
  rw [pow_one, pow_one] at h1
  have h3 : reach r a ≤ reach r a / r := by
    rw [le_div_iff₀ hr]; nlinarith
  have h4 : reach r a / r < 1 := by rwa [div_lt_one hr]
  have e : (reach r a / r / reach r a - 1) / r = (1 - r) / r ^ 2 := by
    field_simp
  rw [hv.high _ h3 h4, e] at h1
  have h5 := fair_value_le hr ha.le har hw (g := (1 - r) / r ^ 2)
    (div_nonneg (by linarith) (by positivity)) (by rw [div_lt_one (by positivity)]; nlinarith)
  have hA : (0 : ℝ) < 1 + a := by linarith
  have hq : 1 - w = r * w := by linarith
  rw [hq] at h1
  rw [le_div_iff₀ hA, le_div_iff₀ (by positivity)] at h5
  -- divide by `w ^ 2`
  have h6 : 1 ≤ r + r ^ 2 * boldV r a w ((1 - r) / r ^ 2) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < w * w)
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h6 hA.le]

end BoldPlay
