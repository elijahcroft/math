import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.ModEq

/-!
# The arithmetic part (Steps 1 to 5 of PROOF.md)

Everything here is about natural numbers only. The geometry is in `Geometry.lean`.
-/

namespace SimplexMissing

/-- Step 1: `r5 = r4 + S` and `r4 = (y+1) S`, where `S = 1 + r1 + r2 + r3`. -/
theorem step1 {y S r4 r5 : ℕ} (h45 : ¬ r4 ∣ r5)
    (C5 : S + r4 = r5) (C4 : S + y * (r5 % r4) = r4) :
    r4 = (y + 1) * S ∧ r5 = (y + 2) * S := by
  have hle : S ≤ r4 := by omega
  have hne : S ≠ r4 := by
    rintro rfl
    exact h45 ⟨2, by omega⟩
  have hmod : r5 % r4 = S := by
    rw [← C5, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at C4
  constructor
  · linarith
  · linarith

/-- Step 2: `r3 = (y+1)(y+2) u`, where `u = 1 + r1 + r2`. -/
theorem step2 {y u k r4 r5 : ℕ} (hy : 0 < y)
    (h34 : ¬ k ∣ r4) (h35 : ¬ k ∣ r5)
    (h4 : r4 = (y + 1) * (u + k)) (h5 : r5 = (y + 2) * (u + k))
    (C3 : u + r4 % k + y * (r5 % k) = k) :
    k = (y + 1) * (y + 2) * u := by
  have hA0 : r4 % k ≠ 0 := fun h => h34 (Nat.dvd_of_mod_eq_zero h)
  have hB0 : r5 % k ≠ 0 := fun h => h35 (Nat.dvd_of_mod_eq_zero h)
  have hyB : 0 < y * (r5 % k) := Nat.mul_pos hy (Nat.pos_of_ne_zero hB0)
  have hA : r4 % k = ((y + 1) * u) % k := by
    rw [h4, mul_add, Nat.add_mul_mod_self_right]
  have hB : r5 % k = r4 % k + u := by
    have e : r5 = r4 + u + k := by rw [h4, h5]; ring
    have hlt : r4 % k + u < k := by omega
    rw [e, Nat.add_mod_right, Nat.add_mod, Nat.mod_eq_of_lt (show u < k by omega),
      Nat.mod_eq_of_lt hlt]
  have hk : k = (y + 1) * (r4 % k + u) := by
    rw [hB] at C3
    linarith
  have hlt : (y + 1) * u < k := by
    have : 0 < (y + 1) * (r4 % k) := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hA0)
    rw [mul_add] at hk
    omega
  rw [hA, Nat.mod_eq_of_lt hlt] at hk
  rw [hk]
  ring

/-- Step 3, first half: `r1 = (y+1) g` with `g = 1 + (r2 mod r1)`. -/
theorem step3a {y u r1 r2 r3 r4 r5 : ℕ} (h1 : 0 < r1)
    (hu : u = 1 + r1 + r2) (h13 : r1 ∣ r3) (h14 : r1 ∣ r4) (h15 : ¬ r1 ∣ r5)
    (h4 : r4 = (y + 1) * (u + r3)) (h5 : r5 = (y + 2) * (u + r3))
    (C1 : 1 + r2 % r1 + y * (r5 % r1) = r1) :
    r1 = (y + 1) * (1 + r2 % r1) := by
  -- modulo `r1`, `r5` is `1 + r2`
  have e : r5 + (y + 1) * r3 = 1 + r2 + r1 + r4 + (y + 2) * r3 := by
    have : (y + 1) * u + (y + 1) * r3 = r4 := by rw [h4]; ring
    have h5' : r5 = (y + 1) * u + u + (y + 2) * r3 := by rw [h5]; ring
    linarith
  have hm : r5 ≡ 1 + r2 [MOD r1] := by
    have z3 : ∀ m, m * r3 ≡ 0 [MOD r1] := fun m =>
      (Nat.modEq_zero_iff_dvd).2 (Dvd.dvd.mul_left h13 m)
    have z4 : r4 ≡ 0 [MOD r1] := (Nat.modEq_zero_iff_dvd).2 h14
    have z1 : r1 ≡ 0 [MOD r1] := (Nat.modEq_zero_iff_dvd).2 dvd_rfl
    calc r5 ≡ r5 + (y + 1) * r3 [MOD r1] := ((Nat.ModEq.refl r5).add (z3 (y + 1))).symm
      _ = 1 + r2 + r1 + r4 + (y + 2) * r3 := e
      _ ≡ 1 + r2 + 0 + 0 + 0 [MOD r1] :=
          (((Nat.ModEq.refl (1 + r2)).add z1).add z4).add (z3 (y + 2))
  have hlt : r2 % r1 < r1 := Nat.mod_lt _ h1
  have hm' : r5 ≡ 1 + r2 % r1 [MOD r1] :=
    hm.trans ((Nat.ModEq.refl 1).add (Nat.mod_modEq r2 r1).symm)
  have hne : 1 + r2 % r1 ≠ r1 := by
    intro h
    rw [h] at hm'
    exact h15 ((Nat.modEq_zero_iff_dvd).1 (hm'.trans ((Nat.modEq_zero_iff_dvd).2 dvd_rfl)))
  have h5m : r5 % r1 = 1 + r2 % r1 := by
    have := hm'
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [h5m] at C1
  linarith

/-- Step 3, second half: `(y+2)(1+r1) = j r2` with `1 ≤ j ≤ y+1`. -/
theorem step3b {y u r1 r2 r3 r4 r5 : ℕ} (h12 : r1 < r2)
    (hu : u = 1 + r1 + r2) (h23 : r2 ∣ r3) (h24 : ¬ r2 ∣ r4) (h25 : r2 ∣ r5)
    (h4 : r4 = (y + 1) * (u + r3)) (h5 : r5 = (y + 2) * (u + r3)) :
    ∃ j, 1 ≤ j ∧ j ≤ y + 1 ∧ (y + 2) * (1 + r1) = j * r2 := by
  have hd : r2 ∣ (y + 2) * u := by
    have : r2 ∣ (y + 2) * u + (y + 2) * r3 := by rw [← mul_add, ← h5]; exact h25
    exact (Nat.dvd_add_left (Dvd.dvd.mul_left h23 _)).1 this
  have hd' : r2 ∣ (y + 2) * (1 + r1) := by
    have e : (y + 2) * u = (y + 2) * (1 + r1) + (y + 2) * r2 := by rw [hu]; ring
    rw [e] at hd
    exact (Nat.dvd_add_left (Dvd.dvd.mul_left dvd_rfl _)).1 hd
  obtain ⟨j, hj⟩ := hd'
  have hne : r2 ≠ 1 + r1 := by
    intro h
    apply h24
    have : u = r2 * 2 := by omega
    rw [h4, mul_add]
    exact Nat.dvd_add (Dvd.dvd.mul_left ⟨2, this⟩ _) (Dvd.dvd.mul_left h23 _)
  have hlt : 1 + r1 < r2 := by omega
  refine ⟨j, ?_, ?_, by rw [hj, mul_comm]⟩
  · rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      have : 0 < (y + 2) * (1 + r1) := by positivity
      omega
    · exact h
  · by_contra hcon
    have h1 : r2 * (y + 2) ≤ r2 * j := Nat.mul_le_mul_left _ (by omega)
    have h2 : (y + 2) * (1 + r1) < (y + 2) * r2 := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    rw [hj, mul_comm (y + 2) r2] at h2
    omega

/-- The "box point" condition in terms of the numbers `c_i = N / r_i`:
every point of height `h ≥ 2` has a strictly smaller nonzero point below it. -/
def BoxCond (y N c1 c2 c3 c4 c5 : ℕ) : Prop :=
  ∀ b h, b < N → 2 ≤ h → b = h + (b / c1 + b / c2 + b / c3 + b / c4 + y * (b / c5)) →
    ∃ b', 0 < b' ∧ b' < b ∧ b' % c1 ≤ b % c1 ∧ b' % c2 ≤ b % c2 ∧ b' % c3 ≤ b % c3 ∧
      b' % c4 ≤ b % c4 ∧ b' % c5 ≤ b % c5

/-- Step 4: the box point `c2 + j` forces `j = 1` or `j = y + 1`.
Here `c2 = (y+1)(M+1)t` with `t = y+2+j` and `M = (y+1)(y+2)`. -/
theorem step4 {y N c1 c2 j : ℕ} (hj1 : 1 ≤ j) (hjy : j ≤ y + 1)
    (hc2 : c2 = (y + 1) * ((y + 1) * (y + 2) + 1) * (y + 2 + j))
    (hc1 : c2 + ((y + 1) * (y + 2) + 1) ≤ c1) (hN : c2 + j < N)
    (box : BoxCond y N c1 c2 ((y + 1) * (y + 2) + 1) (y + 2) (y + 1)) :
    j = 1 ∨ j = y + 1 := by
  by_contra hcon
  have hj2 : 2 ≤ j := by omega
  have hjy' : j ≤ y := by omega
  have hbig : y + 2 ≤ (y + 1) * (y + 2) := Nat.le_mul_of_pos_left _ (by omega)
  have hc2j : j < c2 := by
    have h1 : 1 ≤ (y + 1) * ((y + 1) * (y + 2) + 1) := Nat.mul_pos (by omega) (by omega)
    have : 1 * (y + 2 + j) ≤ c2 := by rw [hc2]; exact Nat.mul_le_mul_right _ h1
    omega
  -- the five quotients
  have q1 : (c2 + j) / c1 = 0 := Nat.div_eq_of_lt (by omega)
  have q2 : (c2 + j) / c2 = 1 := by
    rw [Nat.add_div_left _ (by omega), Nat.div_eq_of_lt hc2j]
  have q3 : (c2 + j) / ((y + 1) * (y + 2) + 1) = (y + 1) * (y + 2 + j) := by
    have e : c2 + j = j + ((y + 1) * (y + 2) + 1) * ((y + 1) * (y + 2 + j)) := by rw [hc2]; ring
    rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  -- `c2 + j` is a multiple of `y + 2`
  have e4 : c2 + j = (y + 2) * ((y + 1) * (y + 2 + j) * (y + 1) + (y + 1 + j)) := by rw [hc2]; ring
  have q4 : (c2 + j) / (y + 2) = (y + 1) * (y + 2 + j) * (y + 1) + (y + 1 + j) := by
    rw [e4, Nat.mul_div_cancel_left _ (by omega)]
  have q5 : (c2 + j) / (y + 1) = ((y + 1) * (y + 2) + 1) * (y + 2 + j) := by
    have e : c2 + j = j + (y + 1) * (((y + 1) * (y + 2) + 1) * (y + 2 + j)) := by rw [hc2]; ring
    rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  obtain ⟨b', hpos, hlt, -, h2, -, h4, -⟩ := box (c2 + j) j hN hj2 (by
    rw [q1, q2, q3, q4, q5, hc2]; ring)
  have m2 : (c2 + j) % c2 = j := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hc2j]
  have m4 : (c2 + j) % (y + 2) = 0 := by rw [e4, Nat.mul_mod_right]
  rw [m2] at h2
  rw [m4] at h4
  have hdvd : (y + 2) ∣ b' := Nat.dvd_of_mod_eq_zero (by omega)
  by_cases hsmall : b' < c2
  · rw [Nat.mod_eq_of_lt hsmall] at h2
    have := Nat.le_of_dvd hpos hdvd
    omega
  · -- then the difference `c2 + j - b'` is a positive multiple of `y + 2` that is at most `j`
    have hdvd' : (y + 2) ∣ (c2 + j) - b' := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero m4) hdvd
    have := Nat.le_of_dvd (by omega) hdvd'
    omega

/-- End of Step 4: `r1 = (y+1)(y+3)` and `r2 = (y+2)^3`. -/
theorem step4b {y r1 r2 j : ℕ} (hy : 0 < y)
    (hr1 : r1 = (y + 1) * (1 + r2 % r1)) (hj : (y + 2) * (1 + r1) = j * r2)
    (hjj : j = 1 ∨ j = y + 1) :
    r1 = (y + 1) * (y + 3) ∧ r2 = (y + 2) ^ 3 := by
  have hj1 : j = 1 := by
    rcases hjj with h | h
    · exact h
    · exfalso
      subst h
      -- `y + 1` divides `(y+2)(1+r1) = (y+1)(1+r1) + 1 + r1` and `r1`, hence `1`
      have d1 : (y + 1) ∣ r1 := ⟨_, hr1⟩
      have d2 : (y + 1) ∣ (y + 1) * (1 + r1) + (r1 + 1) := by
        have : (y + 1) * (1 + r1) + (r1 + 1) = (y + 1) * r2 := by rw [← hj]; ring
        rw [this]; exact dvd_mul_right _ _
      have d3 : (y + 1) ∣ r1 + 1 := (Nat.dvd_add_right (dvd_mul_right _ _)).1 d2
      have d4 : (y + 1) ∣ 1 := (Nat.dvd_add_right d1).1 d3
      have := Nat.le_of_dvd one_pos d4
      omega
  subst hj1
  have hr2 : r2 = (y + 2) + r1 * (y + 2) := by rw [one_mul] at hj; rw [← hj]; ring
  have hmod : r2 % r1 = (y + 2) % r1 := by
    conv_lhs => rw [hr2]
    rw [Nat.add_mul_mod_self_left]
  rw [hmod] at hr1
  have key : (y + 2) % r1 = y + 2 := by
    by_cases hlt : y + 2 < r1
    · exact Nat.mod_eq_of_lt hlt
    · exfalso
      -- `r1` is a multiple of `y + 1` that is at most `y + 2 < 2 (y + 1)`, so `r1 = y + 1`
      rcases Nat.eq_zero_or_pos ((y + 2) % r1) with h0 | h0
      · rw [h0] at hr1
        have h1' : r1 = y + 1 := by simpa using hr1
        rw [h1', show y + 2 = 1 + (y + 1) by ring, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h0
        omega
      · have : (y + 1) * 2 ≤ r1 := by
          rw [hr1]; exact Nat.mul_le_mul_left _ (by omega)
        omega
  rw [key] at hr1
  have h1' : r1 = (y + 1) * (y + 3) := by rw [hr1]; ring
  refine ⟨h1', ?_⟩
  rw [hr2, h1']
  ring

/-- Step 5: the one remaining candidate has a height-two box point with nothing below it.
Here `w = v + 4` (so `y = v + 2`), `w^2 - 1 = (v+3)(v+5)`, `P = w^2 - w + 1 = v^2 + 7 v + 13`, and
the point is `(w^2 - 1)(2 w^2 - w + 2) P + 2`. -/
theorem step5 {v W P K N : ℕ} (hW : W = (v + 3) * (v + 5)) (hP : P = v ^ 2 + 7 * v + 13)
    (hK : K = (v + 4) ^ 3) (hN : N = K * (W * P))
    (box : BoxCond (v + 2) N (K * P) (W * P) P (v + 4) (v + 3)) : False := by
  have hP2 : 2 < P := by rw [hP]; omega
  have hW0 : 0 < W := by rw [hW]; positivity
  have hK0 : 0 < K := by rw [hK]; positivity
  have hWP : 0 < W * P := Nat.mul_pos hW0 (by omega)
  have hWP2 : P ≤ W * P := Nat.le_mul_of_pos_left _ hW0
  have hKbig : (v + 4) ≤ K := by rw [hK]; exact Nat.le_self_pow (by omega) _
  -- the multiplier `m0 = 2 w^2 - w + 2`
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = 2 * v ^ 2 + 15 * v + 30 := ⟨_, rfl⟩
  have hm0K : m0 < K := by rw [hm0, hK]; nlinarith [Nat.zero_le v, Nat.zero_le (v ^ 2), Nat.zero_le (v ^ 3)]
  have crt0 : W * m0 = K * (2 * v + 7) + (v + 2) := by rw [hW, hm0, hK]; ring
  obtain ⟨b, hb⟩ : ∃ b, b = W * P * m0 + 2 := ⟨_, rfl⟩
  have hb1 : b = K * P * (2 * v + 7) + ((v + 2) * P + 2) := by
    calc b = (W * m0) * P + 2 := by rw [hb]; ring
      _ = _ := by rw [crt0]; ring
  have hrem : (v + 2) * P + 2 < K * P := by
    have h1 : (v + 2) * P + 2 < (v + 3) * P := by
      have : (v + 3) * P = (v + 2) * P + P := by ring
      omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (by omega))
  have hb4 : b = (v + 4) * ((v + 4) ^ 2 * (2 * v + 7) * P + (v ^ 2 + 5 * v + 7)) := by
    rw [hb1, hK, hP]; ring
  have hbN : b < N := by
    have h1 : W * P * (m0 + 1) ≤ W * P * K := Nat.mul_le_mul_left _ hm0K
    have h2 : N = W * P * K := by rw [hN]; ring
    rw [mul_add, mul_one] at h1
    omega
  -- the five quotients
  have q1 : b / (K * P) = 2 * v + 7 := by
    rw [hb1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, add_zero]
  have q2 : b / (W * P) = m0 := by
    rw [hb, Nat.mul_add_div hWP, Nat.div_eq_of_lt (by omega), add_zero]
  have q3 : b / P = W * m0 := by
    rw [show b = P * (W * m0) + 2 by rw [hb]; ring, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), add_zero]
  have q4 : b / (v + 4) = (v + 4) ^ 2 * (2 * v + 7) * P + (v ^ 2 + 5 * v + 7) := by
    rw [hb4, Nat.mul_div_cancel_left _ (by omega)]
  have q5 : b / (v + 3) = (v + 5) * m0 * P := by
    rw [show b = (v + 3) * ((v + 5) * m0 * P) + 2 by rw [hb, hW]; ring,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  obtain ⟨b', hpos, hlt, h1, h2, -, h4, -⟩ := box b 2 hbN le_rfl (by
    rw [q1, q2, q3, q4, q5, hb, hW, hm0, hP]; ring)
  rw [hb1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem] at h1
  rw [show b % (W * P) = 2 by rw [hb, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]] at h2
  rw [show b % (v + 4) = 0 by rw [hb4, Nat.mul_mod_right]] at h4
  -- write `b' = W P m + s` and `b' = K P l + (α P + s)`
  obtain ⟨m, hm⟩ : ∃ m, m = b' / (W * P) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = b' % (W * P) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = b' / (K * P) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = b' % (K * P) := ⟨_, rfl⟩
  have e1 : W * P * m + s = b' := by rw [hm, hs]; exact Nat.div_add_mod _ _
  have e2 : K * P * l + z = b' := by rw [hl, hz]; exact Nat.div_add_mod _ _
  rw [← hs] at h2
  rw [← hz] at h1
  have hsP : b' % P = s := by
    rw [← e1, show W * P * m + s = P * (W * m) + s by ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]
  have hzP : z % P = s := by
    rw [← hsP, ← e2, show K * P * l + z = P * (K * l) + z by ring, Nat.mul_add_mod]
  obtain ⟨α, hα⟩ : ∃ α, α = z / P := ⟨_, rfl⟩
  have e3 : P * α + s = z := by rw [hα, ← hzP]; exact Nat.div_add_mod _ _
  have hαle : α ≤ v + 2 := by
    by_contra hcon
    have : P * (v + 3) ≤ P * α := Nat.mul_le_mul_left _ (by omega)
    have e : P * (v + 3) = (v + 2) * P + P := by ring
    omega
  have crt : W * m = K * l + α := by
    have : P * (W * m) = P * (K * l + α) := by
      have a1 : P * (W * m) + s = b' := by rw [← e1]; ring
      have a2 : P * (K * l + α) + s = b' := by rw [← e2, ← e3]; ring
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  -- `v + 4` divides `α + s`
  have hdvd : (v + 4) ∣ α + s := by
    have d0 : (v + 4) ∣ b' := Nat.dvd_of_mod_eq_zero (by omega)
    have e : b' = (v + 4) * ((v + 4) ^ 2 * P * l + (v + 3) * α) + (α + s) := by
      rw [← e2, ← e3, hK]
      have : P * α = (v + 4) * ((v + 3) * α) + α := by rw [hP]; ring
      rw [this]; ring
    rw [e] at d0
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).1 d0
  have hmK : m < K := by
    by_contra hcon
    have : W * P * K ≤ W * P * m := Nat.mul_le_mul_left _ (by omega)
    have h2 : N = W * P * K := by rw [hN]; ring
    omega
  have hcop : Nat.Coprime K W := by
    rw [hK]
    apply Nat.Coprime.pow_left
    have e : W + 1 = (v + 4) * (v + 4) := by rw [hW]; ring
    have : Nat.gcd (v + 4) W ∣ 1 :=
      (Nat.dvd_add_right (Nat.gcd_dvd_right (v + 4) W)).1
        (e ▸ Dvd.dvd.mul_left (Nat.gcd_dvd_left (v + 4) W) (v + 4))
    exact Nat.dvd_one.1 this
  rcases Nat.eq_zero_or_pos (α + s) with h0 | h0
  · -- `b' = 0`
    have ha : α = 0 := by omega
    have hs0 : s = 0 := by omega
    rw [ha, add_zero] at crt
    have : K ∣ m := hcop.dvd_of_dvd_mul_left ⟨l, crt⟩
    have hm00 : m = 0 := Nat.eq_zero_of_dvd_of_lt this hmK
    rw [hm00, hs0] at e1
    omega
  · -- `b' = b`
    have hge := Nat.le_of_dvd h0 hdvd
    have ha : α = v + 2 := by omega
    have hs2 : s = 2 := by omega
    rw [ha] at crt
    have hmod : W * m ≡ W * m0 [MOD K] := by
      rw [crt, crt0]
      unfold Nat.ModEq
      rw [Nat.mul_add_mod, Nat.mul_add_mod]
    have : m ≡ m0 [MOD K] := Nat.ModEq.cancel_left_of_coprime hcop hmod
    have hmm : m = m0 := Nat.ModEq.eq_of_lt_of_lt this hmK hm0K
    rw [hmm, hs2, ← hb] at e1
    omega

/-- Steps 1 to 5 together. The hypotheses `C1`, `C3`, `C4`, `C5` are Corollary 1 of the paper at
`r1`, `r3`, `r4`, `r5`; `box` is the box-point consequence of IDP. -/
theorem arithmetic_core {y r1 r2 r3 r4 r5 N : ℕ} (hy : 2 ≤ y)
    (h1 : 0 < r1) (h12 : r1 < r2) (h23' : r2 < r3) (h34' : r3 < r4) (h45' : r4 < r5)
    (d13 : r1 ∣ r3) (d14 : r1 ∣ r4) (d23 : r2 ∣ r3) (d25 : r2 ∣ r5)
    (n15 : ¬ r1 ∣ r5) (n24 : ¬ r2 ∣ r4)
    (n34 : ¬ r3 ∣ r4) (n35 : ¬ r3 ∣ r5) (n45 : ¬ r4 ∣ r5)
    (hN : N = 1 + (r1 + r2 + r3 + r4 + y * r5))
    (C : ∀ s, s = r1 ∨ s = r3 ∨ s = r4 ∨ s = r5 →
      1 + (r1 % s + r2 % s + r3 % s + r4 % s + y * (r5 % s)) = s)
    (box : ∀ c1 c2 c3 c4 c5, N = r1 * c1 → N = r2 * c2 → N = r3 * c3 → N = r4 * c4 →
      N = r5 * c5 → BoxCond y N c1 c2 c3 c4 c5) : False := by
  have C5 := C r5 (by simp)
  have C4 := C r4 (by simp)
  have C3 := C r3 (by simp)
  have C1 := C r1 (by simp)
  obtain ⟨u, hu⟩ : ∃ u, u = 1 + r1 + r2 := ⟨_, rfl⟩
  -- Step 1
  rw [Nat.mod_self, Nat.mod_eq_of_lt h45', Nat.mod_eq_of_lt (show r3 < r5 by omega),
    Nat.mod_eq_of_lt (show r2 < r5 by omega), Nat.mod_eq_of_lt (show r1 < r5 by omega)] at C5
  rw [Nat.mod_self, Nat.mod_eq_of_lt h34', Nat.mod_eq_of_lt (show r2 < r4 by omega),
    Nat.mod_eq_of_lt (show r1 < r4 by omega)] at C4
  obtain ⟨h4, h5⟩ := step1 (y := y) (S := u + r3) (r4 := r4) (r5 := r5) n45 (by omega) (by omega)
  -- Step 2
  rw [Nat.mod_self, Nat.mod_eq_of_lt h23', Nat.mod_eq_of_lt (show r1 < r3 by omega)] at C3
  have h3 := step2 (y := y) (u := u) (k := r3) (by omega) n34 n35 h4 h5 (by omega)
  -- Step 3
  rw [Nat.mod_self, Nat.mod_eq_zero_of_dvd d13, Nat.mod_eq_zero_of_dvd d14] at C1
  have hr1 := step3a h1 hu d13 d14 n15 h4 h5 (by omega)
  obtain ⟨j, hj1, hjy, hj⟩ := step3b h12 hu d23 n24 d25 h4 h5
  -- the numbers `c_i = N / r_i`
  obtain ⟨M, hM⟩ : ∃ M, M = (y + 1) * (y + 2) := ⟨_, rfl⟩
  have hNu : N = M * (M + 1) * u := by
    have e5 : r5 = 1 + r1 + r2 + r3 + r4 := by omega
    have : N = (y + 1) * r5 := by rw [hN]; linarith
    rw [this, h5, h3, hM]; ring
  have hN3 : N = r3 * (M + 1) := by rw [hNu, h3, hM]; ring
  have hN4 : N = r4 * (y + 2) := by rw [hNu, h4, h3, hM]; ring
  have hN5 : N = r5 * (y + 1) := by rw [hNu, h5, h3, hM]; ring
  have hN2 : N = r2 * ((y + 1) * (M + 1) * (y + 2 + j)) := by
    have hut : (y + 2) * u = (y + 2 + j) * r2 := by
      calc (y + 2) * u = (y + 2) * (1 + r1) + (y + 2) * r2 := by rw [hu]; ring
        _ = _ := by rw [hj]; ring
    calc N = (y + 1) * (M + 1) * ((y + 2) * u) := by rw [hNu, hM]; ring
      _ = _ := by rw [hut]; ring
  obtain ⟨e1, he1⟩ := d13
  have hN1 : N = r1 * (e1 * (M + 1)) := by rw [hN3, he1]; ring
  have hr2 : 0 < r2 := by omega
  -- Step 4
  have hjj : j = 1 ∨ j = y + 1 := by
    obtain ⟨e2, he2⟩ := d23
    have hc2 : (y + 1) * (M + 1) * (y + 2 + j) = e2 * (M + 1) := by
      apply Nat.eq_of_mul_eq_mul_left hr2
      rw [← hN2, hN3, he2]; ring
    have he : e2 < e1 := by
      by_contra hcon
      have a1 : r1 * e1 ≤ r1 * e2 := Nat.mul_le_mul_left _ (by omega)
      have a2 : r1 * e2 < r2 * e2 := by
        apply Nat.mul_lt_mul_of_pos_right h12
        rcases Nat.eq_zero_or_pos e2 with h | h
        · subst h; omega
        · exact h
      omega
    have hB := box _ _ _ _ _ hN1 hN2 hN3 hN4 hN5
    subst hM
    refine step4 (N := N) hj1 hjy rfl ?_ ?_ hB
    · rw [hc2]
      calc e2 * ((y + 1) * (y + 2) + 1) + ((y + 1) * (y + 2) + 1)
          = (e2 + 1) * ((y + 1) * (y + 2) + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ he
    · -- `c2 + j < 2 c2 ≤ r2 c2 = N`
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = (y + 1) * ((y + 1) * (y + 2) + 1) := ⟨_, rfl⟩
      rw [← hZ] at hN2 ⊢
      have hZ0 : 0 < Z := by rw [hZ]; exact Nat.mul_pos (by omega) (by omega)
      have a1 : 1 * (y + 2 + j) ≤ Z * (y + 2 + j) := Nat.mul_le_mul_right _ hZ0
      have a2 : 2 * (Z * (y + 2 + j)) ≤ r2 * (Z * (y + 2 + j)) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  obtain ⟨f1, f2⟩ := step4b (by omega) hr1 hj hjj
  -- Step 5
  obtain ⟨v, rfl⟩ : ∃ v, y = v + 2 := ⟨y - 2, by omega⟩
  obtain ⟨W, hW⟩ : ∃ W, W = (v + 3) * (v + 5) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = v ^ 2 + 7 * v + 13 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = (v + 4) ^ 3 := ⟨_, rfl⟩
  have hr1W : r1 = W := by rw [f1, hW]
  have hr2K : r2 = K := by rw [f2, hK]
  have hMP : M + 1 = P := by rw [hM, hP]; ring
  have hfin : N = K * (W * P) := by
    rw [hNu, hMP, hu, f1, f2, hM, hK, hW]; ring
  refine step5 (N := N) hW hP hK hfin (box _ _ _ _ _ ?_ ?_ ?_ hN4 hN5)
  · rw [hr1W, hfin]; ring
  · rw [hr2K, hfin]
  · rw [← hMP]; exact hN3

end SimplexMissing
