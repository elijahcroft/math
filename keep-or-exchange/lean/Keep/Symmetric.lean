import Keep.Game

/-!
# Equal thresholds: the equation for `a`, its only root, and the value `1/n`

There are `N + 1` players.
-/

namespace Keep

open Finset Filter Topology

/-- `q^(N+1) - p^(N+1)` is between `(N+1) p^N (q-p)` and `(N+1) q^N (q-p)`. -/
lemma pow_between {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) : ∀ N : ℕ,
    ((N : ℝ) + 1) * p ^ N * (q - p) ≤ q ^ (N + 1) - p ^ (N + 1) ∧
      q ^ (N + 1) - p ^ (N + 1) ≤ ((N : ℝ) + 1) * q ^ N * (q - p)
  | 0 => by simp
  | N + 1 => by
      obtain ⟨h1, h2⟩ := pow_between hp hpq N
      have hq := hp.trans hpq
      have e : q ^ (N + 1 + 1) - p ^ (N + 1 + 1)
          = q * (q ^ (N + 1) - p ^ (N + 1)) + p ^ (N + 1) * (q - p) := by ring
      have hpw : p ^ (N + 1) ≤ q ^ (N + 1) := pow_le_pow_left₀ hp hpq _
      have hd : 0 ≤ q - p := by linarith
      have a1 := mul_le_mul_of_nonneg_left h2 hq
      have a2 := mul_le_mul_of_nonneg_left h1 hp
      have a3 : p * (q ^ (N + 1) - p ^ (N + 1)) ≤ q * (q ^ (N + 1) - p ^ (N + 1)) :=
        mul_le_mul_of_nonneg_right hpq (by linarith)
      have a4 := mul_le_mul_of_nonneg_right hpw hd
      rw [e]
      push_cast
      constructor
      · have : ((N : ℝ) + 1 + 1) * p ^ (N + 1) * (q - p)
            = p * (((N : ℝ) + 1) * p ^ N * (q - p)) + p ^ (N + 1) * (q - p) := by ring
        linarith
      · have : ((N : ℝ) + 1 + 1) * q ^ (N + 1) * (q - p)
            = q * (((N : ℝ) + 1) * q ^ N * (q - p)) + q ^ (N + 1) * (q - p) := by ring
        linarith

/-- primitive of `F a ^ N` below `a` -/
noncomputable def A (a : ℝ) (N : ℕ) (x : ℝ) : ℝ := a ^ N * min x a ^ (N + 1) / ((N : ℝ) + 1)

/-- primitive of `F a ^ N` above `a` -/
noncomputable def C (a : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (((1 + a) * max x a - a) ^ (N + 1) - (a ^ 2) ^ (N + 1)) / (((N : ℝ) + 1) * (1 + a))

variable {a : ℝ}

lemma A_step (h0 : 0 ≤ a) (N : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ a) :
    F a x ^ N * (y - x) ≤ A a N y - A a N x ∧ A a N y - A a N x ≤ F a y ^ N * (y - x) := by
  obtain ⟨h1, h2⟩ := pow_between hx hxy N
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have c : 0 ≤ a ^ N / ((N : ℝ) + 1) := by positivity
  unfold A
  rw [F_low (hxy.trans hy), F_low hy, min_eq_left hy, min_eq_left (hxy.trans hy)]
  have e : a ^ N * y ^ (N + 1) / ((N : ℝ) + 1) - a ^ N * x ^ (N + 1) / ((N : ℝ) + 1)
      = a ^ N / ((N : ℝ) + 1) * (y ^ (N + 1) - x ^ (N + 1)) := by ring
  have e1 : ∀ z : ℝ, (a * z) ^ N * (y - x)
      = a ^ N / ((N : ℝ) + 1) * (((N : ℝ) + 1) * z ^ N * (y - x)) := fun z => by
    rw [mul_pow]; field_simp
  rw [e, e1, e1]
  exact ⟨mul_le_mul_of_nonneg_left h1 c, mul_le_mul_of_nonneg_left h2 c⟩

lemma C_step (h0 : 0 ≤ a) (N : ℕ) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) :
    F a x ^ N * (y - x) ≤ C a N y - C a N x ∧ C a N y - C a N x ≤ F a y ^ N * (y - x) := by
  have e0 : ∀ z, a ≤ z → F a z = (1 + a) * z - a := fun z hz => by rw [F_high hz]; ring
  have ha : 0 < 1 + a := by linarith
  have p0 : 0 ≤ (1 + a) * x - a := by rw [← e0 x hx]; exact F_nonneg h0 (h0.trans hx)
  have pq : (1 + a) * x - a ≤ (1 + a) * y - a := by nlinarith
  obtain ⟨h1, h2⟩ := pow_between p0 pq N
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have c : 0 ≤ 1 / (((N : ℝ) + 1) * (1 + a)) := by positivity
  unfold C
  rw [e0 x hx, e0 y (hx.trans hxy), max_eq_left hx, max_eq_left (hx.trans hxy)]
  have e : (((1 + a) * y - a) ^ (N + 1) - (a ^ 2) ^ (N + 1)) / (((N : ℝ) + 1) * (1 + a))
      - (((1 + a) * x - a) ^ (N + 1) - (a ^ 2) ^ (N + 1)) / (((N : ℝ) + 1) * (1 + a))
      = 1 / (((N : ℝ) + 1) * (1 + a)) * (((1 + a) * y - a) ^ (N + 1) - ((1 + a) * x - a) ^ (N + 1)) := by
    ring
  have e1 : ∀ z : ℝ, z ^ N * (y - x)
      = 1 / (((N : ℝ) + 1) * (1 + a)) * (((N : ℝ) + 1) * z ^ N * ((1 + a) * y - a - ((1 + a) * x - a))) :=
    fun z => by field_simp; ring
  rw [e, e1, e1]
  exact ⟨mul_le_mul_of_nonneg_left h1 c, mul_le_mul_of_nonneg_left h2 c⟩

lemma A_const (N : ℕ) {x : ℝ} (h : a ≤ x) : A a N x = A a N a := by
  unfold A; rw [min_eq_right h, min_self]

lemma C_zero (N : ℕ) {x : ℝ} (h : x ≤ a) : C a N x = 0 := by
  unfold C; rw [max_eq_right h]
  have : (1 + a) * a - a = a ^ 2 := by ring
  rw [this, sub_self, zero_div]

lemma FN_mono (h0 : 0 ≤ a) (N : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : F a x ^ N ≤ F a y ^ N :=
  pow_le_pow_left₀ (F_nonneg h0 hx) (F_mono h0 h) N

/-- mean of `F a u ^ N` over the numbers `u ≥ a` -/
lemma hasMean_high (h0 : 0 ≤ a) (h1 : a ≤ 1) (N : ℕ) :
    HasMean (fun u => if a ≤ u then F a u ^ N else 0)
      ((1 - (a ^ 2) ^ (N + 1)) / (((N : ℝ) + 1) * (1 + a))) := by
  have := hasMean_of_primitive (f := fun u => if a ≤ u then F a u ^ N else 0) (Ψ := C a N) (by
    intro x y hx hxy hy
    split_ifs with b c c
    · exact C_step h0 N b hxy
    · linarith
    · have hs := C_step h0 N le_rfl c
      rw [C_zero N le_rfl] at hs
      rw [C_zero N (not_le.1 b).le]
      have n1 : 0 ≤ F a a ^ N := pow_nonneg (F_nonneg h0 h0) N
      have n2 : 0 ≤ F a y ^ N := pow_nonneg (F_nonneg h0 (hx.trans hxy)) N
      have := mul_nonneg n1 (sub_nonneg.2 c)
      have := mul_le_mul_of_nonneg_left (show y - a ≤ y - x by linarith) n2
      constructor <;> linarith
    · rw [C_zero N (not_le.1 b).le, C_zero N (not_le.1 c).le]; simp)
  rw [C_zero N h0, sub_zero] at this
  have e : C a N 1 = (1 - (a ^ 2) ^ (N + 1)) / (((N : ℝ) + 1) * (1 + a)) := by
    unfold C; rw [max_eq_left h1]
    have : (1 + a) * 1 - a = 1 := by ring
    rw [this, one_pow]
  rwa [e] at this

/-- mean of `F a u ^ N` over all `u` -/
lemma hasMean_FN (h0 : 0 ≤ a) (h1 : a ≤ 1) (N : ℕ) : HasMean (fun u => F a u ^ N)
    (a ^ (2 * N + 1) / ((N : ℝ) + 1) + (1 - (a ^ 2) ^ (N + 1)) / (((N : ℝ) + 1) * (1 + a))) := by
  have := hasMean_of_primitive (f := fun u => F a u ^ N) (Ψ := fun u => A a N u + C a N u) (by
    intro x y hx hxy hy
    rcases le_total y a with c | c
    · rw [C_zero N c, C_zero N (hxy.trans c)]
      simpa using A_step h0 N hx hxy c
    · rcases le_total a x with b | b
      · rw [A_const N b, A_const N c]
        simpa using C_step h0 N b hxy
      · obtain ⟨p1, p2⟩ := A_step h0 N hx b le_rfl
        obtain ⟨p3, p4⟩ := C_step h0 N le_rfl c
        rw [C_zero N le_rfl] at p3 p4
        rw [A_const N c, C_zero N b]
        have m1 := mul_le_mul_of_nonneg_right (FN_mono h0 N hx b) (sub_nonneg.2 c)
        have m2 := mul_le_mul_of_nonneg_right (FN_mono h0 N h0 c) (sub_nonneg.2 b)
        constructor <;> linarith)
  have e1 : A a N 1 = a ^ (2 * N + 1) / ((N : ℝ) + 1) := by
    unfold A; rw [min_eq_right h1]; ring
  have e0 : A a N 0 = 0 := by unfold A; rw [min_eq_left h0]; simp
  have e : C a N 1 = (1 - (a ^ 2) ^ (N + 1)) / (((N : ℝ) + 1) * (1 + a)) := by
    unfold C; rw [max_eq_left h1]
    have : (1 + a) * 1 - a = 1 := by ring
    rw [this, one_pow]
  rw [e1, e0, e, C_zero N h0, add_zero, sub_zero] at this
  exact this

lemma G_const (N : ℕ) (i : Fin (N + 1)) (x : ℝ) : G (fun _ => a) i x = F a x ^ N := by
  unfold G
  rw [prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.add_sub_cancel]

/-- Equal thresholds `a` are best replies to themselves exactly when `a` solves the equation. -/
lemma const_iff (h0 : 0 ≤ a) (h1 : a ≤ 1) (N : ℕ) (i : Fin (N + 1)) :
    G (fun _ => a) i a = mean (G (fun _ => a) i)
      ↔ ((N : ℝ) + 1) * a ^ (2 * N) + (N : ℝ) * a ^ (2 * N + 1) = 1 := by
  have e : G (fun _ => a) i = fun x => F a x ^ N := funext (G_const N i)
  rw [e, (hasMean_FN h0 h1 N).eq]
  change F a a ^ N = _ ↔ _
  rw [F_low le_rfl]
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  have ha : 1 + a ≠ 0 := by positivity
  have e1 : (a * a) ^ N = a ^ (2 * N) := by rw [← pow_two, ← pow_mul]
  have e2 : (a ^ 2) ^ (N + 1) = a ^ (2 * N) * a ^ 2 := by rw [← pow_mul]; ring
  rw [e1, e2, pow_succ a (2 * N), div_add_div _ _ hN (mul_ne_zero hN ha), eq_div_iff (mul_ne_zero hN (mul_ne_zero hN ha))]
  constructor
  · intro h
    have h2 : ((N : ℝ) + 1) * (((N : ℝ) + 1) * a ^ (2 * N) + (N : ℝ) * (a ^ (2 * N) * a))
        = ((N : ℝ) + 1) * 1 := by linear_combination h
    exact mul_left_cancel₀ hN h2
  · intro h
    linear_combination ((N : ℝ) + 1) * h

/-- With equal thresholds everybody wins with chance `1/n`. -/
lemma win_const (h0 : 0 ≤ a) (h1 : a ≤ 1) (N : ℕ) (i : Fin (N + 1)) :
    winChance (fun _ => a) i a = 1 / ((N : ℝ) + 1) := by
  have ht : Ok (fun _ : Fin (N + 1) => a) := fun _ => ⟨h0, h1⟩
  have e : G (fun _ => a) i = fun x => F a x ^ N := funext (G_const N i)
  rw [win_eq ht i, e, (hasMean_FN h0 h1 N).eq]
  set I := a ^ (2 * N + 1) / ((N : ℝ) + 1) + (1 - (a ^ 2) ^ (N + 1)) / (((N : ℝ) + 1) * (1 + a)) with hI
  have := (((hasMean_high h0 h1 N).add (hasMean_const I)).sub ((hasMean_ge h0 h1).mul I)).congr
    (g := play (fun x => F a x ^ N) I a) fun u _ _ => by unfold play; split_ifs <;> ring
  rw [this.eq, hI]
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  have ha : 1 + a ≠ 0 := by positivity
  have e2 : (a ^ 2) ^ (N + 1) = a ^ (2 * N) * a ^ 2 := by rw [← pow_mul]; ring
  rw [e2, pow_succ a (2 * N)]
  field_simp
  ring

/-- The left side of the equation. -/
noncomputable def eqn (N : ℕ) (x : ℝ) : ℝ := ((N : ℝ) + 1) * x ^ (2 * N) + (N : ℝ) * x ^ (2 * N + 1)

lemma eqn_lt {N : ℕ} (hN : 1 ≤ N) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : eqn N x < eqn N y := by
  unfold eqn
  have h1 : x ^ (2 * N) < y ^ (2 * N) := pow_lt_pow_left₀ h hx (by omega)
  have h2 : x ^ (2 * N + 1) ≤ y ^ (2 * N + 1) := pow_le_pow_left₀ hx h.le _
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N))

lemma exists_root {N : ℕ} (hN : 1 ≤ N) : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ eqn N a = 1 := by
  have hc : Continuous (eqn N) := by unfold eqn; fun_prop
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have e0 : eqn N 0 = 0 := by
    unfold eqn; rw [zero_pow (by omega), zero_pow (by omega)]; ring
  have e1 : eqn N 1 = 2 * N + 1 := by unfold eqn; simp; ring
  obtain ⟨a, ⟨h0, h1⟩, ha⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (eqn N 0) (eqn N 1) from ⟨by rw [e0]; exact zero_le_one, by rw [e1]; linarith⟩)
  refine ⟨a, lt_of_le_of_ne h0 fun e => ?_, lt_of_le_of_ne h1 fun e => ?_, ha⟩
  · rw [← e, e0] at ha; exact zero_ne_one ha
  · rw [e, e1] at ha; linarith

lemma root_unique {N : ℕ} (hN : 1 ≤ N) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : eqn N x = eqn N y) :
    x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (eqn_lt hN hx h').ne
  · exact h'
  · exact absurd h (eqn_lt hN hy h').ne'

end Keep
