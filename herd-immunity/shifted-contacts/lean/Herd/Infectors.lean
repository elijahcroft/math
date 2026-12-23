import Herd.Compare
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Possible infectors at two rates (Lemma A of the written proofs)

Needed only for the core inequality with `gam1 > lam`, not for Conjecture 6.2.

Claim: the mean number of possible infectors of a member at the rate `λ`, given that there are `b` of them at the rate
`γ₁ ≥ λ`, does not decrease with `b`. The written proof uses volumes of sets in `ℝ^b` and the FKG inequality. Here the
volumes are values of polynomials: `Uu u m k` at `x` is the volume of
`{x ≥ y₁ ≥ ... ≥ y_m, y_j ≥ u (k + j - 1)}`, defined by repeated antiderivatives, and instead of the FKG inequality there are
two monotonicity statements proved with derivatives (`ratio_mono`, `ratio_deriv`) and a positive linear functional `Phi`.
-/

set_option linter.unusedSectionVars false

namespace Herd
open Finset Polynomial

/-! ### Polynomials: antiderivatives and monotonicity -/

theorem poly_hasDerivAt (p : ℝ[X]) (x : ℝ) : HasDerivAt (fun x => p.eval x) (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : HasDerivAt (fun x => p.eval x + q.eval x) (p.derivative.eval x + q.derivative.eval x) x := hp.add hq
    simpa only [eval_add, derivative_add] using h
  | monomial n a =>
    have h := (hasDerivAt_pow n x).const_mul a
    simp only [eval_monomial, derivative_monomial]
    refine h.congr_deriv ?_
    ring

theorem poly_mono {p : ℝ[X]} {a x : ℝ} (hax : a ≤ x)
    (h : ∀ y, a ≤ y → y ≤ x → 0 ≤ p.derivative.eval y) : p.eval a ≤ p.eval x := by
  have h1 := monotoneOn_of_deriv_nonneg (convex_Icc a x) (f := fun x => p.eval x)
    p.continuous.continuousOn (fun y _ => (poly_hasDerivAt p y).differentiableAt.differentiableWithinAt)
    fun y hy => by
      rw [interior_Icc] at hy
      rw [(poly_hasDerivAt p y).deriv]
      exact h y hy.1.le hy.2.le
  exact h1 (Set.left_mem_Icc.2 hax) (Set.right_mem_Icc.2 hax) hax

theorem poly_eq {p q : ℝ[X]} (a : ℝ) (h : p.derivative = q.derivative) (ha : p.eval a = q.eval a) : p = q := by
  have h1 : (p - q).derivative = 0 := by rw [derivative_sub, h, sub_self]
  have h2 := eq_C_of_natDegree_eq_zero (derivative_eq_zero.1 h1)
  have h3 : (p - q).eval a = 0 := by rw [eval_sub, ha, sub_self]
  rw [h2, eval_C] at h3
  rw [h3, C_0] at h2
  exact sub_eq_zero.1 h2

/-- An antiderivative. -/
noncomputable def anti (p : ℝ[X]) : ℝ[X] := ∑ n ∈ p.support, C (p.coeff n / (n + 1)) * X ^ (n + 1)

/-- The antiderivative with value 0 at `a`. -/
noncomputable def prim (a : ℝ) (p : ℝ[X]) : ℝ[X] := anti p - C ((anti p).eval a)

theorem derivative_prim (a : ℝ) (p : ℝ[X]) : derivative (prim a p) = p := by
  rw [prim, derivative_sub, derivative_C, sub_zero, anti, derivative_sum]
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]
  congr 2
  push_cast
  field_simp

theorem eval_prim (a : ℝ) (p : ℝ[X]) : (prim a p).eval a = 0 := by simp [prim]

theorem natDegree_prim (a : ℝ) (p : ℝ[X]) : (prim a p).natDegree ≤ p.natDegree + 1 := by
  rw [prim]
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.succ_le_succ (le_natDegree_of_mem_supp n hn))

/-! ### The polynomials `Uu` -/

/-- See the head of the file. -/
noncomputable def Uu (u : ℕ → ℝ) : ℕ → ℕ → ℝ[X]
  | 0, _ => 1
  | m + 1, k => prim (u k) (Uu u m (k + 1))

variable {u : ℕ → ℝ}

theorem Uu_deriv (m k : ℕ) : derivative (Uu u (m + 1) k) = Uu u m (k + 1) := derivative_prim _ _

theorem Uu_eval (m k : ℕ) : (Uu u (m + 1) k).eval (u k) = 0 := eval_prim _ _

theorem Uu_natDegree (m k : ℕ) : (Uu u m k).natDegree ≤ m := by
  induction m generalizing k with
  | zero => simp [Uu]
  | succ m ih => exact (natDegree_prim _ _).trans (Nat.succ_le_succ (ih (k + 1)))

theorem Uu_iterate (m k j : ℕ) (hj : j ≤ m) : derivative^[j] (Uu u m k) = Uu u (m - j) (k + j) := by
  induction j generalizing m k with
  | zero => rfl
  | succ j ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply, Uu_deriv, ih m (k + 1) (by omega), Nat.add_sub_add_right]
    congr 1; omega

theorem Uu_nonneg (hu : ∀ k, u (k + 1) ≤ u k) (m k : ℕ) {x : ℝ} (hx : u k ≤ x) : 0 ≤ (Uu u m k).eval x := by
  induction m generalizing k x with
  | zero => simp [Uu]
  | succ m ih =>
    rw [← Uu_eval (u := u) m k]
    refine poly_mono hx fun y hy _ => ?_
    rw [Uu_deriv]
    exact ih (k + 1) ((hu k).trans hy)

/-- The triangular equations for `Uu`. -/
theorem Uu_taylor (m k : ℕ) (x : ℝ) :
    ∑ j ∈ range (m + 1), (Uu u j k).eval x * (u (k + j) ^ (m - j) / (m - j).factorial) = x ^ m / m.factorial := by
  have key : ∀ m k, ∑ j ∈ range (m + 1), Uu u j k * C (u (k + j) ^ (m - j) / (m - j).factorial) =
      C (1 / (m.factorial : ℝ)) * X ^ m := by
    intro m
    induction m with
    | zero => intro k; simp [Uu]
    | succ m ih =>
      intro k
      refine poly_eq (u k) ?_ ?_
      · rw [Finset.sum_range_succ', derivative_add, derivative_sum, derivative_C_mul_X_pow, Nat.add_sub_cancel]
        have e1 : derivative (Uu u 0 k * C (u (k + 0) ^ (m + 1 - 0) / (m + 1 - 0).factorial)) = 0 := by
          simp [Uu]
        have e2 : 1 / ((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ) = 1 / (m.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast
          have : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
          field_simp
        rw [e1, add_zero, e2, ← ih (k + 1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [derivative_mul, derivative_C, mul_zero, add_zero, Uu_deriv, Nat.add_sub_add_right,
          show k + (j + 1) = k + 1 + j by omega]
      · rw [Finset.sum_range_succ', eval_add, eval_finsetSum]
        have e1 : ∑ j ∈ range (m + 1), (Uu u (j + 1) k *
            C (u (k + (j + 1)) ^ (m + 1 - (j + 1)) / (m + 1 - (j + 1)).factorial)).eval (u k) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [eval_mul, Uu_eval, zero_mul]
        rw [e1]
        simp [Uu]
        ring
  have h := congrArg (eval x) (key m k)
  rw [eval_finsetSum] at h
  simp only [eval_mul, eval_C, eval_pow, eval_X] at h
  rw [h]; ring

/-- The ratio of two consecutive volumes increases with `x`; written without division. -/
theorem ratio_mono (hu : ∀ k, u (k + 1) ≤ u k) (m : ℕ) : ∀ k y z, u k ≤ y → y ≤ z →
    (Uu u (m + 1) k).eval y * (Uu u m k).eval z ≤ (Uu u (m + 1) k).eval z * (Uu u m k).eval y := by
  induction m with
  | zero =>
    intro k y z _ hyz
    have : (Uu u 1 k).eval y ≤ (Uu u 1 k).eval z := poly_mono hyz fun x _ _ => by
      rw [Uu_deriv]; simp [Uu]
    simpa [Uu] using this
  | succ m ih =>
    intro k y z hy hyz
    -- the ratio is at most the ratio of the derivatives
    have hd : ∀ y z, u k ≤ y → y ≤ z → (Uu u (m + 2) k).eval y * (Uu u m (k + 1)).eval z ≤
        (Uu u (m + 1) (k + 1)).eval z * (Uu u (m + 1) k).eval y := by
      intro y z hy hyz
      have h1 := poly_mono (p := C ((Uu u (m + 1) (k + 1)).eval z) * Uu u (m + 1) k -
        C ((Uu u m (k + 1)).eval z) * Uu u (m + 2) k) hy fun x hx hxy => by
          rw [derivative_sub, derivative_C_mul, derivative_C_mul, Uu_deriv, Uu_deriv, eval_sub, eval_mul, eval_mul,
            eval_C, eval_C]
          have := ih (k + 1) x z ((hu k).trans hx) (hxy.trans hyz)
          linarith
      simp only [eval_sub, eval_mul, eval_C, Uu_eval, mul_zero, sub_zero] at h1
      linarith
    have h1 := poly_mono (p := C ((Uu u (m + 1) k).eval y) * Uu u (m + 2) k -
      C ((Uu u (m + 2) k).eval y) * Uu u (m + 1) k) hyz fun x hx _ => by
        rw [derivative_sub, derivative_C_mul, derivative_C_mul, Uu_deriv, Uu_deriv, eval_sub, eval_mul, eval_mul,
          eval_C, eval_C]
        have := hd y x hy hx
        linarith
    simp only [eval_sub, eval_mul, eval_C] at h1
    linarith

theorem ratio_deriv (hu : ∀ k, u (k + 1) ≤ u k) (m k : ℕ) {y z : ℝ} (hy : u k ≤ y) (hyz : y ≤ z) :
    (Uu u (m + 2) k).eval y * (Uu u m (k + 1)).eval z ≤
      (Uu u (m + 1) (k + 1)).eval z * (Uu u (m + 1) k).eval y := by
  have h1 := poly_mono (p := C ((Uu u (m + 1) (k + 1)).eval z) * Uu u (m + 1) k -
    C ((Uu u m (k + 1)).eval z) * Uu u (m + 2) k) hy fun x hx hxy => by
      rw [derivative_sub, derivative_C_mul, derivative_C_mul, Uu_deriv, Uu_deriv, eval_sub, eval_mul, eval_mul,
        eval_C, eval_C]
      have := ratio_mono hu m (k + 1) x z ((hu k).trans hx) (hxy.trans hyz)
      linarith
  simp only [eval_sub, eval_mul, eval_C, Uu_eval, mul_zero, sub_zero] at h1
  linarith

/-! ### The positive functional -/

/-- `Phi β w N k f = ∑_{d ≥ k} β_d / d! f^(d - k)(w_d)`, `N` terms. -/
noncomputable def Phi (β w : ℕ → ℝ) (N k : ℕ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := ∑ j ∈ range N, β (k + j) / (k + j).factorial * (derivative^[j] f).eval (w (k + j))
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [iterate_map_add, eval_add, mul_add]
  map_smul' c f := by
    simp only [iterate_derivative_smul, eval_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem Phi_apply (β w : ℕ → ℝ) (N k : ℕ) (f : ℝ[X]) :
    Phi β w N k f = ∑ j ∈ range N, β (k + j) / (k + j).factorial * (derivative^[j] f).eval (w (k + j)) := rfl

section
variable {β w : ℕ → ℝ}

theorem Phi_succ (N k : ℕ) (f : ℝ[X]) :
    Phi β w (N + 1) k f = β k / k.factorial * f.eval (w k) + Phi β w N (k + 1) (derivative f) := by
  rw [Phi_apply, Phi_apply, Finset.sum_range_succ', add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.iterate_succ_apply, show k + (j + 1) = k + 1 + j by omega]

variable (hβ0 : β 0 = 0)
  (hcount : ∀ k, ∑ d ∈ range (k + 1), (k.choose d : ℝ) * (β d * w d ^ (k - d)) = k)
include hβ0 hcount

theorem Phi_one (N : ℕ) (f : ℝ[X]) (hf : f.natDegree < N) : Phi β w N 1 f = f.eval 1 := by
  have hX : ∀ m < N, Phi β w N 1 (X ^ m) = 1 := by
    intro m hm
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have h1 := hcount (m + 1)
    rw [Finset.sum_range_succ', hβ0] at h1
    simp only [zero_mul, mul_zero, add_zero, Nat.add_sub_add_right] at h1
    rw [Phi_apply, ← Finset.sum_subset (Finset.range_mono hm)]
    · have h2 : ∀ j ∈ range (m + 1), β (1 + j) / (1 + j).factorial * (derivative^[j] (X ^ m : ℝ[X])).eval (w (1 + j)) =
          ((m + 1).choose (j + 1) : ℝ) * (β (j + 1) * w (j + 1) ^ (m - j)) / ((m + 1 : ℕ) : ℝ) := by
        intro j _
        have h3 : ((m + 1 : ℕ) : ℝ) * m.descFactorial j = (j + 1).factorial * (m + 1).choose (j + 1) := by
          have := (Nat.succ_descFactorial_succ m j).symm.trans (Nat.descFactorial_eq_factorial_mul_choose (m + 1) (j + 1))
          exact_mod_cast this
        have h4 : ((j + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (j + 1).factorial_ne_zero
        rw [iterate_derivative_X_pow_eq_smul, eval_smul, eval_pow, eval_X, smul_eq_mul, Nat.add_comm 1 j,
          div_mul_eq_mul_div, div_eq_div_iff h4 hm0]
        linear_combination β (j + 1) * w (j + 1) ^ (m - j) * h3
      rw [Finset.sum_congr rfl h2, ← Finset.sum_div, h1, div_self hm0]
    · intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [iterate_derivative_X_pow_eq_smul, Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]
      simp
  conv_lhs => rw [f.as_sum_range' N hf]
  conv_rhs => rw [f.as_sum_range' N hf]
  rw [map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, hX m (Finset.mem_range.1 hm)]
  simp

theorem Phi_nonneg (hw : ∀ k, w (k + 1) ≤ w k) (hw0 : w 0 ≤ 1) (k N : ℕ) (f : ℝ[X]) (hf : f.natDegree < N)
    (hpos : ∀ y, w k ≤ y → y ≤ 1 → 0 ≤ f.eval y) : 0 ≤ Phi β w N (k + 1) f := by
  induction k generalizing N f with
  | zero => rw [Phi_one hβ0 hcount N f hf]; exact hpos 1 hw0 le_rfl
  | succ k ih =>
    have h1 := ih (N + 1) (prim (w (k + 1)) f) (Nat.lt_succ_of_le ((natDegree_prim _ _).trans hf)) fun y hy hy1 => by
      rw [← eval_prim (w (k + 1)) f]
      refine poly_mono ((hw k).trans hy) fun x hx hxy => ?_
      rw [derivative_prim]
      exact hpos x hx (hxy.trans hy1)
    rwa [Phi_succ, eval_prim, mul_zero, zero_add, derivative_prim] at h1

end

/-! ### The decomposition -/

/-- `atom β w u b d · b!`: the mean number of members with `b` possible infectors (everybody) at the higher rate and
`d` of them at the lower rate, in a household of `b`. -/
noncomputable def atom (β w u : ℕ → ℝ) (b d : ℕ) : ℝ := β d / d.factorial * (Uu u (b - d) d).eval (w d)

section
variable {β w : ℕ → ℝ}

theorem Phi_Uu {N m k : ℕ} (h : m < N) :
    Phi β w N k (Uu u m k) = ∑ d ∈ Ico k (k + m + 1), atom β w u (k + m) d := by
  rw [Phi_apply, Finset.sum_Ico_eq_sum_range, show k + m + 1 - k = m + 1 by omega,
    ← Finset.sum_subset (Finset.range_mono h)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Uu_iterate m k j (by omega), atom, show k + m - (k + j) = m - j by omega]
  · intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    rw [iterate_derivative_eq_zero ((Uu_natDegree m k).trans_lt (by omega)), eval_zero, mul_zero]

/-- Composition of the two triangular systems. -/
theorem atom_compose (f : ℕ → ℝ) (k : ℕ) :
    ∑ b ∈ range (k + 1), (k.choose b : ℝ) * ((b.factorial * ∑ d ∈ range (b + 1), atom f w u b d) * u b ^ (k - b)) =
      ∑ d ∈ range (k + 1), (k.choose d : ℝ) * (f d * w d ^ (k - d)) := by
  have hfac : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  have hch : ∀ b, b ≤ k → (k.choose b : ℝ) * b.factorial = k.factorial / (k - b).factorial := fun b hb => by
    rw [eq_div_iff (hfac _)]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  have h1 : ∀ b ∈ range (k + 1), (k.choose b : ℝ) *
      ((b.factorial * ∑ d ∈ range (b + 1), atom f w u b d) * u b ^ (k - b)) =
      ∑ d ∈ range (b + 1), k.factorial * (atom f w u b d * (u b ^ (k - b) / (k - b).factorial)) := by
    intro b hb
    have := hch b (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    calc _ = ((k.choose b : ℝ) * b.factorial) * ((∑ d ∈ range (b + 1), atom f w u b d) * u b ^ (k - b)) := by ring
      _ = _ := by rw [this]; ring
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_Ico_comm 0 (k + 1)
    fun d b => (k.factorial : ℝ) * (atom f w u b d * (u b ^ (k - b) / (k - b).factorial))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d ≤ k := by rw [Finset.mem_Ico] at hd; omega
  rw [Finset.sum_Ico_eq_sum_range, show k + 1 - d = k - d + 1 by omega]
  have h2 := Uu_taylor (u := u) (k - d) d (w d)
  have h3 : ∀ j ∈ range (k - d + 1), (k.factorial : ℝ) * (atom f w u (d + j) d *
      (u (d + j) ^ (k - (d + j)) / (k - (d + j)).factorial)) = k.factorial * (f d / d.factorial) *
        ((Uu u j d).eval (w d) * (u (d + j) ^ (k - d - j) / (k - d - j).factorial)) := by
    intro j _
    rw [atom, show d + j - d = j by omega, show k - (d + j) = k - d - j by omega]; ring
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, h2]
  have h4 := hch d hd'
  have : (k.choose d : ℝ) = k.factorial / (k - d).factorial / d.factorial := by
    rw [← h4, mul_div_cancel_right₀ _ (hfac d)]
  rw [this]; ring

/-- If all tails of a sum are nonnegative then so is the sum weighted with `d`. -/
theorem tails_sum {N : ℕ} {c : ℕ → ℝ} (h : ∀ k, 1 ≤ k → 0 ≤ ∑ d ∈ Ico k N, c d) :
    0 ≤ ∑ d ∈ Ico 1 N, (d : ℝ) * c d := by
  have h1 := Finset.sum_Ico_Ico_comm 1 N fun _ d => c d
  have h2 : ∑ d ∈ Ico 1 N, (d : ℝ) * c d = ∑ j ∈ Ico 1 N, ∑ _i ∈ Ico 1 (j + 1), c j :=
    Finset.sum_congr rfl fun d _ => by simp
  rw [h2, ← h1]
  exact Finset.sum_nonneg fun k hk => h k (Finset.mem_Ico.1 hk).1

variable (hβ0 : β 0 = 0) (hβ : ∀ d, 1 ≤ d → 0 < β d)
  (hcount : ∀ k, ∑ d ∈ range (k + 1), (k.choose d : ℝ) * (β d * w d ^ (k - d)) = k)
  (hw : ∀ k, w (k + 1) ≤ w k) (hw0 : w 0 ≤ 1) (hu : ∀ k, u (k + 1) ≤ u k) (huw : ∀ k, u k ≤ w k)
include hβ0 hβ hu huw

theorem atom_nonneg (b d : ℕ) : 0 ≤ atom β w u b d := by
  refine mul_nonneg (div_nonneg ?_ (Nat.cast_nonneg _)) (Uu_nonneg hu _ _ (huw d))
  rcases Nat.eq_zero_or_pos d with h | h
  · rw [h, hβ0]
  · exact (hβ d h).le

include hcount hw hw0

/-- The key comparison: the tail after `k`, against the atom at `k`. -/
theorem tail_atom {b k : ℕ} (hk : 1 ≤ k) :
    atom β w u (b + 1) k * ∑ d ∈ Ico (k + 1) (b + 1), atom β w u b d ≤
      atom β w u b k * ∑ d ∈ Ico (k + 1) (b + 2), atom β w u (b + 1) d := by
  have hnn := atom_nonneg (w := w) hβ0 hβ hu huw
  rcases Nat.lt_or_ge k b with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, b = k + 1 + m := ⟨b - (k + 1), by omega⟩
    have h1 := Phi_nonneg hβ0 hcount hw hw0 k (m + 2)
      ((Uu u (m + 1) k).eval (w k) • Uu u (m + 1) (k + 1) - (Uu u (m + 2) k).eval (w k) • Uu u m (k + 1))
      (by
        refine Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
        · exact (natDegree_smul_le _ _).trans (Uu_natDegree _ _)
        · exact ((natDegree_smul_le _ _).trans (Uu_natDegree _ _)).trans (Nat.le_succ m))
      fun y hy _ => by
        have := ratio_deriv hu m k (huw k) hy
        simp only [eval_sub, eval_smul, smul_eq_mul]
        linarith
    rw [map_sub, map_smul, map_smul, Phi_Uu (by omega), Phi_Uu (by omega), smul_eq_mul, smul_eq_mul] at h1
    have h2 : 0 ≤ β k / k.factorial := div_nonneg (hβ k hk).le (Nat.cast_nonneg _)
    have h3 := mul_nonneg h2 h1
    rw [atom, atom, show k + 1 + m + 1 - k = m + 2 by omega, show k + 1 + m - k = m + 1 by omega,
      show k + 1 + m + 2 = k + 1 + (m + 1) + 1 by omega, show k + 1 + m + 1 = k + 1 + (m + 1) by omega]
    rw [show k + 1 + m + 1 = k + 1 + (m + 1) by omega] at h3
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero]
    exact mul_nonneg (hnn _ _) (Finset.sum_nonneg fun d _ => hnn _ _)

/-- All tails: the law of the number of infectors at the lower rate increases stochastically with `b`. -/
theorem tails (b k : ℕ) (hk : 1 ≤ k) :
    (∑ d ∈ Ico k (b + 1), atom β w u b d) * ∑ d ∈ Ico 1 (b + 2), atom β w u (b + 1) d ≤
      (∑ d ∈ Ico k (b + 2), atom β w u (b + 1) d) * ∑ d ∈ Ico 1 (b + 1), atom β w u b d := by
  have hnn := atom_nonneg (w := w) hβ0 hβ hu huw
  have hX : 0 ≤ ∑ d ∈ Ico 1 (b + 1), atom β w u b d := Finset.sum_nonneg fun d _ => hnn _ _
  induction k, hk using Nat.le_induction with
  | base => rw [mul_comm]
  | succ k hk ih =>
    have hq : 0 ≤ ∑ d ∈ Ico (k + 1) (b + 1), atom β w u b d := Finset.sum_nonneg fun d _ => hnn _ _
    have hp : 0 ≤ ∑ d ∈ Ico (k + 1) (b + 2), atom β w u (b + 1) d := Finset.sum_nonneg fun d _ => hnn _ _
    rcases Nat.lt_or_ge b k with h | h
    · rw [Finset.Ico_eq_empty (by omega : ¬ k + 1 < b + 1), Finset.sum_empty, zero_mul]
      exact mul_nonneg hp hX
    · have hA := tail_atom hβ0 hβ hcount hw hw0 hu huw (b := b) hk
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < b + 1),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : k < b + 2)] at ih
      set q := ∑ d ∈ Ico (k + 1) (b + 1), atom β w u b d
      set p := ∑ d ∈ Ico (k + 1) (b + 2), atom β w u (b + 1) d
      set X := ∑ d ∈ Ico 1 (b + 1), atom β w u b d
      set Y := ∑ d ∈ Ico 1 (b + 2), atom β w u (b + 1) d
      have hα := hnn b k
      rcases (add_nonneg hα hq).eq_or_lt with h0 | h0
      · have : q = 0 := by linarith
        rw [this, zero_mul]; exact mul_nonneg hp hX
      · refine le_of_mul_le_mul_right ?_ h0
        have e1 := mul_le_mul_of_nonneg_left ih hq
        have e2 := mul_le_mul_of_nonneg_right hA hX
        nlinarith

end

namespace GeneralLaw
variable (T : GeneralLaw)

/-- The decomposition for a first rate `gam1 ≥ lam`. -/
theorem split_general {lam gam1 : ℝ} (h : 0 < lam) (hg : 0 < gam1) (hlg : lam ≤ gam1) :
    ∃ D E, Split (fun b => T.lin (ex gam1 hg ^ b)) (fun k => k * mu T.avg lam k) D E := by
  set β := beta (T.moment h) with hβdef
  let w : ℕ → ℝ := fun b => T.lin (ex lam h ^ b)
  let u : ℕ → ℝ := fun b => T.lin (ex gam1 hg ^ b)
  have hS := T.split_self h
  have hβ0 : β 0 = 0 := beta_zero (T.mom h)
  have hβ : ∀ d, 1 ≤ d → 0 < β d := fun d hd => T.beta_pos h hd
  have hw : ∀ k, w (k + 1) ≤ w k := fun k => by
    simp only [w, ← T.phi_lin h]; exact phi_succ_le (T.mom h) k
  have hu : ∀ k, u (k + 1) ≤ u k := fun k => by
    simp only [u, ← T.phi_lin hg]; exact phi_succ_le (T.mom hg) k
  have hw0 : w 0 ≤ 1 := by simp only [w, ← T.phi_lin h]; exact phi_le_one (T.mom h) 0
  have huw : ∀ k, u k ≤ w k := fun k => T.lin_avg.mono fun t ht => by
    simp only [pow_ev, ex_ev]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith)) k
  have hnn := atom_nonneg (w := w) hβ0 hβ hu huw
  -- the sums over `d ≥ 1`
  have hD : ∀ b, ∑ d ∈ range (b + 1), atom β w u b d = ∑ d ∈ Ico 1 (b + 1), atom β w u b d := fun b => by
    rw [sum_range_Icc b _ (by simp [atom, hβ0])]
    rfl
  have hE : ∀ b, ∑ d ∈ range (b + 1), atom (fun d => d * β d) w u b d =
      ∑ d ∈ Ico 1 (b + 1), (d : ℝ) * atom β w u b d := fun b => by
    rw [sum_range_Icc b _ (by simp [atom])]
    exact Finset.sum_congr rfl fun d _ => by rw [atom, atom]; ring
  have hfac : ∀ b : ℕ, (0 : ℝ) < b.factorial := fun b => by exact_mod_cast b.factorial_pos
  have hlast : ∀ b, 1 ≤ b → 0 < atom β w u b b := fun b hb => by
    rw [atom, Nat.sub_self]; simpa [Uu] using div_pos (hβ b hb) (hfac b)
  have hDpos : ∀ b, 1 ≤ b → 0 < ∑ d ∈ Ico 1 (b + 1), atom β w u b d := fun b hb =>
    Finset.sum_pos' (fun d _ => hnn b d) ⟨b, by simp [hb], hlast b hb⟩
  refine ⟨fun b => b.factorial * ∑ d ∈ range (b + 1), atom β w u b d,
    fun b => b.factorial * ∑ d ∈ range (b + 1), atom (fun d => d * β d) w u b d, ?_⟩
  refine ⟨fun k => ?_, fun k => ?_, by simp [atom, hβ0], by simp [atom], fun b hb => ?_, fun b hb => ?_, fun n hn => ?_⟩
  · exact (atom_compose (u := u) β k).trans (hS.count k)
  · exact (atom_compose (u := u) (fun d => d * β d) k).trans (hS.value k)
  · simp only [hD]; exact mul_pos (hfac b) (hDpos b hb)
  · simp only [hD, hE]
    rw [mul_div_mul_left _ _ (hfac b).ne', mul_div_mul_left _ _ (hfac (b + 1)).ne',
      div_le_div_iff₀ (hDpos b hb) (hDpos (b + 1) (by omega))]
    have h1 := tails_sum (N := b + 2) (c := fun d =>
      atom β w u (b + 1) d * (∑ d ∈ Ico 1 (b + 1), atom β w u b d) -
        (if d < b + 1 then atom β w u b d else 0) * ∑ d ∈ Ico 1 (b + 2), atom β w u (b + 1) d) fun k hk => by
          have h2 := tails hβ0 hβ hS.count hw hw0 hu huw b k hk
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_filter,
            show (Ico k (b + 2)).filter (fun d => d < b + 1) = Ico k (b + 1) by
              ext d; simp only [Finset.mem_filter, Finset.mem_Ico]; omega]
          linarith
    have h3 : ∑ d ∈ Ico 1 (b + 2), (d : ℝ) * (if d < b + 1 then atom β w u b d else 0) =
        ∑ d ∈ Ico 1 (b + 1), (d : ℝ) * atom β w u b d := by
      rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega : b + 1 ≤ b + 2))]
      · exact Finset.sum_congr rfl fun d hd => by rw [ite_eq_left (Finset.mem_Ico.1 hd).2]
      · intro d hd hd'
        rw [Finset.mem_Ico] at hd hd'
        rw [ite_eq_right (by omega), mul_zero]
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc] at h1
    rw [← Finset.sum_mul, ← Finset.sum_mul, h3] at h1
    linarith
  · simp only [hD, hE]
    rw [mul_div_mul_left _ _ (hfac 1).ne', mul_div_mul_left _ _ (hfac n).ne']
    have h1 : (∑ d ∈ Ico 1 (1 + 1), ((d : ℕ) : ℝ) * atom β w u 1 d) / ∑ d ∈ Ico 1 (1 + 1), atom β w u 1 d = 1 := by
      simp [(hlast 1 le_rfl).ne']
    rw [h1, one_lt_div (hDpos n (by omega))]
    refine Finset.sum_lt_sum (fun d hd => ?_) ⟨n, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
    · have : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Ico.1 hd).1
      nlinarith [hnn n d]
    · have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      nlinarith [hlast n (by omega)]

/-- **The core inequality** for all rates `lam ≤ gam1 < gam2`. -/
theorem core {lam gam1 gam2 e1 e2 : ℝ} {n : ℕ} (hl : 0 < lam) (hlg : lam ≤ gam1) (hgg : gam1 < gam2)
    (h1 : 0 < e1) (h2 : 0 < e2) (h2' : e2 < 1) (hn : 2 ≤ n)
    (heq : fractionInfected T.avg gam1 n e1 = fractionInfected T.avg gam2 n e2) :
    ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD T.avg gam1 n e1 v * mu T.avg lam (n - v) <
      ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD T.avg gam2 n e2 v * mu T.avg lam (n - v) := by
  have hg := hl.trans_le hlg
  obtain ⟨D, E, hS⟩ := T.split_general hl hg hlg
  exact T.core_of_split hg hS hgg h1 h2 h2' hn heq

end GeneralLaw

end Herd
