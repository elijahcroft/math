import Herd.Law
import Herd.Crossing

/-!
# Two first epidemics that infect the same fraction

`Split φ g D E` describes the possible infectors of a member at rate `γ₁`: `D b` counts groups of `b` in which all `b` are
possible infectors at rate `γ₁`, `E b / D b` is the mean number of possible infectors at the original rate `λ`,
given that. `two_epidemics` compares the epidemics with local rates `γ₁ < γ₂`, for any such decomposition.
The decomposition for `γ₁ = λ` is `split_self`; the one for `γ₁ > λ` is in `Herd/Shift.lean`.
-/

set_option linter.unusedSectionVars false

namespace Herd
open Finset

/-- See the head of the file. `g k` is `k μ_k`. -/
structure Split (φ g D E : ℕ → ℝ) : Prop where
  count : ∀ k, ∑ b ∈ range (k + 1), (k.choose b : ℝ) * (D b * φ b ^ (k - b)) = k
  value : ∀ k, ∑ b ∈ range (k + 1), (k.choose b : ℝ) * (E b * φ b ^ (k - b)) = g k
  D_zero : D 0 = 0
  E_zero : E 0 = 0
  D_pos : ∀ b, 1 ≤ b → 0 < D b
  ratio : ∀ b, 1 ≤ b → E b / D b ≤ E (b + 1) / D (b + 1)
  strict : ∀ n, 2 ≤ n → E 1 / D 1 < E n / D n

/-- A mean over the number who escape, in terms of groups of `b`. -/
theorem sum_groups {n : ℕ} {φ P Q E g : ℕ → ℝ}
    (hE : ∀ k, ∑ b ∈ range (k + 1), (k.choose b : ℝ) * (E b * φ b ^ (k - b)) = g k)
    (hP : ∀ b, ∑ i ∈ range (n + 1), ((n - i).choose b : ℝ) * φ b ^ (n - i - b) * P i = Q b) :
    ∑ i ∈ range (n + 1), g (n - i) * P i = ∑ b ∈ range (n + 1), E b * Q b := by
  have h1 : ∀ i ∈ range (n + 1), g (n - i) * P i =
      ∑ b ∈ range (n + 1), E b * (((n - i).choose b : ℝ) * φ b ^ (n - i - b) * P i) := by
    intro i _
    rw [← hE, Finset.sum_mul]
    rw [Finset.sum_subset (Finset.range_mono (by omega : n - i + 1 ≤ n + 1))]
    · exact Finset.sum_congr rfl fun b _ => by ring
    · intro b _ hb
      rw [Finset.mem_range] at hb
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by rw [← hP b, Finset.mul_sum]

theorem sum_range_Icc (n : ℕ) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ b ∈ range (n + 1), f b = ∑ b ∈ Icc 1 n, f b := by
  symm
  refine Finset.sum_subset (fun b hb => ?_) fun b hb hb' => ?_
  · rw [Finset.mem_Icc] at hb; exact Finset.mem_range.2 (by omega)
  · rw [Finset.mem_range] at hb
    rw [Finset.mem_Icc] at hb'
    obtain rfl : b = 0 := by omega
    exact h0

/-- **The comparison.** `Q1`, `Q2` are the group sums of the two epidemics. -/
theorem two_epidemics {A : Subalgebra ℝ (ℝ → ℝ)} {L : A →ₗ[ℝ] ℝ} (hL : Avg L) {x y : A} (h : Rates L x y)
    (hxy : L (x * y) < L x) {g D E : ℕ → ℝ} (hS : Split (fun b => L (x ^ b)) g D E)
    {n : ℕ} (hn : 2 ≤ n) {p1 p2 : ℝ} (h1 : 0 < p1) (h2 : 0 < p2) (h2' : p2 < 1)
    (heq : ∑ b ∈ range (n + 1), D b * (n.choose b * (p1 ^ b * L (x ^ b) ^ (n - b))) =
      ∑ b ∈ range (n + 1), D b * (n.choose b * (p2 ^ b * L (x ^ b) ^ (n - b) * HH L x y n b p2))) :
    ∑ b ∈ range (n + 1), E b * (n.choose b * (p1 ^ b * L (x ^ b) ^ (n - b))) <
      ∑ b ∈ range (n + 1), E b * (n.choose b * (p2 ^ b * L (x ^ b) ^ (n - b) * HH L x y n b p2)) := by
  set ρ := p2 / p1 with hρ
  have hρ0 : 0 < ρ := div_pos h2 h1
  have hp2 : ∀ b : ℕ, p2 ^ b = p1 ^ b * ρ ^ b := fun b => by rw [← mul_pow, hρ, mul_div_cancel₀ _ h1.ne']
  let w : ℕ → ℝ := fun b => D b * (n.choose b * (p1 ^ b * L (x ^ b) ^ (n - b)))
  let d : ℕ → ℝ := fun b => ρ ^ b * HH L x y n b p2 - 1
  have hstep : ∀ b, 1 ≤ b → b < n → (b + 1) * d b ≤ b * d (b + 1) := fun b _ hb =>
    rr_step hL h hb hρ0.le h2.le h2'.le
  have key := weighted_crossing (n := n) (by omega) (w := w) (d := d) (e := fun b => E b / D b)
    (fun b hb hbn => mul_pos (hS.D_pos b hb) (mul_pos (by exact_mod_cast Nat.choose_pos hbn)
      (mul_pos (pow_pos h1 b) (pow_pos (h.mean_pos b) _))))
    (fun b hb hbn hd => by
      have h3 := hstep b hb hbn
      have h4 : (0 : ℝ) < b := by exact_mod_cast hb
      exact nonneg_of_mul_nonneg_right ((mul_nonneg (by linarith) hd).trans h3) h4)
    (fun b hb hbn hd => by
      have h3 := hstep b hb hbn
      have h4 : (0 : ℝ) < b := by exact_mod_cast hb
      exact pos_of_mul_pos_right ((mul_pos (by linarith) hd).trans_le h3) h4.le)
    (by
      rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, ← Finset.sum_sub_distrib,
        sum_range_Icc n _ (by simp [hS.D_zero])] at heq
      rw [← heq]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [w, d, hp2]; ring)
    (by
      by_contra hcon
      push Not at hcon
      obtain ⟨c1, c2⟩ := hcon
      simp only [d, HH_self, mul_one, pow_one] at c1 c2
      have c3 : ρ = 1 := (pow_eq_one_iff_of_nonneg hρ0.le (by omega : n ≠ 0)).1 (by linarith)
      have c4 := HH_lt_one hL h hn h2.le h2' hxy
      rw [c3, one_mul] at c1
      linarith)
    (fun b hb _ => hS.ratio b hb) (hS.strict n hn)
  rw [← sub_pos, ← Finset.sum_sub_distrib, sum_range_Icc n _ (by simp [hS.E_zero])]
  refine key.trans_eq (Finset.sum_congr rfl fun b hb => ?_)
  have hD := (hS.D_pos b (Finset.mem_Icc.1 hb).1).ne'
  simp only [w, d, hp2]
  field_simp

/-! ### In the notation of the statement file -/

namespace GeneralLaw
variable (T : GeneralLaw)

theorem beta_pos {γ : ℝ} (h : 0 < γ) {b : ℕ} (hb : 1 ≤ b) : 0 < beta (T.moment h) b := by
  have h1 := (dd_law (T.mom h) hb).last
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  rw [dd, lt_div_iff₀ hb0, zero_mul] at h1
  exact h1

/-- The decomposition at the original rate itself. -/
theorem split_self {lam : ℝ} (h : 0 < lam) :
    Split (fun b => T.lin (ex lam h ^ b)) (fun k => k * mu T.avg lam k) (beta (T.moment h))
      fun b => b * beta (T.moment h) b := by
  have hr : ∀ b, 1 ≤ b → b * beta (T.moment h) b / beta (T.moment h) b = b := fun b hb =>
    mul_div_cancel_right₀ _ (T.beta_pos h hb).ne'
  refine ⟨fun k => ?_, fun k => ?_, beta_zero (T.mom h), by simp, fun b hb => T.beta_pos h hb, fun b hb => ?_,
    fun n hn => ?_⟩
  · simp only [← T.phi_lin h]
    exact beta_rec (T.mom h) k
  · simp only [← T.phi_lin h]
    rw [mu_beta (T.rep h) (T.mom h)]
    exact Finset.sum_congr rfl fun b _ => by ring
  · rw [hr b hb, hr (b + 1) (by omega)]; push_cast; linarith
  · rw [hr 1 le_rfl, hr n (by omega)]; exact_mod_cast (by omega : 1 < n)

/-- Groups who escape, in the epidemic with the local rate `γ` itself. -/
theorem groups_self {γ : ℝ} (h : 0 < γ) (n : ℕ) (p : ℝ) (b : ℕ) :
    ∑ i ∈ range (n + 1), ((n - i).choose b : ℝ) * T.lin (ex γ h ^ b) ^ (n - i - b) * PD T.avg γ n p i =
      n.choose b * (p ^ b * T.lin (ex γ h ^ b) ^ (n - b)) := by
  rw [← T.phi_lin h]
  exact triangular (T.rep h) (T.mom h) n b p

/-- Groups who escape, in the epidemic with a larger local rate `γ + δ`. -/
theorem groups_larger {γ δ : ℝ} (h : 0 < γ) (h' : 0 < δ) (n : ℕ) (p : ℝ) (b : ℕ) :
    ∑ i ∈ range (n + 1), ((n - i).choose b : ℝ) * T.lin (ex γ h ^ b) ^ (n - i - b) * PD T.avg (γ + δ) n p i =
      n.choose b * (p ^ b * T.lin (ex γ h ^ b) ^ (n - b) * HH T.lin (ex γ h) (ex δ h') n b p) := by
  refine escape_formula (fun u => ?_) (T.rates h h').mean_pos (fun u => ?_) b
  · rw [ex_mul]; exact (T.rates (add_pos h h') h').mean_pos u
  · rw [ex_mul]; exact T.groups_self (add_pos h h') n p u

/-- The fraction who escape, as a sum. -/
theorem escaped_sum {γ : ℝ} (h : 0 < γ) {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ i ∈ range (n + 1), ((n - i : ℕ) : ℝ) * PD T.avg γ n p i = n * (1 - fractionInfected T.avg γ n p) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : ∑ i ∈ range (n + 1), (n : ℝ) * PD T.avg γ n p i = n := by
    rw [← Finset.mul_sum, PD_total' (T.rep h) (T.mom h) n p, mul_one]
  rw [mul_sub, mul_one, fractionInfected, Finset.mul_sum]
  refine Eq.trans ?_ (congrArg (· - _) h1)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  field_simp

/-- The threshold sum of the second epidemic. -/
theorem second_sum (lam γ : ℝ) {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD T.avg γ n p v * mu T.avg lam (n - v) =
      (∑ i ∈ range (n + 1), ((n - i : ℕ) * mu T.avg lam (n - i)) * PD T.avg γ n p i) / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  field_simp

/-- The core inequality, for any decomposition at the rate `gam1`. -/
theorem core_of_split {lam gam1 gam2 e1 e2 : ℝ} {n : ℕ} {D E : ℕ → ℝ} (hg : 0 < gam1)
    (hS : Split (fun b => T.lin (ex gam1 hg ^ b)) (fun k => k * mu T.avg lam k) D E) (hgg : gam1 < gam2)
    (h1 : 0 < e1) (h2 : 0 < e2) (h2' : e2 < 1) (hn : 2 ≤ n)
    (heq : fractionInfected T.avg gam1 n e1 = fractionInfected T.avg gam2 n e2) :
    ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD T.avg gam1 n e1 v * mu T.avg lam (n - v) <
      ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD T.avg gam2 n e2 v * mu T.avg lam (n - v) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ, 0 < δ ∧ gam2 = gam1 + δ := ⟨gam2 - gam1, sub_pos.2 hgg, by ring⟩
  rw [T.second_sum lam gam1 hn1, T.second_sum lam (gam1 + δ) hn1]
  refine div_lt_div_of_pos_right ?_ hn0
  rw [sum_groups hS.value (T.groups_self hg n e1), sum_groups hS.value (T.groups_larger hg hδ n e2)]
  refine two_epidemics T.lin_avg (T.rates hg hδ) (T.lin_lt hg hδ) hS hn h1 h2 h2' ?_
  rw [← sum_groups hS.count (T.groups_self hg n e1), ← sum_groups hS.count (T.groups_larger hg hδ n e2),
    T.escaped_sum hg hn1, T.escaped_sum (add_pos hg hδ) hn1, heq]

/-- The core inequality for `gam1 = lam`; this case is enough for Conjecture 6.2. -/
theorem core_self {lam gam e1 e2 : ℝ} {n : ℕ} (hl : 0 < lam) (hg : lam < gam)
    (h1 : 0 < e1) (h2 : 0 < e2) (h2' : e2 < 1) (hn : 2 ≤ n)
    (heq : fractionInfected T.avg lam n e1 = fractionInfected T.avg gam n e2) :
    ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD T.avg lam n e1 v * mu T.avg lam (n - v) <
      ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD T.avg gam n e2 v * mu T.avg lam (n - v) :=
  T.core_of_split hl (T.split_self hl) hg h1 h2 h2' hn heq

end GeneralLaw

end Herd
