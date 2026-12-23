import Herd.Core
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Tools for the two herd immunity levels

* `bin g n s`: the mean of `g(X)` for a binomial number `X`; strictly increasing in `s`.
* `gg` is strictly increasing.
* `psi d n x = ∑ d_k (1 - e^(-k x))` (the fraction infected, as a function of the pressure `x` of infection
  from outside) and `MM d n x = ∑ k d_k e^(-k x)` (the threshold parameter of the second epidemic, up to
  the factor `Lam`).
-/

set_option linter.unusedSectionVars false

namespace Herd
open Finset Polynomial

/-! ### Binomial means -/

/-- Mean of `g(X)`, `X` binomial with `n` trials and success probability `s`; one trial at a time. -/
def bin (g : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => g 0
  | n + 1, s => (1 - s) * bin g n s + s * bin (fun k => g (k + 1)) n s

theorem bin_eq_sum {α : Type} [DecidableEq α] (S : Finset α) (g : ℕ → ℝ) (s : ℝ) :
    ∑ K ∈ S.powerset, s ^ #K * (1 - s) ^ (#S - #K) * g #K = bin g #S s := by
  induction S using Finset.induction_on generalizing g with
  | empty => simp [bin]
  | insert a S ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, bin, ← ih, ← ih, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun K hK => ?_
      have h := Finset.card_le_card (Finset.mem_powerset.1 hK)
      rw [show #S + 1 - #K = (#S - #K) + 1 by omega]
      ring
    · refine Finset.sum_congr rfl fun K hK => ?_
      have h : a ∉ K := fun h => ha (Finset.mem_powerset.1 hK h)
      rw [Finset.card_insert_of_notMem h, Nat.add_sub_add_right]
      ring

theorem bin_succ_lt {n : ℕ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {g h : ℕ → ℝ} (hg : ∀ k, g k < h k) :
    bin g n s < bin h n s := by
  induction n generalizing g h with
  | zero => exact hg 0
  | succ n ih =>
    have a := ih hg
    have b := ih fun k => hg (k + 1)
    simp only [bin]
    rcases h0.eq_or_lt with h | h
    · subst h; simpa using a
    · nlinarith [mul_lt_mul_of_pos_left b h, mul_le_mul_of_nonneg_left a.le (sub_nonneg.2 h1)]

theorem bin_mono {n : ℕ} {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (h1 : t ≤ 1) {g : ℕ → ℝ}
    (hg : StrictMono g) : bin g n s ≤ bin g n t ∧ (1 ≤ n → bin g n s < bin g n t) := by
  induction n generalizing g with
  | zero => exact ⟨le_rfl, fun h => absurd h (by omega)⟩
  | succ n ih =>
    have a := (ih hg).1
    have b := (ih (g := fun k => g (k + 1)) fun i j hij => hg (by omega)).1
    have c : bin g n s < bin (fun k => g (k + 1)) n s :=
      bin_succ_lt h0 (hst.le.trans h1) fun k => hg (Nat.lt_succ_self k)
    have : bin g (n + 1) s < bin g (n + 1) t := by
      simp only [bin]
      nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 h1),
        mul_le_mul_of_nonneg_left b (h0.trans hst.le), mul_lt_mul_of_pos_left c (sub_pos.2 hst)]
    exact ⟨this.le, fun _ => this⟩

theorem bin_continuous (g : ℕ → ℝ) (n : ℕ) : Continuous (bin g n) := by
  induction n generalizing g with
  | zero => exact continuous_const
  | succ n ih =>
    have a := ih g
    have b := ih fun k => g (k + 1)
    exact ((continuous_const.sub continuous_id).mul a).add (continuous_id.mul b)

theorem bin_zero (g : ℕ → ℝ) (n : ℕ) : bin g n 0 = g 0 := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp [bin, ih]

theorem bin_one (g : ℕ → ℝ) (n : ℕ) : bin g n 1 = g n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp [bin, ih]

/-- The binomial formula. -/
theorem bin_eq_range (g : ℕ → ℝ) (n : ℕ) (s : ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * s ^ k * (1 - s) ^ (n - k) * g k = bin g n s := by
  have h1 := bin_eq_sum (univ : Finset (Fin n)) g s
  have h2 := Finset.sum_powerset_apply_card (fun k => s ^ k * (1 - s) ^ (n - k) * g k)
    (x := (univ : Finset (Fin n)))
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  rw [← h1, h2]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### `gg` is strictly increasing -/

theorem gg_strictMono {L : ℝ[X] →ₗ[ℝ] ℝ} (hL : Mom L) : StrictMono (gg L) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h1 := Ex_part hL (univ.erase (Fin.last k))
  have h2 := Ex_part hL (univ : Finset (Fin (k + 1)))
  rw [Finset.card_erase_of_mem (mem_univ _)] at h1
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h1 h2
  rw [← h1, ← h2]
  have h3 := Ex_const (wt_sum hL (V := Fin (k + 1))) (1 : ℝ)
  have h4 : Ex (wt L) (fun G : Fin (k + 1) → Finset (Fin (k + 1)) =>
      ∑ j ∈ univ.erase (Fin.last k), (#(anc (univ.erase (Fin.last k)) G j) : ℝ) + 1) ≤
      Ex (wt L) (fun G : Fin (k + 1) → Finset (Fin (k + 1)) => ∑ j, (#(anc univ G j) : ℝ)) := by
    refine Ex_mono _ (wt_nonneg hL) fun G => ?_
    rw [← Finset.sum_erase_add _ _ (mem_univ (Fin.last k))]
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
    · exact_mod_cast Finset.card_le_card (anc_mono (Finset.subset_univ _) G j)
    · exact_mod_cast Finset.card_pos.2 ⟨_, self_mem_anc _ G _⟩
  have h5 : Ex (wt L) (fun G : Fin (k + 1) → Finset (Fin (k + 1)) =>
      ∑ j ∈ univ.erase (Fin.last k), (#(anc (univ.erase (Fin.last k)) G j) : ℝ) + 1) =
      Ex (wt L) (fun G : Fin (k + 1) → Finset (Fin (k + 1)) =>
        ∑ j ∈ univ.erase (Fin.last k), (#(anc (univ.erase (Fin.last k)) G j) : ℝ)) + 1 := by
    simp only [Ex, mul_add, Finset.sum_add_distrib, mul_one] at h3 ⊢
    rw [h3]
  linarith

theorem gg_zero (L : ℝ[X] →ₗ[ℝ] ℝ) : gg L 0 = 0 := by simp [gg, Ex]

/-! ### Two elementary bounds -/

theorem one_sub_exp_lt {u : ℝ} (hu : 0 < u) : 1 - Real.exp (-u) < u := by
  linarith [Real.add_one_lt_exp (neg_ne_zero.2 hu.ne')]

theorem mul_exp_lt {u : ℝ} (hu : 0 < u) : u * Real.exp (-u) < 1 - Real.exp (-u) := by
  have h1 := Real.add_one_lt_exp hu.ne'
  have h2 := Real.exp_pos (-u)
  have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

theorem ratio_lt {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    u * (1 - Real.exp (-v)) < v * (1 - Real.exp (-u)) := by
  have hw : 0 < v - u := sub_pos.2 huv
  have h1 := mul_exp_lt hu
  have h2 := one_sub_exp_lt hw
  have h3 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : 0 < u * Real.exp (-u) := mul_pos hu (Real.exp_pos _)
  rw [h3]
  nlinarith [mul_lt_mul_of_pos_left h1 hw, mul_lt_mul_of_pos_left h2 h4]

/-! ### The functions `psi` and `MM` -/

/-- `∑ d_k (1 - e^(-k x))` -/
noncomputable def psi (d : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range (n + 1), d k * (1 - Real.exp (-(k * x)))

/-- `∑ k d_k e^(-k x)` -/
noncomputable def MM (d : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range (n + 1), d k * (k * Real.exp (-(k * x)))

/-- `d` is a probability law on `1, ..., n` that gives a positive chance to `n`. -/
structure IsLaw (d : ℕ → ℝ) (n : ℕ) : Prop where
  pos_n : 1 ≤ n
  nonneg : ∀ k, 0 ≤ d k
  zero : d 0 = 0
  sum : ∑ k ∈ range (n + 1), d k = 1
  last : 0 < d n

section
variable {d : ℕ → ℝ} {n : ℕ} (h : IsLaw d n)
include h

/-- Termwise strict comparison of sums with weights `d`. -/
theorem IsLaw.sum_lt {f g : ℕ → ℝ} (hfg : ∀ k, 1 ≤ k → f k < g k) :
    ∑ k ∈ range (n + 1), d k * f k < ∑ k ∈ range (n + 1), d k * g k := by
  refine Finset.sum_lt_sum (fun k _ => ?_)
    ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), mul_lt_mul_of_pos_left (hfg n h.pos_n) h.last⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [h.zero]
  · exact mul_le_mul_of_nonneg_left (hfg k hk).le (h.nonneg k)

theorem psi_pos {x : ℝ} (hx : 0 < x) : 0 < psi d n x := by
  have := h.sum_lt (f := fun _ => 0) (g := fun k => 1 - Real.exp (-(k * x))) fun k hk => by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have : Real.exp (-(k * x)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [mul_pos hk' hx])
    linarith
  simpa [psi] using this

theorem psi_lt_one (x : ℝ) : psi d n x < 1 := by
  have := h.sum_lt (f := fun k => 1 - Real.exp (-(k * x))) (g := fun _ => 1) fun k _ => by
    linarith [Real.exp_pos (-(k * x))]
  simpa [psi, h.sum] using this

theorem MM_anti {x y : ℝ} (hxy : x < y) : MM d n y < MM d n x :=
  h.sum_lt fun k hk => by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hk'

theorem mul_MM_lt_psi {x : ℝ} (hx : 0 < x) : x * MM d n x < psi d n x := by
  rw [MM, Finset.mul_sum, psi]
  have := h.sum_lt (f := fun k => k * x * Real.exp (-(k * x))) (g := fun k => 1 - Real.exp (-(k * x)))
    fun k hk => mul_exp_lt (mul_pos (by exact_mod_cast hk) hx)
  refine lt_of_eq_of_lt (Finset.sum_congr rfl fun k _ => ?_) this
  ring

theorem psi_lt {x : ℝ} (hx : 0 < x) : psi d n x < x * MM d n 0 := by
  rw [MM, Finset.mul_sum, psi]
  have := h.sum_lt (f := fun k => 1 - Real.exp (-(k * x))) (g := fun k => k * x)
    fun k hk => one_sub_exp_lt (mul_pos (by exact_mod_cast hk) hx)
  refine lt_of_lt_of_eq this (Finset.sum_congr rfl fun k _ => ?_)
  simp; ring

/-- `psi x / x` is strictly decreasing. -/
theorem psi_ratio {x y : ℝ} (hx : 0 < x) (hxy : x < y) : x * psi d n y < y * psi d n x := by
  rw [psi, psi, Finset.mul_sum, Finset.mul_sum]
  have := h.sum_lt (f := fun k => x * (1 - Real.exp (-(k * y)))) (g := fun k => y * (1 - Real.exp (-(k * x))))
    fun k hk => by
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have := ratio_lt (mul_pos hk' hx) (mul_lt_mul_of_pos_left hxy hk')
      exact lt_of_mul_lt_mul_left (by linarith) hk'.le
  refine lt_of_eq_of_lt (Finset.sum_congr rfl fun k _ => ?_)
    (lt_of_lt_of_eq this (Finset.sum_congr rfl fun k _ => ?_)) <;> ring

omit h in
theorem psi_continuous : Continuous (psi d n) := by
  unfold psi; fun_prop

omit h in
theorem MM_continuous : Continuous (MM d n) := by
  unfold MM; fun_prop

theorem MM_le {x : ℝ} (hx : 0 ≤ x) : MM d n x ≤ n * Real.exp (-x) := by
  have : (n : ℝ) * Real.exp (-x) = ∑ k ∈ range (n + 1), d k * (n * Real.exp (-x)) := by
    rw [← Finset.sum_mul, h.sum, one_mul]
  rw [this, MM]
  refine Finset.sum_le_sum fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0; simp [h.zero]
  · have h1 : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 (Real.exp_le_exp.2 (by nlinarith))
      (Real.exp_pos _).le (by positivity)) (h.nonneg k)

/-- The critical pressure: there is `x > 0` with `Lam * MM x = 1`. -/
theorem exists_critical {Lam : ℝ} (hLam : 0 < Lam) (hR : 1 < Lam * MM d n 0) :
    ∃ x, 0 < x ∧ Lam * MM d n x = 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.pos_n
  have hu : 0 < Lam * n := mul_pos hLam hn
  have h1 : Lam * MM d n (Lam * n) < 1 := by
    have a := mul_le_mul_of_nonneg_left (MM_le h hu.le) hLam.le
    have b := mul_exp_lt hu
    have c := Real.exp_pos (-(Lam * n))
    nlinarith
  have hcont : ContinuousOn (fun x => Lam * MM d n x) (Set.Icc 0 (Lam * n)) :=
    (continuous_const.mul MM_continuous).continuousOn
  obtain ⟨x, hx, hx1⟩ := intermediate_value_Icc' hu.le hcont ⟨h1.le, hR.le⟩
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hx1⟩
  rintro rfl
  simp only at hx1
  linarith

/-- The final size equation has a solution when `κ R_* > 1` (here `Lam` includes the factor `κ`). -/
theorem exists_size {Lam : ℝ} (hLam : 0 < Lam) (hR : 1 < Lam * MM d n 0) :
    ∃ x, 0 < x ∧ x = Lam * psi d n x := by
  obtain ⟨x0, hx0, hx1⟩ := exists_critical h hLam hR
  have h1 : x0 < Lam * psi d n x0 := by
    have := mul_lt_mul_of_pos_left (mul_MM_lt_psi h hx0) hLam
    calc x0 = x0 * (Lam * MM d n x0) := by rw [hx1, mul_one]
      _ = Lam * (x0 * MM d n x0) := by ring
      _ < _ := this
  have h2 : ∀ x, Lam * psi d n x < Lam := fun x => by
    have := mul_lt_mul_of_pos_left (psi_lt_one h x) hLam
    linarith
  have hcont : ContinuousOn (fun x => Lam * psi d n x - x) (Set.Icc x0 Lam) :=
    ((continuous_const.mul psi_continuous).sub continuous_id).continuousOn
  obtain ⟨x, hx, hx2⟩ := intermediate_value_Icc' (h1.trans (h2 _)).le hcont
    ⟨(sub_neg.2 (h2 Lam)).le, (sub_pos.2 h1).le⟩
  exact ⟨x, hx0.trans_le hx.1, (sub_eq_zero.1 hx2).symm⟩

end

end Herd
