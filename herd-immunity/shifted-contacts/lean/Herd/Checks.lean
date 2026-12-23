import Herd.Main

/-!
# Checks of the definitions

The definitions of `Herd/Statement.lean` are compared with other descriptions of the same quantities:
* `graphProb_explicit`: the chance of a contact pattern, written with one period for every member;
* `graphProb_total`, `PD_total`: the chances add up to 1;
* `mu_fixed`: `μ_k` does not depend on which member is infected first;
* `paper_2_5`: `P` satisfies the equations (2.5) of Ball, Critcher, Neal and Sirl (J. Math. Biol. 87 (2023) 83),
  which determine it;
* `paper_2_2`: `μ_n` is given by the formula (2.2) of that paper;
* `size_unique`: a first epidemic with given rates has at most one size;
* `contacts_fixed`: the factor `L(κ)` keeps the mean total number of contacts fixed.
None of this is used in the proof of the theorems.
-/

set_option linter.unusedSectionVars false

namespace Herd
open Finset Polynomial

/-- The chance of a contact pattern: sum over all choices `τ` of the members' infectious periods. -/
theorem graphProb_explicit (T : PeriodLaw) (lamL : ℝ) {V : Type} [Fintype V] [DecidableEq V]
    (G : V → Finset V) :
    graphProb T.avg lamL G = ∑ τ ∈ Fintype.piFinset fun _ : V => T.values, (∏ i, T.prob (τ i)) *
      ∏ i, ∏ j, if j ∈ G i then contactProb lamL (τ i) i j else 1 - contactProb lamL (τ i) i j := by
  simp only [graphProb, PeriodLaw.avg, Finset.prod_univ_sum, Finset.prod_mul_distrib]

/-! ### The checks, for the laws of the statement file -/

section
variable (T : PeriodLaw) {lamL : ℝ} (hl : 0 < lamL)
include hl

/-- The paper's `φ(θ) = E[e^(-θ T)]`, at `θ = k lamL`. -/
theorem phi_eq (k : ℕ) : phi (T.toGeneral.moment hl) k = T.avg fun t => Real.exp (-(k * lamL * t)) := by
  rw [phi, ← T.toGeneral.rep hl]
  show T.avg _ = _
  congr 1
  funext t
  rw [eval_pow, eval_X, ← Real.exp_natCast_mul]
  congr 1; ring

/-- The chances of all contact patterns add up to 1. -/
theorem graphProb_total (V : Type) [Fintype V] [DecidableEq V] :
    ∑ G : V → Finset V, graphProb T.avg lamL G = 1 :=
  graphProb_total' (T.toGeneral.rep hl) (T.toGeneral.mom hl)

/-- The chances of 0, 1, ..., n infected members add up to 1. -/
theorem PD_total (n : ℕ) (esc : ℝ) : ∑ v ∈ range (n + 1), PD T.avg lamL n esc v = 1 :=
  PD_total' (T.toGeneral.rep hl) (T.toGeneral.mom hl) n esc

/-- `μ_k` is also the mean outbreak size when a fixed member `i` is infected first. -/
theorem mu_fixed {k : ℕ} (i : Fin k) :
    mu T.avg lamL k = ∑ G : Fin k → Finset (Fin k), graphProb T.avg lamL G * #(infected G {i}) :=
  mu_fixed' (T.toGeneral.rep hl) (T.toGeneral.mom hl) i

/-- **Equation (2.5) of the paper of 2023** (Addy, Longini and Haber): these equations determine `P^D`. -/
theorem paper_2_5 {n v : ℕ} (hv : v ≤ n) {esc : ℝ} (he : 0 < esc) :
    ∑ i ∈ range (v + 1), ((n - i).choose (v - i) : ℝ) * (PD T.avg lamL n esc i /
      ((T.avg fun t => Real.exp (-((n - v : ℕ) * lamL * t))) ^ i * esc ^ (n - v))) = n.choose v := by
  rw [← phi_eq T hl]
  have hf := phi_pos (T.toGeneral.mom hl) (n - v)
  set f := phi (T.toGeneral.moment hl) (n - v) with hfdef
  have h := triangular (T.toGeneral.rep hl) (T.toGeneral.mom hl) n (n - v) esc
  rw [← hfdef, Nat.choose_symm hv, Nat.sub_sub_self hv] at h
  have hc : 0 < esc ^ (n - v) * f ^ v := by positivity
  rw [← mul_div_cancel_right₀ ((n.choose v : ℝ)) hc.ne', ← h, Finset.sum_div,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hv))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ v := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e1 : (n - i).choose (n - v) = (n - i).choose (v - i) := by
      rw [← Nat.choose_symm (by omega : n - v ≤ n - i)]; congr 1; omega
    have e2 : f ^ v = f ^ (n - i - (n - v)) * f ^ i := by rw [← pow_add]; congr 1; omega
    rw [show T.toGeneral.avg = T.avg from rfl, e1, e2]
    field_simp
  · intro i hi hi'
    simp only [Finset.mem_range] at hi hi'
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- **Equation (2.2) of the paper of 2023** (Ball 1986): `μ_n` from the numbers `β_k`. -/
theorem paper_2_2 {β : ℕ → ℝ}
    (hβ : ∀ k, 1 ≤ k → ∑ i ∈ Icc 1 k, (k.choose i : ℝ) * β i *
      (T.avg fun t => Real.exp (-(i * lamL * t))) ^ (k - i) = k) {n : ℕ} (hn : 1 ≤ n) :
    mu T.avg lamL n = n - ∑ k ∈ Icc 1 (n - 1), ((n - 1).choose k : ℝ) * β k *
      (T.avg fun t => Real.exp (-(k * lamL * t))) ^ (n - k) := by
  simp only [← phi_eq T hl] at hβ ⊢
  exact mu_formula (T.toGeneral.rep hl) (T.toGeneral.mom hl) hβ hn

end

/-- For given rates the final size equation has at most one nonzero solution. -/
theorem size_unique (T : PeriodLaw) {loc Lam κ z z' : ℝ} {n : ℕ} (hl : 0 < loc) (hLam : 0 < Lam) (hκ : 0 < κ)
    (hn : 2 ≤ n) (h : IsEpidemicSize T.avg loc Lam n κ z) (h' : IsEpidemicSize T.avg loc Lam n κ z') : z = z' := by
  have hr := T.toGeneral.rep hl
  have hL := T.toGeneral.mom hl
  rcases lt_or_ge 1 (κ * Rstar T.avg loc Lam n) with hR | hR
  · exact (size_exists hr hL hLam hn hκ hR).unique h h'
  · exact absurd h (size_not_exists hr hL hLam hn hκ hR z)

/-- With the local rate `L(κ) λ_L` and the global rate `κ λ_G`, the mean total number of contacts is that of the
unrestricted epidemic. -/
theorem contacts_fixed {lamG lamL ET κ : ℝ} {n : ℕ} (hl : 0 < lamL) (hn : 2 ≤ n) :
    (κ * lamG + (n - 1) * (boost lamG lamL n κ * lamL)) * ET = (lamG + (n - 1) * lamL) * ET := by
  have h1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [boost_mul hl hn]
  field_simp
  ring

end Herd
