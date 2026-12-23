import Herd.Levels
import Mathlib.Algebra.BigOperators.Field

/-!
# From the definitions in `Herd/Statement.lean` to the formulas of the proof

`Rep avg lamL L` says that `L` gives the means of polynomials in `r = e^(-lamL T)`. Under this
assumption the core inequality and all facts about the two levels are proved here; `Herd/Main.lean`
and `Herd/General.lean` only check the assumption for concrete and for general infectious periods.
-/

set_option linter.unusedSectionVars false

namespace Herd
open Finset Polynomial

/-- `L` and `avg` agree on polynomials in `r = e^(-lamL t)`. -/
def Rep (avg : (ℝ → ℝ) → ℝ) (lamL : ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) : Prop :=
  ∀ p : ℝ[X], avg (fun t => p.eval (Real.exp (-(lamL * t)))) = L p

section
variable {avg : (ℝ → ℝ) → ℝ} {lamL : ℝ} {L : ℝ[X] →ₗ[ℝ] ℝ} (hr : Rep avg lamL L)
include hr

theorem graphProb_eq {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V) :
    graphProb avg lamL G = ∏ i, wt L i (G i) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [wt, ← hr]
  congr 1
  funext t
  rw [eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h2 : i = j
  · subst h2
    by_cases h1 : i ∈ G i <;> simp [contactProb, h1]
  · by_cases h1 : j ∈ G i <;> simp [contactProb, h1, h2]

theorem mu_eq (k : ℕ) : (k : ℝ) * mu avg lamL k = gg L k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [gg_zero]
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [mu, gg, Ex, Finset.mul_sum]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [graphProb_eq hr, sum_infected_eq]
    field_simp

/-- The mean of a function of the number infected. -/
theorem PD_mean (n : ℕ) (p : ℝ) (F : ℕ → ℝ) :
    ∑ v ∈ range (n + 1), F v * PD avg lamL n p v =
      Ex (wt L) (fun G : Fin n → Finset (Fin n) => ∑ A : Finset (Fin n),
        (1 - p) ^ #A * p ^ (Fintype.card (Fin n) - #A) * F #(infected G A)) := by
  simp only [PD, Finset.mul_sum, Ex, Fintype.card_fin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hmem : #(infected G A) ∈ range (n + 1) := by
    have := Finset.card_le_univ (infected G A)
    rw [Fintype.card_fin] at this
    exact Finset.mem_range.2 (Nat.lt_succ_of_le this)
  rw [Finset.sum_eq_single_of_mem _ hmem fun v _ hv => by rw [ite_eq_right (Ne.symm hv), mul_zero],
    ite_eq_left rfl, graphProb_eq hr]
  ring

omit hr in
theorem card_escaped {n : ℕ} (G : Fin n → Finset (Fin n)) (A : Finset (Fin n)) :
    #(infected G A)ᶜ = n - #(infected G A) ∧ (#(infected G A)ᶜ : ℝ) = n - #(infected G A) := by
  have h := Finset.card_add_card_compl (infected G A)
  rw [Fintype.card_fin] at h
  refine ⟨by omega, ?_⟩
  have : (#(infected G A) : ℝ) + #(infected G A)ᶜ = n := by exact_mod_cast h
  linarith

variable (hL : Mom L)

variable (L) in
/-- `dd L n k`: the chance that a member has exactly `k` possible infectors (himself included). -/
noncomputable def dd (n k : ℕ) : ℝ :=
  Ex (wt L) (fun G : Fin n → Finset (Fin n) => ∑ j, if #(anc univ G j) = k then (1 : ℝ) else 0) / n

omit hr in
theorem dd_mean {n : ℕ} (θ : ℕ → ℝ) :
    ∑ k ∈ range (n + 1), dd L n k * θ k =
      Ex (wt L) (fun G : Fin n → Finset (Fin n) => ∑ j, θ #(anc univ G j)) / n := by
  have h1 : ∀ k, dd L n k * θ k = Ex (wt L) (fun G : Fin n → Finset (Fin n) =>
      θ k * ∑ j, if #(anc univ G j) = k then (1 : ℝ) else 0) / n := by
    intro k; rw [Ex_mul_left, dd]; ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, ← Finset.sum_div, ← Ex_sum]
  congr 1
  refine Ex_congr _ fun G => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmem : #(anc univ G j) ∈ range (n + 1) := by
    have := Finset.card_le_univ (anc univ G j)
    rw [Fintype.card_fin] at this
    exact Finset.mem_range.2 (Nat.lt_succ_of_le this)
  rw [Finset.sum_eq_single_of_mem _ hmem fun v _ hv => by rw [ite_eq_right (Ne.symm hv), mul_zero],
    ite_eq_left rfl, mul_one]

omit hr in
include hL in
theorem dd_law {n : ℕ} (hn : 1 ≤ n) : IsLaw (dd L n) n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnonneg : ∀ k, 0 ≤ dd L n k := fun k =>
    div_nonneg (Ex_nonneg _ (wt_nonneg hL) fun G => Finset.sum_nonneg fun j _ => by
      split_ifs <;> norm_num) hn0.le
  refine ⟨hn, hnonneg, ?_, ?_, ?_⟩
  · have : ∀ G : Fin n → Finset (Fin n), ∑ j, (if #(anc univ G j) = 0 then (1 : ℝ) else 0) = 0 := by
      intro G
      refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
      exact (Finset.card_pos.2 ⟨j, self_mem_anc _ G j⟩).ne'
    rw [dd, Ex_congr _ this, Ex_const (wt_sum hL), zero_div]
  · have h := dd_mean (L := L) (n := n) fun _ => 1
    simp only [mul_one] at h
    rw [h, Ex_const (wt_sum hL)]
    simp [hn0.ne']
  · refine div_pos ?_ hn0
    have j0 : Fin n := ⟨0, hn⟩
    refine (aa_univ_pos hL j0).trans_le (Ex_mono _ (wt_nonneg hL) fun G => ?_)
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => if #(anc univ G j) = n then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (mem_univ j0))
    by_cases h : anc univ G j0 = univ
    · simp [h]
    · simp only [h, ite_false]; split_ifs <;> norm_num

include hL

/-- The fraction infected. -/
theorem fraction_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    fractionInfected avg lamL n (Real.exp (-x)) = psi (dd L n) n x := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set p := Real.exp (-x) with hp
  have h1 := PD_mean hr n p fun v => (v / n : ℝ)
  have h2 := epi_card (V := Fin n) (L := L) p
  have h3 := (dd_law hL hn).sum
  have h4 : ∀ G : Fin n → Finset (Fin n), ∑ A : Finset (Fin n),
      (1 - p) ^ #A * p ^ (Fintype.card (Fin n) - #A) * (#(infected G A) / n : ℝ) =
      ∑ A : Finset (Fin n), (1 - p) ^ #A * p ^ (Fintype.card (Fin n) - #A) * (1 : ℝ) -
      (n : ℝ)⁻¹ * ∑ A : Finset (Fin n), (1 - p) ^ #A * p ^ (Fintype.card (Fin n) - #A) *
        (#(infected G A)ᶜ : ℝ) := by
    intro G
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [(card_escaped G A).2]
    field_simp; ring
  have h5 : ∑ A : Finset (Fin n), (1 - p) ^ #A * p ^ (Fintype.card (Fin n) - #A) * (1 : ℝ) = 1 := by
    simpa using sum_outside_avoid (V := Fin n) p ∅
  have h6 : Ex (wt L) (fun G : Fin n → Finset (Fin n) => (1 : ℝ) -
      (n : ℝ)⁻¹ * ∑ A : Finset (Fin n), (1 - p) ^ #A * p ^ (Fintype.card (Fin n) - #A) *
        (#(infected G A)ᶜ : ℝ)) = 1 - (n : ℝ)⁻¹ * Ex (wt L)
        (fun G : Fin n → Finset (Fin n) => ∑ A : Finset (Fin n),
          (1 - p) ^ #A * p ^ (Fintype.card (Fin n) - #A) * (#(infected G A)ᶜ : ℝ)) := by
    have := Ex_const (wt_sum hL (V := Fin n)) (1 : ℝ)
    rw [← Ex_mul_left]
    simp only [Ex, mul_sub, Finset.sum_sub_distrib] at this ⊢
    rw [this]
  rw [fractionInfected, h1, Ex_congr _ h4]
  simp only [h5]
  rw [h6, h2, psi]
  have h7 := dd_mean (L := L) (n := n) fun k => p ^ k
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h3]
  rw [inv_mul_eq_div, ← h7]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hp, ← Real.exp_natCast_mul]
  congr 2; ring

omit hL in
theorem weight_mu {n : ℕ} (hn : 1 ≤ n) {v : ℕ} (hv : v ≤ n) :
    (1 - v / n : ℝ) * mu avg lamL (n - v) = gg L (n - v) / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [← mu_eq hr, Nat.cast_sub hv]
  field_simp

/-- The threshold sum of the second epidemic, as a mean over possible infectors. -/
theorem second_eq_Ex {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD avg lamL n p v * mu avg lamL (n - v) =
      Ex (wt L) (fun G : Fin n → Finset (Fin n) => ∑ j, (#(anc univ G j) : ℝ) * p ^ #(anc univ G j)) / n := by
  have h1 : ∀ v ∈ range (n + 1), (1 - v / n : ℝ) * PD avg lamL n p v * mu avg lamL (n - v) =
      gg L (n - v) / n * PD avg lamL n p v := by
    intro v hv
    rw [← weight_mu hr hn (Nat.lt_succ_iff.1 (Finset.mem_range.1 hv))]; ring
  rw [Finset.sum_congr rfl h1, PD_mean hr n p fun v => gg L (n - v) / n, ← epi_gg hL, div_eq_inv_mul,
    ← Ex_mul_left]
  refine Ex_congr _ fun G => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [(card_escaped G A).1]; ring

theorem second_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD avg lamL n (Real.exp (-x)) v * mu avg lamL (n - v) =
      MM (dd L n) n x := by
  rw [second_eq_Ex hr hL hn, ← dd_mean (L := L) (n := n) fun k => (k : ℝ) * Real.exp (-x) ^ k, MM]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Real.exp_natCast_mul]
  congr 3; ring

omit hL in
theorem mu_eq_MM {n : ℕ} (hn : 1 ≤ n) : mu avg lamL n = MM (dd L n) n 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h := dd_mean (L := L) (n := n) fun k => (k : ℝ)
  have h2 : MM (dd L n) n 0 = ∑ k ∈ range (n + 1), dd L n k * (k : ℝ) := by simp [MM]
  rw [h2, h, ← gg, ← mu_eq hr]
  field_simp

omit hL in
/-- The threshold sum after vaccination, as a binomial mean. -/
theorem vaccine_eq {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PU n c v * mu avg lamL (n - v) = bin (gg L) n (1 - c) / n := by
  rw [← bin_eq_range, ← Finset.sum_range_reflect, Finset.sum_div]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' : v ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hv)
  have h1 : (1 - (n - v : ℕ) / n : ℝ) * PU n c (n - v) * mu avg lamL (n - (n - v)) =
      PU n c (n - v) * (gg L (n - (n - v)) / n) := by
    rw [← weight_mu hr hn (Nat.sub_le n v)]; ring
  rw [show n + 1 - 1 - v = n - v by omega, h1, PU, Nat.choose_symm hv', Nat.sub_sub_self hv', sub_sub_cancel]
  ring

/-- **The core inequality**, in the notation of the statement file. -/
theorem core_ineq {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PU n (fractionInfected avg lamL n p) v * mu avg lamL (n - v) <
      ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD avg lamL n p v * mu avg lamL (n - v) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [vaccine_eq hr hn1, second_eq_Ex hr hL hn1]
  refine div_lt_div_of_pos_right ?_ hn0
  have hx : p = Real.exp (-(-Real.log p)) := by rw [neg_neg, Real.exp_log hp0]
  have hs : (Fintype.card (Fin n) : ℝ) * (1 - fractionInfected avg lamL n p) =
      Ex (wt L) (fun G : Fin n → Finset (Fin n) => ∑ j, p ^ #(anc univ G j)) := by
    have h7 := dd_mean (L := L) (n := n) fun k => p ^ k
    have h3 := (dd_law hL hn1).sum
    have h8 : fractionInfected avg lamL n p = 1 - ∑ k ∈ range (n + 1), dd L n k * p ^ k := by
      conv_lhs => rw [hx]
      rw [fraction_eq hr hL hn1, psi]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h3]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      conv_rhs => rw [hx]
      rw [← Real.exp_natCast_mul]
      congr 2; ring
    rw [h8, h7, Fintype.card_fin]
    field_simp
    ring
  have h := core_pairs (V := Fin n) hL hp0 hp1 (by simpa using hn) hs
  have h2 := bin_eq_sum (univ : Finset (Fin n)) (gg L) (1 - fractionInfected avg lamL n p)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h h2
  rwa [h2] at h

/-! ### The two levels -/

variable {Lam : ℝ} (hLam : 0 < Lam) {n : ℕ} (hn : 2 ≤ n)

omit hL in
theorem Rstar_eq (hn1 : 1 ≤ n) : Rstar avg lamL Lam n = Lam * MM (dd L n) n 0 := by
  rw [Rstar, mu_eq_MM hr hn1]

omit hL in
theorem RU_eq (hn1 : 1 ≤ n) (c : ℝ) : RU avg lamL Lam n c = Lam * (bin (gg L) n (1 - c) / n) := by
  rw [RU, vaccine_eq hr hn1]

theorem RDI_eq (hn1 : 1 ≤ n) (κ z : ℝ) :
    RDI avg lamL Lam n (escape Lam κ z) = Lam * MM (dd L n) n (κ * Lam * z) := by
  rw [RDI, escape, second_eq hr hL hn1]

theorem size_iff (hn1 : 1 ≤ n) (κ z : ℝ) :
    IsEpidemicSize avg lamL Lam n κ z ↔ 0 < z ∧ z < 1 ∧ z = psi (dd L n) n (κ * Lam * z) := by
  rw [IsEpidemicSize, escape, fraction_eq hr hL hn1]

include hLam hn

/-- `R_U` is strictly decreasing on `[0, 1]`. -/
theorem RU_anti {c c' : ℝ} (h0 : 0 ≤ c) (h : c < c') (h1 : c' ≤ 1) :
    RU avg lamL Lam n c' < RU avg lamL Lam n c := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [RU_eq hr hn1, RU_eq hr hn1]
  refine mul_lt_mul_of_pos_left (div_lt_div_of_pos_right ?_ hn0) hLam
  exact (bin_mono (by linarith) (by linarith) (by linarith) (gg_strictMono hL)).2 hn1

theorem vaccine_exists (hR : 1 < Rstar avg lamL Lam n) : ∃! c, IsVaccineLevel avg lamL Lam n c := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h0 : RU avg lamL Lam n 0 = Rstar avg lamL Lam n := by
    rw [RU_eq hr hn1, sub_zero, bin_one, Rstar, ← mu_eq hr]
    field_simp
  have h1 : RU avg lamL Lam n 1 = 0 := by
    rw [RU_eq hr hn1, sub_self, bin_zero, gg_zero]; simp
  have hcont : ContinuousOn (RU avg lamL Lam n) (Set.Icc 0 1) := by
    have : RU avg lamL Lam n = fun c => Lam * (bin (gg L) n (1 - c) / n) := funext fun c => RU_eq hr hn1 c
    rw [this]
    exact (continuous_const.mul
      (((bin_continuous _ _).comp (continuous_const.sub continuous_id)).div_const _)).continuousOn
  obtain ⟨c, hc, hc1⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcont
    (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨by rw [h1]; norm_num, by rw [h0]; exact hR.le⟩)
  refine ⟨c, ⟨hc.1, hc.2, hc1⟩, ?_⟩
  rintro c' ⟨h2, h3, h4⟩
  rcases lt_trichotomy c' c with h | h | h
  · have := RU_anti hr hL hLam hn h2 h hc.2
    linarith
  · exact h
  · have := RU_anti hr hL hLam hn hc.1 h h3
    linarith

/-- For every `κ > 1 / R_*` the final size equation has exactly one nonzero solution. -/
theorem size_exists {κ : ℝ} (hκ : 0 < κ) (hR : 1 < κ * Rstar avg lamL Lam n) :
    ∃! z, IsEpidemicSize avg lamL Lam n κ z := by
  have hn1 : 1 ≤ n := by omega
  have hd := dd_law hL hn1
  have hK : 0 < κ * Lam := mul_pos hκ hLam
  rw [Rstar_eq hr hn1, ← mul_assoc] at hR
  obtain ⟨x, hx0, hx⟩ := exists_size hd hK hR
  refine ⟨psi (dd L n) n x, ?_, ?_⟩
  · refine (size_iff hr hL hn1 κ _).2 ⟨psi_pos hd hx0, psi_lt_one hd x, ?_⟩
    rw [← hx]
  · intro z hz
    obtain ⟨hz0, _, hz1⟩ := (size_iff hr hL hn1 κ _).1 hz
    set y := κ * Lam * z with hy
    have hy0 : 0 < y := mul_pos hK hz0
    have hyx : y = x := by
      by_contra hne
      have e1 : y * psi (dd L n) n x = x * psi (dd L n) n y := by
        calc _ = κ * Lam * psi (dd L n) n y * psi (dd L n) n x := by rw [← hz1]
          _ = (κ * Lam * psi (dd L n) n x) * psi (dd L n) n y := by ring
          _ = _ := by rw [← hx]
      rcases lt_or_gt_of_ne hne with h | h
      · have := psi_ratio hd hy0 h; linarith
      · have := psi_ratio hd hx0 h; linarith
    rw [hz1, hyx]

/-- If `κ R_* ≤ 1` there is no large epidemic. -/
theorem size_not_exists {κ : ℝ} (hκ : 0 < κ) (hR : κ * Rstar avg lamL Lam n ≤ 1) (z : ℝ) :
    ¬ IsEpidemicSize avg lamL Lam n κ z := by
  intro hz
  have hn1 : 1 ≤ n := by omega
  have hd := dd_law hL hn1
  have hK : 0 < κ * Lam := mul_pos hκ hLam
  rw [Rstar_eq hr hn1, ← mul_assoc] at hR
  obtain ⟨hz0, _, hz1⟩ := (size_iff hr hL hn1 κ _).1 hz
  have hy0 := mul_pos hK hz0
  have h1 := psi_lt hd hy0
  rw [← hz1] at h1
  nlinarith

/-- There is a critical `κ̂` in `(1 / R_*, 1)`: the second epidemic is above threshold for smaller `κ`, below
threshold for larger `κ`. -/
theorem kappa_exists (hR : 1 < Rstar avg lamL Lam n) :
    ∃ κ', 1 / Rstar avg lamL Lam n < κ' ∧ κ' < 1 ∧ (∃ z, IsEpidemicSize avg lamL Lam n κ' z) ∧
      ∀ κ z, 0 < κ → IsEpidemicSize avg lamL Lam n κ z →
        (RDI avg lamL Lam n (escape Lam κ z) ≤ 1 ↔ κ' ≤ κ) ∧
        (RDI avg lamL Lam n (escape Lam κ z) = 1 ↔ κ = κ') := by
  have hn1 : 1 ≤ n := by omega
  have hd := dd_law hL hn1
  have hR' := hR
  rw [Rstar_eq hr hn1] at hR'
  obtain ⟨x, hx0, hx⟩ := exists_critical hd hLam hR'
  have hp := psi_pos hd hx0
  have hLp : 0 < Lam * psi (dd L n) n x := mul_pos hLam hp
  have hK : x / (Lam * psi (dd L n) n x) * Lam * psi (dd L n) n x = x := by field_simp
  refine ⟨x / (Lam * psi (dd L n) n x), ?_, ?_, ⟨psi (dd L n) n x, ?_⟩, ?_⟩
  · rw [Rstar_eq hr hn1, div_lt_div_iff₀ (by linarith) hLp]
    have := mul_lt_mul_of_pos_left (psi_lt hd hx0) hLam
    linarith
  · rw [div_lt_one hLp]
    have := mul_lt_mul_of_pos_left (mul_MM_lt_psi hd hx0) hLam
    calc x = x * (Lam * MM (dd L n) n x) := by rw [hx, mul_one]
      _ = Lam * (x * MM (dd L n) n x) := by ring
      _ < _ := this
  · refine (size_iff hr hL hn1 _ _).2 ⟨hp, psi_lt_one hd x, ?_⟩
    rw [hK]
  · intro κ z hκ hz
    obtain ⟨hz0, _, hz1⟩ := (size_iff hr hL hn1 κ _).1 hz
    rw [RDI_eq hr hL hn1]
    set y := κ * Lam * z with hy
    have hy0 : 0 < y := mul_pos (mul_pos hκ hLam) hz0
    have hκy : κ = y / (Lam * psi (dd L n) n y) := by
      rw [← hz1, hy]; field_simp
    have hpy := psi_pos hd hy0
    have hLpy : 0 < Lam * psi (dd L n) n y := mul_pos hLam hpy
    -- everything is monotone in the pressure
    have hlt : ∀ {a b : ℝ}, 0 < a → a < b →
        a / (Lam * psi (dd L n) n a) < b / (Lam * psi (dd L n) n b) := by
      intro a b ha hab
      rw [div_lt_div_iff₀ (mul_pos hLam (psi_pos hd ha)) (mul_pos hLam (psi_pos hd (ha.trans hab)))]
      have := mul_lt_mul_of_pos_left (psi_ratio hd ha hab) hLam
      linarith
    rcases lt_trichotomy y x with h | h | h
    · have h1 := mul_lt_mul_of_pos_left (MM_anti hd h) hLam
      have h2 := hlt hy0 h
      rw [hx] at h1; rw [← hκy] at h2
      exact ⟨⟨fun h => absurd h h1.not_ge, fun h => absurd h h2.not_ge⟩,
        ⟨fun h => absurd h h1.ne', fun h => absurd h h2.ne⟩⟩
    · rw [h, hx]
      rw [h] at hκy
      exact ⟨⟨fun _ => hκy.symm.le, fun _ => le_rfl⟩, ⟨fun _ => hκy, fun _ => rfl⟩⟩
    · have h1 := mul_lt_mul_of_pos_left (MM_anti hd h) hLam
      have h2 := hlt hx0 h
      rw [hx] at h1; rw [← hκy] at h2
      exact ⟨⟨fun _ => h2.le, fun _ => h1.le⟩, ⟨fun h => absurd h h1.ne, fun h => absurd h h2.ne'⟩⟩

theorem disease_exists (hR : 1 < Rstar avg lamL Lam n) : ∃! h, IsDiseaseLevel avg lamL Lam n h := by
  have hR0 : 0 < 1 / Rstar avg lamL Lam n := by positivity
  obtain ⟨κ', h1, h2, ⟨z, hz⟩, h3⟩ := kappa_exists hr hL hLam hn hR
  have hκ' : 0 < κ' := hR0.trans h1
  refine ⟨z, ⟨κ', h1, h2, hz, ((h3 κ' z hκ' hz).2).2 rfl⟩, ?_⟩
  rintro h ⟨κ, h4, _, h6, h7⟩
  have hκ : κ = κ' := ((h3 κ h (hR0.trans h4) h6).2).1 h7
  subst hκ
  have : 1 < κ * Rstar avg lamL Lam n := by
    rwa [div_lt_iff₀ (by linarith)] at h4
  exact (size_exists hr hL hLam hn hκ' this).unique h6 hz

theorem disease_gt_vaccine (hR : 1 < Rstar avg lamL Lam n) {hC hD : ℝ}
    (h1 : IsVaccineLevel avg lamL Lam n hC) (h2 : IsDiseaseLevel avg lamL Lam n hD) : hC < hD := by
  obtain ⟨κ, h3, _, h5, h6⟩ := h2
  have hκ : 0 < κ := lt_trans (by positivity) h3
  have he0 : 0 < escape Lam κ hD := Real.exp_pos _
  have he1 : escape Lam κ hD < 1 :=
    Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 (mul_pos (mul_pos hκ hLam) h5.1))
  have h7 := mul_lt_mul_of_pos_left (core_ineq hr hL hn he0 he1) hLam
  rw [← h5.2.2] at h7
  have h8 : RU avg lamL Lam n hD < 1 := h6 ▸ h7
  by_contra hcon
  push Not at hcon
  rcases hcon.eq_or_lt with h | h
  · rw [h, h1.2.2] at h8; linarith
  · have := RU_anti hr hL hLam hn h5.1.le h h1.2.1
    rw [h1.2.2] at this; linarith

end

end Herd
