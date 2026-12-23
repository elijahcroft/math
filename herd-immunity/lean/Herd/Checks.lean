import Herd.Main

/-!
# Checks of the definitions

The definitions of `Herd/Statement.lean` are compared with other descriptions of the same quantities:
* `graphProb_explicit`: the chance of a contact pattern, written with one period for every member;
* `graphProb_total`, `PD_total`: the chances add up to 1;
* `mu_fixed`: `μ_k` does not depend on which member is infected first;
* `paper_2_5`: `P^D` satisfies the equations (2.5) of the paper, which determine it;
* `paper_2_2`: `μ_n` is given by the formula (2.2) of the paper.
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

section
variable {avg : (ℝ → ℝ) → ℝ} {lamL : ℝ} {L : ℝ[X] →ₗ[ℝ] ℝ} (hr : Rep avg lamL L) (hL : Mom L)
include hr hL

theorem graphProb_total' {V : Type} [Fintype V] [DecidableEq V] :
    ∑ G : V → Finset V, graphProb avg lamL G = 1 := by
  have := Ex_const (wt_sum hL (V := V)) (1 : ℝ)
  simpa [Ex, graphProb_eq hr] using this

theorem PD_total' (n : ℕ) (p : ℝ) : ∑ v ∈ range (n + 1), PD avg lamL n p v = 1 := by
  have h := PD_mean hr n p fun _ => 1
  have h5 : ∑ A : Finset (Fin n), (1 - p) ^ #A * p ^ (Fintype.card (Fin n) - #A) * (1 : ℝ) = 1 := by
    simpa using sum_outside_avoid (V := Fin n) p ∅
  simp only [one_mul, h5] at h
  rw [h, Ex_const (wt_sum hL)]

/-- The mean outbreak size does not depend on who is infected first. -/
theorem mu_fixed' {k : ℕ} (i : Fin k) :
    mu avg lamL k = ∑ G : Fin k → Finset (Fin k), graphProb avg lamL G * #(infected G {i}) := by
  have hinf : ∀ (G : Fin k → Finset (Fin k)) (i : Fin k), (#(infected G {i}) : ℝ) =
      ∑ j, if i ∈ anc univ G j then (1 : ℝ) else 0 := by
    intro G i
    rw [Finset.sum_boole]
    congr 2
    ext j
    simp [mem_infected, mem_anc, reach_univ]
  have hsym : ∀ i' : Fin k, Ex (wt L) (fun G : Fin k → Finset (Fin k) => (#(infected G {i'}) : ℝ)) =
      Ex (wt L) (fun G : Fin k → Finset (Fin k) => (#(infected G {i}) : ℝ)) := by
    intro i'
    let e : Fin k ≃ Fin k := Equiv.swap i i'
    rw [← Ex_pull hL e.toEmbedding fun G : Fin k → Finset (Fin k) => (#(infected G {i}) : ℝ)]
    refine Ex_congr _ fun G => ?_
    rw [hinf G i', hinf (pull e.toEmbedding G) i]
    refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl)
    have h := reach_pull (e := e.toEmbedding) (G := G) (i := i) (j := j)
    have hu : (univ : Finset (Fin k)).map e.toEmbedding = univ := by simp
    rw [hu] at h
    rw [mem_anc, mem_anc, ← h]
    simp [e]
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  have h1 : mu avg lamL k = Ex (wt L) (fun G : Fin k → Finset (Fin k) =>
      ∑ i', (#(infected G {i'}) : ℝ)) / k := by
    rw [mu, Ex, Finset.sum_div]
    exact Finset.sum_congr rfl fun G _ => by rw [graphProb_eq hr]; ring
  rw [h1, Ex_sum, Finset.sum_congr rfl fun i' _ => hsym i']
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hk, Ex]
  exact Finset.sum_congr rfl fun G _ => by rw [graphProb_eq hr]

/-- `B` escapes and nobody outside `B` contacts `B`, split according to the set of all who escape. -/
theorem wald {n : ℕ} (p : ℝ) (B : Finset (Fin n)) :
    Ex (wt L) (fun G : Fin n → Finset (Fin n) => ∑ A : Finset (Fin n),
      (1 - p) ^ #A * p ^ (n - #A) * (if B ⊆ (infected G A)ᶜ then phi L #B ^ (#(infected G A)ᶜ - #B) else 0)) =
    p ^ #B * phi L #B ^ (n - #B) := by
  -- `Q G C`: nobody in `C` outside `B` contacts `B`
  let Q : (Fin n → Finset (Fin n)) → Finset (Fin n) → ℝ := fun G C =>
    ∏ i, if i ∈ C \ B then (if Disjoint (G i) B then 1 else 0) else 1
  have hQ : ∀ C, B ⊆ C → Ex (wt L) (fun G => Q G C) = phi L #B ^ (#C - #B) := by
    intro C hC
    rw [Ex_prod (wt L) (fun i O => if i ∈ C \ B then (if Disjoint O B then 1 else 0) else 1),
      ← Finset.card_sdiff_of_subset hC, ← Finset.prod_const,
      ← Finset.prod_subset (Finset.subset_univ (C \ B))]
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp only [hi, ite_true]
      exact wt_avoid hL i B (Finset.mem_sdiff.1 hi).2
    · intro i _ hi
      simp only [hi, ite_false, mul_one]
      exact wt_sum hL i
  have hQ1 : ∀ G C, Q G C = if ∀ i ∈ C \ B, Disjoint (G i) B then 1 else 0 := by
    intro G C
    split_ifs with h
    · exact Finset.prod_eq_one fun i _ => by
        by_cases hi : i ∈ C \ B
        · simp only [hi, h i hi, ite_true]
        · simp only [hi, ite_false]
    · push Not at h
      obtain ⟨i, hi, hd⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, hd, ite_true, ite_false])
  -- for fixed `A`
  have hA : ∀ A : Finset (Fin n), Ex (wt L) (fun G : Fin n → Finset (Fin n) =>
      if B ⊆ (infected G A)ᶜ then phi L #B ^ (#(infected G A)ᶜ - #B) else 0) =
      Ex (wt L) (fun G => (if Disjoint A B then (1 : ℝ) else 0) * Q G univ) := by
    intro A
    have h1 : ∀ G : Fin n → Finset (Fin n),
        (if B ⊆ (infected G A)ᶜ then phi L #B ^ (#(infected G A)ᶜ - #B) else 0) =
        ∑ C : Finset (Fin n), (if B ⊆ C then phi L #B ^ (#C - #B) else 0) *
          (if (infected G A)ᶜ = C then 1 else 0) := by intro G; simp
    have h2 : ∀ G : Fin n → Finset (Fin n), (if Disjoint A B then (1 : ℝ) else 0) * Q G univ =
        ∑ C : Finset (Fin n), (if B ⊆ C then 1 else 0) *
          (Q G C * (if (infected G A)ᶜ = C then 1 else 0)) := by
      intro G
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp only [hQ1, ite_mul, one_mul, zero_mul, ← ite_and]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨h3, h4⟩
        have h5 : B ⊆ (infected G A)ᶜ := by
          intro b hb
          rw [escapes_iff, ← anc_of_closed (Finset.subset_univ B) ?_ hb]
          · exact Finset.disjoint_of_subset_right (anc_subset G hb) h3
          · intro a b' _ hab hb'
            by_contra ha
            exact Finset.disjoint_left.1 (h4 a (by simp [ha])) hab hb'
        exact ⟨h5, fun i hi => h4 i (by simp [(Finset.mem_sdiff.1 hi).2])⟩
      · rintro ⟨h3, h4⟩
        refine ⟨Finset.disjoint_left.2 fun a ha hb => ?_, fun i hi => ?_⟩
        · exact Finset.disjoint_left.1 (escapes_iff.1 (h3 hb)) ha (self_mem_anc _ G a)
        · by_cases hie : i ∈ (infected G A)ᶜ
          · exact h4 i (Finset.mem_sdiff.2 ⟨hie, (Finset.mem_sdiff.1 hi).2⟩)
          · exact Finset.disjoint_left.2 fun b hb hbB => hie (escaped_closed i b hb (h3 hbB))
    rw [Ex_congr _ h1, Ex_congr _ h2, Ex_sum, Ex_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Ex_mul_left, Ex_mul_left]
    by_cases hC : B ⊆ C
    · rw [ite_eq_left hC, ite_eq_left hC, one_mul, ← hQ C hC]
      symm
      refine Ex_indep (wt_sum hL) C _ _ (fun G G' hG => ?_) (fun G G' hG => ?_)
      · refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ C \ B
        · rw [hG i (Finset.mem_sdiff.1 hi).1]
        · simp only [hi, ite_false]
      · have aux : ∀ G G' : Fin n → Finset (Fin n), (∀ i ∉ C, G i = G' i) → (infected G A)ᶜ = C →
            (infected G' A)ᶜ = C := by
          intro G G' hG h
          rw [infected_congr (G := G) (G' := G') fun i hi => hG i fun hiB => ?_, h]
          rw [← h] at hiB
          exact Finset.mem_compl.1 hiB hi
        by_cases h : (infected G A)ᶜ = C
        · rw [ite_eq_left h, ite_eq_left (aux G G' hG h)]
        · rw [ite_eq_right h, ite_eq_right fun h' => h (aux G' G (fun i hi => (hG i hi).symm) h')]
    · rw [ite_eq_right hC, ite_eq_right hC, zero_mul, zero_mul]
  rw [Ex_sum]
  simp only [Ex_mul_left, hA, hQ univ (Finset.subset_univ B)]
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  have h := sum_outside_avoid (V := Fin n) p B
  simp only [Finset.card_univ, Fintype.card_fin] at h ⊢
  rw [h]

/-- Equation (2.5) of the paper, with `u = n - v` escaping members and without division. -/
theorem triangular (n u : ℕ) (p : ℝ) :
    ∑ i ∈ range (n + 1), ((n - i).choose u : ℝ) * phi L u ^ (n - i - u) * PD avg lamL n p i =
      n.choose u * (p ^ u * phi L u ^ (n - u)) := by
  have h := Finset.sum_congr rfl (s₁ := powersetCard u (univ : Finset (Fin n)))
    fun B _ => wald hr hL (n := n) p B
  have h1 : ∑ B ∈ powersetCard u (univ : Finset (Fin n)), p ^ #B * phi L #B ^ (n - #B) =
      n.choose u * (p ^ u * phi L u ^ (n - u)) := by
    rw [Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.1 hB).2]]
    simp
  rw [h1] at h
  rw [← h, ← Ex_sum, PD_mean hr n p fun i => ((n - i).choose u : ℝ) * phi L u ^ (n - i - u)]
  refine Ex_congr _ fun G => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.mul_sum, Fintype.card_fin]
  congr 1
  rw [← (card_escaped G A).1]
  set S := (infected G A)ᶜ
  have h2 : ∀ B ∈ powersetCard u (univ : Finset (Fin n)),
      (if B ⊆ S then phi L #B ^ (#S - #B) else 0) = if B ⊆ S then phi L u ^ (#S - u) else 0 :=
    fun B hB => by rw [(Finset.mem_powersetCard.1 hB).2]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
  have h3 : (powersetCard u (univ : Finset (Fin n))).filter (fun B => B ⊆ S) = powersetCard u S := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact and_comm
  rw [h3]
  simp

variable (L) in
omit hr hL in
/-- `β_k` of the paper: here the mean number of members who have all `k` members as possible infectors. -/
noncomputable def beta (k : ℕ) : ℝ :=
  Ex (wt L) fun G : Fin k → Finset (Fin k) => ∑ j, if #(anc univ G j) = k then (1 : ℝ) else 0

omit hr in
theorem sum_aa {n : ℕ} (F : ℕ → ℝ) :
    ∑ j, ∑ B : Finset (Fin n), (if j ∈ B then aa L B j else 0) * F #B =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (beta L k * F k) := by
  rw [Finset.sum_comm]
  have h1 : ∀ B : Finset (Fin n), ∑ j, (if j ∈ B then aa L B j else 0) * F #B = beta L #B * F #B := by
    intro B
    rw [← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter, beta,
      ← Ex_part_fun hL B fun k => if k = #B then (1 : ℝ) else 0, Ex_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [aa]
    refine Ex_congr _ fun G => if_congr ?_ rfl rfl
    exact ⟨fun h => by rw [h], fun h => Finset.eq_of_subset_of_card_le (anc_subset G hj) h.ge⟩
  rw [Finset.sum_congr rfl fun B _ => h1 B]
  have h2 := Finset.sum_powerset_apply_card (fun k => beta L k * F k) (x := (univ : Finset (Fin n)))
  simpa using h2

omit hr in
/-- The recursion for `β_k` in the paper. -/
theorem beta_rec (k : ℕ) :
    ∑ i ∈ range (k + 1), (k.choose i : ℝ) * (beta L i * phi L i ^ (k - i)) = k := by
  have h := epi_pairs (V := Fin k) hL 1 fun _ => 1
  simp only [one_pow, one_mul, mul_one, Fintype.card_fin] at h
  rw [Ex_const (wt_sum hL), sum_aa hL fun i => phi L i ^ (k - i)] at h
  rw [← h]; simp

theorem mu_beta (n : ℕ) :
    (n : ℝ) * mu avg lamL n = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (beta L k * (k * phi L k ^ (n - k))) := by
  have h := epi_pairs (V := Fin n) hL 1 fun k => (k : ℝ)
  simp only [one_pow, one_mul, mul_one, Fintype.card_fin] at h
  rw [mu_eq hr, gg, h, sum_aa hL fun k => (k : ℝ) * phi L k ^ (n - k)]

omit hr in
theorem beta_zero : beta L 0 = 0 := by simpa using beta_rec hL 0

theorem mu_formula {b : ℕ → ℝ}
    (hb : ∀ k, 1 ≤ k → ∑ i ∈ Icc 1 k, (k.choose i : ℝ) * b i * phi L i ^ (k - i) = k) {n : ℕ} (hn : 1 ≤ n) :
    mu avg lamL n = n - ∑ k ∈ Icc 1 (n - 1), ((n - 1).choose k : ℝ) * b k * phi L k ^ (n - k) := by
  have hrange : ∀ (m : ℕ) (f : ℕ → ℝ), f 0 = 0 → ∑ i ∈ range (m + 1), f i = ∑ i ∈ Icc 1 m, f i := by
    intro m f h0
    rw [Finset.sum_range_succ', h0, add_zero]
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at *; omega
    · intro i _ j _ h; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      exact ⟨i - 1, by simp only [Finset.mem_range]; omega, by omega⟩
    · intro i _; rfl
  -- the recursion determines `b`
  have hbb : ∀ k, 1 ≤ k → b k = beta L k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have h1 := hb k hk
      have h2 := beta_rec hL k
      rw [hrange k _ (by simp [beta_zero hL])] at h2
      rw [← Finset.sum_erase_add _ _ (Finset.mem_Icc.2 ⟨hk, le_rfl⟩)] at h1 h2
      have h3 : ∑ i ∈ (Icc 1 k).erase k, (k.choose i : ℝ) * b i * phi L i ^ (k - i) =
          ∑ i ∈ (Icc 1 k).erase k, (k.choose i : ℝ) * (beta L i * phi L i ^ (k - i)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_erase, Finset.mem_Icc] at hi
        rw [ih i (by omega) hi.2.1, mul_assoc]
      rw [h3] at h1
      simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one] at h1 h2
      linarith
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  refine mul_left_cancel₀ hn0 ?_
  rw [mu_beta hr hL n]
  have h1 := beta_rec hL n
  have h2 : (n : ℝ) * ∑ k ∈ Icc 1 (n - 1), ((n - 1).choose k : ℝ) * b k * phi L k ^ (n - k) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (beta L k * ((n - k) * phi L k ^ (n - k))) := by
    rw [Finset.sum_range_succ, sub_self, zero_mul, mul_zero, mul_zero, add_zero]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, hrange m _ (by simp [beta_zero hL]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [hbb k hk.1]
    have h3 : ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) = ((m + 1).choose k : ℝ) * (((m + 1 : ℕ) : ℝ) - k) := by
      have h5 : (m + 1) * m.choose k = (m + 1).choose k * (m + 1 - k) := by
        have := Nat.choose_mul_succ_eq m k
        linarith [mul_comm (m.choose k) (m + 1)]
      have h6 : ((m + 1 - k : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - k := Nat.cast_sub (by omega)
      rw [← h6]; exact_mod_cast h5
    calc _ = (((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) * (beta L k * phi L k ^ (m + 1 - k)) := by ring
      _ = _ := by rw [h3]; ring
  rw [mul_sub, h2]
  have h3 : (n : ℝ) * n = ∑ k ∈ range (n + 1), (n : ℝ) * ((n.choose k : ℝ) * (beta L k * phi L k ^ (n - k))) := by
    rw [← Finset.mul_sum, h1]
  rw [h3, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end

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

/-- **Equation (2.5) of the paper** (Addy, Longini and Haber): these equations determine `P^D`. -/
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

/-- **Equation (2.2) of the paper** (Ball 1986): `μ_n` from the numbers `β_k`. -/
theorem paper_2_2 {β : ℕ → ℝ}
    (hβ : ∀ k, 1 ≤ k → ∑ i ∈ Icc 1 k, (k.choose i : ℝ) * β i *
      (T.avg fun t => Real.exp (-(i * lamL * t))) ^ (k - i) = k) {n : ℕ} (hn : 1 ≤ n) :
    mu T.avg lamL n = n - ∑ k ∈ Icc 1 (n - 1), ((n - 1).choose k : ℝ) * β k *
      (T.avg fun t => Real.exp (-(k * lamL * t))) ^ (n - k) := by
  simp only [← phi_eq T hl] at hβ ⊢
  exact mu_formula (T.toGeneral.rep hl) (T.toGeneral.mom hl) hβ hn

end

end Herd
