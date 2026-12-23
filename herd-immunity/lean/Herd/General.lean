import Herd.Bridge
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The theorem for every infectious period with a finite, positive mean

A law of `T ≥ 0` enters the definitions only through the means `avg f = E[f(T)]` of bounded continuous
functions `f` and through `E[T]`. `GeneralLaw` lists the properties of such means that are used. Every
probability law on `[0, ∞)` with a finite positive mean has them (take `avg f = ∫ f dP`); in Lean this is
checked here for laws with countably many values (`CountableLaw`), and in `Herd/Main.lean` for finitely many.
(The part of Mathlib with integrals was not available for this project.)
-/

namespace Herd
open Finset Polynomial

/-- `f` is continuous and bounded on `[0, ∞)`. -/
def Nice (f : ℝ → ℝ) : Prop := ContinuousOn f (Set.Ici 0) ∧ ∃ C, ∀ t, 0 ≤ t → |f t| ≤ C

/-- The means `avg f = E[f(T)]` for a law of the infectious period `T ≥ 0` with `0 < E[T] < ∞`. -/
structure GeneralLaw where
  avg : (ℝ → ℝ) → ℝ
  avg_add : ∀ f g, Nice f → Nice g → avg (fun t => f t + g t) = avg f + avg g
  avg_mul : ∀ (c : ℝ) f, Nice f → avg (fun t => c * f t) = c * avg f
  avg_nonneg : ∀ f, Nice f → (∀ t, 0 ≤ t → 0 ≤ f t) → 0 ≤ avg f
  avg_one : avg (fun _ => 1) = 1
  /-- `E[T]` is the limit of `E[min(T, M)]` for large `M`. -/
  mean : ℝ
  mean_spec : IsLUB (Set.range fun M : ℕ => avg fun t => min t M) mean
  mean_pos : 0 < mean

theorem Nice.const (c : ℝ) : Nice fun _ => c := ⟨continuousOn_const, |c|, fun _ _ => le_rfl⟩

theorem Nice.mul_left {f : ℝ → ℝ} (hf : Nice f) (c : ℝ) : Nice fun t => c * f t := by
  obtain ⟨h1, C, h2⟩ := hf
  refine ⟨continuousOn_const.mul h1, |c| * C, fun t ht => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h2 t ht) (abs_nonneg c)

theorem Nice.add {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) : Nice fun t => f t + g t := by
  obtain ⟨h1, C, h2⟩ := hf
  obtain ⟨h3, D, h4⟩ := hg
  exact ⟨h1.add h3, C + D, fun t ht => (abs_add_le _ _).trans (add_le_add (h2 t ht) (h4 t ht))⟩

theorem nice_min (M : ℕ) : Nice fun t => min t (M : ℝ) := by
  refine ⟨(continuous_id.min continuous_const).continuousOn, M, fun t ht => ?_⟩
  rw [abs_of_nonneg (le_min ht (Nat.cast_nonneg M))]
  exact min_le_right _ _

/-- `r = e^(-lamL t)` lies in `[0, 1]`. -/
theorem exp_mem {lamL t : ℝ} (hl : 0 < lamL) (ht : 0 ≤ t) :
    0 ≤ Real.exp (-(lamL * t)) ∧ Real.exp (-(lamL * t)) ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hl.le ht))⟩

theorem nice_poly {lamL : ℝ} (hl : 0 < lamL) (p : ℝ[X]) :
    Nice fun t => p.eval (Real.exp (-(lamL * t))) := by
  refine ⟨(p.continuous.comp (by fun_prop)).continuousOn, ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    (f := fun x => p.eval x) p.continuous.continuousOn
  exact ⟨C, fun t ht => hC _ (exp_mem hl ht)⟩

namespace GeneralLaw
variable (T : GeneralLaw)

theorem avg_mono {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) (h : ∀ t, 0 ≤ t → f t ≤ g t) :
    T.avg f ≤ T.avg g := by
  have h1 := T.avg_nonneg (fun t => g t + (-1) * f t) (hg.add (hf.mul_left _))
    fun t ht => by linarith [h t ht]
  rw [T.avg_add _ _ hg (hf.mul_left _), T.avg_mul _ _ hf] at h1
  linarith

/-- The linear map `p ↦ E[p(e^(-lamL T))]`. -/
noncomputable def moment {lamL : ℝ} (hl : 0 < lamL) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := T.avg fun t => p.eval (Real.exp (-(lamL * t)))
  map_add' p q := by
    simp only [eval_add]
    exact T.avg_add _ _ (nice_poly hl p) (nice_poly hl q)
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    exact T.avg_mul _ _ (nice_poly hl p)

theorem rep {lamL : ℝ} (hl : 0 < lamL) : Rep T.avg lamL (T.moment hl) := fun _ => rfl

theorem mom {lamL : ℝ} (hl : 0 < lamL) : Mom (T.moment hl) := by
  have hX : T.moment hl X = T.avg fun t => Real.exp (-(lamL * t)) := by simp [moment]
  have hE : Nice fun t => Real.exp (-(lamL * t)) := by simpa using nice_poly hl X
  refine ⟨by simpa [moment] using T.avg_one, fun p hp => ?_, ?_, ?_⟩
  · exact T.avg_nonneg _ (nice_poly hl p) fun t ht => hp _ (exp_mem hl ht).1 (exp_mem hl ht).2
  · -- `T` is positive with positive probability
    obtain ⟨_, ⟨M, rfl⟩, hM, _⟩ := T.mean_spec.exists_between T.mean_pos
    simp only at hM
    have hMn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hd : 0 < 1 + lamL * M := by positivity
    have h1 : T.avg (fun t => Real.exp (-(lamL * t))) ≤
        T.avg (fun t => 1 + (-(lamL / (1 + lamL * M))) * min t M) := by
      refine T.avg_mono hE ((Nice.const 1).add ((nice_min M).mul_left _)) fun t ht => ?_
      set m := min t (M : ℝ) with hm
      have hm0 : 0 ≤ m := le_min ht hMn
      have hmt : m ≤ t := min_le_left _ _
      have hmM : m ≤ M := min_le_right _ _
      have e1 : Real.exp (-(lamL * t)) ≤ Real.exp (-(lamL * m)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have e2 := Real.add_one_le_exp (lamL * m)
      have e3 : Real.exp (lamL * m) * Real.exp (-(lamL * m)) = 1 := by rw [← Real.exp_add]; simp
      have e4 := Real.exp_pos (-(lamL * m))
      have e5 : 0 ≤ lamL * m := by positivity
      have e6 : (lamL * m + 1) * Real.exp (-(lamL * m)) ≤ 1 :=
        (mul_le_mul_of_nonneg_right e2 e4.le).trans_eq e3
      have e7 : Real.exp (-(lamL * m)) ≤ 1 / (lamL * m + 1) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have e8 : 1 / (lamL * m + 1) = 1 - lamL * m / (lamL * m + 1) := by field_simp; ring
      have e9 : lamL * m / (1 + lamL * M) ≤ lamL * m / (lamL * m + 1) :=
        div_le_div_of_nonneg_left e5 (by linarith) (by nlinarith)
      have e10 : -(lamL / (1 + lamL * M)) * m = -(lamL * m / (1 + lamL * M)) := by ring
      rw [e10]; linarith
    rw [T.avg_add _ _ (Nice.const 1) ((nice_min M).mul_left _), T.avg_mul _ _ (nice_min M), T.avg_one] at h1
    have : 0 < lamL / (1 + lamL * M) * T.avg (fun t => min t (M : ℝ)) := mul_pos (div_pos hl hd) hM
    rw [hX]; linarith
  · -- `T` is finite with positive probability
    obtain ⟨K, hK⟩ := exists_nat_gt T.mean
    have hK0 : (0 : ℝ) < K := T.mean_pos.trans hK
    have hup : T.avg (fun t => min t (K : ℝ)) ≤ T.mean := T.mean_spec.1 ⟨K, rfl⟩
    have h1 : T.avg (fun t => Real.exp (-(lamL * K)) * (1 + (-(1 / (K : ℝ))) * min t K)) ≤
        T.avg (fun t => Real.exp (-(lamL * t))) := by
      refine T.avg_mono (((Nice.const 1).add ((nice_min K).mul_left _)).mul_left _) hE fun t ht => ?_
      have e4 := Real.exp_pos (-(lamL * K))
      rcases le_total t K with h | h
      · rw [min_eq_left h]
        have e1 : Real.exp (-(lamL * K)) ≤ Real.exp (-(lamL * t)) := Real.exp_le_exp.2 (by nlinarith)
        have e2 : 0 ≤ 1 / (K : ℝ) * t := by positivity
        nlinarith
      · rw [min_eq_right h]
        have : (1 : ℝ) + -(1 / (K : ℝ)) * K = 0 := by field_simp; ring
        rw [this, mul_zero]
        exact (Real.exp_pos _).le
    rw [T.avg_mul _ _ ((Nice.const 1).add ((nice_min K).mul_left _)),
      T.avg_add _ _ (Nice.const 1) ((nice_min K).mul_left _), T.avg_mul _ _ (nice_min K), T.avg_one] at h1
    rw [hX]
    refine lt_of_lt_of_le (mul_pos (Real.exp_pos _) ?_) h1
    have : 1 / (K : ℝ) * T.avg (fun t => min t (K : ℝ)) < 1 := by
      rw [one_div, inv_mul_lt_iff₀ hK0]; linarith
    linarith

/-- The core inequality for a general infectious period. -/
theorem core {lamL esc : ℝ} {n : ℕ} (hl : 0 < lamL) (h0 : 0 < esc) (h1 : esc < 1) (hn : 2 ≤ n) :
    0 < ∑ v ∈ range (n + 1), (1 - v / n : ℝ) *
      (PD T.avg lamL n esc v - PU n (fractionInfected T.avg lamL n esc) v) * mu T.avg lamL (n - v) := by
  have h := core_ineq (T.rep hl) (T.mom hl) hn h0 h1
  rw [← sub_pos, ← Finset.sum_sub_distrib] at h
  refine lt_of_lt_of_eq h (Finset.sum_congr rfl fun v _ => ?_)
  ring

variable {lamL lamG : ℝ} {n : ℕ}

/-- **Conjecture 4.12 for a general infectious period.** -/
theorem conjecture_4_12 (hl : 0 < lamL) (hG : 0 < lamG) (hn : 2 ≤ n)
    (hR : 1 < Rstar T.avg lamL (lamG * T.mean) n) :
    (∃! hC, IsVaccineLevel T.avg lamL (lamG * T.mean) n hC) ∧
    (∃! hD, IsDiseaseLevel T.avg lamL (lamG * T.mean) n hD) ∧
    ∀ hC hD, IsVaccineLevel T.avg lamL (lamG * T.mean) n hC →
      IsDiseaseLevel T.avg lamL (lamG * T.mean) n hD → hD > hC :=
  have hLam := mul_pos hG T.mean_pos
  ⟨vaccine_exists (T.rep hl) (T.mom hl) hLam hn hR, disease_exists (T.rep hl) (T.mom hl) hLam hn hR,
    fun _ _ h1 h2 => disease_gt_vaccine (T.rep hl) (T.mom hl) hLam hn hR h1 h2⟩

/-- The definition of the disease-induced level works as described in the paper. -/
theorem kappa (hl : 0 < lamL) (hG : 0 < lamG) (hn : 2 ≤ n)
    (hR : 1 < Rstar T.avg lamL (lamG * T.mean) n) :
    (∀ κ, 1 / Rstar T.avg lamL (lamG * T.mean) n < κ →
      ∃! z, IsEpidemicSize T.avg lamL (lamG * T.mean) n κ z) ∧
    ∃ κ', 1 / Rstar T.avg lamL (lamG * T.mean) n < κ' ∧ κ' < 1 ∧
      ∀ κ z, 1 / Rstar T.avg lamL (lamG * T.mean) n < κ →
        IsEpidemicSize T.avg lamL (lamG * T.mean) n κ z →
        (RDI T.avg lamL (lamG * T.mean) n (escape (lamG * T.mean) κ z) ≤ 1 ↔ κ' ≤ κ) ∧
        (RDI T.avg lamL (lamG * T.mean) n (escape (lamG * T.mean) κ z) = 1 ↔ κ = κ') := by
  have hLam := mul_pos hG T.mean_pos
  have hR0 : 0 < 1 / Rstar T.avg lamL (lamG * T.mean) n := by positivity
  constructor
  · intro κ hκ
    refine size_exists (T.rep hl) (T.mom hl) hLam hn (hR0.trans hκ) ?_
    rwa [div_lt_iff₀ (by linarith)] at hκ
  · obtain ⟨κ', h1, h2, _, h3⟩ := kappa_exists (T.rep hl) (T.mom hl) hLam hn hR
    exact ⟨κ', h1, h2, fun κ z hκ hz => h3 κ z (hR0.trans hκ) hz⟩

end GeneralLaw

/-! ### Laws with countably many values -/

/-- `T` takes the value `value i` with probability `prob i` (`i = 0, 1, 2, ...`), and has mean `mean`. -/
structure CountableLaw where
  value : ℕ → ℝ
  prob : ℕ → ℝ
  value_nonneg : ∀ i, 0 ≤ value i
  prob_nonneg : ∀ i, 0 ≤ prob i
  prob_sum : HasSum prob 1
  mean : ℝ
  mean_sum : HasSum (fun i => prob i * value i) mean
  mean_pos : 0 < mean

namespace CountableLaw
variable (T : CountableLaw)

theorem summable {f : ℝ → ℝ} (hf : Nice f) : Summable fun i => T.prob i * f (T.value i) := by
  obtain ⟨_, C, hC⟩ := hf
  refine Summable.of_norm_bounded (T.prob_sum.summable.mul_right C) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (T.prob_nonneg i)]
  exact mul_le_mul_of_nonneg_left (hC _ (T.value_nonneg i)) (T.prob_nonneg i)

/-- A law with countably many values is a `GeneralLaw`. -/
noncomputable def toGeneral : GeneralLaw where
  avg f := ∑' i, T.prob i * f (T.value i)
  avg_add f g hf hg := by
    simp only [mul_add]
    exact (T.summable hf).tsum_add (T.summable hg)
  avg_mul c f _ := by
    rw [← tsum_mul_left]
    exact tsum_congr fun i => by ring
  avg_nonneg f _ h := tsum_nonneg fun i => mul_nonneg (T.prob_nonneg i) (h _ (T.value_nonneg i))
  avg_one := by simpa using T.prob_sum.tsum_eq
  mean := T.mean
  mean_pos := T.mean_pos
  mean_spec := by
    constructor
    · rintro _ ⟨M, rfl⟩
      simp only
      rw [← T.mean_sum.tsum_eq]
      exact (T.summable (nice_min M)).tsum_le_tsum
        (fun i => mul_le_mul_of_nonneg_left (min_le_left _ _) (T.prob_nonneg i)) T.mean_sum.summable
    · intro b hb
      refine hasSum_le_of_sum_le T.mean_sum fun s => ?_
      obtain ⟨M, hM⟩ := exists_nat_ge (∑ i ∈ s, T.value i)
      have h1 : ∀ i ∈ s, T.value i ≤ M := fun i hi =>
        (Finset.single_le_sum (fun i _ => T.value_nonneg i) hi).trans hM
      have h2 : ∑ i ∈ s, T.prob i * T.value i = ∑ i ∈ s, T.prob i * min (T.value i) M :=
        Finset.sum_congr rfl fun i hi => by rw [min_eq_left (h1 i hi)]
      rw [h2]
      exact ((T.summable (nice_min M)).sum_le_tsum s fun i _ => mul_nonneg (T.prob_nonneg i)
        (le_min (T.value_nonneg i) (Nat.cast_nonneg M))).trans (hb ⟨M, rfl⟩)

end CountableLaw

end Herd
