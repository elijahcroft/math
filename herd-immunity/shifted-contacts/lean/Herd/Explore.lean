import Herd.Levels
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Following an epidemic person by person

`L f` is the mean of `f(T)` for `f` in an algebra `A` of functions. Two such functions, `x` and `y`, decreasing in `t`,
describe the contacts: an infectious person with period `t` misses a given other person with probability `x t * y t`.
(Later: `x t = e^(-γ₁ t)` and `y t = e^(-(γ₂ - γ₁) t)`.)

The infected members are handled one after the other. The state is `(N, s)`: `N` members are not yet handled,
`s ≤ N` of them are not infected, the other `N - s` wait to be handled.
* `ff q g N s`: the mean of `g (number who escape)`, starting from `(N, s)`.
* `vv x y b e N s`: the mean of `∏ y(t_i)^e` over the infected, when the law of each `t_i` is weighted with `x^b`.
The facts used later are `vv_tilt`, `vv_mono`, `vv_succ_succ`, `vv_bernoulli`, and the formula `ff_choose`.
-/

set_option linter.unusedSectionVars false

namespace Herd
open Finset

/-! ### More about binomial means -/

theorem bin_congr {n : ℕ} {s : ℝ} {g h : ℕ → ℝ} (hg : ∀ k, k ≤ n → g k = h k) : bin g n s = bin h n s := by
  induction n generalizing g h with
  | zero => exact hg 0 le_rfl
  | succ n ih =>
    simp only [bin]
    rw [ih fun k hk => hg k (by omega), ih fun k hk => hg (k + 1) (by omega)]

theorem bin_le {n : ℕ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {g h : ℕ → ℝ} (hg : ∀ k, k ≤ n → g k ≤ h k) :
    bin g n s ≤ bin h n s := by
  induction n generalizing g h with
  | zero => exact hg 0 le_rfl
  | succ n ih =>
    simp only [bin]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih fun k hk => hg k (by omega)) (sub_nonneg.2 h1))
      (mul_le_mul_of_nonneg_left (ih fun k hk => hg (k + 1) (by omega)) h0)

theorem bin_lin (n : ℕ) (s a b c : ℝ) (g h : ℕ → ℝ) :
    bin (fun k => a * g k + b * h k + c) n s = a * bin g n s + b * bin h n s + c := by
  induction n generalizing g h with
  | zero => rfl
  | succ n ih =>
    simp only [bin]
    rw [ih g h, ih (fun k => g (k + 1)) fun k => h (k + 1)]
    ring

theorem bin_const (n : ℕ) (s c : ℝ) : bin (fun _ => c) n s = c := by
  simpa using bin_lin n s 0 0 c (fun _ => 0) fun _ => 0

theorem bin_smul (n : ℕ) (s a : ℝ) (g : ℕ → ℝ) : bin (fun k => a * g k) n s = a * bin g n s := by
  simpa using bin_lin n s a 0 0 g fun _ => 0

theorem bin_mem {n : ℕ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1) :
    0 ≤ bin g n s ∧ bin g n s ≤ 1 :=
  ⟨(bin_const n s 0).symm.trans_le (bin_le h0 h1 fun k _ => (hg k).1),
    (bin_le h0 h1 fun k _ => (hg k).2).trans_eq (bin_const n s 1)⟩

theorem bin_le_shift {n : ℕ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {g : ℕ → ℝ} (hg : Monotone g) :
    bin g n s ≤ bin (fun k => g (k + 1)) n s := bin_le h0 h1 fun k _ => hg (Nat.le_succ k)

theorem bin_le_succ {n : ℕ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {g : ℕ → ℝ} (hg : Monotone g) :
    bin g n s ≤ bin g (n + 1) s := by
  have := mul_le_mul_of_nonneg_left (bin_le_shift (n := n) h0 h1 hg) h0
  simp only [bin]
  linarith

theorem bin_le_arg {n : ℕ} {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1) {g : ℕ → ℝ} (hg : Monotone g) :
    bin g n s ≤ bin g n t := by
  induction n generalizing g with
  | zero => exact le_rfl
  | succ n ih =>
    have a := ih hg
    have b := ih (g := fun k => g (k + 1)) fun i j hij => hg (by omega)
    have c := bin_le_shift (n := n) h0 (hst.trans h1) hg
    simp only [bin]
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 h1),
      mul_le_mul_of_nonneg_left b (h0.trans hst), mul_le_mul_of_nonneg_left c (sub_nonneg.2 hst)]

/-- Choosing `b` of the successes: they succeed with probability `q^b`, the rest is binomial. -/
theorem bin_choose (h : ℕ → ℝ) (b n : ℕ) (q : ℝ) :
    bin (fun j => (j.choose b : ℝ) * h (j - b)) n q = n.choose b * (q ^ b * bin h (n - b) q) := by
  induction n generalizing b h with
  | zero =>
    cases b with
    | zero => simp [bin]
    | succ b => simp [bin]
  | succ n ih =>
    cases b with
    | zero => simp
    | succ b =>
      have e : (fun k => ((k + 1).choose (b + 1) : ℝ) * h (k + 1 - (b + 1))) =
          fun k => 1 * ((k.choose b : ℝ) * h (k - b)) + 1 * ((k.choose (b + 1) : ℝ) * h (k + 1 - (b + 1))) + 0 := by
        funext k
        rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
        push_cast; ring
      have e2 : bin (fun k => (k.choose (b + 1) : ℝ) * h (k + 1 - (b + 1))) n q =
          n.choose (b + 1) * (q ^ (b + 1) * bin (fun k => h (k + 1)) (n - (b + 1)) q) := by
        rw [← ih (fun k => h (k + 1)) (b + 1)]
        refine bin_congr fun k _ => ?_
        rcases Nat.lt_or_ge k (b + 1) with hk | hk
        · simp [Nat.choose_eq_zero_of_lt hk]
        · rw [show k + 1 - (b + 1) = k - (b + 1) + 1 by omega]
      simp only [bin]
      rw [ih h (b + 1), e, bin_lin, ih h b, e2, Nat.add_sub_add_right, Nat.choose_succ_succ]
      rcases Nat.lt_or_ge n (b + 1) with hn | hn
      · simp [Nat.choose_eq_zero_of_lt hn]; ring
      · rw [show n - b = n - (b + 1) + 1 by omega]
        simp only [bin]
        push_cast; ring

/-! ### Means of functions of the infectious period -/

variable {A : Subalgebra ℝ (ℝ → ℝ)}

/-- `L` behaves like the mean of functions of `T ≥ 0`. -/
structure Avg (L : A →ₗ[ℝ] ℝ) : Prop where
  one : L 1 = 1
  nonneg : ∀ f : A, (∀ t, 0 ≤ t → 0 ≤ (f : ℝ → ℝ) t) → 0 ≤ L f

@[simp] theorem mul_ev (f g : A) (t : ℝ) : ((f * g : A) : ℝ → ℝ) t = (f : ℝ → ℝ) t * (g : ℝ → ℝ) t := rfl
@[simp] theorem add_ev (f g : A) (t : ℝ) : ((f + g : A) : ℝ → ℝ) t = (f : ℝ → ℝ) t + (g : ℝ → ℝ) t := rfl
@[simp] theorem sub_ev (f g : A) (t : ℝ) : ((f - g : A) : ℝ → ℝ) t = (f : ℝ → ℝ) t - (g : ℝ → ℝ) t := rfl
@[simp] theorem smul_ev (c : ℝ) (f : A) (t : ℝ) : ((c • f : A) : ℝ → ℝ) t = c * (f : ℝ → ℝ) t := rfl
@[simp] theorem pow_ev (f : A) (n : ℕ) (t : ℝ) : ((f ^ n : A) : ℝ → ℝ) t = (f : ℝ → ℝ) t ^ n := rfl
@[simp] theorem one_ev (t : ℝ) : ((1 : A) : ℝ → ℝ) t = 1 := rfl

theorem ext_ev {f g : A} (h : ∀ t, (f : ℝ → ℝ) t = (g : ℝ → ℝ) t) : f = g := Subtype.ext (funext h)

/-- `bin`, applied to a function `q` of the period. -/
def binA (h : ℕ → ℝ) : ℕ → A → A
  | 0, _ => h 0 • 1
  | n + 1, q => (1 - q) * binA h n q + q * binA (fun k => h (k + 1)) n q

@[simp] theorem binA_ev (h : ℕ → ℝ) (n : ℕ) (q : A) (t : ℝ) :
    (binA h n q : ℝ → ℝ) t = bin h n ((q : ℝ → ℝ) t) := by
  induction n generalizing h with
  | zero => simp [binA, bin]
  | succ n ih => simp [binA, bin, ih]

section
variable {L : A →ₗ[ℝ] ℝ} (hL : Avg L)
include hL

theorem Avg.mono {f g : A} (h : ∀ t, 0 ≤ t → (f : ℝ → ℝ) t ≤ (g : ℝ → ℝ) t) : L f ≤ L g := by
  have := hL.nonneg (g - f) fun t ht => by simpa using h t ht
  rw [map_sub] at this
  linarith

/-- Chebyshev's inequality: if `f` and `g` both decrease with `t` then they are positively correlated, for any
weight `w ≥ 0`. -/
theorem Avg.chebyshev {w f g : A} (hw : ∀ t, 0 ≤ t → 0 ≤ (w : ℝ → ℝ) t)
    (hf : ∀ s t, 0 ≤ s → s ≤ t → (f : ℝ → ℝ) t ≤ (f : ℝ → ℝ) s)
    (hg : ∀ s t, 0 ≤ s → s ≤ t → (g : ℝ → ℝ) t ≤ (g : ℝ → ℝ) s) :
    L (w * f) * L (w * g) ≤ L (w * f * g) * L w := by
  have key : ∀ s t, 0 ≤ s → 0 ≤ t → 0 ≤ (w : ℝ → ℝ) s * (w : ℝ → ℝ) t *
      (((f : ℝ → ℝ) s - (f : ℝ → ℝ) t) * ((g : ℝ → ℝ) s - (g : ℝ → ℝ) t)) := by
    intro s t hs ht
    refine mul_nonneg (mul_nonneg (hw s hs) (hw t ht)) ?_
    rcases le_total s t with h | h
    · exact mul_nonneg (sub_nonneg.2 (hf s t hs h)) (sub_nonneg.2 (hg s t hs h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf t s ht h)) (sub_nonpos.2 (hg t s ht h))
  have h1 : ∀ t, 0 ≤ t → 0 ≤ (w : ℝ → ℝ) t * L (w * f * g) - (w : ℝ → ℝ) t * (g : ℝ → ℝ) t * L (w * f)
      - (w : ℝ → ℝ) t * (f : ℝ → ℝ) t * L (w * g) + (w : ℝ → ℝ) t * (f : ℝ → ℝ) t * (g : ℝ → ℝ) t * L w := by
    intro t ht
    have := hL.nonneg ((w : ℝ → ℝ) t • (w * f * g) - ((w : ℝ → ℝ) t * (g : ℝ → ℝ) t) • (w * f)
      - ((w : ℝ → ℝ) t * (f : ℝ → ℝ) t) • (w * g) + ((w : ℝ → ℝ) t * (f : ℝ → ℝ) t * (g : ℝ → ℝ) t) • w)
      fun s hs => by
        have := key s t hs ht
        simp only [add_ev, sub_ev, smul_ev, mul_ev]
        linarith
    simpa only [map_add, map_sub, map_smul, smul_eq_mul] using this
  have h2 := hL.nonneg (L (w * f * g) • w - L (w * f) • (w * g) - L (w * g) • (w * f) + L w • (w * f * g))
    fun t ht => by
      have := h1 t ht
      simp only [add_ev, sub_ev, smul_ev, mul_ev]
      linarith
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at h2
  linarith

end

/-- `x` and `y` have values in `(0, 1]` and decrease with `t`; all powers of `x` have a positive mean. -/
structure Rates (L : A →ₗ[ℝ] ℝ) (x y : A) : Prop where
  x_pos : ∀ t, 0 ≤ t → 0 ≤ (x : ℝ → ℝ) t
  x_le : ∀ t, 0 ≤ t → (x : ℝ → ℝ) t ≤ 1
  y_pos : ∀ t, 0 ≤ t → 0 ≤ (y : ℝ → ℝ) t
  y_le : ∀ t, 0 ≤ t → (y : ℝ → ℝ) t ≤ 1
  x_anti : ∀ s t, 0 ≤ s → s ≤ t → (x : ℝ → ℝ) t ≤ (x : ℝ → ℝ) s
  y_anti : ∀ s t, 0 ≤ s → s ≤ t → (y : ℝ → ℝ) t ≤ (y : ℝ → ℝ) s
  mean_pos : ∀ b : ℕ, 0 < L (x ^ b)

/-! ### The weighted epidemic -/

/-- See the head of the file. -/
noncomputable def vv (L : A →ₗ[ℝ] ℝ) (x y : A) (b e : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | N + 1 => fun s => if N + 1 ≤ s then 1 else L (x ^ b * y ^ e * binA (vv L x y b e N) s (x * y)) / L (x ^ b)

theorem vv_of_le (L : A →ₗ[ℝ] ℝ) (x y : A) (b e : ℕ) {N s : ℕ} (h : N ≤ s) : vv L x y b e N s = 1 := by
  cases N with
  | zero => rfl
  | succ N => simp only [vv]; exact ite_eq_left h

theorem vv_of_lt (L : A →ₗ[ℝ] ℝ) (x y : A) (b e : ℕ) {N s : ℕ} (h : s ≤ N) :
    vv L x y b e (N + 1) s = L (x ^ b * y ^ e * binA (vv L x y b e N) s (x * y)) / L (x ^ b) := by
  simp only [vv]; exact ite_eq_right (by omega)

section
variable {L : A →ₗ[ℝ] ℝ} (hL : Avg L) {x y : A} (h : Rates L x y)
include h

theorem Rates.q_mem (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (x : ℝ → ℝ) t * (y : ℝ → ℝ) t ∧ (x : ℝ → ℝ) t * (y : ℝ → ℝ) t ≤ 1 :=
  ⟨mul_nonneg (h.x_pos t ht) (h.y_pos t ht), (mul_le_of_le_one_right (h.x_pos t ht) (h.y_le t ht)).trans (h.x_le t ht)⟩

theorem Rates.w_nonneg (b e : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (x : ℝ → ℝ) t ^ b * (y : ℝ → ℝ) t ^ e :=
  mul_nonneg (pow_nonneg (h.x_pos t ht) _) (pow_nonneg (h.y_pos t ht) _)

include hL

/-- Comparison of two values, one step before the end. -/
theorem step_le {b e m n : ℕ} {g g' : ℕ → ℝ}
    (hg : ∀ q, 0 ≤ q → q ≤ 1 → bin g m q ≤ bin g' n q) :
    L (x ^ b * y ^ e * binA g m (x * y)) / L (x ^ b) ≤ L (x ^ b * y ^ e * binA g' n (x * y)) / L (x ^ b) := by
  refine div_le_div_of_nonneg_right (hL.mono fun t ht => ?_) (h.mean_pos b).le
  simp only [mul_ev, pow_ev, binA_ev]
  exact mul_le_mul_of_nonneg_left (hg _ (h.q_mem t ht).1 (h.q_mem t ht).2) (h.w_nonneg b e t ht)

theorem vv_mem (b e N s : ℕ) : 0 ≤ vv L x y b e N s ∧ vv L x y b e N s ≤ 1 := by
  induction N generalizing s with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ N ih =>
    rcases Nat.lt_or_ge N s with hs | hs
    · rw [vv_of_le _ _ _ _ _ hs]; exact ⟨zero_le_one, le_rfl⟩
    · rw [vv_of_lt _ _ _ _ _ hs]
      constructor
      · refine div_nonneg (hL.nonneg _ fun t ht => ?_) (h.mean_pos b).le
        simp only [mul_ev, pow_ev, binA_ev]
        exact mul_nonneg (h.w_nonneg b e t ht) (bin_mem (h.q_mem t ht).1 (h.q_mem t ht).2 ih).1
      · rw [div_le_one (h.mean_pos b)]
        refine hL.mono fun t ht => ?_
        simp only [mul_ev, pow_ev, binA_ev]
        have h1 := (bin_mem (n := s) (h.q_mem t ht).1 (h.q_mem t ht).2 ih).2
        have h2 := h.w_nonneg b e t ht
        have h3 : (y : ℝ → ℝ) t ^ e ≤ 1 := pow_le_one₀ (h.y_pos t ht) (h.y_le t ht)
        calc _ ≤ (x : ℝ → ℝ) t ^ b * (y : ℝ → ℝ) t ^ e * 1 := mul_le_mul_of_nonneg_left h1 h2
          _ ≤ (x : ℝ → ℝ) t ^ b * 1 := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left h3 (pow_nonneg (h.x_pos t ht) _)
          _ = _ := mul_one _

/-- One infected member less, one more who is not infected: the value increases. -/
theorem vv_mono (b e N : ℕ) : Monotone (vv L x y b e N) := by
  induction N with
  | zero => exact fun _ _ _ => le_rfl
  | succ N ih =>
    refine monotone_nat_of_le_succ fun s => ?_
    rcases Nat.lt_or_ge N (s + 1) with hs | hs
    · rw [vv_of_le _ _ _ _ _ hs]; exact (vv_mem hL h b e _ _).2
    · rw [vv_of_lt _ _ _ _ _ hs, vv_of_lt _ _ _ _ _ (by omega : s ≤ N)]
      exact step_le hL h fun q h0 h1 => bin_le_succ h0 h1 ih

/-- One member less: the value increases. -/
theorem vv_succ_succ (b e N s : ℕ) : vv L x y b e (N + 1) (s + 1) ≤ vv L x y b e N s := by
  induction N generalizing s with
  | zero => exact (vv_mem hL h b e _ _).2
  | succ N ih =>
    rcases Nat.lt_or_ge N s with hs | hs
    · rw [vv_of_le _ _ _ _ _ hs]; exact (vv_mem hL h b e _ _).2
    · rw [vv_of_lt _ _ _ _ _ hs, vv_of_lt _ _ _ _ _ (by omega : s + 1 ≤ N + 1)]
      refine step_le hL h fun q h0 h1 => ?_
      have a := bin_le (n := s) h0 h1 fun k _ => (vv_mono hL h b e (N + 1) (Nat.le_succ k)).trans (ih k)
      have c := bin_le (n := s) h0 h1 fun k _ => ih k
      simp only [bin]
      nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left c h0]

theorem vv_succ (b e N s : ℕ) : vv L x y b e (N + 1) s ≤ vv L x y b e N s :=
  (vv_mono hL h b e (N + 1) (Nat.le_succ s)).trans (vv_succ_succ hL h b e N s)

/-- More weight on short periods: the value increases. -/
theorem vv_tilt (b e N s : ℕ) : vv L x y b e N s ≤ vv L x y (b + 1) e N s := by
  induction N generalizing s with
  | zero => exact le_rfl
  | succ N ih =>
    rcases Nat.lt_or_ge N s with hs | hs
    · rw [vv_of_le _ _ _ _ _ hs, vv_of_le _ _ _ _ _ hs]
    · rw [vv_of_lt _ _ _ _ _ hs, vv_of_lt _ _ _ _ _ hs]
      refine (step_le hL h fun q h0 h1 => bin_le h0 h1 fun k _ => ih k).trans ?_
      have hc := hL.chebyshev (w := x ^ b) (f := y ^ e * binA (vv L x y (b + 1) e N) s (x * y)) (g := x)
        (fun t ht => pow_nonneg (h.x_pos t ht) _) (fun t t' ht htt => ?_) h.x_anti
      · rw [div_le_div_iff₀ (h.mean_pos b) (h.mean_pos (b + 1))]
        have e1 : x ^ b * (y ^ e * binA (vv L x y (b + 1) e N) s (x * y)) =
          x ^ b * y ^ e * binA (vv L x y (b + 1) e N) s (x * y) := by ring
        have e2 : x ^ b * x = x ^ (b + 1) := (pow_succ x b).symm
        have e3 : x ^ b * (y ^ e * binA (vv L x y (b + 1) e N) s (x * y)) * x =
          x ^ (b + 1) * y ^ e * binA (vv L x y (b + 1) e N) s (x * y) := by ring
        rwa [e3, e1, e2] at hc
      · simp only [mul_ev, pow_ev, binA_ev]
        have ht' := ht.trans htt
        have hq : (x : ℝ → ℝ) t' * (y : ℝ → ℝ) t' ≤ (x : ℝ → ℝ) t * (y : ℝ → ℝ) t :=
          mul_le_mul (h.x_anti t t' ht htt) (h.y_anti t t' ht htt) (h.y_pos t' ht') (h.x_pos t ht)
        exact mul_le_mul (pow_le_pow_left₀ (h.y_pos t' ht') (h.y_anti t t' ht htt) e)
          (bin_le_arg (h.q_mem t' ht').1 hq (h.q_mem t ht).2 (vv_mono hL h (b + 1) e N))
          (bin_mem (h.q_mem t' ht').1 (h.q_mem t' ht').2 (vv_mem hL h (b + 1) e N)).1
          (pow_nonneg (h.y_pos t ht) _)

omit hL h in
/-- `(b + 1) a^b ≤ b a^(b + 1) + 1` for `a ≥ 0`. -/
theorem bernoulli (b : ℕ) {a : ℝ} (ha : 0 ≤ a) : (b + 1) * a ^ b ≤ b * a ^ (b + 1) + 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 := mul_le_mul_of_nonneg_left ih ha
    have h2 : 0 ≤ (a ^ (b + 1) - 1) * (a - 1) := by
      rcases le_total 1 a with h | h
      · exact mul_nonneg (sub_nonneg.2 (one_le_pow₀ h)) (sub_nonneg.2 h)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_one₀ ha h)) (sub_nonpos.2 h)
    push_cast
    have e1 : a ^ (b + 1 + 1) = a * a ^ (b + 1) := by ring
    have e2 : a * ((b + 1) * a ^ b) = (b + 1) * a ^ (b + 1) := by ring
    have e3 : a * (b * a ^ (b + 1) + 1) = b * a ^ (b + 1 + 1) + a := by ring
    rw [e2, e3] at h1
    rw [e1] at h1 ⊢
    nlinarith

/-- Jensen's inequality in the form that is needed: the inequality `bernoulli`, averaged. -/
theorem vv_bernoulli (β b N s : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (b + 1) * a ^ b * vv L x y β b N s ≤ b * a ^ (b + 1) * vv L x y β (b + 1) N s + 1 := by
  induction N generalizing s a with
  | zero => simpa [vv] using bernoulli b ha
  | succ N ih =>
    rcases Nat.lt_or_ge N s with hs | hs
    · rw [vv_of_le _ _ _ _ _ hs, vv_of_le _ _ _ _ _ hs]
      simpa using bernoulli b ha
    · rw [vv_of_lt _ _ _ _ _ hs, vv_of_lt _ _ _ _ _ hs]
      have hp := h.mean_pos β
      have key := hL.nonneg ((b * a ^ (b + 1)) • (x ^ β * y ^ (b + 1) * binA (vv L x y β (b + 1) N) s (x * y))
        - ((b + 1) * a ^ b) • (x ^ β * y ^ b * binA (vv L x y β b N) s (x * y)) + x ^ β) fun t ht => ?_
      · simp only [map_add, map_sub, map_smul, smul_eq_mul] at key
        rw [← sub_nonneg]
        have : b * a ^ (b + 1) * (L (x ^ β * y ^ (b + 1) * binA (vv L x y β (b + 1) N) s (x * y)) / L (x ^ β)) + 1 -
            (b + 1) * a ^ b * (L (x ^ β * y ^ b * binA (vv L x y β b N) s (x * y)) / L (x ^ β)) =
            (b * a ^ (b + 1) * L (x ^ β * y ^ (b + 1) * binA (vv L x y β (b + 1) N) s (x * y)) -
              (b + 1) * a ^ b * L (x ^ β * y ^ b * binA (vv L x y β b N) s (x * y)) + L (x ^ β)) / L (x ^ β) := by
          field_simp
          ring
        rw [this]
        exact div_nonneg key hp.le
      · simp only [add_ev, sub_ev, smul_ev, mul_ev, pow_ev, binA_ev]
        set u := (x : ℝ → ℝ) t
        set v := (y : ℝ → ℝ) t
        have hav : 0 ≤ a * v := mul_nonneg ha (h.y_pos t ht)
        have h1 := bin_le (n := s) (h.q_mem t ht).1 (h.q_mem t ht).2 fun k _ => ih k hav
        have h2 := bin_lin s (u * v) (b * (a * v) ^ (b + 1)) 0 1 (vv L x y β (b + 1) N) fun _ => 0
        simp only [mul_zero, add_zero, zero_mul] at h2
        rw [h2, bin_smul] at h1
        have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (h.x_pos t ht) β)
        have e1 : (a * v) ^ (b + 1) = a ^ (b + 1) * v ^ (b + 1) := mul_pow _ _ _
        have e2 : (a * v) ^ b = a ^ b * v ^ b := mul_pow _ _ _
        rw [e1, e2] at h3
        linarith

end

end Herd
