import SumDiff.Labels
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two relations leave few numbers within a given distance

If every number `f v` is reached from `f z` by a sum of differences in which each difference occurs at
most `R` times, and there are two relations that are not parallel, then `f` has at most
`(300 R + 1) ^ (K - 2)` values, where `K` is the number of differences.
-/

namespace SumDiff

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma ev_comb (d n r₁ r₂ : ι → ℤ) (t a b : ℤ) (h₁ : ev d r₁ = 0) (h₂ : ev d r₂ = 0) :
    ev d (fun l => t * n l - a * r₁ l - b * r₂ l) = t * ev d n := by
  have : ev d (fun l => t * n l - a * r₁ l - b * r₂ l) = t * ev d n - a * ev d r₁ - b * ev d r₂ := by
    simp only [ev, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [this, h₁, h₂]; ring

lemma abs_mul_le {x y X Y : ℤ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem card_bound {V : Type*} [Fintype V] (f : V → ℤ) (hf : Function.Injective f) (z : V)
    (d : ι → ℤ) (R : ℕ) (hn : ∀ v, ∃ n : ι → ℤ, (∀ i, |n i| ≤ R) ∧ f v - f z = ev d n)
    (r₁ r₂ : ι → ℤ) (h₁ : ev d r₁ = 0) (h₂ : ev d r₂ = 0) (b₁ : ∀ i, |r₁ i| ≤ 5)
    (b₂ : ∀ i, |r₂ i| ≤ 5) (i j : ι) (hij : r₁ i * r₂ j - r₁ j * r₂ i ≠ 0) :
    Fintype.card V ≤ (300 * R + 1) ^ (Fintype.card ι - 2) := by
  classical
  have hne : i ≠ j := by rintro rfl; exact hij (by ring)
  choose n hnR hnf using hn
  -- `t` times the vector, made `0` in the places `i` and `j` with the help of the two relations
  set t := r₁ i * r₂ j - r₁ j * r₂ i with ht
  let a : V → ℤ := fun v => n v i * r₂ j - n v j * r₂ i
  let b : V → ℤ := fun v => r₁ i * n v j - r₁ j * n v i
  let m : V → ι → ℤ := fun v l => t * n v l - a v * r₁ l - b v * r₂ l
  have hmi : ∀ v, m v i = 0 := by intro v; simp only [m, a, b, ht]; ring
  have hmj : ∀ v, m v j = 0 := by intro v; simp only [m, a, b, ht]; ring
  have hmb : ∀ v l, |m v l| ≤ 150 * R := by
    intro v l
    have t1 : |t| ≤ 50 := by
      have x1 := abs_le.1 (abs_mul_le (b₁ i) (b₂ j))
      have x2 := abs_le.1 (abs_mul_le (b₁ j) (b₂ i))
      rw [ht, abs_le]; constructor <;> linarith
    have t2 : |a v| ≤ 10 * R := by
      have x1 := abs_le.1 (abs_mul_le (hnR v i) (b₂ j))
      have x2 := abs_le.1 (abs_mul_le (hnR v j) (b₂ i))
      simp only [a]; rw [abs_le]; constructor <;> linarith
    have t3 : |b v| ≤ 10 * R := by
      have x1 := abs_le.1 (abs_mul_le (b₁ i) (hnR v j))
      have x2 := abs_le.1 (abs_mul_le (b₁ j) (hnR v i))
      simp only [b]; rw [abs_le]; constructor <;> linarith
    have y1 := abs_le.1 (abs_mul_le t1 (hnR v l))
    have y2 := abs_le.1 (abs_mul_le t2 (b₁ l))
    have y3 := abs_le.1 (abs_mul_le t3 (b₂ l))
    simp only [m]; rw [abs_le]; constructor <;> linarith
  have hinj : Function.Injective m := by
    intro v w hvw
    have e1 := ev_comb d (n v) r₁ r₂ t (a v) (b v) h₁ h₂
    have e2 := ev_comb d (n w) r₁ r₂ t (a w) (b w) h₁ h₂
    have e3 : ev d (m v) = ev d (m w) := by rw [hvw]
    have e4 : t * ev d (n v) = t * ev d (n w) := by rw [← e1, ← e2]; exact e3
    have e5 := mul_left_cancel₀ hij e4
    rw [← hnf, ← hnf] at e5
    exact hf (by linarith)
  -- counting
  let box : ι → Finset ℤ := fun l =>
    if l ∈ ({i, j} : Finset ι) then {0} else Finset.Icc (-(150 * R : ℤ)) (150 * R)
  have hmem : ∀ v ∈ (univ : Finset V), m v ∈ Fintype.piFinset box := by
    intro v _
    rw [Fintype.mem_piFinset]
    intro l
    simp only [box]
    split_ifs with hl
    · rw [mem_singleton]
      rcases mem_insert.1 hl with rfl | hl
      · exact hmi v
      · rw [mem_singleton.1 hl]; exact hmj v
    · rw [Finset.mem_Icc]; exact abs_le.1 (hmb v l)
  have hcard := card_le_card_of_injOn m hmem hinj.injOn
  have hbox : (Fintype.piFinset box).card = (300 * R + 1) ^ (Fintype.card ι - 2) := by
    rw [Fintype.card_piFinset]
    have : ∀ l, (box l).card = if l ∈ ({i, j} : Finset ι) then 1 else 300 * R + 1 := by
      intro l
      simp only [box]
      split_ifs
      · simp
      · rw [Int.card_Icc]; omega
    simp only [this]
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    congr 1
    rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
      card_univ, card_pair hne]
  rw [hbox, card_univ] at hcard
  exact hcard

end SumDiff
