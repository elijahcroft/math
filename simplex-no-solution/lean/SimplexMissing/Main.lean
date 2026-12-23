import SimplexMissing.Arith
import SimplexMissing.Geometry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The theorem, and the "exists" half of Conjecture 1

* `no_idp_reflexive`: the theorem for every `y ≥ 2`, written out in full.
* `existence_half_false`, `conjecture1_false`: the consequences for Conjecture 1 of the paper,
  with multiplicity vector `(1,1,1,1,2)`.
-/

namespace SimplexMissing

/-- The common core: `q` is any vector whose entries are `r1, r2, r3, r4` once each and `r5`
exactly `y` times. This is expressed by `hsum`. -/
theorem core {n : ℕ} (q : Fin n → ℕ) {y r1 r2 r3 r4 r5 : ℕ} (hy : 2 ≤ y)
    (h1 : 0 < r1) (h12 : r1 < r2) (h23 : r2 < r3) (h34 : r3 < r4) (h45 : r4 < r5)
    (d13 : r1 ∣ r3) (d14 : r1 ∣ r4) (d23 : r2 ∣ r3) (d25 : r2 ∣ r5)
    (n15 : ¬ r1 ∣ r5) (n24 : ¬ r2 ∣ r4) (n34 : ¬ r3 ∣ r4) (n35 : ¬ r3 ∣ r5) (n45 : ¬ r4 ∣ r5)
    (hsum : ∀ g : ℕ → ℕ, ∑ i, g (q i) = g r1 + g r2 + g r3 + g r4 + y * g r5)
    (hrefl : Reflexive (simplex q)) (hidp : IDP (simplex q)) : False := by
  -- every entry of `q` is positive
  have hpos : ∀ i, 0 < q i := by
    have h := hsum (fun s => if s = 0 then 1 else 0)
    simp only [show r1 ≠ 0 by omega, show r2 ≠ 0 by omega, show r3 ≠ 0 by omega,
      show r4 ≠ 0 by omega, show r5 ≠ 0 by omega, ite_false, mul_zero, add_zero] at h
    intro i
    have h2 := (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i)
    by_contra hcon
    have h0 : q i = 0 := by omega
    simp [h0] at h2
  -- every `r` occurs in `q`
  have hocc : ∀ s, s = r1 ∨ s = r2 ∨ s = r3 ∨ s = r4 ∨ s = r5 → ∃ i, q i = s := by
    intro s hs
    by_contra hcon
    have h := hsum (fun t => if t = s then 1 else 0)
    rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => hcon ⟨i, hi⟩] at h
    rcases hs with hs | hs | hs | hs | hs <;> simp [hs] at h <;> omega
  have hdvd := (reflexive_iff hpos).1 hrefl
  have hN : vol q = 1 + (r1 + r2 + r3 + r4 + y * r5) := by
    unfold vol; rw [hsum fun s => s]
  refine arithmetic_core hy h1 h12 h23 h34 h45 d13 d14 d23 d25 n15 n24 n34 n35 n45 hN ?_ ?_
  · -- Corollary 1
    intro s hs
    obtain ⟨j, hj⟩ := hocc s (by tauto)
    have h := corollary_one hpos hdvd hidp j
    rw [hj, hsum fun t => t % s] at h
    exact h
  · -- box points
    intro c1 c2 c3 c4 c5 e1 e2 e3 e4 e5 b h hb hh hbh
    have hN0 := vol_pos q
    have hdiv : ∀ r c, 0 < r → vol q = r * c → b * r / vol q = b / c := fun r c hr e => by
      rw [e, mul_comm r c, Nat.mul_div_mul_right _ _ hr]
    obtain ⟨b', hb0, hlt, -, hle⟩ := box_of_idp hidp hh (by
      rw [hsum fun t => b * t / vol q, hdiv r1 c1 (by omega) e1, hdiv r2 c2 (by omega) e2,
        hdiv r3 c3 (by omega) e3, hdiv r4 c4 (by omega) e4, hdiv r5 c5 (by omega) e5]
      exact hbh)
    have hmod : ∀ r c, 0 < r → (∃ i, q i = r) → vol q = r * c → b' % c ≤ b % c := by
      rintro r c hr ⟨i, rfl⟩ e
      have := hle i
      rw [e, mul_comm b', mul_comm b, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at this
      exact Nat.le_of_mul_le_mul_left this hr
    exact ⟨b', hb0, hlt, hmod r1 c1 (by omega) (hocc _ (by simp)) e1,
      hmod r2 c2 (by omega) (hocc _ (by simp)) e2, hmod r3 c3 (by omega) (hocc _ (by simp)) e3,
      hmod r4 c4 (by omega) (hocc _ (by simp)) e4, hmod r5 c5 (by omega) (hocc _ (by simp)) e5⟩

/-- `q = (r1, r2, r3, r4, r5, …, r5)` with `r5` repeated `y` times, a vector of length `4 + y`. -/
def qVec (y r1 r2 r3 r4 r5 : ℕ) : Fin (4 + y) → ℕ :=
  Fin.append ![r1, r2, r3, r4] (fun _ : Fin y => r5)

/-- **Main theorem.** For every `y ≥ 2` there are no positive integers `r1 < r2 < r3 < r4 < r5`
whose only divisibilities are `r1 ∣ r3`, `r1 ∣ r4`, `r2 ∣ r3`, `r2 ∣ r5`, such that the simplex
`Δ_(1,q)` with `q = (r1, r2, r3, r4, r5, …, r5)` (`r5` repeated `y` times) is reflexive and IDP. -/
theorem no_idp_reflexive (y : ℕ) (hy : 2 ≤ y) :
    ¬ ∃ r1 r2 r3 r4 r5 : ℕ,
      (0 < r1 ∧ r1 < r2 ∧ r2 < r3 ∧ r3 < r4 ∧ r4 < r5) ∧
      (r1 ∣ r3 ∧ r1 ∣ r4 ∧ r2 ∣ r3 ∧ r2 ∣ r5) ∧
      (¬ r1 ∣ r2 ∧ ¬ r1 ∣ r5 ∧ ¬ r2 ∣ r4 ∧ ¬ r3 ∣ r4 ∧ ¬ r3 ∣ r5 ∧ ¬ r4 ∣ r5) ∧
      Reflexive (simplex (qVec y r1 r2 r3 r4 r5)) ∧ IDP (simplex (qVec y r1 r2 r3 r4 r5)) := by
  rintro ⟨r1, r2, r3, r4, r5, ⟨h1, h12, h23, h34, h45⟩, ⟨d13, d14, d23, d25⟩,
    ⟨-, n15, n24, n34, n35, n45⟩, hrefl, hidp⟩
  refine core _ hy h1 h12 h23 h34 h45 d13 d14 d23 d25 n15 n24 n34 n35 n45 (fun g => ?_) hrefl hidp
  rw [Fin.sum_univ_add]
  simp [qVec, Fin.sum_univ_four]

/-! ### Conjecture 1 of the paper -/

variable {d : ℕ}

/-- The vector `(r, x) = (r_1, …, r_1, r_2, …, r_2, …, r_d, …, r_d)` with `r_i` repeated `x_i`
times, as a list. -/
def expand (r x : Fin d → ℕ) : List ℕ := (List.ofFn fun i => List.replicate (x i) (r i)).flatten

/-- The simplex `Δ_(1,q)` for `q = (r, x)`; it lives in `ℝ^n` with `n = x_1 + … + x_d`. -/
def simplexOf (r x : Fin d → ℕ) : Set (Fin (expand r x).length → ℝ) :=
  simplex fun i => (expand r x).get i

/-- `r` is division compatible with the relation `R` (read `R i j` as `i < j` in the poset):
`i < j` in the poset if and only if `r_i ∣ r_j`, for distinct `i, j`. -/
def DivisionCompatible (r : Fin d → ℕ) (R : Fin d → Fin d → Prop) : Prop :=
  ∀ i j, R i j ↔ i ≠ j ∧ r i ∣ r j

/-- A support vector: positive entries in increasing order `r_1 < … < r_d`. -/
def IsSupport (r : Fin d → ℕ) : Prop := (∀ i, 0 < r i) ∧ StrictMono r

/-- A divisibility poset: one that arises from a set of positive integers, listed in increasing
order. -/
def IsDivisibilityPoset (R : Fin d → Fin d → Prop) : Prop :=
  ∃ r : Fin d → ℕ, IsSupport r ∧ DivisionCompatible r R

/-- `r` is the support vector of an IDP reflexive simplex with multiplicity vector `x` that is
division compatible with `R`. -/
def Solves (x : Fin d → ℕ) (R : Fin d → Fin d → Prop) (r : Fin d → ℕ) : Prop :=
  IsSupport r ∧ DivisionCompatible r R ∧ Reflexive (simplexOf r x) ∧ IDP (simplexOf r x)

/-- Conjecture 1 of the paper: for every positive multiplicity vector and every divisibility poset
that is not an antichain there is a unique IDP reflexive simplex with these data. -/
def Conjecture1 : Prop :=
  ∀ (d : ℕ) (x : Fin d → ℕ) (R : Fin d → Fin d → Prop), (∀ i, 0 < x i) →
    IsDivisibilityPoset R → (∃ i j, R i j) → ∃! r, Solves x R r

/-- The "exists" half of Conjecture 1. -/
def ExistenceHalf : Prop :=
  ∀ (d : ℕ) (x : Fin d → ℕ) (R : Fin d → Fin d → Prop), (∀ i, 0 < x i) →
    IsDivisibilityPoset R → (∃ i j, R i j) → ∃ r, Solves x R r

/-- The relation on `{1,…,5}` with exactly `1<3, 1<4, 2<3, 2<5` (indices here start at 0). -/
def R0 : Fin 5 → Fin 5 → Prop := fun i j =>
  (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 4)

/-- `R0` is a divisibility poset: it comes from the numbers `2, 3, 6, 8, 9`. -/
theorem R0_isDivisibilityPoset : IsDivisibilityPoset R0 := by
  refine ⟨![2, 3, 6, 8, 9], ⟨by decide, by decide⟩, ?_⟩
  unfold DivisionCompatible R0
  decide

/-- The theorem in the language of Conjecture 1: nothing has multiplicity vector `(1,1,1,1,y)`
and poset `R0` once `y ≥ 2`. -/
theorem no_solution (y : ℕ) (hy : 2 ≤ y) : ¬ ∃ r, Solves ![1, 1, 1, 1, y] R0 r := by
  rintro ⟨r, ⟨hpos, hmono⟩, hcomp, hrefl, hidp⟩
  have lt : ∀ i j : Fin 5, i < j → r i < r j := fun i j h => hmono h
  have yes : ∀ i j, R0 i j → r i ∣ r j := fun i j h => ((hcomp i j).1 h).2
  have no : ∀ i j, i ≠ j → ¬ R0 i j → ¬ r i ∣ r j := fun i j h h' h'' =>
    h' ((hcomp i j).2 ⟨h, h''⟩)
  unfold R0 at yes no
  refine core (fun i => (expand r ![1, 1, 1, 1, y]).get i) hy (hpos 0) (lt 0 1 (by decide))
    (lt 1 2 (by decide)) (lt 2 3 (by decide)) (lt 3 4 (by decide)) (yes 0 2 (by decide))
    (yes 0 3 (by decide)) (yes 1 2 (by decide)) (yes 1 4 (by decide)) (no 0 4 (by decide) (by decide))
    (no 1 3 (by decide) (by decide)) (no 2 3 (by decide) (by decide))
    (no 2 4 (by decide) (by decide)) (no 3 4 (by decide) (by decide)) (fun g => ?_) hrefl hidp
  have e : ∀ l : List ℕ, ∑ i : Fin l.length, g (l.get i) = (l.map g).sum := by
    intro l
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rw [e]
  simp [expand, List.ofFn_succ, add_assoc]

/-- The "exists" half of Conjecture 1 is false: take `y = 2`, multiplicities `(1,1,1,1,2)`. -/
theorem existence_half_false : ¬ ExistenceHalf := fun h =>
  no_solution 2 le_rfl (h 5 ![1, 1, 1, 1, 2] R0 (by decide) R0_isDivisibilityPoset
    ⟨0, 2, by unfold R0; decide⟩)

/-- Hence Conjecture 1 itself is false. -/
theorem conjecture1_false : ¬ Conjecture1 := fun h =>
  existence_half_false fun d x R h1 h2 h3 => (h d x R h1 h2 h3).exists

end SimplexMissing
