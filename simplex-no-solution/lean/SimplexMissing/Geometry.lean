import SimplexMissing.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Int.GCD

/-!
# From the real simplex to box points

* `mem_simplex_iff`, `mem_smul_simplex_iff`, `mem_cone_iff`: the simplex, its dilates and its cone
  described by inequalities (barycentric coordinates times `N = 1 + ∑ q_i`).
* `box_of_idp`: IDP implies that a box point of height at least 2 has a height-one box point below it.
* `reflexive_iff`: the paper's Theorem 1 (every `q_i` divides `1 + ∑ q_j`).
* `corollary_one`: the paper's Corollary 1.
-/

open scoped Pointwise NNReal

namespace SimplexMissing

variable {n : ℕ}

/-- `N = 1 + ∑ q_i`. -/
def vol (q : Fin n → ℕ) : ℕ := 1 + ∑ i, q i

theorem vol_pos (q : Fin n → ℕ) : 0 < vol q := by unfold vol; omega

theorem vol_real (q : Fin n → ℕ) : (vol q : ℝ) = 1 + ∑ i, (q i : ℝ) := by
  unfold vol; push_cast; rfl

theorem vol_int (q : Fin n → ℕ) : (vol q : ℤ) = 1 + ∑ i, (q i : ℤ) := by
  unfold vol; push_cast; rfl

/-- The inequalities cutting out the `t`-th dilate. The numbers are `N` times the barycentric
coordinates of `x` at `-q` and at `e_i`. -/
def Ineq (q : Fin n → ℕ) (t : ℝ) (x : Fin n → ℝ) : Prop :=
  0 ≤ t - ∑ i, x i ∧ ∀ i, 0 ≤ (vol q : ℝ) * x i + (t - ∑ i, x i) * q i

theorem Ineq.add {q : Fin n → ℕ} {s t : ℝ} {x z : Fin n → ℝ} (h : Ineq q s x) (h' : Ineq q t z) :
    Ineq q (s + t) (x + z) := by
  have e : s + t - ∑ i, (x + z) i = (s - ∑ i, x i) + (t - ∑ i, z i) := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  refine ⟨by rw [e]; exact add_nonneg h.1 h'.1, fun i => ?_⟩
  rw [e, Pi.add_apply]
  have := add_nonneg (h.2 i) (h'.2 i)
  linarith

theorem Ineq.smul {q : Fin n → ℕ} {t a : ℝ} {x : Fin n → ℝ} (ha : 0 ≤ a) (h : Ineq q t x) :
    Ineq q (a * t) (a • x) := by
  have e : a * t - ∑ i, (a • x) i = a * (t - ∑ i, x i) := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
  refine ⟨by rw [e]; exact mul_nonneg ha h.1, fun i => ?_⟩
  rw [e, Pi.smul_apply, smul_eq_mul]
  have := mul_nonneg ha (h.2 i)
  linarith

/-- The simplex is exactly the set of points with nonnegative barycentric coordinates. -/
theorem mem_simplex_iff (q : Fin n → ℕ) (x : Fin n → ℝ) : x ∈ simplex q ↔ Ineq q 1 x := by
  have hN : (0 : ℝ) < vol q := by exact_mod_cast vol_pos q
  constructor
  · intro hx
    have hconv : Convex ℝ {x | Ineq q 1 x} := by
      intro x hx z hz a b ha hb hab
      have := (Ineq.smul ha hx).add (Ineq.smul hb hz)
      rwa [mul_one, mul_one, hab] at this
    refine convexHull_min ?_ hconv hx
    rintro v (rfl | ⟨j, rfl⟩)
    · have e : (1 : ℝ) - ∑ i, -(q i : ℝ) = vol q := by
        rw [vol_real, Finset.sum_neg_distrib]; ring
      refine ⟨by rw [e]; exact hN.le, fun i => ?_⟩
      rw [e]; apply le_of_eq; ring
    · have e : (1 : ℝ) - ∑ i, (Pi.single j (1 : ℝ) : Fin n → ℝ) i = 0 := by
        rw [Finset.sum_pi_single']; simp
      refine ⟨e.ge, fun i => ?_⟩
      rw [e, zero_mul, add_zero]
      apply mul_nonneg hN.le
      change 0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) i
      rw [Pi.single_apply]
      split <;> norm_num
  · rintro ⟨h0, hi⟩
    let b : ℝ := (1 - ∑ i, x i) / vol q
    let w : Option (Fin n) → ℝ := fun o => o.elim b (fun i => x i + b * q i)
    let z : Option (Fin n) → (Fin n → ℝ) :=
      fun o => o.elim (fun i => -(q i : ℝ)) (fun i => Pi.single i (1 : ℝ))
    have hb : b * vol q = 1 - ∑ i, x i := div_mul_cancel₀ _ hN.ne'
    have hmem : ∑ o, w o • z o ∈ simplex q := by
      refine (convex_convexHull ℝ (vertices q)).sum_mem ?_ ?_ ?_
      · rintro (_ | i) -
        · exact div_nonneg h0 hN.le
        · have := hi i
          rw [← hb] at this
          have h2 : 0 ≤ (vol q : ℝ) * (x i + b * q i) := by linarith
          exact nonneg_of_mul_nonneg_right h2 hN
      · rw [Fintype.sum_option]
        change b + ∑ i, (x i + b * q i) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [vol_real] at hb
        linarith
      · rintro (_ | i) -
        · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
        · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have hsum : ∑ o, w o • z o = x := by
      rw [Fintype.sum_option]
      funext j
      change b * -(q j : ℝ) + (∑ i, (x i + b * q i) • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j = x j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    rwa [hsum] at hmem

theorem mem_smul_simplex_iff (q : Fin n → ℕ) {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    x ∈ t • simplex q ↔ Ineq q t x := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_simplex_iff]
  constructor
  · intro h
    have := h.smul ht.le
    rwa [mul_one, smul_inv_smul₀ ht.ne'] at this
  · intro h
    have := h.smul (inv_nonneg.2 ht.le)
    rwa [inv_mul_cancel₀ ht.ne'] at this

theorem mem_cone_iff (q : Fin n → ℕ) (t : ℝ) (x : Fin n → ℝ) :
    (t, x) ∈ cone (simplex q) ↔ Ineq q t x := by
  have hN : (0 : ℝ) < vol q := by exact_mod_cast vol_pos q
  constructor
  · intro h
    have key : ∀ p ∈ Submodule.span ℝ≥0 ((fun v => ((1 : ℝ), v)) '' simplex q), Ineq q p.1 p.2 := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨v, hv, rfl⟩ := hp
        exact (mem_simplex_iff q v).1 hv
      | zero => exact ⟨by simp, fun i => by simp⟩
      | add p p' _ _ h h' => exact h.add h'
      | smul a p _ h => exact h.smul a.2
    exact key _ h
  · intro h
    -- the sum of all the inequalities is `0 ≤ N t`
    have hsum : (t - ∑ i, x i) + ∑ i, ((vol q : ℝ) * x i + (t - ∑ i, x i) * q i) = vol q * t := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have := vol_real q
      have e : ∑ i, (q i : ℝ) = vol q - 1 := by linarith
      rw [e]; ring
    have hs0 : 0 ≤ ∑ i, ((vol q : ℝ) * x i + (t - ∑ i, x i) * q i) :=
      Finset.sum_nonneg fun i _ => h.2 i
    have ht : 0 ≤ t := by
      have : 0 ≤ (vol q : ℝ) * t := by rw [← hsum]; exact add_nonneg h.1 hs0
      exact nonneg_of_mul_nonneg_right this hN
    rcases ht.eq_or_lt with h0 | hpos
    · subst h0
      rw [mul_zero] at hsum
      have hb : (0 : ℝ) - ∑ i, x i = 0 := le_antisymm (by linarith) h.1
      have hx : x = 0 := by
        funext i
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h.2 i).1
          (le_antisymm (by linarith [h.1]) hs0) i (Finset.mem_univ i)
        rw [hb, zero_mul, add_zero] at h1
        exact (mul_eq_zero.1 h1).resolve_left hN.ne'
      subst hx
      exact Submodule.zero_mem _
    · obtain ⟨v, hv, rfl⟩ := (mem_smul_simplex_iff q hpos x).2 h
      have : ((t, t • v) : ℝ × (Fin n → ℝ)) = (⟨t, ht⟩ : ℝ≥0) • ((1 : ℝ), v) := by
        ext i
        · change t = t * 1; ring
        · rfl
      change (t, t • v) ∈ cone (simplex q)
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩)

/-- For these simplices, IDP can equally be stated with the cone, as in the paper. -/
theorem idp_iff_cone (q : Fin n → ℕ) : IDP (simplex q) ↔
    ∀ m : ℕ, 1 ≤ m → ∀ w : Fin n → ℤ, ((m : ℝ), toReal w) ∈ cone (simplex q) →
      ∃ v : Fin m → Fin n → ℤ, (∀ j, toReal (v j) ∈ simplex q) ∧
        ((m : ℤ), w) = ∑ j, ((1 : ℤ), v j) := by
  have e : ∀ (m : ℕ) (v : Fin m → Fin n → ℤ), ∑ j, ((1 : ℤ), v j) = ((m : ℤ), ∑ j, v j) := by
    intro m v
    apply Prod.ext
    · rw [Prod.fst_sum]; simp
    · rw [Prod.snd_sum]
  unfold IDP
  refine forall_congr' fun m => forall_congr' fun hm => forall_congr' fun w => ?_
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [mem_smul_simplex_iff q hm', mem_cone_iff]
  refine imp_congr_right fun _ => exists_congr fun v => and_congr_right fun _ => ?_
  rw [e, Prod.mk.injEq]
  exact ⟨fun h => ⟨rfl, h.symm⟩, fun h => h.2.symm⟩

/-- The inequalities at a lattice point, over the integers. -/
theorem ineq_int {q : Fin n → ℕ} {k : ℤ} {w : Fin n → ℤ} : Ineq q k (toReal w) ↔
    0 ≤ k - ∑ i, w i ∧ ∀ i, 0 ≤ (vol q : ℤ) * w i + (k - ∑ i, w i) * q i := by
  unfold Ineq toReal
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨by exact_mod_cast h0, fun i => by have := h i; exact_mod_cast this⟩
  · rintro ⟨h0, h⟩
    exact ⟨by exact_mod_cast h0, fun i => by have := h i; exact_mod_cast this⟩

/-- **(a)** IDP implies the box-point condition: if `b` has height `h ≥ 2`, that is
`b = h + ∑ ⌊b q_i / N⌋`, then some `0 < c < b` has height one and lies below `b` in every
coordinate. (Neither reflexivity nor `b < N` is needed for this.) -/
theorem box_of_idp {q : Fin n → ℕ} (hidp : IDP (simplex q)) {b h : ℕ}
    (hh : 2 ≤ h) (hbh : b = h + ∑ i, b * q i / vol q) :
    ∃ c, 0 < c ∧ c < b ∧ c = 1 + ∑ i, c * q i / vol q ∧
      ∀ i, c * q i % vol q ≤ b * q i % vol q := by
  have hN : (0 : ℤ) < vol q := by exact_mod_cast vol_pos q
  -- the lattice point of the box point `b`
  let w : Fin n → ℤ := fun i => -((b * q i / vol q : ℕ) : ℤ)
  have hbk : ((h : ℕ) : ℤ) - ∑ i, w i = b := by
    simp only [w, Finset.sum_neg_distrib]
    have : (b : ℤ) = h + ∑ i, ((b * q i / vol q : ℕ) : ℤ) := by exact_mod_cast hbh
    linarith
  have hrem : ∀ i, (vol q : ℤ) * w i + b * q i = ((b * q i % vol q : ℕ) : ℤ) := by
    intro i
    have := Nat.div_add_mod (b * q i) (vol q)
    have h2 : (vol q : ℤ) * ((b * q i / vol q : ℕ) : ℤ) + ((b * q i % vol q : ℕ) : ℤ) = b * q i := by
      exact_mod_cast this
    simp only [w]
    linarith
  have hmem : toReal w ∈ (h : ℝ) • simplex q := by
    rw [mem_smul_simplex_iff q (by exact_mod_cast (show 0 < h by omega))]
    have : Ineq q ((h : ℤ) : ℝ) (toReal w) := by
      rw [ineq_int, hbk]
      exact ⟨by positivity, fun i => by rw [hrem i]; positivity⟩
    exact_mod_cast this
  obtain ⟨v, hv, hvw⟩ := hidp h (by omega) w hmem
  have hv' : ∀ j, 0 ≤ 1 - ∑ i, v j i ∧ ∀ i, 0 ≤ (vol q : ℤ) * v j i + (1 - ∑ i, v j i) * q i := by
    intro j
    have := (mem_simplex_iff q _).1 (hv j)
    rw [← Int.cast_one (R := ℝ)] at this
    exact ineq_int.1 this
  have hvi : ∀ i, ∑ j, v j i = w i := fun i => by rw [← hvw, Finset.sum_apply]
  -- the first summand
  let j0 : Fin h := ⟨0, by omega⟩
  have sum0 : ∑ j, (1 - ∑ i, v j i) = b := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_congr rfl fun i _ => hvi i]
    simpa using hbk
  have sumi : ∀ i, ∑ j, ((vol q : ℤ) * v j i + (1 - ∑ i, v j i) * q i) =
      ((b * q i % vol q : ℕ) : ℤ) := by
    intro i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hvi, sum0, hrem]
  have le0 : 1 - ∑ i, v j0 i ≤ b := by
    rw [← sum0]
    exact Finset.single_le_sum (f := fun j => 1 - ∑ i, v j i) (fun j _ => (hv' j).1)
      (Finset.mem_univ j0)
  have lei : ∀ i, (vol q : ℤ) * v j0 i + (1 - ∑ i, v j0 i) * q i ≤ ((b * q i % vol q : ℕ) : ℤ) := by
    intro i
    rw [← sumi i]
    exact Finset.single_le_sum (f := fun j => (vol q : ℤ) * v j i + (1 - ∑ i, v j i) * q i)
      (fun j _ => (hv' j).2 i) (Finset.mem_univ j0)
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (hv' j0).1
  have hnn := (hv' j0).2
  rw [hc] at le0
  simp only [hc] at lei hnn
  -- quotient and remainder of `c q_i` by `N`
  have hdm : ∀ i, ((c * q i / vol q : ℕ) : ℤ) = -v j0 i ∧
      ((c * q i % vol q : ℕ) : ℤ) = (vol q : ℤ) * v j0 i + c * q i := by
    intro i
    have hlt : ((b * q i % vol q : ℕ) : ℤ) < vol q := by
      exact_mod_cast Nat.mod_lt _ (vol_pos q)
    have := (Int.ediv_emod_unique (a := (c : ℤ) * q i) (b := vol q)
      (r := (vol q : ℤ) * v j0 i + c * q i) (q := -v j0 i) hN).2
      ⟨by ring, hnn i, lt_of_le_of_lt (lei i) hlt⟩
    push_cast
    exact this
  have hc1 : c = 1 + ∑ i, c * q i / vol q := by
    have : (c : ℤ) = 1 + ∑ i, ((c * q i / vol q : ℕ) : ℤ) := by
      rw [Finset.sum_congr rfl fun i _ => (hdm i).1, Finset.sum_neg_distrib, ← hc]; ring
    exact_mod_cast this
  have hcb : c ≤ b := by exact_mod_cast le0
  refine ⟨c, by omega, lt_of_le_of_ne hcb ?_, hc1, fun i => ?_⟩
  · intro hcon
    rw [hcon] at hc1
    omega
  · have := lei i
    rw [← (hdm i).2] at this
    exact_mod_cast this

/-! ### Reflexivity -/

theorem interior_of_strict {q : Fin n → ℕ} {t : ℝ} {x : Fin n → ℝ} (h0 : 0 < t - ∑ i, x i)
    (h : ∀ i, 0 < (vol q : ℝ) * x i + (t - ∑ i, x i) * q i) :
    (t, x) ∈ interior (cone (simplex q)) := by
  let U : Set (ℝ × (Fin n → ℝ)) := {p | 0 < p.1 - ∑ i, p.2 i} ∩
    ⋂ i, {p | 0 < (vol q : ℝ) * p.2 i + (p.1 - ∑ i, p.2 i) * q i}
  have hU : IsOpen U := by
    refine (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_iInter_of_finite fun i => ?_)
    exact isOpen_lt continuous_const (by fun_prop)
  have hsub : U ⊆ cone (simplex q) := by
    rintro ⟨s, z⟩ ⟨h1, h2⟩
    exact (mem_cone_iff q s z).2 ⟨le_of_lt h1, fun i => le_of_lt (Set.mem_iInter.1 h2 i)⟩
  exact interior_maximal hsub hU ⟨h0, Set.mem_iInter.2 h⟩

theorem strict_of_interior {q : Fin n → ℕ} (hpos : ∀ i, 0 < q i) {t : ℝ} {x : Fin n → ℝ}
    (h : (t, x) ∈ interior (cone (simplex q))) :
    0 < t - ∑ i, x i ∧ ∀ i, 0 < (vol q : ℝ) * x i + (t - ∑ i, x i) * q i := by
  -- moving a little in the direction `-(1, 0)` stays in the cone
  have hcont : Filter.Tendsto (fun ε : ℝ => ((t - ε, x) : ℝ × (Fin n → ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (t, x)) := by
    have : Continuous (fun ε : ℝ => ((t - ε, x) : ℝ × (Fin n → ℝ))) := by fun_prop
    have h2 := this.tendsto 0
    rw [sub_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hev := (hcont.eventually (mem_interior_iff_mem_nhds.1 h)).and self_mem_nhdsWithin
  obtain ⟨ε, hε, hε0⟩ := hev.exists
  have hε0 : 0 < ε := hε0
  obtain ⟨h1, h2⟩ := (mem_cone_iff q (t - ε) x).1 hε
  refine ⟨by linarith, fun i => ?_⟩
  have h3 := h2 i
  have h4 : 0 < ε * q i := mul_pos hε0 (by exact_mod_cast hpos i)
  linarith

/-- **Theorem 1 of the paper** (Conrads): `Δ_(1,q)` is reflexive, in the sense of the cone
definition, if and only if every `q_i` divides `1 + ∑ q_j`. -/
theorem reflexive_iff {q : Fin n → ℕ} (hpos : ∀ i, 0 < q i) :
    Reflexive (simplex q) ↔ ∀ i, q i ∣ vol q := by
  have hN : (0 : ℤ) < vol q := by exact_mod_cast vol_pos q
  have mem_cone : ∀ (m : ℤ) (x : Fin n → ℤ), (m, x) ∈ latticePoints (cone (simplex q)) ↔
      0 ≤ m - ∑ i, x i ∧ ∀ i, 0 ≤ (vol q : ℤ) * x i + (m - ∑ i, x i) * q i := fun m x =>
    (mem_cone_iff q _ _).trans ineq_int
  have mem_int : ∀ (m : ℤ) (x : Fin n → ℤ),
      (m, x) ∈ latticePoints (interior (cone (simplex q))) ↔
      0 < m - ∑ i, x i ∧ ∀ i, 0 < (vol q : ℤ) * x i + (m - ∑ i, x i) * q i := by
    intro m x
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := strict_of_interior hpos h
      unfold toReal at h1 h2
      exact ⟨by exact_mod_cast h1, fun i => by have := h2 i; exact_mod_cast this⟩
    · rintro ⟨h1, h2⟩
      refine interior_of_strict ?_ ?_
      · unfold toReal; exact_mod_cast h1
      · intro i; unfold toReal; have := h2 i; exact_mod_cast this
  constructor
  · rintro ⟨c, hc⟩
    -- every interior lattice point minus `(1,c)` is in the cone
    have hsub : ∀ (m : ℤ) (x : Fin n → ℤ), 0 < m - ∑ i, x i →
        (∀ i, 0 < (vol q : ℤ) * x i + (m - ∑ i, x i) * q i) →
        1 - ∑ i, c i ≤ m - ∑ i, x i ∧ ∀ i, (vol q : ℤ) * c i + (1 - ∑ i, c i) * q i ≤
          (vol q : ℤ) * x i + (m - ∑ i, x i) * q i := by
      intro m x h1 h2
      have := (mem_int m x).2 ⟨h1, h2⟩
      rw [← hc] at this
      obtain ⟨⟨m', x'⟩, hp, he⟩ := this
      obtain ⟨h3, h4⟩ := (mem_cone m' x').1 hp
      obtain ⟨rfl, rfl⟩ : 1 + m' = m ∧ c + x' = x := Prod.mk.inj he
      have e : 1 + m' - ∑ i, (c + x') i = (1 - ∑ i, c i) + (m' - ∑ i, x' i) := by
        simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
      rw [e]
      refine ⟨by linarith, fun i => ?_⟩
      have := h4 i
      rw [Pi.add_apply]
      linarith
    -- the coordinate of `(1,c)` at `-q` is at most one
    have hc0 : 1 - ∑ i, c i ≤ 1 := by
      have e : (1 + ∑ _i : Fin n, (1 : ℤ)) - ∑ _i : Fin n, (1 : ℤ) = 1 := by ring
      have := (hsub (1 + ∑ _i : Fin n, (1 : ℤ)) (fun _ => 1) (by rw [e]; norm_num)
        (fun i => by rw [e]; positivity)).1
      rwa [e] at this
    -- the coordinate of `(1,c)` at `e_i` is at most `gcd (q i) N`
    have hci : ∀ i, (vol q : ℤ) * c i + (1 - ∑ i, c i) * q i ≤ (Nat.gcd (q i) (vol q) : ℤ) := by
      intro i
      let A := Nat.gcdA (q i) (vol q)
      let B := Nat.gcdB (q i) (vol q)
      have hbez : (Nat.gcd (q i) (vol q) : ℤ) = q i * A + vol q * B := Nat.gcd_eq_gcd_ab _ _
      have hg : (0 : ℤ) < Nat.gcd (q i) (vol q) := by
        exact_mod_cast Nat.gcd_pos_of_pos_left _ (hpos i)
      let b : ℤ := A + vol q * (|A| + 1)
      have hb : 0 < b := by
        have h1 : 1 * (|A| + 1) ≤ (vol q : ℤ) * (|A| + 1) :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        have h2 := neg_abs_le A
        change 0 < A + vol q * (|A| + 1)
        linarith
      let x : Fin n → ℤ := fun k => if k = i then B - q i * (|A| + 1) else 1
      have e : (b + ∑ k, x k) - ∑ k, x k = b := by ring
      have hxi : (vol q : ℤ) * x i + b * q i = Nat.gcd (q i) (vol q) := by
        have : x i = B - q i * (|A| + 1) := ite_eq_left rfl
        rw [this, hbez]
        change _ + (A + vol q * (|A| + 1)) * _ = _
        ring
      have := (hsub (b + ∑ k, x k) x (by rw [e]; exact hb) (fun k => by
        rw [e]
        by_cases hk : k = i
        · subst hk; rw [hxi]; exact hg
        · have : x k = 1 := ite_eq_right hk
          rw [this]
          have := mul_nonneg hb.le (Int.natCast_nonneg (q k))
          linarith)).2 i
      rwa [e, hxi] at this
    -- all these coordinates add up to `N = 1 + ∑ q_i`, so every bound is attained
    have hsum : (1 - ∑ i, c i) + ∑ i, ((vol q : ℤ) * c i + (1 - ∑ i, c i) * q i) = vol q := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have : ∑ i, (q i : ℤ) = vol q - 1 := by rw [vol_int]; ring
      rw [this]; ring
    have hle : ∀ i ∈ Finset.univ, Nat.gcd (q i) (vol q) ≤ q i := fun i _ =>
      Nat.gcd_le_left _ (hpos i)
    have hge : ∑ i, q i ≤ ∑ i, Nat.gcd (q i) (vol q) := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hci i
      have h2 := vol_int q
      have : (∑ i, (q i : ℤ)) ≤ ∑ i, (Nat.gcd (q i) (vol q) : ℤ) := by linarith
      exact_mod_cast this
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) hge)
    intro i
    have := heq i (Finset.mem_univ i)
    rw [← this]
    exact Nat.gcd_dvd_right _ _
  · intro hdvd
    refine ⟨0, ?_⟩
    ext ⟨m, x⟩
    rw [mem_int]
    constructor
    · rintro ⟨⟨m', x'⟩, hp, he⟩
      obtain ⟨h3, h4⟩ := (mem_cone m' x').1 hp
      obtain ⟨rfl, rfl⟩ : 1 + m' = m ∧ 0 + x' = x := Prod.mk.inj he
      rw [zero_add]
      refine ⟨by linarith, fun i => ?_⟩
      have h5 := h4 i
      have h6 : (0 : ℤ) < q i := by exact_mod_cast hpos i
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨(m - 1, x), (mem_cone _ _).2 ⟨by linarith, fun i => ?_⟩, ?_⟩
      · -- a positive multiple of `q i` is at least `q i`
        have hd : (q i : ℤ) ∣ (vol q : ℤ) * x i + (m - ∑ i, x i) * q i :=
          Int.dvd_add (Dvd.dvd.mul_right (by exact_mod_cast hdvd i) _) (Dvd.intro_left _ rfl)
        have := Int.le_of_dvd (h2 i) hd
        linarith
      · change (1 + (m - 1), 0 + x) = (m, x)
        rw [zero_add, add_sub_cancel]

/-- **(b)** Corollary 1 of the paper: if every `q_i` divides `N` and the simplex is IDP, then
`1 + ∑ (q_i mod q_j) = q_j` for every `j`. -/
theorem corollary_one {q : Fin n → ℕ} (hpos : ∀ i, 0 < q i) (hdvd : ∀ i, q i ∣ vol q)
    (hidp : IDP (simplex q)) (j : Fin n) : 1 + ∑ i, q i % q j = q j := by
  obtain ⟨c, hc⟩ := hdvd j
  have hQ := hpos j
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc; have := vol_pos q; omega
    · exact h
  rcases Nat.lt_or_ge 1 (q j) with hQ1 | hQ1
  · have hdiv : ∀ i, c * q i / vol q = q i / q j := by
      intro i
      rw [hc, mul_comm (q j) c, Nat.mul_div_mul_left _ _ hc0]
    have hN : q j * c = 1 + ∑ i, q i % q j + q j * ∑ i, q i / q j := by
      rw [← hc, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      unfold vol
      congr 1
      exact Finset.sum_congr rfl fun i _ => (Nat.mod_add_div _ _).symm
    -- the height of the box point `c`
    obtain ⟨h, hh⟩ : ∃ h, c = h + ∑ i, q i / q j := by
      have : ∑ i, q i / q j ≤ c := by
        by_contra hcon
        have := Nat.mul_le_mul_left (q j) (Nat.le_of_lt (Nat.lt_of_not_le hcon))
        omega
      exact ⟨c - ∑ i, q i / q j, by omega⟩
    have hQh : q j * h = 1 + ∑ i, q i % q j := by
      have : q j * c = q j * h + q j * ∑ i, q i / q j := by rw [← mul_add, ← hh]
      omega
    have hlt : c < vol q := by
      rw [hc]
      calc c = 1 * c := (one_mul c).symm
        _ < q j * c := Nat.mul_lt_mul_of_pos_right hQ1 hc0
    by_cases h2 : 2 ≤ h
    · exfalso
      obtain ⟨c', hc'0, hc'lt, -, hle⟩ := box_of_idp hidp h2 (by
        rw [Finset.sum_congr rfl fun i _ => hdiv i]; exact hh)
      have h3 := hle j
      have e : c * q j = vol q := by rw [hc]; ring
      rw [e, Nat.mod_self] at h3
      rw [Nat.mod_eq_of_lt (by rw [← e]; exact Nat.mul_lt_mul_of_pos_right hc'lt hQ)] at h3
      have := Nat.mul_pos hc'0 hQ
      omega
    · have : h = 1 := by
        rcases Nat.eq_zero_or_pos h with h0 | h0
        · rw [h0, mul_zero] at hQh; omega
        · omega
      rw [this, mul_one] at hQh
      exact hQh.symm
  · have h1 : q j = 1 := by omega
    rw [h1]
    simp [Nat.mod_one]

end SimplexMissing
