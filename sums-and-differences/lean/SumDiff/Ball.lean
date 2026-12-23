import SumDiff.Statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The graphs

The vertices are integer vectors with `k` entries. Two different vectors are joined if their sum is
`2 e_i`, twice a unit vector. We take the vertices that can be reached from a vector `z` in at most `R`
steps.
-/

namespace SumDiff

open Finset

variable {k : ℕ}

/-- All vectors that can be reached from `z` in at most `R` steps `v ↦ 2 e_i - v`. -/
def ball (z : Fin k → ℤ) : ℕ → Finset (Fin k → ℤ)
  | 0 => {z}
  | R + 1 => ball z R ∪ (univ ×ˢ ball z R).image (fun q => Pi.single q.1 2 - q.2)

/-- The graph on this ball: `v` and `w` are joined if `v ≠ w` and `v + w = 2 e_i` for some `i`. -/
def ballGraph (z : Fin k → ℤ) (R : ℕ) : SimpleGraph (ball z R) where
  Adj v w := v ≠ w ∧ ∃ i, (v : Fin k → ℤ) + (w : Fin k → ℤ) = Pi.single i 2
  symm := ⟨fun v w h => ⟨h.1.symm, h.2.imp fun i hi => by rw [add_comm]; exact hi⟩⟩
  loopless := ⟨fun v h => h.1 rfl⟩

variable (z : Fin k → ℤ)

lemma mem_ball_succ {R : ℕ} {v : Fin k → ℤ} :
    v ∈ ball z (R + 1) ↔ v ∈ ball z R ∨ ∃ i, ∃ w ∈ ball z R, Pi.single i 2 - w = v := by
  simp only [ball, mem_union, mem_image, mem_product, mem_univ, true_and, Prod.exists]

lemma ball_mono {R S : ℕ} (h : R ≤ S) : ball z R ⊆ ball z S := by
  induction h with
  | refl => exact Subset.refl _
  | step _ ih => exact fun v hv => (mem_ball_succ z).2 (Or.inl (ih hv))

lemma self_mem (R : ℕ) : z ∈ ball z R := ball_mono z (Nat.zero_le R) (by simp [ball])

lemma step_mem {R : ℕ} {v : Fin k → ℤ} (hv : v ∈ ball z R) (i : Fin k) :
    Pi.single i 2 - v ∈ ball z (R + 1) := (mem_ball_succ z).2 (Or.inr ⟨i, v, hv, rfl⟩)

/-- Induction along paths that start at `z` and stay in the ball. -/
lemma ball_induction (R : ℕ) (P : ℕ → ball z R → Prop) (h0 : P 0 ⟨z, self_mem z R⟩)
    (hmono : ∀ r v, P r v → P (r + 1) v)
    (hstep : ∀ r v w, (ballGraph z R).Adj v w → P r v → P (r + 1) w) (v : ball z R) : P R v := by
  have key : ∀ r, r ≤ R → ∀ v : ball z R, (v : Fin k → ℤ) ∈ ball z r → P r v := by
    intro r
    induction r with
    | zero =>
      intro _ v hv
      have : v = ⟨z, self_mem z R⟩ := Subtype.ext (by simpa [ball] using hv)
      rw [this]; exact h0
    | succ r ih =>
      intro hr v hv
      rcases (mem_ball_succ z).1 hv with h | ⟨i, w, hw, hwv⟩
      · exact hmono r v (ih (by omega) v h)
      · have hw' := ih (by omega) ⟨w, ball_mono z (by omega) hw⟩ hw
        by_cases he : (w : Fin k → ℤ) = v
        · have : (⟨w, ball_mono z (by omega) hw⟩ : ball z R) = v := Subtype.ext he
          rw [this] at hw'; exact hmono r v hw'
        · refine hstep r _ v ⟨fun h => he (congrArg Subtype.val h), i, ?_⟩ hw'
          simp [← hwv]
  exact key R le_rfl v v.2

lemma ball_connected (R : ℕ) : (ballGraph z R).Connected := by
  have h : ∀ v, (ballGraph z R).Reachable ⟨z, self_mem z R⟩ v :=
    ball_induction z R (fun _ v => (ballGraph z R).Reachable ⟨z, self_mem z R⟩ v)
      (SimpleGraph.Reachable.refl _) (fun _ _ h => h) (fun _ _ _ h h' => h'.trans h.reachable)
  have : Nonempty (ball z R) := ⟨⟨z, self_mem z R⟩⟩
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

lemma ball_bound (hz : ∀ i, |z i| ≤ 2) (R : ℕ) :
    ∀ v ∈ ball z R, ∀ i, |v i| ≤ 2 + 2 * R := by
  induction R with
  | zero => intro v hv i; simp only [ball, mem_singleton] at hv; subst hv; simpa using hz i
  | succ R ih =>
    intro v hv i
    rcases (mem_ball_succ z).1 hv with h | ⟨j, w, hw, rfl⟩
    · have := ih v h i; push_cast; linarith
    · have h1 := abs_le.1 (ih w hw i)
      have h2 : (0 : ℤ) ≤ (Pi.single j 2 : Fin k → ℤ) i ∧ (Pi.single j 2 : Fin k → ℤ) i ≤ 2 := by
        rw [Pi.single_apply]; split_ifs <;> simp
      rw [Pi.sub_apply, abs_le]; push_cast
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### The sum index is at most `k` -/

/-- Read the vector as digits in base `B`. -/
def digits (B : ℤ) (v : Fin k → ℤ) : ℤ := ∑ i, v i * B ^ (i : ℕ)

lemma digits_eq_zero (B : ℤ) : ∀ (k : ℕ) (c : Fin k → ℤ), (∀ i, |c i| < B) →
    digits B c = 0 → c = 0 := by
  intro k
  induction k with
  | zero => intro c _ _; funext i; exact i.elim0
  | succ k ih =>
    intro c hc h
    have hB : 0 < B := (abs_nonneg _).trans_lt (hc 0)
    have h1 : digits B c = c 0 + B * digits B (fun i : Fin k => c i.succ) := by
      simp only [digits, Fin.sum_univ_succ, mul_sum, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [h] at h1
    have h2 : c 0 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (m := B) ?_ (hc 0)
      exact ⟨-digits B (fun i : Fin k => c i.succ), by linarith⟩
    rw [h2, zero_add] at h1
    have h3 : digits B (fun i : Fin k => c i.succ) = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · omega
      · exact h
    have h4 := ih _ (fun i => hc i.succ) h3
    funext i
    refine Fin.cases h2 (fun j => ?_) i
    exact congrFun h4 j

lemma digits_sub (B : ℤ) (v w : Fin k → ℤ) : digits B (v - w) = digits B v - digits B w := by
  simp only [digits, Pi.sub_apply, sub_mul, sum_sub_distrib]

lemma digits_add (B : ℤ) (v w : Fin k → ℤ) : digits B (v + w) = digits B v + digits B w := by
  simp only [digits, Pi.add_apply, add_mul, sum_add_distrib]

lemma sums_le (hz : ∀ i, |z i| ≤ 2) (R : ℕ) :
    ∃ f : ball z R → ℤ, Function.Injective f ∧ (sums (ballGraph z R) f).ncard ≤ k := by
  refine ⟨fun v => digits (4 * R + 5) (v : Fin k → ℤ), fun v w h => ?_, ?_⟩
  · have h1 : digits (4 * R + 5) ((v : Fin k → ℤ) - (w : Fin k → ℤ)) = 0 := by
      rw [digits_sub]; exact sub_eq_zero.2 h
    have h2 := digits_eq_zero _ k _ (fun i => ?_) h1
    · exact Subtype.ext (sub_eq_zero.1 h2)
    · have a1 := abs_le.1 (ball_bound z hz R v v.2 i)
      have a2 := abs_le.1 (ball_bound z hz R w w.2 i)
      rw [Pi.sub_apply, abs_lt]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · have hsub : sums (ballGraph z R) (fun v => digits (4 * R + 5) (v : Fin k → ℤ)) ⊆
        ((univ : Finset (Fin k)).image fun i => digits (4 * R + 5) (Pi.single i 2 : Fin k → ℤ)) := by
      rintro s ⟨u, v, ⟨-, i, hi⟩, rfl⟩
      rw [← digits_add, hi]
      simp
    calc (sums (ballGraph z R) (fun v => digits (4 * R + 5) (v : Fin k → ℤ))).ncard
        ≤ (((univ : Finset (Fin k)).image fun i =>
            digits (4 * R + 5) (Pi.single i 2 : Fin k → ℤ) : Finset ℤ) : Set ℤ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ ≤ k := by
          rw [Set.ncard_coe_finset]
          exact card_image_le.trans (by simp)

/-! ### The sum index is at least `k` -/

lemma sums_finite {V : Type} [Finite V] (G : SimpleGraph V) (f : V → ℤ) : (sums G f).Finite := by
  refine (Set.finite_range fun q : V × V => f q.1 + f q.2).subset ?_
  rintro s ⟨u, v, -, rfl⟩
  exact ⟨(u, v), rfl⟩

lemma differences_finite {V : Type} [Finite V] (G : SimpleGraph V) (f : V → ℤ) :
    (differences G f).Finite := by
  refine (Set.finite_range fun q : V × V => |f q.1 - f q.2|).subset ?_
  rintro s ⟨u, v, -, rfl⟩
  exact ⟨(u, v), rfl⟩

lemma le_sums (hz : ∀ i, Pi.single i 2 - z ≠ z) (R : ℕ) (hR : 1 ≤ R) (f : ball z R → ℤ)
    (hf : Function.Injective f) : k ≤ (sums (ballGraph z R) f).ncard := by
  let w : Fin k → ball z R := fun i => ⟨Pi.single i 2 - z, ball_mono z hR (step_mem z (self_mem z 0) i)⟩
  let g : Fin k → ℤ := fun i => f ⟨z, self_mem z R⟩ + f (w i)
  have hg : Function.Injective g := by
    intro i j hij
    have h1 : w i = w j := hf (by simpa [g] using hij)
    have h2 : (Pi.single i 2 - z : Fin k → ℤ) = Pi.single j 2 - z := congrArg Subtype.val h1
    have h3 := congrFun (sub_left_injective h2) i
    by_contra hne
    simp [hne] at h3
  have hsub : ((univ.image g : Finset ℤ) : Set ℤ) ⊆ sums (ballGraph z R) f := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hs)
    refine ⟨⟨z, self_mem z R⟩, w i, ⟨fun h => hz i (congrArg Subtype.val h).symm, i, ?_⟩, rfl⟩
    simp [w]
  have h := Set.ncard_le_ncard hsub (sums_finite _ f)
  rw [Set.ncard_coe_finset, card_image_of_injective _ hg] at h
  simpa using h

/-! ### The ball is large -/

lemma shift_mem {R : ℕ} {v : Fin k → ℤ} (hv : v ∈ ball z R) (i j : Fin k) (t : ℕ) :
    v + (t : ℤ) • (Pi.single j 2 - Pi.single i 2 : Fin k → ℤ) ∈ ball z (R + 2 * t) := by
  induction t with
  | zero => simpa using hv
  | succ t ih =>
    have h := step_mem z (step_mem z ih i) j
    have e : v + ((t + 1 : ℕ) : ℤ) • (Pi.single j 2 - Pi.single i 2 : Fin k → ℤ)
        = Pi.single j 2 - (Pi.single i 2
          - (v + (t : ℤ) • (Pi.single j 2 - Pi.single i 2 : Fin k → ℤ))) := by
      funext l
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [e]; exact h

lemma shifts_mem {m : ℕ} (z : Fin (m + 1) → ℤ) (t : Fin m → ℕ) (s : Finset (Fin m)) :
    z + ∑ i ∈ s, (t i : ℤ) • (Pi.single i.succ 2 - Pi.single 0 2 : Fin (m + 1) → ℤ)
      ∈ ball z (∑ i ∈ s, 2 * t i) := by
  induction s using Finset.induction_on with
  | empty => simp [ball]
  | insert a s ha ih =>
    have h := shift_mem z ih 0 a.succ (t a)
    rw [sum_insert ha, sum_insert ha, add_comm (2 * t a)]
    have e : ∀ x y : Fin (m + 1) → ℤ, z + (x + y) = z + y + x := by intro x y; ring
    rw [e]; exact h

lemma le_card_ball {m : ℕ} (z : Fin (m + 1) → ℤ) (u : ℕ) :
    (u + 1) ^ m ≤ (ball z (2 * m * u)).card := by
  let g : (Fin m → Fin (u + 1)) → (Fin (m + 1) → ℤ) := fun t =>
    z + ∑ i, ((t i : ℕ) : ℤ) • (Pi.single i.succ 2 - Pi.single 0 2 : Fin (m + 1) → ℤ)
  have hg : ∀ t j, g t j.succ = z j.succ + 2 * (t j : ℕ) := by
    intro t j
    simp only [g, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Pi.single_apply, Fin.succ_inj, Fin.succ_ne_zero, ite_false, sub_zero, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]; simp; ring
  have hinj : Function.Injective g := by
    intro t t' h
    funext j
    have h1 := congrFun h j.succ
    rw [hg, hg] at h1
    exact Fin.ext (by omega)
  have hmem : ∀ t ∈ (univ : Finset (Fin m → Fin (u + 1))), g t ∈ ball z (2 * m * u) := by
    intro t _
    refine ball_mono z ?_ (shifts_mem z (fun i => (t i : ℕ)) univ)
    calc ∑ i, 2 * (t i : ℕ) ≤ ∑ _i : Fin m, 2 * u :=
          sum_le_sum fun i _ => by have := (t i).2; omega
      _ = 2 * m * u := by simp; ring
  have h := card_le_card_of_injOn g hmem hinj.injOn
  simpa using h

end SumDiff
