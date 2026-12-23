import Mutant.Four
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Theorem C: for every fitness below 1 some network prefers the temperature start

Every place of a network `w` is replaced by a cluster of `k` places. The child of an individual in cluster `i` stays, with
probability `1 - e`, in cluster `i`, and moves, with probability `e`, to a cluster chosen by `w i`; inside the cluster all `k`
places are equally likely. For small `e` a cluster is nearly always uniform, and the clusters together behave like
the network `w` with fitness `r ^ k`.
-/

namespace Mutant

open Finset Filter Topology

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The network of clusters: `(i, a)` is place number `a` in cluster `i`. -/
noncomputable def clusters (w : V → V → ℝ) (k : ℕ) (e : ℝ) (p q : V × Fin k) : ℝ :=
  (e * w p.1 q.1 + (1 - e) * (if p.1 = q.1 then 1 else 0)) / k

section

variable {w : V → V → ℝ} {k : ℕ}

lemma clusters_isNetwork (hw : IsNetwork w) (hk : 0 < k) {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    IsNetwork (clusters w k e) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hpos : ∀ (i j : V) (a b : Fin k), i = j ∨ 0 < w i j → 0 < clusters w k e (i, a) (j, b) := by
    intro i j a b h
    refine div_pos ?_ hk'
    have := mul_nonneg h0.le (hw.nonneg i j)
    rcases h with h | h
    · simp only [h, ite_true, mul_one]
      have := mul_nonneg h0.le (hw.nonneg j j)
      linarith
    · have h2 := mul_pos h0 h
      have h3 : (0 : ℝ) ≤ (1 - e) * (if i = j then 1 else 0) := by split_ifs <;> linarith
      simp only
      linarith
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    refine div_nonneg (add_nonneg (mul_nonneg h0.le (hw.nonneg _ _)) ?_) hk'.le
    split_ifs <;> linarith
  · intro p
    have hc : ∀ j b, clusters w k e p (j, b) = (e * w p.1 j + (1 - e) * (if p.1 = j then 1 else 0)) / k := fun _ _ => rfl
    rw [Fintype.sum_prod_type]
    simp only [hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, ← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, hw.row_sum]
    simp only [sum_ite_eq, mem_univ, ite_true]
    field_simp
    ring
  · rintro ⟨i, a⟩ ⟨j, b⟩
    have key : ∀ j, Relation.ReflTransGen (fun a b => 0 < w a b) i j →
        ∀ b, Relation.ReflTransGen (fun p q => 0 < clusters w k e p q) (i, a) (j, b) := by
      intro j h
      induction h with
      | refl => exact fun b => .single (hpos _ _ _ _ (.inl rfl))
      | tail _ h ih => exact fun b => (ih a).tail (hpos _ _ _ _ (.inr h))
    exact key j (hw.connected i j) b

lemma clusters_temperature (hk : 0 < k) (e : ℝ) (q : V × Fin k) :
    1 - temperature (clusters w k e) q = e * (1 - temperature w q.1) := by
  have hk' : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 hk).ne'
  have hc : ∀ i a, clusters w k e (i, a) q = (e * w i q.1 + (1 - e) * (if i = q.1 then 1 else 0)) / k := fun _ _ => rfl
  unfold temperature
  rw [Fintype.sum_prod_type]
  simp only [hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, ← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum]
  simp only [sum_ite_eq', mem_univ, ite_true]
  field_simp
  ring

/-- The set of mutants in which the clusters in `S` are full and, besides, cluster `j` has mutants at `B`. -/
def mixed (S : Finset V) (j : V) (B : Finset (Fin k)) : Finset (V × Fin k) :=
  univ.filter fun p => p.1 ∈ S ∨ (p.1 = j ∧ p.2 ∈ B)

/-- All places of the clusters in `S`. -/
def full (S : Finset V) : Finset (V × Fin k) := univ.filter fun p => p.1 ∈ S

lemma mixed_empty (S : Finset V) (j : V) : mixed S j (∅ : Finset (Fin k)) = full S := by
  ext p; simp [mixed, full]

lemma mixed_univ (S : Finset V) (j : V) : mixed S j (univ : Finset (Fin k)) = full (insert j S) := by
  ext p; simp [mixed, full, or_comm]

lemma mixed_insert (S : Finset V) (j : V) (B : Finset (Fin k)) (b : Fin k) :
    insert (j, b) (mixed S j B) = mixed S j (insert b B) := by
  ext ⟨i, a⟩
  simp only [mixed, mem_insert, mem_filter, mem_univ, true_and, Prod.mk.injEq]
  tauto

lemma mixed_erase {S : Finset V} {j : V} (hj : j ∉ S) (B : Finset (Fin k)) (b : Fin k) :
    (mixed S j B).erase (j, b) = mixed S j (B.erase b) := by
  ext ⟨i, a⟩
  simp only [mixed, mem_erase, mem_filter, mem_univ, true_and, Prod.mk.injEq, ne_eq]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact .inl h2
    · exact .inr ⟨h2.1, fun h => h1 ⟨h2.1, h⟩, h2.2⟩
  · rintro (h | h)
    · exact ⟨fun h' => hj (h'.1 ▸ h), .inl h⟩
    · exact ⟨fun h' => h.2.1 h'.2, .inr ⟨h.1, h.2.2⟩⟩

/-- The left side of the first-step equation for the clusters, as a sum over all pairs. -/
lemma stepSum_pairs (w : V → V → ℝ) (r : ℝ) (f : Finset V → ℝ) (A : Finset V) :
    stepSum w r f A = ∑ x, ∑ y, w x y *
      (if x ∈ A then (if y ∈ A then 0 else r * (f (insert y A) - f A))
      else (if y ∈ A then f (A.erase y) - f A else 0)) := by
  rw [stepSum_eq]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-! ## The equation at a union of full clusters -/

/-- At a union of full clusters only the arrows between clusters matter, so the equation has the factor `e`. -/
lemma stepSum_full (hk : 0 < k) (e r : ℝ) (f : Finset (V × Fin k) → ℝ) (S : Finset V) :
    stepSum (clusters w k e) r f (full S) = e *
      (∑ i ∈ S, ∑ j ∈ Sᶜ, r * w i j * ∑ b, (f (insert (j, b) (full S)) - f (full S))
        + ∑ i ∈ Sᶜ, ∑ j ∈ S, w i j * ∑ b, (f ((full S).erase (j, b)) - f (full S))) := by
  have hk' : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 hk).ne'
  have hm : ∀ (i : V) (a : Fin k), ((i, a) ∈ full S) ↔ i ∈ S := fun i a => by simp [full]
  rw [stepSum_pairs, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, hm, clusters]
  have h1 : ∀ i : V, (∑ _a : Fin k, ∑ j : V, ∑ b : Fin k,
      (e * w i j + (1 - e) * (if i = j then 1 else 0)) / k *
        (if i ∈ S then (if j ∈ S then 0 else r * (f (insert (j, b) (full S)) - f (full S)))
          else (if j ∈ S then f ((full S).erase (j, b)) - f (full S) else 0)))
      = e * ∑ j : V, (if i ∈ S then (if j ∈ S then 0 else r * w i j * ∑ b, (f (insert (j, b) (full S)) - f (full S)))
          else (if j ∈ S then w i j * ∑ b, (f ((full S).erase (j, b)) - f (full S)) else 0)) := by
    intro i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [hi, hj, ite_true, ite_false, mul_zero, sum_const_zero]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hij, ite_false, mul_zero, add_zero, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      field_simp
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hij, ite_false, mul_zero, add_zero, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      field_simp
  rw [sum_congr rfl fun i _ => h1 i, ← mul_sum]
  congr 1
  rw [← sum_add_sum_compl S]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    simp only [hi, ite_true]
    symm
    rw [← sum_add_sum_compl S, add_comm]
    symm
    rw [sum_eq_zero (s := S) (fun j hj => ite_eq_left hj), add_zero]
    exact sum_congr rfl fun j hj => (ite_eq_right (mem_compl.1 hj))
  · refine sum_congr rfl fun i hi => ?_
    simp only [mem_compl.1 hi, ite_false]
    rw [← sum_add_sum_compl S, sum_eq_zero (s := Sᶜ) (fun j hj => ite_eq_right (mem_compl.1 hj)), add_zero]
    exact sum_congr rfl fun j hj => (ite_eq_left hj)

/-! ## Inside one cluster, at `e = 0` -/

/-- All `k` places equally likely. -/
noncomputable def mixing (k : ℕ) (_ _ : Fin k) : ℝ := 1 / k

lemma mixing_isNetwork (hk : 0 < k) : IsNetwork (mixing k) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine ⟨fun _ _ => by unfold mixing; positivity, fun x => ?_, fun x y => .single (by unfold mixing; positivity)⟩
  simp only [mixing, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- At `e = 0` the equation at a set with one mixed cluster is the equation inside that cluster. -/
lemma stepSum_mixed (r : ℝ) (g : Finset (V × Fin k) → ℝ) {S : Finset V} {j : V} (hj : j ∉ S) (B : Finset (Fin k)) :
    stepSum (clusters w k 0) r g (mixed S j B) = stepSum (mixing k) r (fun C => g (mixed S j C)) B := by
  have hm : ∀ (i : V) (a : Fin k), ((i, a) ∈ mixed S j B) ↔ (i ∈ S ∨ (i = j ∧ a ∈ B)) :=
    fun i a => by simp [mixed]
  rw [stepSum_pairs, stepSum_pairs]
  simp only [Fintype.sum_prod_type, clusters, zero_mul, zero_add, sub_zero, one_mul]
  rw [sum_eq_single j]
  · refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single j]
    · refine sum_congr rfl fun b _ => ?_
      simp only [ite_true, hm, hj, false_or, true_and, mixing, mixed_insert, mixed_erase hj]
    · intro i _ hij
      refine sum_eq_zero fun b _ => ?_
      simp [hij.symm]
    · simp
  · intro i _ hij
    refine sum_eq_zero fun a _ => sum_eq_zero fun i' _ => sum_eq_zero fun b _ => ?_
    by_cases h : i = i'
    · subst h
      by_cases hi : i ∈ S <;> simp [hm, hi, hij]
    · simp [h]
  · simp

/-- The chance that `m` mutants take over a well-mixed group of `k`, with `s = 1 / r`. -/
noncomputable def phi (s : ℝ) (k m : ℕ) : ℝ := (1 - s ^ m) / (1 - s ^ k)

lemma phi_step {r : ℝ} (hr : 0 < r) (B : Finset (Fin k)) :
    stepSum (mixing k) r (fun C => phi (1 / r) k #C) B = 0 := by
  unfold stepSum
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  have hB' : 0 < #B := card_pos.2 hB
  have h1 : ∑ x ∈ B, ∑ y ∈ Bᶜ, r * mixing k x y * (phi (1 / r) k #(insert y B) - phi (1 / r) k #B)
      = ∑ x ∈ B, ∑ y ∈ Bᶜ, r * (1 / k) * (phi (1 / r) k (#B + 1) - phi (1 / r) k #B) :=
    sum_congr rfl fun x _ => sum_congr rfl fun y hy => by rw [card_insert_of_notMem (mem_compl.1 hy), mixing]
  have h2 : ∑ x ∈ Bᶜ, ∑ y ∈ B, mixing k x y * (phi (1 / r) k #(B.erase y) - phi (1 / r) k #B)
      = ∑ x ∈ Bᶜ, ∑ y ∈ B, (1 / k : ℝ) * (phi (1 / r) k (#B - 1) - phi (1 / r) k #B) :=
    sum_congr rfl fun x _ => sum_congr rfl fun y hy => by rw [card_erase_of_mem hy, mixing]
  rw [h1, h2]
  simp only [sum_const, nsmul_eq_mul]
  obtain ⟨m, hm⟩ : ∃ m, #B = m + 1 := ⟨#B - 1, by omega⟩
  rw [hm]
  simp only [Nat.add_sub_cancel, phi]
  have : r * (((1 - (1 / r) ^ (m + 1 + 1)) / (1 - (1 / r) ^ k)) - (1 - (1 / r) ^ (m + 1)) / (1 - (1 / r) ^ k))
      = - ((1 - (1 / r) ^ m) / (1 - (1 / r) ^ k) - (1 - (1 / r) ^ (m + 1)) / (1 - (1 / r) ^ k)) := by
    rw [← sub_div, ← sub_div, ← mul_div_assoc, ← neg_div]
    congr 1
    rw [pow_succ (1 / r) (m + 1), pow_succ (1 / r) m]
    field_simp
    ring
  linear_combination (#Bᶜ : ℝ) * (↑(m + 1)) * (1 / k) * this

/-- A check of the definitions against the classical formula of Moran: if the child of every individual goes to all `k` places with
equal chance and `r ≠ 1`, then `m` mutants take over with probability `(1 - (1/r)^m) / (1 - (1/r)^k)`. -/
theorem well_mixed (hk : 0 < k) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (A : Finset (Fin k)) :
    fixation (mixing k) r A = (1 - (1 / r) ^ #A) / (1 - (1 / r) ^ k) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hd : 1 - (1 / r) ^ k ≠ 0 := by
    refine sub_ne_zero.2 fun h => hr1 ?_
    have := (pow_eq_one_iff_of_nonneg (one_div_pos.2 hr).le hk.ne').1 h.symm
    rwa [div_eq_one_iff_eq hr.ne', eq_comm] at this
  have hsol : IsSolution (mixing k) r fun C => phi (1 / r) k #C :=
    ⟨by simp [phi], by simp only [phi, card_univ, Fintype.card_fin, div_self hd], fun C _ _ => phi_step hr C⟩
  exact (congrFun (hsol.unique (mixing_isNetwork hk) hr (fixation_isSolution (mixing_isNetwork hk) hr)) A).symm

/-- Inside one mixed cluster a solution at `e = 0` is given by its values for the empty and for the full cluster. -/
lemma mixed_value (hk : 0 < k) {r : ℝ} (hr : 0 < r) (hs : (1 / r) ^ k ≠ 1) {g : Finset (V × Fin k) → ℝ}
    (hg : ∀ A : Finset (V × Fin k), A.Nonempty → A ≠ univ → stepSum (clusters w k 0) r g A = 0)
    {S : Finset V} {j : V} (hj : j ∉ S) (B : Finset (Fin k)) :
    g (mixed S j B) = g (full S) + (g (full (insert j S)) - g (full S)) * phi (1 / r) k #B := by
  have hd : 1 - (1 / r) ^ k ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set c := g (full (insert j S)) - g (full S) with hc
  have h := eq_zero_of_stepSum (mixing_isNetwork hk) hr
    (h := fun C => (g (mixed S j C) - c * phi (1 / r) k #C) - g (full S)) ?_ ?_ ?_ B
  · linarith
  · simp [mixed_empty, phi]
  · simp only [mixed_univ, card_univ, Fintype.card_fin, phi, div_self hd]
    rw [hc]; ring
  · intro C hC hC'
    have hconst : stepSum (mixing k) r (fun _ => g (full S)) C = 0 := by simp [stepSum]
    rw [stepSum_sub (mixing k) r (fun C => g (mixed S j C) - c * phi (1 / r) k #C) (fun _ => g (full S)), hconst,
      stepSum_sub (mixing k) r (fun C => g (mixed S j C)) (fun C => c * phi (1 / r) k #C),
      stepSum_mul, phi_step hr, ← stepSum_mixed (w := w) r g hj, hg]
    · ring
    · obtain ⟨b, hb⟩ := hC
      exact ⟨(j, b), by simp [mixed, hb]⟩
    · intro h
      refine hC' (eq_univ_iff_forall.2 fun b => ?_)
      have := eq_univ_iff_forall.1 h (j, b)
      simpa [mixed, hj] using this

/-! ## The limit `e → 0` -/

lemma stepSum_tendsto {ι : Type} {l : Filter ι} {W : ι → V → V → ℝ} {f : ι → Finset V → ℝ} {g : Finset V → ℝ} (r : ℝ)
    (hW : ∀ x y, Tendsto (fun n => W n x y) l (𝓝 (w x y))) (hf : ∀ A, Tendsto (fun n => f n A) l (𝓝 (g A)))
    (A : Finset V) : Tendsto (fun n => stepSum (W n) r (f n) A) l (𝓝 (stepSum w r g A)) := by
  unfold stepSum
  exact (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
      ((hW x y).const_mul r).mul ((hf _).sub (hf _))).add
    (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => (hW x y).mul ((hf _).sub (hf _)))

lemma phi_one_pos {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hk : 0 < k) : 0 < phi (1 / r) k 1 := by
  have h1 : 1 < 1 / r := (one_lt_div hr).2 hr1
  have h2 : 1 < (1 / r) ^ k := one_lt_pow₀ h1 hk.ne'
  unfold phi
  rw [pow_one]
  exact div_pos_of_neg_of_neg (by linarith) (by linarith)

/-- **Clusters.** If `gap` is negative in the network `w` for fitness `r ^ k`, then for some `e` it is negative in the network of
clusters of size `k` for fitness `r`. -/
theorem clusters_gap [Nonempty V] (hw : IsNetwork w) (hk : 0 < k) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hgap : gap w (r ^ k) < 0) : ∃ e : ℝ, 0 < e ∧ e < 1 ∧ gap (clusters w k e) r < 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hs1 : 1 < (1 / r) ^ k := one_lt_pow₀ ((one_lt_div hr).2 hr1) hk.ne'
  -- the sequence `e n = 1 / (n + 2)` and a convergent subsequence of the solutions
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1 + 1) with he
  have he0 : ∀ n, 0 < e n := fun n => by simp only [he]; positivity
  have he1 : ∀ n, e n < 1 := fun n => by
    simp only [he]
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hnet : ∀ n, IsNetwork (clusters w k (e n)) := fun n => clusters_isNetwork hw hk (he0 n) (he1 n)
  have hlim : Tendsto e atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    simp [he]
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Finset (V × Fin k) => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g, -, ψ, hψ, hg⟩ := hcomp.tendsto_subseq (x := fun n => fixation (clusters w k (e n)) r)
    fun n A _ => ⟨fixation_nonneg (hnet n) hr A, fixation_le_one (hnet n) hr A⟩
  have hgA : ∀ A, Tendsto (fun n => fixation (clusters w k (e (ψ n))) r A) atTop (𝓝 (g A)) :=
    fun A => (tendsto_pi_nhds.1 hg) A
  have hlimψ : Tendsto (fun n => e (ψ n)) atTop (𝓝 0) := hlim.comp hψ.tendsto_atTop
  have hsol : ∀ n, IsSolution (clusters w k (e n)) r (fixation (clusters w k (e n)) r) :=
    fun n => fixation_isSolution (hnet n) hr
  have g0 : g ∅ = 0 := tendsto_nhds_unique (hgA ∅) (by simp only [(hsol _).empty]; exact tendsto_const_nhds)
  have g1 : g univ = 1 := tendsto_nhds_unique (hgA univ) (by simp only [(hsol _).full]; exact tendsto_const_nhds)
  -- the limit solves the equations at `e = 0`
  have hW : ∀ x y, Tendsto (fun n => clusters w k (e (ψ n)) x y) atTop (𝓝 (clusters w k 0 x y)) := fun x y =>
    ((hlimψ.mul_const _).add ((tendsto_const_nhds.sub hlimψ).mul_const _)).div_const _
  have hstep0 : ∀ A : Finset (V × Fin k), A.Nonempty → A ≠ univ → stepSum (clusters w k 0) r g A = 0 := by
    intro A hA hA'
    refine tendsto_nhds_unique (stepSum_tendsto r hW hgA A) ?_
    have : ∀ n, stepSum (clusters w k (e (ψ n))) r (fixation (clusters w k (e (ψ n))) r) A = 0 :=
      fun n => (hsol _).step A hA hA'
    simp only [this]
    exact tendsto_const_nhds
  have hval := fun {S : Finset V} {j : V} (hj : j ∉ S) (B : Finset (Fin k)) =>
    mixed_value (w := w) hk hr hs1.ne' hstep0 hj B
  -- the equation at unions of full clusters, divided by `e`, in the limit
  have hfull : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      ∑ i ∈ S, ∑ j ∈ Sᶜ, r * w i j * ∑ b, (g (insert (j, b) (full S)) - g (full S))
        + ∑ i ∈ Sᶜ, ∑ j ∈ S, w i j * ∑ b, (g ((full S).erase (j, b)) - g (full S)) = 0 := by
    intro S hS hS'
    have hzero : ∀ n, ∑ i ∈ S, ∑ j ∈ Sᶜ, r * w i j * ∑ b : Fin k,
          (fixation (clusters w k (e (ψ n))) r (insert (j, b) (full S)) - fixation (clusters w k (e (ψ n))) r (full S))
        + ∑ i ∈ Sᶜ, ∑ j ∈ S, w i j * ∑ b : Fin k,
          (fixation (clusters w k (e (ψ n))) r ((full S).erase (j, b)) - fixation (clusters w k (e (ψ n))) r (full S))
        = 0 := by
      intro n
      have h := (hsol (ψ n)).step (full S) ?_ ?_
      · have h' := stepSum_full (w := w) hk (e (ψ n)) r (fixation (clusters w k (e (ψ n))) r) S
        rw [stepSum, h] at h'
        exact (mul_eq_zero.1 h'.symm).resolve_left (he0 _).ne'
      · obtain ⟨i, hi⟩ := hS
        exact ⟨(i, ⟨0, hk⟩), by simp [full, hi]⟩
      · intro h
        refine hS' (eq_univ_iff_forall.2 fun i => ?_)
        simpa [full] using eq_univ_iff_forall.1 h (i, ⟨0, hk⟩)
    refine tendsto_nhds_unique (l := atTop)
      ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          (tendsto_finsetSum _ fun b _ => (hgA (insert (j, b) (full S))).sub (hgA (full S))).const_mul (r * w i j)).add
        (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          (tendsto_finsetSum _ fun b _ => (hgA ((full S).erase (j, b))).sub (hgA (full S))).const_mul (w i j))) ?_
    simp only [hzero]
    exact tendsto_const_nhds
  -- the values inside a cluster turn this into the equations of `w` for fitness `r ^ k`
  set t : ℝ := 1 - phi (1 / r) k (k - 1) with ht
  have hφ : r * phi (1 / r) k 1 = r ^ k * t := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hd : 1 - (1 / r) ^ (m + 1) ≠ 0 := by linarith
    have hrm : r ^ m * (1 / r) ^ m = 1 := by rw [← mul_pow, mul_one_div_cancel hr.ne', one_pow]
    rw [ht, phi, phi, Nat.add_sub_cancel, eq_comm, one_sub_div hd, ← mul_div_assoc, ← mul_div_assoc]
    congr 1
    have e1 : r ^ (m + 1) * (1 - (1 / r) ^ (m + 1) - (1 - (1 / r) ^ m))
        = (r ^ m * (1 / r) ^ m) * r * (1 - 1 / r) := by ring
    rw [e1, hrm]
    field_simp
  have hφ1 := phi_one_pos hr hr1 hk
  have htpos : 0 < t := by
    have : 0 < r ^ k * t := hφ ▸ mul_pos hr hφ1
    exact (mul_pos_iff_of_pos_left (pow_pos hr k)).1 this
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hins : ∀ {S : Finset V} {j : V}, j ∉ S → ∀ b : Fin k,
      g (insert (j, b) (full S)) - g (full S) = phi (1 / r) k 1 * (g (full (insert j S)) - g (full S)) := by
    intro S j hj b
    rw [← mixed_empty S j, mixed_insert, hval hj, hval hj]
    simp [phi]
    ring
  have hdel : ∀ {S : Finset V} {j : V}, j ∈ S → ∀ b : Fin k,
      g ((full S).erase (j, b)) - g (full S) = t * (g (full (S.erase j)) - g (full S)) := by
    intro S j hj b
    have hj' : j ∉ S.erase j := notMem_erase j S
    have h1 : (full S : Finset (V × Fin k)) = mixed (S.erase j) j univ := by rw [mixed_univ, insert_erase hj]
    have h2 : g ((full S).erase (j, b))
        = g (full (S.erase j)) + (g (full S) - g (full (S.erase j))) * phi (1 / r) k (k - 1) := by
      rw [h1, mixed_erase hj', hval hj', card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin, mixed_univ]
    rw [h2, ht]
    ring
  have hX : IsSolution w (r ^ k) fun S => g (full S) := by
    refine ⟨?_, ?_, fun S hS hS' => ?_⟩
    · have : (full ∅ : Finset (V × Fin k)) = ∅ := by simp [full]
      simp only [this, g0]
    · have : (full univ : Finset (V × Fin k)) = univ := by simp [full]
      simp only [this, g1]
    · have h := hfull S hS hS'
      have h1 : ∑ i ∈ S, ∑ j ∈ Sᶜ, r * w i j * ∑ b : Fin k, (g (insert (j, b) (full S)) - g (full S))
          = k * t * ∑ i ∈ S, ∑ j ∈ Sᶜ, r ^ k * w i j * (g (full (insert j S)) - g (full S)) := by
        simp only [mul_sum (a := (k : ℝ) * t)]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
        rw [sum_congr rfl fun b _ => hins (mem_compl.1 hj) b, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        linear_combination (w i j * k * (g (full (insert j S)) - g (full S))) * hφ
      have h2 : ∑ i ∈ Sᶜ, ∑ j ∈ S, w i j * ∑ b : Fin k, (g ((full S).erase (j, b)) - g (full S))
          = k * t * ∑ i ∈ Sᶜ, ∑ j ∈ S, w i j * (g (full (S.erase j)) - g (full S)) := by
        simp only [mul_sum (a := (k : ℝ) * t)]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
        rw [sum_congr rfl fun b _ => hdel hj b, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [h1, h2, ← mul_add] at h
      exact (mul_eq_zero.1 h).resolve_left (mul_pos hk' htpos).ne'
  have hXfix : (fun S => g (full S)) = fixation w (r ^ k) :=
    hX.unique hw (pow_pos hr k) (fixation_isSolution hw (pow_pos hr k))
  -- the sum `gap`, divided by `e`, in the limit
  have hgapeq : ∀ n, gap (clusters w k (e n)) r
      = e n * ∑ i, (1 - temperature w i) * ∑ b : Fin k, fixation (clusters w k (e n)) r {(i, b)} := by
    intro n
    unfold gap fixationFrom
    simp only [clusters_temperature hk, Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring
  have hT : Tendsto (fun n => ∑ i, (1 - temperature w i) * ∑ b : Fin k, fixation (clusters w k (e (ψ n))) r {(i, b)}) atTop
      (𝓝 (∑ i, (1 - temperature w i) * ∑ b : Fin k, g {(i, b)})) :=
    tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun b _ => hgA _).const_mul _
  have hneg : ∑ i, (1 - temperature w i) * ∑ b : Fin k, g {(i, b)} < 0 := by
    have : ∑ i, (1 - temperature w i) * ∑ b : Fin k, g {(i, b)} = k * phi (1 / r) k 1 * gap w (r ^ k) := by
      unfold gap fixationFrom
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hi : ∀ b : Fin k, g {(i, b)} = phi (1 / r) k 1 * fixation w (r ^ k) {i} := by
        intro b
        have h := hins (notMem_empty i) b
        have h0 : (full ∅ : Finset (V × Fin k)) = ∅ := by simp [full]
        rw [h0, g0, sub_zero, sub_zero, insert_empty_eq, insert_empty_eq] at h
        rw [h, ← hXfix]
      rw [sum_congr rfl fun b _ => hi b, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [this]
    exact mul_neg_of_pos_of_neg (mul_pos hk' hφ1) hgap
  obtain ⟨n, hn⟩ := (hT.eventually_lt_const hneg).exists
  exact ⟨e (ψ n), he0 _, he1 _, by rw [hgapeq]; exact mul_neg_of_pos_of_neg (he0 _) hn⟩

end

/-! ## Renaming the places -/

section Rename

variable {U : Type} [Fintype U] [DecidableEq U]

lemma allMutants_rename (σ : V ≃ U) (w : V → V → ℝ) (r : ℝ) (n : ℕ) (A : Finset V) :
    allMutants (fun x y => w (σ.symm x) (σ.symm y)) r n (A.map σ.toEmbedding) = allMutants w r n A := by
  have hm : ∀ (B : Finset V) (x : V), σ x ∈ B.map σ.toEmbedding ↔ x ∈ B := fun B x => by simp
  induction n generalizing A with
  | zero =>
    have : A.map σ.toEmbedding = univ ↔ A = univ := by
      rw [← map_univ_equiv σ]; exact map_inj
    simp only [allMutants, this]
  | succ n ih =>
    simp only [allMutants]
    rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun y _ => ?_
    have h1 : after (A.map σ.toEmbedding) (σ x) (σ y) = (after A x y).map σ.toEmbedding := by
      unfold after
      simp only [hm]
      split_ifs
      · rw [map_insert]; rfl
      · rw [map_erase]; rfl
    have h2 : stepChance (fun x y => w (σ.symm x) (σ.symm y)) r (A.map σ.toEmbedding) (σ x) (σ y) = stepChance w r A x y := by
      unfold stepChance
      rw [← Equiv.sum_comp σ]
      simp only [fitness, hm, Equiv.symm_apply_apply]
    rw [h1, h2, ih]

lemma gap_rename (σ : V ≃ U) (w : V → V → ℝ) (r : ℝ) : gap (fun x y => w (σ.symm x) (σ.symm y)) r = gap w r := by
  unfold gap
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun v _ => ?_
  have h1 : temperature (fun x y => w (σ.symm x) (σ.symm y)) (σ v) = temperature w v := by
    unfold temperature
    rw [← Equiv.sum_comp σ]
    simp only [Equiv.symm_apply_apply]
  have h2 : fixationFrom (fun x y => w (σ.symm x) (σ.symm y)) r (σ v) = fixationFrom w r v := by
    unfold fixationFrom fixation
    have : ({σ v} : Finset U) = ({v} : Finset V).map σ.toEmbedding := by simp
    simp only [this, allMutants_rename]
  rw [h1, h2]

lemma isNetwork_rename (σ : V ≃ U) {w : V → V → ℝ} (hw : IsNetwork w) :
    IsNetwork fun x y => w (σ.symm x) (σ.symm y) where
  nonneg := fun _ _ => hw.nonneg _ _
  row_sum := fun x => by rw [Equiv.sum_comp σ.symm fun y => w (σ.symm x) y]; exact hw.row_sum _
  connected := fun x y => by
    have h : Relation.ReflTransGen (fun a b => 0 < w (σ.symm a) (σ.symm b)) (σ (σ.symm x)) (σ (σ.symm y)) :=
      (hw.connected (σ.symm x) (σ.symm y)).lift σ fun a b hab => by
        change 0 < w (σ.symm (σ a)) (σ.symm (σ b))
        simpa using hab
    rwa [σ.apply_symm_apply, σ.apply_symm_apply] at h

end Rename

/-- Theorem C with the size of the network: `4 k` places are enough as soon as `r ^ k ≤ 3 / 10000`. -/
theorem clusters_of_four {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {k : ℕ} (hk : 0 < k) (h : r ^ k ≤ 3 / 10000) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ IsNetwork (clusters fourPlaces k e) ∧
      randomStart (clusters fourPlaces k e) r < temperatureStart (clusters fourPlaces k e) r := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hg := (gap_neg_iff four_isNetwork _).2 (theorem_B.1 (r ^ k) (pow_pos hr k) h)
  obtain ⟨e, h0, h1, he⟩ := clusters_gap four_isNetwork hk hr hr1 hg
  have hnet := clusters_isNetwork four_isNetwork hk h0 h1
  exact ⟨e, h0, h1, hnet, (gap_neg_iff hnet r).1 he⟩

theorem theorem_C : TheoremC := by
  intro r hr hr1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 3 / 10000 by norm_num) hr1
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · norm_num at hk
    · exact h
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have : NeZero (4 * k) := ⟨by omega⟩
  obtain ⟨e, -, -, hnet, he⟩ := clusters_of_four hr hr1 hk0 hk.le
  refine ⟨4 * k, fun x y => clusters fourPlaces k e (finProdFinEquiv.symm x) (finProdFinEquiv.symm y),
    isNetwork_rename finProdFinEquiv hnet, ?_⟩
  rw [← gap_neg_iff (isNetwork_rename finProdFinEquiv hnet), gap_rename, gap_neg_iff hnet]
  exact he

end Mutant
